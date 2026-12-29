"""Targeted source hints and one prefix replay for a failed compilation."""

import difflib
import heapq
import re
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING

from rocq_diagnostics import (
    IDENTIFIER, Compilation, ProofError, Report, annotate_context_hints,
    byte_offset, compact_signature, find_hypothesis, location, marker_text, parse_show_goals,
)
from rocq_source import (
    DECLARATION_RE, PROOF_END, PROOF_START, SENTENCE_END, VERNAC_MODS, candidates, signature_end,
    strip_comments_and_strings,
)

if TYPE_CHECKING:
    from rocq_proof import Project


NAME = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
MISSING = re.compile(
    rf"""(?:["']?({NAME})["']?\s+was not found\b|Cannot find\s+"""
    rf"""(?:(?:the\s+)?(?:reference|variable|constant|object|identifier|lemma)\s+)?["']?({NAME}))"""
)
APPLICATION = re.compile(r"Illegal application|Not enough arguments|applied to too many", re.I)
APP_HEADS = (
    rf'Not enough arguments\s+(?:applied\s+to|for|to)\s+(?:(?:the\s+)?(?:function|constant|constructor)\s+|the\s+)?"?@?({NAME})',
    rf'"?@?({NAME})"?\s+(?:is\s+)?applied to too many',
    rf'(?:expression|term|function|constant|constructor)\s+"\(?@?({NAME})',
)
IMPLICIT_HEADS = (
    rf'Cannot infer\s+(?:the\s+)?(?:implicit\s+)?(?:parameter|argument)\s+\S+\s+of\s+"?@?({NAME})',
    rf'found\s+for\s+(?:the\s+)?implicit\s+(?:parameter|argument)\s+\S+\s+of\s+"?@?({NAME})',
)
SENTENCE_PREFIX = re.compile(rf"^(?:(?:Time|Timeout\s+\d+)\s+)*{VERNAC_MODS}(?:(?:Time|Timeout\s+\d+)\s+)*")
PROOF_OPEN_DECL = re.compile(
    r"(?:Program\s+)?(?:Theorem|Lemma|Fact|Remark|Corollary|Proposition|Property|Example|"
    r"Definition|Fixpoint|CoFixpoint|Instance)(?:\s+([\w']+)|\s*:)"
)
PROOF_OPEN_ANON = re.compile(r"(?:Goal|(?:Next\s+)?Obligation)\b")
EXISTENTIAL_ERROR_RE = re.compile(
    r"proof term is not complete|Attempt to save an incomplete proof|"
    r"existential|shelved|given up|Cannot instantiate metavariable|Unable to find an instance",
    re.I,
)
RESERVED_KEYWORDS = frozenset({
    "_", "as", "at", "by", "cofix", "else", "end", "exists", "exists2",
    "fix", "for", "forall", "fun", "if", "in", "let", "match", "return",
    "then", "using", "where", "with", "Prop", "Set", "SProp", "Type",
    "Axiom", "CoFixpoint", "Definition", "Fixpoint", "Hypothesis",
    "Parameter", "Theorem", "Variable",
})


NO_PROOF_EDITING = "Command not supported (No proof-editing in progress)."
MISSING_REF_RE = re.compile(rf"The (?:reference|variable)\s+({NAME})\s+was not found\b")


@dataclass(frozen=True)
class ProofSpan:
    start: int
    end: int
    name: str | None
    closed: bool


@dataclass(frozen=True)
class DeclSpan:
    start: int
    end: int
    names: tuple[str, ...]


def _decl_names(scopes: list[tuple[str, str]], identifier: str) -> tuple[str, ...]:
    if identifier.startswith('"') or any(kind == "Module Type" for kind, _ in scopes):
        return ()
    modules = [module for kind, module in scopes if kind == "Module" and module]
    return (identifier, *(".".join([*modules[i:], identifier]) for i in range(len(modules))))


def _scan_structure(data: bytes) -> tuple[list[ProofSpan], list[DeclSpan], int]:
    """Return (proof spans, declaration spans, Admitted count) via comment-safe scanning."""
    source = data.decode()
    masked = strip_comments_and_strings(source)
    proof_spans: list[ProofSpan] = []
    decl_spans: list[DeclSpan] = []
    proof_stack: list[tuple[int, str | None, tuple[str, ...]]] = []
    scopes: list[tuple[str, str]] = []
    admitted = 0
    prev_char = prev_byte = 0
    for end in SENTENCE_END.finditer(masked):
        begin_char, begin_byte = prev_char, prev_byte
        end_char = end.end()
        end_byte = prev_byte + len(source[prev_char:end_char].encode())
        prev_char, prev_byte = end_char, end_byte
        sentence = SENTENCE_PREFIX.sub("", masked[begin_char:end_char].lstrip("} \t\r\n").rstrip())
        if not sentence:
            continue
        if match := PROOF_END.match(sentence):
            if match[0].strip() == "Admitted":
                admitted += 1
            if proof_stack:
                open_start, open_name, open_names = proof_stack.pop()
                proof_spans.append(ProofSpan(open_start, end_byte, open_name, closed=True))
                if open_names:
                    decl_spans.append(DeclSpan(open_start, end_byte, open_names))
            continue
        if PROOF_START.match(sentence):
            if not proof_stack:
                proof_stack.append((begin_byte, None, ()))
            continue
        if re.match(r"Proof\b", sentence):  # `Proof <term>.` closes immediately.
            if proof_stack:
                open_start, open_name, open_names = proof_stack.pop()
                proof_spans.append(ProofSpan(open_start, end_byte, open_name, closed=True))
                if open_names:
                    decl_spans.append(DeclSpan(open_start, end_byte, open_names))
            continue
        if PROOF_OPEN_ANON.match(sentence):
            proof_stack.append((begin_byte, None, ()))
            continue
        decl_names: tuple[str, ...] = ()
        if not proof_stack and (decl_match := DECLARATION_RE.match(masked, begin_char, end.start())):
            kind, identifier = decl_match.groups()
            if kind == "End":
                if scopes:
                    scopes.pop()
                continue
            if kind == "Section":
                scopes.append((kind, ""))
                continue
            if kind.startswith("Module"):
                statement = masked[decl_match.start("kind"):end.start()]
                if ":=" not in statement:
                    scopes.append((kind, identifier))
                elif names := _decl_names(scopes, identifier):
                    decl_spans.append(DeclSpan(begin_byte, end_byte, names))
                continue
            decl_names = _decl_names(scopes, identifier)
        if decl := PROOF_OPEN_DECL.match(sentence):
            if signature_end(sentence) == len(sentence):
                proof_stack.append((begin_byte, decl[1], decl_names))
                continue
        if decl_names:
            decl_spans.append(DeclSpan(begin_byte, end_byte, decl_names))
    while proof_stack:
        open_start, open_name, open_names = proof_stack.pop()
        proof_spans.append(ProofSpan(open_start, len(data), open_name, closed=False))
        if open_names:
            decl_spans.append(DeclSpan(open_start, len(data), open_names))
    return proof_spans, decl_spans, admitted


def scan_proofs(data: bytes) -> tuple[list[ProofSpan], int]:
    """Return (proof byte spans, Admitted count) via comment-safe sentence scanning."""
    spans, _, admitted = _scan_structure(data)
    return spans, admitted


def count_admitted(data: bytes) -> int:
    return scan_proofs(data)[1]


def pending_proof_name(data: bytes) -> str | None:
    for span in reversed(scan_proofs(data)[0]):
        if not span.closed:
            return span.name
    return None


def _enclosing_span(spans: Sequence[ProofSpan | DeclSpan], offset: int) -> int | None:
    best = best_width = None
    for idx, span in enumerate(spans):
        if span.start <= offset < span.end:
            width = span.end - span.start
            if best_width is None or width < best_width:
                best, best_width = idx, width
    return best


def subsequent_errors(data: bytes, diagnostics: list[dict], *, limit: int = 4) -> tuple[list[dict], int]:
    """Return (up to `limit` subsequent independent errors, omitted count).

    Suppresses cascading errors within an already-errored proof span,
    no-proof-editing errors after an earlier error, and missing-reference
    errors naming a top-level declaration whose span already errored.
    """
    errors = [issue for issue in diagnostics if issue["severity"] == "error"]
    if len(errors) <= 1:
        return [], 0
    proof_spans, decl_spans, _ = _scan_structure(data)
    errored_proofs: set[int] = set()
    errored_decls: set[str] = set()

    def mark(offset: int) -> None:
        if (proof_idx := _enclosing_span(proof_spans, offset)) is not None:
            errored_proofs.add(proof_idx)
        if (decl_idx := _enclosing_span(decl_spans, offset)) is not None:
            errored_decls.update(decl_spans[decl_idx].names)

    mark(byte_offset(data, errors[0]["start"]))
    independent: list[dict] = []
    for issue in errors[1:]:
        offset = byte_offset(data, issue["start"])
        proof_idx = _enclosing_span(proof_spans, offset)
        message = issue["message"]
        suppressed = (
            (proof_idx is not None and proof_idx in errored_proofs)
            or NO_PROOF_EDITING in message
            or bool((missing := MISSING_REF_RE.search(message)) and missing[1] in errored_decls)
        )
        mark(offset)
        if not suppressed:
            independent.append(issue)
    return independent[:limit], max(0, len(independent) - limit)


def in_proof(data: bytes, result: Compilation, offset: int) -> bool:
    """Look backwards over completed Rocq sentences, including proofs omitting Proof."""
    for span in reversed(result.spans):
        if span.end > offset:
            continue
        sentence = strip_comments_and_strings(data[span.start:span.end].decode()).lstrip("} \t\r\n").rstrip()
        sentence = SENTENCE_PREFIX.sub("", sentence)
        if PROOF_END.match(sentence):
            return False
        if PROOF_START.match(sentence) or PROOF_OPEN_ANON.match(sentence):
            return True
        if re.match(r"Proof\b", sentence):  # Proof <term>. closes immediately.
            return False
        if PROOF_OPEN_DECL.match(sentence):
            return signature_end(sentence) == len(sentence)
    return False


def describe(item: dict) -> str:
    prefix = "Local " if item.get("local") else ""
    return f"{item['name']} ({item['file']}:{item['line']}): {prefix}{item['statement']}"


def _module_rank(mod_path: str, qualifier: str) -> int:
    if not qualifier:
        return 0
    if mod_path == qualifier or mod_path.endswith("." + qualifier):
        return 0
    if f".{qualifier}." in f".{mod_path}.":
        return 1
    return 2


def suggestions(name: str, items) -> list[str]:
    full_query = name.casefold()
    qualifier, _, query = full_query.rpartition(".")
    matcher = difflib.SequenceMatcher(b=query)

    def ranked():
        for item in items:
            if item["name"] == "-":
                continue
            full_name = item["name"].casefold()
            mod_path, _, label = full_name.rpartition(".")
            depth = full_name.count(".") + 1
            is_local = 1 if item.get("local") else 0
            if qualifier and (full_name == full_query or full_name.endswith("." + full_query)):
                yield 0, is_local, depth, describe(item)
            elif label == query:
                yield 1, _module_rank(mod_path, qualifier), is_local, depth, describe(item)
            elif query in label:
                yield 2, _module_rank(mod_path, qualifier), is_local, len(label) - len(query), depth, describe(item)
            else:
                matcher.set_seq1(label)
                is_sub = len(label) >= 3 and label in query
                if is_sub or matcher.quick_ratio() >= 0.65:
                    score = matcher.ratio()
                    if is_sub or score >= 0.65:
                        yield 3, _module_rank(mod_path, qualifier), -score, is_local, depth, describe(item)

    return [entry[-1] for entry in heapq.nsmallest(5, ranked())]


def _hint_name(diagnostic: dict, data: bytes) -> str | None:
    """Extract the applied symbol name referenced by a diagnostic, if any."""
    message = diagnostic["message"].rpartition("Error:")[2]
    if MISSING.search(message):
        return None
    if "Reason is:" in message:
        message = message.rpartition("Reason is:")[2]
    if APPLICATION.search(message):
        # The pretty-printer may hide the head behind notation (e.g. S 0 is 1).
        for pattern in APP_HEADS:
            if match := re.search(pattern, message, re.I):
                name = match[1]
                break
        else:
            if "start" not in diagnostic:
                return None
            start = byte_offset(data, diagnostic["start"])
            match = re.match(rf"[\s(@]*({NAME})", data[start:].decode())
            if not match:
                return None
            name = match[1]
    elif re.search(r"Cannot infer", message, re.I):
        for pattern in IMPLICIT_HEADS:
            if match := re.search(pattern, message, re.I):
                name = match[1]
                break
        else:
            return None
    elif "actual_type" in diagnostic and "start" in diagnostic:
        # For a mistyped argument Rocq points at the argument, omitting
        # the head of the application from the error message.
        point = byte_offset(data, diagnostic["start"])
        prefix = strip_comments_and_strings(data[:point].decode())
        match = re.search(rf"(?:\(|:=)\s*@?({NAME})\s+[^().:;,|=<>]*$", prefix)
        if not match:
            return None
        name = match[1]
    else:
        return None
    if any(part in RESERVED_KEYWORDS for part in name.split(".")):
        return None
    return name


def source_hints(
    diagnostic: dict,
    data: bytes,
    tree: Path,
    staged: list[Path],
    maps: list,
    *,
    target: Path | None = None,
    hypotheses: Sequence[str] = (),
) -> str | None:
    """Return an applied name only when its signature still needs About."""
    message = diagnostic["message"].rpartition("Error:")[2]
    if missing := MISSING.search(message):
        name = missing[1] or missing[2]
        hits = suggestions(name, candidates(tree, staged, maps, public=True, include_local=True))
        if hits:
            diagnostic["suggestions"] = hits
        return None
    name = _hint_name(diagnostic, data)
    if name is None:
        return None
    unqualified = "." not in name
    if unqualified and find_hypothesis(hypotheses, name):
        return None
    pattern = re.compile("^" + re.escape(name.split(".")[-1]) + "$")
    hits = [
        item for item in candidates(tree, staged, maps, pattern, public=True, include_local=True)
        if (item["name"].endswith("." + name) or item["name"] == name)
        and not (
            unqualified
            and item.get("local")
            and (item["file"] != str(target) if target is not None else len(staged) > 1)
        )
    ]
    if len(hits) == 1:
        diagnostic["signature"] = describe(hits[0])
        return None
    # Let Rocq resolve ambiguous short names in the actual import context.
    return name


def should_attach_signature(name: str, info: str, *, showing_goals: bool) -> bool:
    """Keep `About` output unless missing or already printed as a local goal hypothesis."""
    if info == marker_text(name):
        return False
    if showing_goals and (
        "Hypothesis of the goal context." in info
        or "Constant (let in) of the goal context." in info
    ):
        return False
    return True


def explain(project: "Project", target: Path, staged: list[Path], data: bytes, offset: int,
            result: Compilation, output: Report,
            explain_timeout: float | None = None, prefix_time: float = 0.0) -> None:
    diagnostic = output.diagnostics[-1]
    try:
        about = None if output.pending_proof else source_hints(
            diagnostic, data, project.tree, staged, project.args.maps, target=target,
        )
        goals = output.pending_proof or in_proof(data, result, offset)
        if not goals and not about:
            return
        if explain_timeout is not None and (explain_timeout < 1.5 or (prefix_time + 1.0) >= explain_timeout * 0.75):
            output.explanation_error = f"skipped: prefix took {prefix_time:.1f}s (budget {explain_timeout:.1f}s)"
            return
        commands = [f"About {about}."] if about else []
        show_evars = goals and (output.pending_proof or bool(EXISTENTIAL_ERROR_RE.search(diagnostic["message"])))
        if goals:
            commands.extend(["Show Conjectures.", "Show."])
            if show_evars:
                commands.append("Show Existentials.")
        (project.tree / target).write_bytes(data[:offset])
        with output.phase("explain"):
            answers = project.query_each(target, commands, timeout=explain_timeout)
        info = answers.pop(0) if about else None
        if goals:
            output.proof, output.goals = answers[:2]
            if show_evars:
                output.existentials = answers[2]
            if not output.pending_proof:
                parsed = parse_show_goals(output.goals)
                if parsed:
                    annotate_context_hints(diagnostic, parsed[0])
                    if about is None and "signature" in diagnostic:
                        hint = _hint_name(diagnostic, data)
                        if hint and "." not in hint and find_hypothesis(parsed[0], hint):
                            diagnostic.pop("signature", None)
        if about and info is not None and should_attach_signature(about, info, showing_goals=bool(output.goals)):
            diagnostic["signature"] = compact_signature(info)
    except (OSError, ProofError, UnicodeError) as error:
        output.explanation_error = str(error)


def _compact_line(text: str, limit: int, head: int, tail: int) -> str:
    if len(text) <= limit:
        return text
    return f"{text[:head].rstrip()} … {text[-tail:].lstrip()}"


def _next_command(data: bytes, offset: int) -> tuple[int | None, str | None]:
    tail = data[offset:].decode()
    masked_tail = strip_comments_and_strings(tail)
    start = 0
    while start < len(masked_tail) and masked_tail[start].isspace():
        start += 1
    if start >= len(tail):
        return None, None
    end = SENTENCE_END.search(masked_tail, start)
    chunk = tail[start:end.end()] if end else tail[start:].split("\n", 1)[0]
    return offset + len(tail[:start].encode()), _compact_line(" ".join(chunk.split()), 240, 150, 80)


def timeout_command_offset(data: bytes, offset: int) -> int | None:
    """Return the byte offset where the hung command after `offset` starts, if any."""
    return _next_command(data, offset)[0]


def format_timeout_command(data: bytes, offset: int) -> str | None:
    """Return the compacted hung command after `offset`, with `(at LINE:COL)` if on a later line."""
    cmd_offset, command = _next_command(data, offset)
    if command is None:
        return None
    if cmd_offset is not None and b"\n" in data[offset:cmd_offset]:
        return f"{command} (at {location(data, cmd_offset)})"
    return command


def timeout_context(data: bytes, offset: int) -> tuple[str | None, str | None]:
    """Return (last_completed_excerpt, hung_command) around completed byte `offset`."""
    last = None
    if offset > 0:
        prefix = data[:offset].decode()
        masked = strip_comments_and_strings(prefix)
        trimmed = len(masked.rstrip())
        if trimmed:
            prev_end = 0
            for match in SENTENCE_END.finditer(masked):
                if match.end() < trimmed:
                    prev_end = match.end()
            start = prev_end
            while start < trimmed and masked[start].isspace():
                start += 1
            start_byte = len(prefix[:start].encode())
            text = " ".join(data[start_byte:offset].decode().split())
            last = f"{location(data, start_byte)}  {_compact_line(text, 180, 110, 60)}"
    _, command = _next_command(data, offset)
    return last, command
