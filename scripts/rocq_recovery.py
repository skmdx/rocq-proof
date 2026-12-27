"""Targeted source hints and one prefix replay for a failed compilation."""

import difflib
import heapq
import re
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING

from rocq_diagnostics import (
    IDENTIFIER, Compilation, ProofError, Report, Sentence, annotate_context_hints,
    byte_offset, excerpt, marker_text, parse_show_goals,
)
from rocq_source import (
    PROOF_END, PROOF_START, SENTENCE_END, VERNAC_MODS, candidates, signature_end, strip_comments_and_strings,
)

if TYPE_CHECKING:
    from rocq_proof import Project


NAME = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
MISSING = re.compile(
    rf"""(?:["']?({NAME})["']?\s+was not found\b|Cannot find\s+"""
    rf"""(?:(?:the\s+)?(?:reference|variable|constant|object|identifier|lemma)\s+)?["']?({NAME}))"""
)
APPLICATION = re.compile(r"Illegal application|Not enough arguments|applied to too many", re.I)
HEADS = (
    rf'Cannot infer (?:the )?(?:implicit )?(?:parameter|argument)\s+\S+\s+of\s+"?@?({NAME})',
    rf'Not enough arguments (?:for|to)\s+(?:(?:the )?(?:function|constant|constructor)\s+)?"?@?({NAME})',
    rf'"?@?({NAME})"?\s+(?:is )?applied to too many',
    rf'(?:expression|term|function|constant|constructor)\s+"\(?@?({NAME})',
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


@dataclass(frozen=True)
class ProofSpan:
    start: int
    end: int
    name: str | None
    closed: bool


def scan_proofs(data: bytes) -> tuple[list[ProofSpan], int]:
    """Return (proof byte spans, Admitted count) via comment-safe sentence scanning."""
    source = data.decode()
    masked = strip_comments_and_strings(source)
    spans: list[ProofSpan] = []
    stack: list[tuple[int, str | None]] = []
    admitted = 0
    prev_char = prev_byte = 0
    for end in SENTENCE_END.finditer(masked):
        begin_char, begin_byte = prev_char, prev_byte
        end_char = end.end()
        end_byte = prev_byte + len(source[prev_char:end_char].encode())
        prev_char, prev_byte = end_char, end_byte
        sentence = SENTENCE_PREFIX.sub("", masked[begin_char:end.end()].lstrip("} \t\r\n").rstrip())
        if not sentence:
            continue
        if match := PROOF_END.match(sentence):
            if match[0].strip() == "Admitted":
                admitted += 1
            if stack:
                open_start, open_name = stack.pop()
                spans.append(ProofSpan(open_start, end_byte, open_name, closed=True))
            continue
        if PROOF_START.match(sentence):
            if not stack:
                stack.append((begin_byte, None))
            continue
        if re.match(r"Proof\b", sentence):  # `Proof <term>.` closes immediately.
            if stack:
                open_start, open_name = stack.pop()
                spans.append(ProofSpan(open_start, end_byte, open_name, closed=True))
            continue
        if PROOF_OPEN_ANON.match(sentence):
            stack.append((begin_byte, None))
        elif decl := PROOF_OPEN_DECL.match(sentence):
            if signature_end(sentence) == len(sentence):
                stack.append((begin_byte, decl[1]))
    while stack:
        open_start, open_name = stack.pop()
        spans.append(ProofSpan(open_start, len(data), open_name, closed=False))
    return spans, admitted


def count_admitted(data: bytes) -> int:
    return scan_proofs(data)[1]


def pending_proof_name(data: bytes) -> str | None:
    for span in reversed(scan_proofs(data)[0]):
        if not span.closed:
            return span.name
    return None


def _enclosing_proof(spans: list[ProofSpan], offset: int) -> int | None:
    best = best_width = None
    for idx, span in enumerate(spans):
        if span.start <= offset < span.end:
            width = span.end - span.start
            if best_width is None or width < best_width:
                best, best_width = idx, width
    return best


def subsequent_errors(data: bytes, diagnostics: list[dict], *, limit: int = 4) -> tuple[list[dict], int]:
    """Return (up to `limit` subsequent independent errors, omitted count).

    Once a proof span has an error, its proof state is corrupted for the rest of
    that proof, so later errors in the same proof span are suppressed as cascading.
    """
    errors = [issue for issue in diagnostics if issue["severity"] == "error"]
    if len(errors) <= 1:
        return [], 0
    spans, _ = scan_proofs(data)
    errored_proofs: set[int] = set()
    first_proof = _enclosing_proof(spans, byte_offset(data, errors[0]["start"]))
    if first_proof is not None:
        errored_proofs.add(first_proof)
    independent: list[dict] = []
    for issue in errors[1:]:
        proof_idx = _enclosing_proof(spans, byte_offset(data, issue["start"]))
        if proof_idx is not None:
            if proof_idx in errored_proofs:
                continue
            errored_proofs.add(proof_idx)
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
    return f"{item['name']} ({item['file']}:{item['line']}): {item['statement']}"


def suggestions(name: str, items) -> list[str]:
    query = name.split(".")[-1].casefold()
    matcher = difflib.SequenceMatcher(b=query)

    def ranked():
        for item in items:
            label = item["name"].split(".")[-1].casefold()
            if label == query:
                yield 0, 0, describe(item)
            elif query in label or (len(label) >= 3 and label in query):
                yield 1, abs(len(label) - len(query)), describe(item)
            else:
                matcher.set_seq1(label)
                if matcher.quick_ratio() >= 0.65 and (score := matcher.ratio()) >= 0.65:
                    yield 2, -score, describe(item)

    return [text for _, _, text in heapq.nsmallest(5, ranked())]


def source_hints(diagnostic: dict, data: bytes, tree: Path, staged: list[Path], maps: list) -> str | None:
    """Return an applied name only when its signature still needs About."""
    message = diagnostic["message"].rpartition("Error:")[2]
    if missing := MISSING.search(message):
        name = missing[1] or missing[2]
        hits = suggestions(name, candidates(tree, staged, maps, public=True))
        if hits:
            diagnostic["suggestions"] = hits
        return None
    is_app = bool(APPLICATION.search(message))
    if is_app or re.search(r"Cannot infer", message, re.I):
        # The pretty-printer may hide the head behind notation (e.g. S 0 is 1).
        for pattern in HEADS:
            if match := re.search(pattern, message, re.I):
                name = match[1]
                break
        else:
            if not is_app or "start" not in diagnostic:
                return None
            start = byte_offset(data, diagnostic["start"])
            match = re.match(rf"[\s(@]*({NAME})", data[start:].decode())
            if not match:
                return None
            name = match[1]
    elif "actual_type" in diagnostic and "start" in diagnostic:
        # For a mistyped argument Rocq points at the argument, omitting
        # the head of the application from the error message.
        point = byte_offset(data, diagnostic["start"])
        prefix = strip_comments_and_strings(data[:point].decode())
        match = re.search(rf"(?:\(|:=)\s*@?({NAME})\s+[^().]*$", prefix)
        if not match:
            return None
        name = match[1]
    else:
        return None
    if any(part in RESERVED_KEYWORDS for part in name.split(".")):
        return None
    pattern = re.compile("^" + re.escape(name.split(".")[-1]) + "$")
    hits = [item for item in candidates(tree, staged, maps, pattern)
            if item["name"].endswith("." + name) or item["name"] == name]
    if len(hits) == 1:
        diagnostic["signature"] = describe(hits[0])
        return None
    # Let Rocq resolve ambiguous short names in the actual import context.
    return name


def explain(project: "Project", target: Path, staged: list[Path], data: bytes, offset: int,
            result: Compilation, output: Report) -> None:
    diagnostic = output.diagnostics[-1]
    try:
        about = None if output.pending_proof else source_hints(diagnostic, data, project.tree, staged, project.args.maps)
        goals = output.pending_proof or in_proof(data, result, offset)
        if not goals and not about:
            return
        commands = [f"About {about}."] if about else []
        show_evars = goals and (output.pending_proof or bool(EXISTENTIAL_ERROR_RE.search(diagnostic["message"])))
        if goals:
            commands.extend(["Show Conjectures.", "Show."])
            if show_evars:
                commands.append("Show Existentials.")
        (project.tree / target).write_bytes(data[:offset])
        with output.phase("explain"):
            answers = project.query_each(target, commands)
        if about:
            info = answers.pop(0)
            if info != marker_text(about):
                diagnostic["signature"] = info
        if goals:
            output.proof, output.goals = answers[:2]
            if show_evars:
                output.existentials = answers[2]
            if not output.pending_proof:
                parsed = parse_show_goals(output.goals)
                if parsed:
                    annotate_context_hints(diagnostic, parsed[0])
    except (OSError, ProofError, UnicodeError) as error:
        output.explanation_error = str(error)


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
            last = excerpt(data, Sentence(len(prefix[:start].encode()), offset, 0.0))
    tail = data[offset:].decode()
    masked_tail = strip_comments_and_strings(tail)
    start = 0
    while start < len(masked_tail) and masked_tail[start].isspace():
        start += 1
    command = None
    if start < len(tail):
        end = SENTENCE_END.search(masked_tail, start)
        chunk = tail[start:end.end()] if end else tail[start:].split("\n", 1)[0]
        command = " ".join(chunk.split())[:110]
    return last, command
