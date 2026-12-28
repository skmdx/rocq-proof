"""Compiler diagnostics and query output for rocq-proof."""

import re
import sys
import time
from collections.abc import Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field


IDENTIFIER = r"[^\W\d][\w']*"
TYPE_TOKEN_RE = re.compile(r"[\w']+(?:\.[\w']+)*|<->|->|=>|:=|\S")
UNABLE_TO_APPLY_RE = re.compile(
    r'Unable to apply lemma of type\s+"([^"]+)"(?:\s+on hypothesis of type\s+"([^"]+)")?'
)
UNIFY_RES = (
    re.compile(r'Unable to unify\s+"([^"]+)"\s+with\s+"([^"]+)"'),
    re.compile(r'\(\s*cannot unify\s+"([^"]+)"\s+and\s+"([^"]+)"\s*\)'),
)
ALREADY_USED_RE = re.compile(rf"(?:The variable\s+)?({IDENTIFIER})\s+is already (?:used|declared)\.")
ENV_DECL_RE = re.compile(rf"^{IDENTIFIER}(?:\s*,\s*{IDENTIFIER})*(?:\s*,$|\s+:=?(?:\s|$))")
NAME_LIST_CONT_RE = re.compile(rf"^{IDENTIFIER}(?:\s*,\s*{IDENTIFIER})*\s*,$")
ENV_BINDING_RE = re.compile(rf"^[ \t]*({IDENTIFIER}(?:\s*,\s*{IDENTIFIER})*)\s+(:=?)(\s+[\s\S]*)$")
LEADING_ENV_RE = re.compile(r"^(?P<prefix>[ \t]*(?:Error:[ \t]+)?)In environment:?[ \t]*$")
TRAILING_ENV_SAME_LINE_RE = re.compile(r"^(.*?)(?:[ \t]+|^)in[ \t]+environment:[ \t]*$")
TRAILING_ENV_IN_RE = re.compile(r"^(.*?)(?:[ \t]+|^)in[ \t]*$")
TRAILING_ENV_ONLY_RE = re.compile(r"^[ \t]*environment:[ \t]*$")
TRAILING_ENV_RE = re.compile(r"\s+in environment:.*$")


class ProofError(Exception):
    pass


class RocqTimeout(ProofError):
    def __init__(self, message: str, output: bytes = b""):
        super().__init__(message)
        self.output = output.decode(errors="replace")


def bounded(text: str) -> str:
    """Keep both ends so long contexts cannot push errors out of the report."""
    if len(text) > 980:
        return text[:300] + "\n…\n" + text[-640:]
    return text


def render_goals(hypotheses: Sequence[str], conclusions: Sequence[str], *,
                 shelf: Sequence[str] = (), stack: Sequence[str] = (), given_up: Sequence[str] = ()) -> str:
    lines = [f"{len(conclusions)} focused goal(s)"]
    if conclusions:
        lines.extend(f"  {hyp}" for hyp in hypotheses)
        lines.append(f"  ⊢ {conclusions[0]}")
    for index, goal in enumerate(conclusions[1:10], 2):
        lines.append(f"subgoal {index}: ⊢ {bounded(goal)}")
    if len(conclusions) > 10:
        lines.append(f"… {len(conclusions)-10} more (probe with --goal N)")
    for label, items in (("stack", stack), ("shelf", shelf), ("given up", given_up)):
        if items:
            lines.append(f"{label} ({len(items)}):")
            for item in items[:5]:
                lines.append(f"  ⊢ {bounded(' '.join(item.split()))}")
            if len(items) > 5:
                lines.append(f"  … {len(items) - 5} more")
    return "\n".join(lines)


def render_selected_goals(total: int, items: Sequence[tuple[int, Sequence[str], str]]) -> str:
    """Render full hypotheses and conclusions for explicitly selected 1-based subgoals."""
    lines = [f"{total} focused goal(s)"]
    for index, hypotheses, conclusion in items:
        lines.append(f"goal {index}:")
        lines.extend(f"  {hyp}" for hyp in hypotheses)
        lines.append(f"  ⊢ {conclusion}")
    return "\n".join(lines)


def parse_existentials(existentials: str) -> tuple[list[str], list[str]]:
    """Extract (shelved, given_up) goals from Rocq `Show Existentials.` output."""
    shelf: list[str] = []
    given_up: list[str] = []
    for block in re.split(r"(?m)^Existential \d+ =\s*", existentials):
        entry = " ".join(block.split())
        match = re.match(r"(\?[\w']+)\s*:\s*\[.*?\|-\s*(.+)\]\s*\((shelved|given up)\)$", entry)
        if not match:
            continue
        name, ty, status = match.groups()
        label = f"{name} : {ty}" if not name.startswith("?Goal") else ty
        (shelf if status == "shelved" else given_up).append(label)
    return shelf, given_up


def parse_show_goals(response: str) -> tuple[list[str], list[str]] | None:
    """Extract (hypotheses, conclusions) from Rocq `Show.` output with focused goals."""
    context, separator, goals = response.partition("============================")
    if not separator:
        return None
    hypotheses: list[str] = []
    for line in context.splitlines()[1:]:
        if not line.strip():
            continue
        if hypotheses and (
            line.startswith("    ")
            or (":" not in hypotheses[-1] and hypotheses[-1].endswith(","))
        ):
            hypotheses[-1] = f"{hypotheses[-1]} {line.strip()}"
        else:
            hypotheses.append(line.strip())
    conclusions = re.split(r"(?m)^goal \d+ (?:\([^\n]*\) )?is:\s*", goals)
    return hypotheses, [" ".join(goal.split()) for goal in conclusions]


def show_goals(response: str, existentials: str | None = None) -> str:
    """Normalize Rocq Show output without truncating the first goal."""
    shelf, given_up = parse_existentials(existentials) if existentials else ([], [])
    parsed = parse_show_goals(response)
    if parsed is None:
        if shelf or given_up or response.strip() == "No more goals.":
            return render_goals([], [], shelf=shelf, given_up=given_up)
        return response
    hypotheses, conclusions = parsed
    return render_goals(hypotheses, conclusions, shelf=shelf, given_up=given_up)


def _boundary_match(actual: str, expected: str, *, arrow: str = " → ") -> tuple[int, str]:
    left = list(TYPE_TOKEN_RE.finditer(actual))
    right = list(TYPE_TOKEN_RE.finditer(expected))
    start = end = 0
    size = min(len(left), len(right))
    while start < size and left[start][0] == right[start][0]:
        start += 1
    while end < size - start and left[-end - 1][0] == right[-end - 1][0]:
        end += 1

    def changed(text, tokens):
        part = tokens[start:len(tokens) - end]
        return " ".join(text[part[0].start():part[-1].end()].split()) if part else "∅"

    return start + end, f"{changed(actual, left)}{arrow}{changed(expected, right)}"


def type_difference(actual: str, expected: str) -> str:
    """Trim equal tokens at both ends, retaining spelling inside the change."""
    return _boundary_match(actual, expected)[1]


def _top_level_index(text: str, target: str, start: int = 0) -> int | None:
    depth = 0
    i = start
    limit = len(text) - len(target)
    while i <= limit:
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif depth == 0 and text.startswith(target, i):
            if target == "->" and i > 0 and text[i - 1] == "<":
                i += 1
                continue
            return i
        i += 1
    return None


def _strip_outer_parens(text: str) -> str:
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for i, ch in enumerate(text):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
                if depth == 0 and i < len(text) - 1:
                    return text
        if depth != 0:
            return text
        text = text[1:-1].strip()
    return text


def _iff_sides(lemma_type: str) -> tuple[str, str] | None:
    """Return (lhs, rhs) when the lemma conclusion is an equivalence `lhs <-> rhs`."""
    body = _strip_outer_parens(lemma_type)
    while True:
        if re.match(r"forall\b", body):
            comma = _top_level_index(body, ",", 6)
            if comma is None:
                break
            body = _strip_outer_parens(body[comma + 1:])
            continue
        arrow = _top_level_index(body, "->")
        if arrow is not None:
            body = _strip_outer_parens(body[arrow + 2:])
            continue
        break
    iff = _top_level_index(body, "<->")
    if iff is None:
        return None
    lhs, rhs = body[:iff].strip(), body[iff + 3:].strip()
    return (lhs, rhs) if lhs and rhs else None


def find_hypothesis(hypotheses: Sequence[str], name: str) -> str | None:
    """Return the first hypothesis declaration introducing `name` (handling `a, b : T`)."""
    for hyp in hypotheses:
        head = hyp.split(":", 1)[0]
        if name in (part.strip() for part in head.split(",")):
            return hyp
    return None


def annotate_types(diagnostic: dict) -> None:
    # Unification errors alone do not assign an expected/actual direction.
    error = diagnostic["message"].rpartition("Error:")[2]
    mismatch = re.search(r'has type\s+"([^"]+)"\s+while it is expected to have type\s+"([^"]+)"', error)
    if mismatch:
        diagnostic.update(actual_type=mismatch[1], expected_type=mismatch[2],
                          type_diff=type_difference(*mismatch.groups()))
        return
    apply_err = UNABLE_TO_APPLY_RE.search(error)
    if apply_err:
        lemma_type = " ".join(apply_err[1].split())
        if sides := _iff_sides(lemma_type):
            diagnostic.setdefault("hints", []).append(
                "equivalence (<->) lemma; try rewrite, apply ->, or apply <-"
            )
            if apply_err[2]:
                hyp_type = " ".join(apply_err[2].split())
                shared, diff = max((_boundary_match(hyp_type, side) for side in sides),
                                   key=lambda pair: pair[0])
                if shared > 0 and diff != "∅ → ∅":
                    diagnostic["type_diff"] = diff
        return
    for pattern in UNIFY_RES:
        if unify := pattern.search(error):
            shared, diff = _boundary_match(unify[1], unify[2], arrow=" ↔ ")
            if shared > 0 and diff != "∅ ↔ ∅":
                diagnostic["type_diff"] = diff
                return


def annotate_context_hints(diagnostic: dict, hypotheses: Sequence[str]) -> None:
    """Attach Ltac hints that depend on the focused goal's local context."""
    error = diagnostic["message"].rpartition("Error:")[2]
    if match := ALREADY_USED_RE.search(error):
        name = match[1]
        if existing := find_hypothesis(hypotheses, name):
            diagnostic.setdefault("hints", []).append(
                f"colliding hypothesis: {existing} (choose a fresh name or clear {name})"
            )


@dataclass(frozen=True)
class _Binding:
    names: list[str]
    op: str
    rhs_tail: str
    norm_rhs: str


def _parse_binding(text: str) -> _Binding | None:
    """Parse `a, b : T` or `x := v : T` into its names, operator, raw RHS, and normalized RHS."""
    match = ENV_BINDING_RE.match(text)
    if not match:
        return None
    rhs_norm = " ".join(match[3].split())
    if not rhs_norm:
        return None
    names = [part.strip() for part in match[1].split(",")]
    return _Binding(names, match[2], match[3], f"{match[2]} {rhs_norm}")


def _parse_env_block(
    lines: Sequence[str], start: int,
) -> tuple[str, list[tuple[list[str], _Binding]], int]:
    """Consume contiguous environment declarations starting at `start`."""
    if start >= len(lines):
        return "", [], start
    first = lines[start]
    indent = first[:len(first) - len(first.lstrip(" \t"))]
    entries: list[tuple[list[str], _Binding]] = []
    idx = start
    while idx < len(lines):
        line = lines[idx]
        if not line.startswith(indent):
            break
        rest = line[len(indent):]
        if not rest or rest[0] in " \t" or not ENV_DECL_RE.match(rest):
            break
        entry_start = idx
        raw_lines = [line]
        idx += 1
        valid = True
        while NAME_LIST_CONT_RE.match(rest):
            if idx >= len(lines) or not lines[idx].startswith(indent):
                valid = False
                break
            next_rest = lines[idx][len(indent):].lstrip(" \t")
            if not ENV_DECL_RE.match(next_rest):
                valid = False
                break
            raw_lines.append(lines[idx])
            rest = next_rest
            idx += 1
        if not valid:
            idx = entry_start
            break
        while idx < len(lines):
            cont = lines[idx]
            if not cont.strip() or not cont.startswith(indent):
                break
            if len(cont) <= len(indent) or cont[len(indent)] not in " \t":
                break
            raw_lines.append(cont)
            idx += 1
        parsed = _parse_binding("\n".join(raw_lines))
        if parsed is None:
            idx = entry_start
            break
        entries.append((raw_lines, parsed))
    return indent, entries, idx


def _filter_env_entries(
    indent: str,
    entries: Sequence[tuple[list[str], _Binding]],
    displayed: set[tuple[str, str]],
) -> tuple[list[str], bool]:
    kept: list[str] = []
    removed = False
    for raw_lines, binding in entries:
        remaining = [name for name in binding.names if (name, binding.norm_rhs) not in displayed]
        if len(remaining) == len(binding.names):
            kept.extend(raw_lines)
        elif remaining:
            removed = True
            kept.append(f"{indent}{', '.join(remaining)} {binding.op}{binding.rhs_tail}")
        else:
            removed = True
    return kept, removed


def _match_trailing_env(lines: Sequence[str], idx: int) -> tuple[str, list[str], int] | None:
    line = lines[idx]
    if match := TRAILING_ENV_SAME_LINE_RE.match(line):
        return match[1].rstrip(), [line], idx + 1
    if (
        idx + 1 < len(lines)
        and TRAILING_ENV_ONLY_RE.match(lines[idx + 1])
        and (match := TRAILING_ENV_IN_RE.match(line))
    ):
        return match[1].rstrip(), [line, lines[idx + 1]], idx + 2
    return None


def dedup_environment(message: str, hypotheses: Sequence[str]) -> str:
    """Drop environment bindings already displayed in the focused goal hypotheses."""
    if not hypotheses:
        return message
    displayed: set[tuple[str, str]] = set()
    for hyp in hypotheses:
        if binding := _parse_binding(hyp):
            displayed.update((name, binding.norm_rhs) for name in binding.names)
    if not displayed:
        return message

    lines = message.splitlines()
    out: list[str] = []
    changed = False
    idx = 0
    while idx < len(lines):
        line = lines[idx]
        if match := LEADING_ENV_RE.match(line):
            indent, entries, end = _parse_env_block(lines, idx + 1)
            if entries:
                kept, removed = _filter_env_entries(indent, entries, displayed)
                if removed:
                    if kept:
                        changed = True
                        out.append(line)
                        out.extend(kept)
                        idx = end
                        continue
                    body_idx = end
                    while body_idx < len(lines) and not lines[body_idx].strip():
                        body_idx += 1
                    if body_idx < len(lines):
                        changed = True
                        prefix = match.group("prefix")
                        if prefix.strip():
                            out.append(f"{prefix}{lines[body_idx]}")
                            idx = body_idx + 1
                        else:
                            idx = body_idx
                        continue
            out.extend(lines[idx:end])
            idx = end
            continue

        trailing = _match_trailing_env(lines, idx)
        if trailing is not None:
            trimmed, header_lines, decl_start = trailing
            indent, entries, end = _parse_env_block(lines, decl_start)
            if entries:
                kept, removed = _filter_env_entries(indent, entries, displayed)
                if removed:
                    changed = True
                    if kept:
                        out.extend(header_lines)
                        out.extend(kept)
                    elif trimmed:
                        out.append(trimmed)
                    idx = end
                    continue
            out.extend(lines[idx:end])
            idx = end
            continue

        out.append(line)
        idx += 1

    return "\n".join(out).rstrip("\r\n") if changed else message


def _strip_environment(message: str) -> str:
    """Drop Rocq's leading `In environment` context listing, preserving the error body."""
    lines = message.lstrip("\r\n").splitlines()
    if not lines or lines[0].strip() not in ("In environment", "In environment:"):
        return message
    idx = 1
    while idx < len(lines) and (
        lines[idx].startswith((" ", "\t")) or ENV_DECL_RE.match(lines[idx])
    ):
        idx += 1
    body = "\n".join(lines[idx:]).strip()
    return body or message


def concise_error(message: str) -> str:
    """Collapse a diagnostic message to one bounded line for multi-error summaries."""
    text = " ".join(_strip_environment(message).split())
    text = TRAILING_ENV_RE.sub("", text)
    if len(text) > 180:
        return text[:60] + " … " + text[-115:]
    return text


def normalize_proof_name(name: str | None) -> str | None:
    if not name:
        return None
    names = [part.strip() for part in name.splitlines() if part.strip() and part.strip() != "Unnamed_thm"]
    return ", ".join(names) if names else None


def format_pending_proof(file: str, at: str, proof_name: str | None = None) -> str:
    name = normalize_proof_name(proof_name)
    label = f"pending proof {name}" if name else "pending proof"
    return f"{file}:{at}: {label} (all preceding declarations checked)"


def admitted_note(count: int) -> str | None:
    if not count:
        return None
    return f"note: {count} Admitted {'proof' if count == 1 else 'proofs'} remaining"


def diagnostic_hints(diagnostic: dict):
    if "type_diff" in diagnostic:
        yield "type diff: " + diagnostic["type_diff"]
    for hint in diagnostic.get("hints", ()):
        yield "hint: " + hint
    if "suggestions" in diagnostic:
        yield "suggestions:\n  " + "\n  ".join(diagnostic["suggestions"])
    if "signature" in diagnostic:
        yield "signature: " + diagnostic["signature"]


@dataclass(frozen=True)
class Trial:
    label: str
    expr: str


@dataclass
class Step:
    tactic: str
    status: str
    goals: str = ""
    message: str = ""


@dataclass
class Report:
    mode: str
    file: str
    error: str | None = None
    at: str | None = None
    diagnostics: list[dict] = field(default_factory=list)
    slow: list[dict] = field(default_factory=list)
    steps: list[Step] = field(default_factory=list)
    proof: str | None = None
    command: str | None = None
    goals: str | None = None
    existentials: str | None = None
    pending_proof: bool = False
    admitted: int = 0
    explanation_error: str | None = None
    output: str | None = None
    target_reused: bool = False
    closed: list[str] = field(default_factory=list)
    kernel: bool = False
    timeout_phase: str | None = None
    profile: dict[str, float] | None = None

    @contextmanager
    def phase(self, name: str):
        start = time.monotonic()
        try:
            yield
        except RocqTimeout:
            self.timeout_phase = name
            raise
        finally:
            if self.profile is not None:
                self.profile[name] = time.monotonic() - start

    def emit(self) -> None:
        def err(*args: object) -> None:
            sys.stdout.flush()
            print(*args, file=sys.stderr, flush=True)

        if self.pending_proof:
            err(format_pending_proof(self.file, self.at or "", self.proof))
            if self.explanation_error:
                err("explanation unavailable:", bounded(self.explanation_error))
            if self.goals:
                err(show_goals(self.goals, self.existentials))
        else:
            parsed_goals = parse_show_goals(self.goals) if self.goals else None
            hypotheses = parsed_goals[0] if parsed_goals else ()
            for diagnostic in self.diagnostics:
                err(bounded(dedup_environment(diagnostic["message"], hypotheses)))
                for hint in diagnostic_hints(diagnostic):
                    err(bounded(hint))
            if self.command:
                print("command:", bounded(self.command))
            if self.proof:
                print("proof:", self.proof)
            if self.explanation_error:
                err("explanation unavailable:", bounded(self.explanation_error))
            if self.mode == "probe" and self.at:
                print(f"{self.file}:{self.at}")
            if self.goals:
                print(show_goals(self.goals, self.existentials))
        if self.output:
            print(bounded(self.output))
        for i, step in enumerate(self.steps, 1):
            print(f"try {i} {step.status}: {bounded(step.tactic)}")
            if step.message:
                print(bounded(step.message))
            if step.goals and step.status == "progress":
                print(show_goals(step.goals))
        if self.target_reused:
            print(f"reused target {self.file} (compile only)")
        if self.closed:
            print("closed:", ", ".join(self.closed))
        if self.kernel:
            print("rocq check succeeded")
        for item in self.slow:
            print(f"{item['seconds']:7.3f}s  {item['start']}  {item['command']}")
        if self.profile:
            print("profile:", " ".join(f"{name}={seconds:.3f}s" for name, seconds in self.profile.items()))
        if self.timeout_phase:
            err(f"timeout during {self.timeout_phase}")
        if self.error:
            if not self.pending_proof:
                err("rocq-proof:", bounded(self.error))
        elif self.mode == "check":
            print(f"checked {self.file}")
            if note := admitted_note(self.admitted):
                print(note)


def location(data: bytes, offset: int) -> str:
    line = data.count(b"\n", 0, offset) + 1
    return f"{line}:{offset - data.rfind(b'\n', 0, offset) - 1}"


def byte_offset(data: bytes, where: str) -> int:
    """Match Rocq's one-based line, zero-based UTF-8 byte convention."""
    match = re.fullmatch(r"([1-9]\d*)(?::(\d+))?", where)
    if not match:
        raise ProofError("expected LINE or LINE:BYTE")
    line, column = int(match[1]), int(match[2] or 0)
    rows = data.split(b"\n")
    if match[2] is None:
        line = min(line, len(rows))
    if line > len(rows) or column > len(rows[line - 1]):
        raise ProofError(f"position outside source: {where}")
    start = sum(len(row) + 1 for row in rows[:line - 1])
    if column < len(rows[line - 1]) and rows[line - 1][column] & 0xC0 == 0x80:
        raise ProofError(f"position splits a UTF-8 character: {where}")
    return start + column


@dataclass(frozen=True)
class Sentence:
    start: int
    end: int
    seconds: float


@dataclass(frozen=True)
class Compilation:
    returncode: int
    log: str
    spans: list[Sentence]
    timeout: bool = False


def trace(output: str) -> tuple[str, list[Sentence]]:
    # Rocq parses the sentences. Its -time stream is flushed even when a
    # later tactic times out, whereas -time-file can lose the last block.
    timing = re.compile(r"^Chars (\d+) - (\d+) \[.*\] ([\d.]+) secs .*?$", re.MULTILINE)
    spans = [Sentence(int(a), int(b), float(s)) for a, b, s in timing.findall(output)]
    return "\n".join(line for line in output.splitlines() if not timing.match(line)), spans


def failure_offset(data: bytes, result: Compilation, output: Report) -> int:
    """Use Rocq's sentence boundaries, including on a truncated -time stream."""
    diagnostic = {"severity": "error", "message": result.log.strip()}
    annotate_types(diagnostic)
    output.diagnostics.append(diagnostic)
    if result.timeout:
        if not output.timeout_phase:
            output.timeout_phase = "compile"
        if not result.spans:
            raise ProofError("timeout before the first completed sentence")
        offset = result.spans[-1].end
    elif "pending proofs in file" in result.log:
        return len(data)
    else:
        sites = re.findall(r'File "[^"]+", line (\d+), characters (\d+)-(\d+):', result.log)
        if not sites:
            raise ProofError("no source position in diagnostic; use probe FILE.v:LINE[:BYTE]")
        line, start, end = sites[-1]
        point = byte_offset(data, f"{line}:{start}")
        # A multiline site's end column is relative to its first line.
        diagnostic.update(start=location(data, point), end=location(data, point + int(end) - int(start)))
        offset = 0
        for span in reversed(result.spans):
            if span.start <= point < span.end:
                output.command = data[span.start:span.end].decode().strip()
                return span.start
            if span.end <= point:
                offset = span.end
                break
    # A parse error or timeout has no timing record for the failed sentence.
    # Replay only the completed prefix, and quote the next source line as a hint.
    remaining = data[offset:].lstrip()
    if remaining:
        output.command = remaining.split(b"\n", 1)[0].decode()
    return offset


def excerpt(data: bytes, span: Sentence) -> str:
    text = " ".join(data[span.start:span.end].decode().split())
    return f"{location(data, span.start)}  {text[:110]}"


def marker_text(marker: str) -> str:
    return f"{marker} not a defined object."


def qualified_names(names: list[str], kind: str = "theorem") -> None:
    for name in names:
        if not re.fullmatch(rf"{IDENTIFIER}(?:\.{IDENTIFIER})*", name):
            raise ProofError(f"expected a qualified {kind} name: {name}")


def trial_commands(steps: Sequence[Trial], marker: str) -> list[str]:
    """Run each tactic once, then undo the sentence including evar assignments."""
    if not steps:
        return []
    # Show omits given-up goals until the last active goal disappears. Check
    # the existential state too, without counting already-shelved siblings.
    existentials = [f"About {marker}Evars.", "Show Existentials."]
    lines = list(existentials)
    for step in steps:
        # Ltac progress tests the proof state, including context-only changes.
        # idtac messages survive backtracking, distinguishing failure from a
        # successful no-op. numgoals counts only the focused goal's children.
        # Keep spaces inside parens so a leading `*` never opens a `(*` comment.
        lines += [
            f"About {marker}Step.",
            f'tryif progress (tryif ( {step.expr} ) then idtac "{marker}OK" else idtac) '
            f'then let n := numgoals in idtac "{marker}Progress" n else idtac.',
            f"About {marker}Goals.",
            "Show.",
            *existentials,
            "Undo.",
        ]
    lines.append(f"About {marker}End.")
    return lines


def pending_goals(existentials: str) -> int:
    shelf, given_up = parse_existentials(existentials)
    return len(shelf) + len(given_up)


def read_trials(text: str, steps: Sequence[Trial], marker: str, failed: bool, timeout: bool) -> tuple[str, list[Step]]:
    """Recover complete trials and the interrupted trial, leaving later ones for a new batch."""
    body, end, tail = text.partition(marker_text(marker + "End"))
    prefix, *blocks = body.split(marker_text(marker + "Step"))
    if not blocks or (end and failed):
        raise ProofError((tail or text).strip() or "trial batch failed before the first tactic")
    if not failed and (not end or len(blocks) != len(steps)):
        raise ProofError("incomplete trial output")
    output, sep, baseline = prefix.partition(marker_text(marker + "Evars"))
    if not sep:
        raise ProofError("missing initial proof state")
    pending = pending_goals(baseline)
    results = []
    for index, block in enumerate(blocks):
        tactic = steps[index].label
        if failed and index == len(blocks) - 1:
            results.append(Step(tactic, "timeout" if timeout else "failed", message=block.strip()))
            continue
        messages, sep, state = block.partition(marker_text(marker + "Goals"))
        goals, evars, remaining = state.partition(marker_text(marker + "Evars"))
        if not sep or not evars:
            raise ProofError("missing trial goal output")
        count = re.search(rf"^{marker}Progress (\d+)$", messages, re.MULTILINE)
        message = ""
        if count:
            if pending_goals(remaining) > pending:
                message = "A goal was shelved or given up."
            status = "solved" if count[1] == "0" and not message else "progress"
        elif marker + "OK" in messages:
            status = "unchanged"
        else:
            status = "failed"
        results.append(Step(tactic, status, goals.strip(), message))
    return output.strip(), results
