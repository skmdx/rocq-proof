"""Compiler diagnostics and query output for rocq-proof."""

import re
import sys
import time
from contextlib import contextmanager
from dataclasses import dataclass, field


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


def render_goals(hypotheses: list[str], conclusions: list[str]) -> str:
    lines = [f"{len(conclusions)} focused goal(s)"]
    if conclusions:
        lines.extend(f"  {hyp}" for hyp in hypotheses)
        lines.append(f"  ⊢ {conclusions[0]}")
    for index, goal in enumerate(conclusions[1:10], 2):
        lines.append(f"subgoal {index}: ⊢ {bounded(goal)}")
    if len(conclusions) > 10:
        lines.append(f"… {len(conclusions)-10} more (probe with -e 'Show N.')")
    return "\n".join(lines)


def show_goals(response: str) -> str:
    """Normalize Rocq Show output without truncating the first goal."""
    context, separator, goals = response.partition("============================")
    if not separator:
        return response
    hypotheses = [line.strip() for line in context.splitlines()[1:] if line.strip()]
    conclusions = re.split(r"(?m)^goal \d+ (?:\([^\n]*\) )?is:\s*", goals)
    return render_goals(hypotheses, [" ".join(goal.split()) for goal in conclusions])


def type_difference(actual: str, expected: str) -> str:
    """Trim equal tokens at both ends, retaining spelling inside the change."""
    token = re.compile(r"[\w']+(?:\.[\w']+)*|->|=>|:=|\S")
    left, right = list(token.finditer(actual)), list(token.finditer(expected))
    start = end = 0
    size = min(len(left), len(right))
    while start < size and left[start][0] == right[start][0]:
        start += 1
    while end < size - start and left[-end-1][0] == right[-end-1][0]:
        end += 1

    def changed(text, tokens):
        part = tokens[start:len(tokens) - end]
        return " ".join(text[part[0].start():part[-1].end()].split()) if part else "∅"

    return f"{changed(actual, left)} → {changed(expected, right)}"


def annotate_types(diagnostic: dict) -> None:
    # Unification errors alone do not assign an expected/actual direction.
    error = diagnostic["message"].rpartition("Error:")[2]
    mismatch = re.search(r'has type\s+"([^"]+)"\s+while it is expected to have type\s+"([^"]+)"', error)
    if mismatch:
        diagnostic.update(actual_type=mismatch[1], expected_type=mismatch[2],
                          type_diff=type_difference(*mismatch.groups()))


def diagnostic_hints(diagnostic: dict):
    if "type_diff" in diagnostic:
        yield "type diff: " + diagnostic["type_diff"]
    if "suggestions" in diagnostic:
        yield "suggestions:\n  " + "\n  ".join(diagnostic["suggestions"])
    if "signature" in diagnostic:
        yield "signature: " + diagnostic["signature"]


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
        for diagnostic in self.diagnostics:
            print(bounded(diagnostic["message"]), file=sys.stderr)
            for hint in diagnostic_hints(diagnostic):
                print(bounded(hint), file=sys.stderr)
        if self.command:
            print("command:", bounded(self.command))
        if self.proof:
            print("proof:", self.proof)
        if self.explanation_error:
            print("explanation unavailable:", bounded(self.explanation_error), file=sys.stderr)
        if self.mode == "probe" and self.at:
            print(f"{self.file}:{self.at}")
        if self.goals:
            print(show_goals(self.goals))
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
            print(f"timeout during {self.timeout_phase}", file=sys.stderr)
        if self.error:
            print("rocq-proof:", bounded(self.error), file=sys.stderr)
        elif self.mode == "check":
            print(f"checked {self.file}")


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


IDENTIFIER = r"[^\W\d][\w']*"


def qualified_names(names: list[str], kind: str = "theorem") -> None:
    for name in names:
        if not re.fullmatch(rf"{IDENTIFIER}(?:\.{IDENTIFIER})*", name):
            raise ProofError(f"expected a qualified {kind} name: {name}")


def trial_commands(steps: list[str], marker: str) -> list[str]:
    """Run each tactic once, then undo the sentence including evar assignments."""
    if not steps:
        return []
    # Show omits given-up goals until the last active goal disappears. Check
    # the existential state too, without counting already-shelved siblings.
    existentials = [f"About {marker}Evars.", "Show Existentials."]
    lines = list(existentials)
    for tactic in steps:
        # Ltac progress tests the proof state, including context-only changes.
        # idtac messages survive backtracking, distinguishing failure from a
        # successful no-op. numgoals counts only the focused goal's children.
        lines += [
            f"About {marker}Step.",
            f'tryif progress (tryif ({tactic}) then idtac "{marker}OK" else idtac) '
            f'then let n := numgoals in idtac "{marker}Progress" n else idtac.',
            f"About {marker}Goals.",
            "Show.",
            *existentials,
            "Undo.",
        ]
    lines.append(f"About {marker}End.")
    return lines


def pending_goals(existentials: str) -> int:
    return len(re.findall(r"\((?:shelved|given up)\)$", existentials, re.MULTILINE))


def read_trials(text: str, steps: list[str], marker: str, failed: bool, timeout: bool) -> tuple[str, list[Step]]:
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
        tactic = steps[index]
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
