"""Compiler diagnostics and query output for rocq-proof."""

import re
import sys
import time
from collections.abc import Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field


IDENTIFIER = r"[^\W\d][\w']*"
TYPE_TOKEN_RE = re.compile(r"@\{|\?[\w']+|[\w']+(?:\.[\w']+)*|<->|->|=>|:=|\S")
TYPE_MISMATCH_RE = re.compile(
    r'has type\s+"([^"]+)"\s+while it is expected to have type\s+"([^"]+)"'
)
UNABLE_TO_APPLY_RE = re.compile(
    r'Unable to apply lemma of type\s+"([^"]+)"(?:\s+on hypothesis of type\s+"([^"]+)")?'
)
UNIFY_RES = (
    re.compile(r'Unable to unify\s+"([^"]+)"\s+with\s+"([^"]+)"'),
    re.compile(r'(?:[;(]\s*)cannot\s+unify\s+"([^"]+)"\s+and\s+"([^"]+)"\s*\)'),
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
ERROR_RE = re.compile(r"^Error:.*", re.MULTILINE | re.DOTALL)
_ALPHA_TOKEN_RE = re.compile(
    rf'"(?:""|[^"])*"|{IDENTIFIER}(?:\.{IDENTIFIER})*|@\{{|<->|->|=>|:=|\S'
)
_BARE_IDENT_RE = re.compile(rf"^{IDENTIFIER}$")
_BINDER_TERMINATORS = {"forall": ",", "exists": ",", "fun": "=>"}
_HEADER_TERMINATORS = {**_BINDER_TERMINATORS, "let": ":=", "fix": ":=", "cofix": ":="}
_TOP_LEVEL_SCAN_RE = re.compile(
    rf'"(?:""|[^"])*"|{IDENTIFIER}(?:\.{IDENTIFIER})*|@\{{|:{{2,}}=?|:=|:>|<:|=>|[,;:()\[\]{{}}]'
)
_BINDER_OPENS = ("(", "[", "{")
_CLOSE_FOR = {"(": ")", "[": "]", "{": "}", "@{": "}"}
UNIVERSE_BLOCK_RE = re.compile(r"@\{([^{}]+)\}")
UNIVERSE_CONSTRAINT_RE = re.compile(
    r"\(\*(?:(?!\*\)|\(\*)[\s\S])*?\|=(?:(?!\*\)|\(\*)[\s\S])*?\*\)"
)
MAX_TYPE_DIFF = 600
_UNIVERSE_INCONSISTENCY_RE = re.compile(
    r"(?:[;(]\s*)?(?:universe inconsistency|the universe constraints are inconsistent)\b[\s\S]*$",
    re.I,
)
_UNIVERSE_NAME_RE = re.compile(rf"{IDENTIFIER}(?:\.[\w']+)*")
_UNIVERSE_TOKEN_RE = re.compile(r"max\([^()]*\)\S*|\S+")
_UNIVERSE_SORTS = frozenset({"Set", "Prop", "SProp", "Type"})
_UNIVERSE_CLAUSE_WORDS = frozenset({
    "universe", "inconsistency", "the", "constraints", "are", "inconsistent",
    "cannot", "enforce", "because", "max",
})
_EVAR_REF = r'(?:"[^"]+"|\?' + r"[\w']+)"
# Parenthesized reasons emitted by Rocq `explain_unification_error` (`vernac/himsg.ml`).
_UNIFICATION_REASON_START_RE = re.compile(
    r"\(\s*(?:"
    r'cannot\s+satisfy\s+constraint\s+"'
    r'|cannot\s+unify\s+"'
    rf'|cannot\s+define\s+{_EVAR_REF}\s+with\s+term\s+"'
    rf'|cannot\s+instantiate\s+{_EVAR_REF}\s+because\s+"'
    rf'|{_EVAR_REF}\s+has\s+otherwise\s+to\s+unify\s+with\s+"'
    rf"|instance\s+for\s+{_EVAR_REF}\s+refers\s+to\s+a\s+metavariable\b"
    rf"|unable\s+to\s+find\s+a\s+well-typed\s+instantiation\s+for\s+{_EVAR_REF}"
    r")"
)
_REASON_PAIR_RES = (
    re.compile(r'cannot\s+unify\s+"([^"]+)"\s+and\s+"([^"]+)"'),
    re.compile(r'cannot\s+satisfy\s+constraint\s+"([^"]+)"\s+==\s+"([^"]+)"'),
    re.compile(r'cannot\s+ensure\s+that\s+"([^"]+)"\s+is\s+a\s+subtype\s+of\s+"([^"]+)"'),
    re.compile(r'has\s+otherwise\s+to\s+unify\s+with\s+"([^"]+)"\s+which\s+is\s+incompatible\s+with\s+"([^"]+)"'),
)
_SCOPE_ITEM = r"(?:section|module(?: type)?)\s+[^\s,]+"
UNCLOSED_SCOPE_RE = re.compile(
    rf"The {_SCOPE_ITEM}(?:(?:,\s*{_SCOPE_ITEM})*\s+and\s+{_SCOPE_ITEM}\s+need|\s+needs)\s+to be closed\."
)
_NON_BINDER_KEYWORDS = frozenset({
    "forall", "fun", "exists", "let", "in", "match", "with", "end",
    "if", "then", "else", "fix", "cofix", "as", "return", "where", "struct",
})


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


def _compact_universe_constraints(text: str) -> str:
    """Summarize oversized Rocq `(* ... |= ... *)` universe-constraint comments."""
    if "|=" not in text or "(*" not in text:
        return text

    def shorten(match: re.Match[str]) -> str:
        block = match[0]
        lines = block.splitlines()
        if len(lines) <= 6 and len(block) <= 320:
            return block
        if len(lines) > 6:
            head = [_compact_span(line, 240, 120, 80) for line in lines[:3]]
            tail = [_compact_span(line, 240, 120, 80) for line in lines[-2:]]
            return "\n".join([*head, f"  … ({len(lines) - 5} more constraint lines) …", *tail])
        return _compact_span(block, 280, 140, 100)

    return UNIVERSE_CONSTRAINT_RE.sub(shorten, text)


def _compact_output_universes(text: str) -> str:
    """Summarize oversized `@{...}` blocks in command output while keeping short instances verbatim."""
    if "@{" not in text:
        return text

    def shorten(match: re.Match[str]) -> str:
        inner = match[1].strip()
        tokens = inner.split()
        if len(inner) > 200 and len(tokens) > 8:
            return f"@{{{tokens[0]} {tokens[1]} … ({len(tokens) - 4} more) … {tokens[-2]} {tokens[-1]}}}"
        return match[0]

    return UNIVERSE_BLOCK_RE.sub(shorten, text)


def bounded_output(text: str) -> str:
    """Bound command output while keeping leading type signatures ahead of trailing constraints."""
    text = _compact_universe_constraints(text)
    if len(text) > 1200:
        text = _compact_output_universes(text)
    if len(text) > 1200:
        return text[:720] + "\n…\n" + text[-320:]
    return text


def _referenced_universes(clause: str) -> frozenset[str]:
    return frozenset(
        name
        for name in _UNIVERSE_NAME_RE.findall(clause)
        if name not in _UNIVERSE_SORTS and name.lower() not in _UNIVERSE_CLAUSE_WORDS
    )


def _compact_universe_blocks(text: str, referenced: frozenset[str] = frozenset()) -> str:
    """Collapse verbose `@{...}` blocks, keeping any tokens referencing `referenced` levels."""
    def shorten(match: re.Match[str]) -> str:
        inner = match[1].strip()
        tokens = _UNIVERSE_TOKEN_RE.findall(inner) if referenced else inner.split()
        if len(inner) <= 40 and len(tokens) <= 4:
            return match[0]
        if not referenced:
            return "@{...}"
        kept: list[str] = []
        seen: set[str] = set()
        for raw_tok in tokens:
            tok = " ".join(raw_tok.split())
            if tok not in seen and any(name in referenced for name in _UNIVERSE_NAME_RE.findall(tok)):
                seen.add(tok)
                kept.append(tok)
        if not kept:
            return "@{...}"
        if len(kept) == len(tokens):
            return match[0]
        return f"@{{... {' '.join(kept)} ...}}"

    return UNIVERSE_BLOCK_RE.sub(shorten, text)


def compact_signature(info: str) -> str:
    """Collapse verbose `@{...}` universe lists so `bounded()` keeps the type signature."""
    return _compact_universe_blocks(info)


def _same_modulo_universes(actual: str, expected: str) -> bool:
    return (
        " ".join(UNIVERSE_BLOCK_RE.sub("@{...}", actual).split())
        == " ".join(UNIVERSE_BLOCK_RE.sub("@{...}", expected).split())
    )


def _differs_only_in_universes(actual: str, expected: str) -> bool:
    """Return True when two terms differ exclusively inside `@{...}` universe blocks."""
    if "@{" not in actual or "@{" not in expected:
        return False
    if " ".join(actual.split()) == " ".join(expected.split()):
        return False
    return _same_modulo_universes(actual, expected)


def _is_pure_universe_mismatch(actual: str, expected: str) -> bool:
    """Return True when two terms differ only inside universe blocks that compact away."""
    if " ".join(actual.split()) == " ".join(expected.split()):
        return False
    return " ".join(compact_signature(actual).split()) == " ".join(compact_signature(expected).split())


def _unification_reason(message: str) -> str | None:
    """Return the parenthesized `explain_unification_error` clause, if present."""
    match = _UNIFICATION_REASON_START_RE.search(message)
    if not match:
        return None
    start = match.start()
    depth = 0
    in_quote = False
    for i in range(start, len(message)):
        ch = message[i]
        if ch == '"':
            in_quote = not in_quote
        elif not in_quote:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    return message[start:i + 1]
    return message[start:]


def _unification_reason_is_non_universe(message: str) -> bool | None:
    """Classify an `explain_unification_error` clause: True if non-universe, False if universe, None if absent."""
    if _UNIVERSE_INCONSISTENCY_RE.search(message):
        return False
    reason = _unification_reason(message)
    if reason is None:
        return None
    return not any(
        _differs_only_in_universes(match[1], match[2])
        for pattern in _REASON_PAIR_RES
        for match in pattern.finditer(reason)
    )


def _comparison_pairs(message: str) -> list[tuple[str, str]]:
    pairs: list[tuple[str, str]] = []
    for pattern in (TYPE_MISMATCH_RE, *UNIFY_RES):
        for match in pattern.finditer(message):
            pairs.append((match[1], match[2]))
    for match in UNABLE_TO_APPLY_RE.finditer(message):
        if match[2]:
            lemma_type = " ".join(match[1].split())
            hyp_type = " ".join(match[2].split())
            pairs.append((lemma_type, hyp_type))
            if sides := _iff_sides(lemma_type):
                pairs.extend((hyp_type, side) for side in sides)
    return pairs


def compact_diagnostic_universes(message: str) -> str:
    """Collapse verbose `@{...}` blocks unless universe levels are the error itself."""
    if "@{" not in message:
        return message
    if clause := _UNIVERSE_INCONSISTENCY_RE.search(message):
        if len(message) <= 980:
            return message
        prefix, suffix = message[:clause.start()], clause[0]
        return _compact_universe_blocks(prefix, _referenced_universes(suffix)) + suffix
    reason_non_universe = _unification_reason_is_non_universe(message)
    if reason_non_universe is False:
        return message
    if reason_non_universe is None and any(
        _is_pure_universe_mismatch(a, b) for a, b in _comparison_pairs(message)
    ):
        return message
    return compact_signature(message)


def _compact_diff_pair(actual: str, expected: str, *, preserve_universes: bool) -> tuple[str, str]:
    if preserve_universes or _is_pure_universe_mismatch(actual, expected):
        return actual, expected
    return compact_signature(actual), compact_signature(expected)


def _compact_span(text: str, limit: int, head: int, tail: int) -> str:
    if len(text) <= limit:
        return text
    return f"{text[:head].rstrip()} … {text[-tail:].lstrip()}"


def _compact_hypothesis(hyp: str) -> str:
    """Keep focused-goal hypotheses bounded without dropping names or types."""
    hyp = compact_signature(hyp)
    match = ENV_BINDING_RE.match(hyp)
    if match and match[2] == ":=" and (parts := _split_let_rhs(match[3])) is not None:
        body, typ = parts
        if len(body) <= 200 and len(typ) <= 400:
            return hyp
        return (
            f"{hyp[:match.end(1)]} := "
            f"{_compact_span(body, 200, 80, 40)} : "
            f"{_compact_span(typ, 400, 160, 160)}"
        )
    return _compact_span(hyp, 600, 260, 260)


def _compact_hypotheses(hypotheses: Sequence[str]) -> list[str]:
    """Keep focused-goal hypothesis lists bounded while preserving leading context and recent locals."""
    compacted = [_compact_hypothesis(hyp) for hyp in hypotheses]
    if len(compacted) <= 16 and sum(len(hyp) for hyp in compacted) <= 1400:
        return compacted

    tail_count = 0
    tail_chars = 0
    for hyp in reversed(compacted):
        if tail_count >= 10:
            break
        if tail_count >= 3 and tail_chars + len(hyp) > 900:
            break
        tail_count += 1
        tail_chars += len(hyp)

    tail_start = len(compacted) - tail_count
    if tail_start < 2:
        return compacted

    head_count = 0
    total_chars = tail_chars
    for hyp in compacted[: min(2, tail_start - 2)]:
        if total_chars + len(hyp) > 1200:
            break
        head_count += 1
        total_chars += len(hyp)

    omitted = tail_start - head_count
    return [
        *compacted[:head_count],
        f"… ({omitted} more hypotheses; probe with --goal 1)",
        *compacted[tail_start:],
    ]


def render_goals(hypotheses: Sequence[str], conclusions: Sequence[str], *,
                 shelf: Sequence[str] = (), stack: Sequence[str] = (), given_up: Sequence[str] = ()) -> str:
    lines = [f"{len(conclusions)} focused goal(s)"]
    if conclusions:
        lines.extend(f"  {hyp}" for hyp in _compact_hypotheses(hypotheses))
        lines.append(f"  ⊢ {_compact_span(compact_signature(conclusions[0]), 1200, 560, 560)}")
    for index, goal in enumerate(conclusions[1:10], 2):
        lines.append(f"subgoal {index}: ⊢ {_compact_span(compact_signature(goal), 240, 110, 110)}")
    if len(conclusions) > 10:
        lines.append(f"… {len(conclusions)-10} more (probe with --goal N)")
    for label, items in (("stack", stack), ("shelf", shelf), ("given up", given_up)):
        if items:
            lines.append(f"{label} ({len(items)}):")
            for item in items[:5]:
                lines.append(f"  ⊢ {_compact_span(compact_signature(' '.join(item.split())), 240, 110, 110)}")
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
    """Normalize Rocq Show output with bounded context and goals."""
    shelf, given_up = parse_existentials(existentials) if existentials else ([], [])
    parsed = parse_show_goals(response)
    if parsed is None:
        if shelf or given_up or response.strip() == "No more goals.":
            return render_goals([], [], shelf=shelf, given_up=given_up)
        return response
    hypotheses, conclusions = parsed
    return render_goals(hypotheses, conclusions, shelf=shelf, given_up=given_up)


_PREFIX_STOP = frozenset({"(", "[", "{", "@{", "->", "<->", ",", ";", ":", "=>", ":="})
_SUFFIX_STOP = frozenset({")", "]", "}", ",", ";", "->", "<->"})


def _delimiter_imbalance(tokens: Sequence[re.Match[str]]) -> tuple[int, int]:
    """Return (unmatched_close_count, unmatched_open_count) for `()[]{}` in `tokens`."""
    stack: list[str] = []
    unmatched_close = 0
    for tok in tokens:
        ch = tok[0]
        if ch in _CLOSE_FOR:
            stack.append(_CLOSE_FOR[ch])
        elif ch in (")", "]", "}"):
            if stack and stack[-1] == ch:
                stack.pop()
            else:
                unmatched_close += 1
    return unmatched_close, len(stack)


def _is_infix_op(tok: str) -> bool:
    return tok in ("->", "<->", "=>", ":=") or (
        len(tok) == 1 and not tok.isalnum() and tok not in "()[]{}'\"_?@!~#."
    )


def _dangling_edge(
    part_l: Sequence[re.Match[str]],
    part_r: Sequence[re.Match[str]],
    index: int,
) -> bool:
    if not part_l and not part_r:
        return False
    if part_l and part_r and all(_is_infix_op(t[0]) for t in part_l) and all(_is_infix_op(t[0]) for t in part_r):
        return False
    return bool((part_l and _is_infix_op(part_l[index][0])) or (part_r and _is_infix_op(part_r[index][0])))


def _dangling_suffix(
    part_l: Sequence[re.Match[str]],
    part_r: Sequence[re.Match[str]],
) -> bool:
    return _dangling_edge(part_l, part_r, -1)


def _dangling_prefix(
    part_l: Sequence[re.Match[str]],
    part_r: Sequence[re.Match[str]],
) -> bool:
    return _dangling_edge(part_l, part_r, 0)


def _has_top_level_infix(tokens: Sequence[re.Match[str]]) -> bool:
    depth = 0
    for tok in tokens:
        ch = tok[0]
        if ch in _CLOSE_FOR:
            depth += 1
        elif ch in (")", "]", "}"):
            if depth > 0:
                depth -= 1
        elif depth == 0 and _is_infix_op(ch):
            return True
    return False


def _backoff_start_to_boundary(
    tokens: Sequence[re.Match[str]], start: int, *, initial_depth: int = 0, min_steps: int = 0,
) -> int:
    depth = initial_depth
    steps = 0
    while start > 0:
        tok = tokens[start - 1][0]
        if depth == 0 and steps >= min_steps and tok in _PREFIX_STOP:
            break
        if tok in (")", "]", "}"):
            depth += 1
        elif tok in _CLOSE_FOR and depth > 0:
            depth -= 1
        start -= 1
        steps += 1
    return start


def _backoff_end_to_boundary(
    tokens: Sequence[re.Match[str]], end: int, *, initial_depth: int = 0, min_steps: int = 0,
) -> int:
    depth = initial_depth
    steps = 0
    while end > 0:
        tok = tokens[-end][0]
        if depth == 0 and steps >= min_steps and tok in _SUFFIX_STOP:
            break
        if tok in _CLOSE_FOR:
            depth += 1
        elif tok in (")", "]", "}") and depth > 0:
            depth -= 1
        end -= 1
        steps += 1
    return end


def _boundary_match(actual: str, expected: str, *, arrow: str = " → ") -> tuple[int, str]:
    left = list(TYPE_TOKEN_RE.finditer(actual))
    right = list(TYPE_TOKEN_RE.finditer(expected))
    start = end = 0
    size = min(len(left), len(right))
    while start < size and left[start][0] == right[start][0]:
        start += 1
    while end < size - start and left[-end - 1][0] == right[-end - 1][0]:
        end += 1
    while True:
        part_l = left[start:len(left) - end]
        part_r = right[start:len(right) - end]
        l_close, l_open = _delimiter_imbalance(part_l)
        r_close, r_open = _delimiter_imbalance(part_r)
        if bool(part_l) != bool(part_r) and _has_top_level_infix(part_l or part_r):
            new_start = _backoff_start_to_boundary(left, start, initial_depth=l_close or r_close)
            new_end = _backoff_end_to_boundary(left, end, initial_depth=l_open or r_open)
            if new_start != start or new_end != end:
                start, end = new_start, new_end
                continue
        if (l_close or r_close) and start > 0:
            start -= 1
            continue
        if (l_open or r_open) and end > 0:
            end -= 1
            continue
        if end > 0 and _dangling_suffix(part_l, part_r):
            end = _backoff_end_to_boundary(left, end, min_steps=1)
            continue
        if start > 0 and _dangling_prefix(part_l, part_r):
            start = _backoff_start_to_boundary(left, start, min_steps=1)
            continue
        break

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


def _top_level_scan(text: str) -> tuple[bool, int | None, bool]:
    """Scan `text` at ()[]{} depth 0 for balance, last `:` outside binder headers, and pair `,`/`;`."""
    stack: list[str] = []
    balanced = True
    header_stops: list[str] = []
    last_colon: int | None = None
    has_pair_sep = False
    for match in _TOP_LEVEL_SCAN_RE.finditer(text):
        tok = match[0]
        if tok in _CLOSE_FOR:
            stack.append(_CLOSE_FOR[tok])
        elif tok in (")", "]", "}"):
            if stack and stack[-1] == tok:
                stack.pop()
            else:
                balanced = False
        elif not stack:
            if header_stops and tok == header_stops[-1]:
                header_stops.pop()
            elif tok in _HEADER_TERMINATORS:
                stop = _HEADER_TERMINATORS[tok]
                if not (tok in ("fix", "cofix") and header_stops and header_stops[-1] == ":="):
                    header_stops.append(stop)
            elif not header_stops:
                if tok == ":":
                    last_colon = match.start()
                elif tok in (",", ";"):
                    has_pair_sep = True
    return balanced and not stack, last_colon, has_pair_sep


def _split_let_rhs(rhs: str) -> tuple[str, str] | None:
    """Split a `:=` binding RHS `<body> : <type>` at the last top-level `:`."""
    _, colon, _ = _top_level_scan(rhs)
    if colon is None:
        return None
    body, typ = rhs[:colon].strip(), rhs[colon + 1:].strip()
    return (body, typ) if body and typ else None


def _strip_outer_parens(text: str) -> str:
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        inner = text[1:-1]
        balanced, _, has_pair_sep = _top_level_scan(inner)
        if not balanced or has_pair_sep or not inner.strip():
            return text
        text = inner.strip()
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


def _skip_universe_diff(error: str, preserve_universes: bool, actual: str, expected: str) -> bool:
    return preserve_universes and len(error) > 980 and _is_pure_universe_mismatch(actual, expected)


def annotate_types(diagnostic: dict) -> None:
    # Unification errors alone do not assign an expected/actual direction.
    error = diagnostic["message"].rpartition("Error:")[2]
    preserve_universes = bool(_UNIVERSE_INCONSISTENCY_RE.search(error))
    non_universe_reason = _unification_reason_is_non_universe(error) is True
    mismatch = TYPE_MISMATCH_RE.search(error)
    if mismatch:
        actual, expected = mismatch.groups()
        diagnostic.update(actual_type=actual, expected_type=expected)
        if not (non_universe_reason and _same_modulo_universes(actual, expected)):
            if not _skip_universe_diff(error, preserve_universes, actual, expected):
                left, right = _compact_diff_pair(actual, expected, preserve_universes=preserve_universes)
                diff = type_difference(left, right)
                if len(diff) <= MAX_TYPE_DIFF:
                    diagnostic["type_diff"] = diff
            return
    elif apply_err := UNABLE_TO_APPLY_RE.search(error):
        lemma_type = " ".join(apply_err[1].split())
        if sides := _iff_sides(lemma_type):
            diagnostic.setdefault("hints", []).append(
                "equivalence (<->) lemma; try rewrite, apply ->, or apply <-"
            )
            if apply_err[2]:
                hyp_type = " ".join(apply_err[2].split())
                shared, diff, matched_side = max(
                    ((*_boundary_match(*_compact_diff_pair(hyp_type, side, preserve_universes=preserve_universes)), side)
                     for side in sides),
                    key=lambda item: item[0],
                )
                if (
                    shared > 0
                    and diff != "∅ → ∅"
                    and len(diff) <= MAX_TYPE_DIFF
                    and not _skip_universe_diff(error, preserve_universes, hyp_type, matched_side)
                ):
                    diagnostic["type_diff"] = diff
        return
    for pattern in UNIFY_RES:
        if unify := pattern.search(error):
            if _skip_universe_diff(error, preserve_universes, unify[1], unify[2]):
                continue
            if non_universe_reason and _same_modulo_universes(unify[1], unify[2]):
                continue
            left, right = _compact_diff_pair(unify[1], unify[2], preserve_universes=preserve_universes)
            shared, diff = _boundary_match(left, right, arrow=" ↔ ")
            if shared > 0 and diff != "∅ ↔ ∅" and len(diff) <= MAX_TYPE_DIFF:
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


def _is_binder_name(tok: str) -> bool:
    return tok == "_" or (bool(_BARE_IDENT_RE.match(tok)) and tok not in _NON_BINDER_KEYWORDS)


def _find_matching(tokens: Sequence[str], open_idx: int, end: int) -> int | None:
    stack = [_CLOSE_FOR[tokens[open_idx]]]
    for i in range(open_idx + 1, end):
        tok = tokens[i]
        if tok in _CLOSE_FOR:
            stack.append(_CLOSE_FOR[tok])
        elif tok in (")", "]", "}"):
            if not stack or stack[-1] != tok:
                return None
            stack.pop()
            if not stack:
                return i
    return None


def _find_top_level(
    tokens: Sequence[str], start: int, end: int, targets: set[str], *, nest_open: str | None = None,
) -> int | None:
    depth = nested = 0
    for i in range(start, end):
        tok = tokens[i]
        if tok in _CLOSE_FOR:
            depth += 1
        elif tok in (")", "]", "}"):
            if depth == 0:
                return None
            depth -= 1
        elif depth == 0:
            if nest_open and tok == nest_open:
                nested += 1
            elif tok in targets:
                if nested == 0:
                    return i
                nested -= 1
    return None


def _bind_names(names: Sequence[str], env: dict[str, str], depth: int) -> tuple[list[str], int]:
    out: list[str] = []
    for name in names:
        if name == "_":
            out.append("_")
        else:
            canon = f"\x00{depth}"
            env[name] = canon
            depth += 1
            out.append(canon)
    return out, depth


def _parse_binders(
    tokens: Sequence[str],
    start: int,
    end: int,
    terminator: str,
    env: dict[str, str],
    depth: int,
) -> tuple[list[str], int, dict[str, str], int] | None:
    cur_env = dict(env)
    cur_depth = depth
    out: list[str] = []
    i = start
    saw_binder = False
    while i < end and tokens[i] != terminator:
        tok = tokens[i]
        backtick = False
        if tok == "`" and i + 1 < end and tokens[i + 1] in _BINDER_OPENS:
            out.append(tok)
            i += 1
            tok = tokens[i]
            backtick = True
        if tok in _BINDER_OPENS:
            close_idx = _find_matching(tokens, i, end)
            if close_idx is None:
                return None
            saw_binder = True
            sep_idx = _find_top_level(tokens, i + 1, close_idx, {":", ":="})
            if sep_idx is not None:
                head = tokens[i + 1:sep_idx]
                if not head or not all(_is_binder_name(name) for name in head):
                    return None
                if tokens[sep_idx] == ":=" and len(head) != 1:
                    return None
                rhs_out, _ = _canon_expr(tokens, sep_idx + 1, close_idx, cur_env, cur_depth)
                bound, cur_depth = _bind_names(head, cur_env, cur_depth)
                body = [*bound, tokens[sep_idx], *rhs_out]
            else:
                inner = tokens[i + 1:close_idx]
                if not backtick and tok in ("(", "{") and inner and all(_is_binder_name(name) for name in inner):
                    body, cur_depth = _bind_names(inner, cur_env, cur_depth)
                else:
                    body, _ = _canon_expr(tokens, i + 1, close_idx, cur_env, cur_depth)
            out.extend([tok, *body, tokens[close_idx]])
            i = close_idx + 1
            continue
        if _is_binder_name(tok):
            saw_binder = True
            names: list[str] = []
            while i < end and tokens[i] != terminator and _is_binder_name(tokens[i]):
                names.append(tokens[i])
                i += 1
            if i < end and tokens[i] == ":":
                term_idx = _find_top_level(tokens, i + 1, end, {terminator})
                if term_idx is None:
                    return None
                rhs_out, _ = _canon_expr(tokens, i + 1, term_idx, cur_env, cur_depth)
                bound, cur_depth = _bind_names(names, cur_env, cur_depth)
                out.extend(bound)
                out.append(":")
                out.extend(rhs_out)
                i = term_idx
                break
            bound, cur_depth = _bind_names(names, cur_env, cur_depth)
            out.extend(bound)
            continue
        return None
    if not saw_binder or i >= end or tokens[i] != terminator:
        return None
    out.append(terminator)
    return out, i + 1, cur_env, cur_depth


def _canon_expr(
    tokens: Sequence[str],
    start: int,
    end: int,
    env: dict[str, str],
    depth: int,
    stop_at: frozenset[str] = frozenset(),
) -> tuple[list[str], int]:
    out: list[str] = []
    i = start
    while i < end:
        tok = tokens[i]
        if tok in stop_at:
            return out, i
        if tok in _BINDER_TERMINATORS:
            parsed = _parse_binders(tokens, i + 1, end, _BINDER_TERMINATORS[tok], env, depth)
            if parsed is not None:
                binder_out, next_i, body_env, body_depth = parsed
                body_out, after = _canon_expr(tokens, next_i, end, body_env, body_depth, stop_at)
                out.append(tok)
                out.extend(binder_out)
                out.extend(body_out)
                i = after
                continue
        if tok == "let" and i + 2 < end and tokens[i + 2] in (":=", ":") and _is_binder_name(tokens[i + 1]):
            in_idx = _find_top_level(tokens, i + 2, end, {"in"}, nest_open="let")
            if in_idx is not None and _find_top_level(tokens, i + 2, in_idx, {":="}) is not None:
                rhs_out, _ = _canon_expr(tokens, i + 2, in_idx, env, depth)
                body_env = dict(env)
                bound, body_depth = _bind_names([tokens[i + 1]], body_env, depth)
                body_out, after = _canon_expr(tokens, in_idx + 1, end, body_env, body_depth, stop_at)
                out.extend([tok, *bound, *rhs_out, "in", *body_out])
                i = after
                continue
        if tok in _CLOSE_FOR:
            close_idx = _find_matching(tokens, i, end)
            if close_idx is not None:
                if tok == "@{" or (tok == "(" and i > start and tokens[i - 1] == "." and close_idx == i + 2):
                    out.extend(tokens[i:close_idx + 1])
                else:
                    inner_stop = frozenset({","}) if tok == "(" else frozenset({";"})
                    out.append(tok)
                    pos = i + 1
                    while pos < close_idx:
                        chunk, pos = _canon_expr(tokens, pos, close_idx, env, depth, inner_stop)
                        out.extend(chunk)
                        if pos < close_idx:
                            out.append(tokens[pos])
                            pos += 1
                    out.append(tokens[close_idx])
                i = close_idx + 1
                continue
        if tok in env and not (i + 1 < end and tokens[i + 1] == ":="):
            out.append(env[tok])
        else:
            out.append(tok)
        i += 1
    return out, i


def _alpha_canonicalize(text: str) -> str:
    """Canonicalize bound variable names in forall/fun/exists/let binders using de Bruijn levels."""
    tokens = _ALPHA_TOKEN_RE.findall(text)
    if not tokens:
        return ""
    canon, _ = _canon_expr(tokens, 0, len(tokens), {}, 0)
    return " ".join(canon)


def _parse_binding(text: str) -> _Binding | None:
    """Parse `a, b : T` or `x := v : T` into its names, operator, raw RHS, and normalized RHS."""
    match = ENV_BINDING_RE.match(text)
    if not match:
        return None
    op, rhs = match[2], match[3]
    if op == ":=" and (parts := _split_let_rhs(rhs)) is not None:
        val, typ = parts
        val_norm = _alpha_canonicalize(_strip_outer_parens(val))
        typ_norm = _alpha_canonicalize(typ)
        rhs_norm = f"{val_norm} : {typ_norm}" if val_norm and typ_norm else ""
    else:
        rhs_norm = _alpha_canonicalize(rhs)
    if not rhs_norm:
        return None
    names = [part.strip() for part in match[1].split(",")]
    return _Binding(names, op, rhs, f"{op} {rhs_norm}")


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
    text = compact_diagnostic_universes(text)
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


def format_axioms(axioms: Sequence[str]) -> str:
    return ", ".join(axioms) or "<none>"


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
    outputs: list[str] = field(default_factory=list)
    target_reused: bool = False
    closed: list[str] = field(default_factory=list)
    closed_axioms: list[str] | None = None
    closed_summary: str | None = None
    kernel_axioms: list[str] | None = None
    timeout_phase: str | None = None
    profile: dict[str, float] | None = None

    @contextmanager
    def phase(self, name: str):
        start = time.monotonic()
        try:
            yield
        except RocqTimeout:
            if self.timeout_phase is None:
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
                err(bounded(compact_diagnostic_universes(dedup_environment(diagnostic["message"], hypotheses))))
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
        if blocks := [bounded_output(text) for text in self.outputs if text]:
            print("\n\n".join(blocks))
        for i, step in enumerate(self.steps, 1):
            print(f"try {i} {step.status}: {bounded(step.tactic)}")
            if step.message:
                print(bounded(step.message))
            if step.goals and step.status == "progress":
                print(show_goals(step.goals))
        if self.target_reused:
            print(f"reused target {self.file} (compile only)")
        if self.kernel_axioms is not None:
            print(f"rocq check succeeded (axioms: {format_axioms(self.kernel_axioms)})")
        if self.closed:
            line = f"closed: {', '.join(self.closed)}"
            if self.closed_axioms is not None:
                line += f" (axioms: {format_axioms(self.closed_axioms)})"
            print(line)
        if self.closed_summary:
            print(self.closed_summary)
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


def is_eof_diagnostic(log: str) -> bool:
    return "pending proofs in file" in log or bool(UNCLOSED_SCOPE_RE.search(log))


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
    elif UNCLOSED_SCOPE_RE.search(result.log):
        eof = location(data, len(data))
        diagnostic.update(start=eof, end=eof)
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


def clean_command_error(raw: str, marker: str, *, compact_universes: bool = True) -> str:
    """Strip internal synthetic query file locations from a Rocq command/trial error."""
    loc_re = re.compile(rf'^File "\./{re.escape(marker)}\.v",[^\n]*:\n?', re.MULTILINE)
    matches = list(loc_re.finditer(raw))
    tail = raw[matches[-1].end():] if matches else raw
    if match := ERROR_RE.search(tail):
        tail = match.group()
    cleaned = loc_re.sub("", tail).strip()
    if not cleaned:
        return "command failed"
    return compact_diagnostic_universes(cleaned) if compact_universes else cleaned


def read_trials(
    text: str, steps: Sequence[Trial], marker: str, failed: bool, timeout: bool,
    *, compact_universes: bool = True,
) -> tuple[str, list[Step]]:
    """Recover complete trials and the interrupted trial, leaving later ones for a new batch."""
    body, end, tail = text.partition(marker_text(marker + "End"))
    prefix, *blocks = body.split(marker_text(marker + "Step"))
    if not blocks or (end and failed):
        raw = (tail or text).strip()
        raise ProofError(
            clean_command_error(raw, marker, compact_universes=compact_universes)
            if raw else "trial batch failed before the first tactic"
        )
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
            if timeout:
                results.append(Step(tactic, "timeout", message=block.strip()))
            else:
                results.append(Step(
                    tactic, "failed",
                    message=clean_command_error(block, marker, compact_universes=compact_universes),
                ))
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
