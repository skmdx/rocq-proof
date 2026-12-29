"""Static inspection of Rocq source declarations and statements."""

import re
from pathlib import Path

from rocq_diagnostics import ProofError, Trial, byte_offset


SENTENCE_START = r"(?:^\s*|(?<=\.)\s+)"
VERNAC_MODS = r"(?:(?:#\[[^\]]*\]|Local|Global|Polymorphic|Monomorphic)\s+)*"


def strip_comments_and_strings(text: str, *, strict: bool = False) -> str:
    """Mask nested Rocq (* ... *) comments and string literals while preserving newlines."""
    out: list[str] = []
    depth = 0
    in_str = False
    start = 0
    for token in re.finditer(r'\(\*|\*\)|"', text):
        ch = token[0]
        if ch != '"' and (in_str or (not depth and ch == "*)")):
            continue
        segment = text[start:token.start()]
        if depth or in_str:
            segment = re.sub(r"[^\n]+", lambda m: " " * len(m[0]), segment)
        out.append(segment)
        if ch == '"':
            in_str = not in_str
            out.append(" " if depth else ch)
        else:
            depth += 1 if ch == "(*" else -1
            out.append("  ")
        start = token.end()
    rest = text[start:]
    out.append(re.sub(r"[^\n]", " ", rest) if in_str or depth else rest)
    if strict and (in_str or depth):
        raise ProofError("unclosed string or comment in search query")
    return "".join(out)


BULLET_LINE_RE = re.compile(rb"[ \t]*(?:[-+]+|\*+|\{)(?:[ \t]+|(?=\r?$))")


def require_closed_prefix(data: bytes, offset: int, at: str) -> None:
    """Reject a prefix cut inside an unclosed Rocq comment or string literal."""
    try:
        strip_comments_and_strings(data[:offset].decode("utf-8"), strict=True)
    except ProofError as error:
        raise ProofError(f"position {at} lands inside an unclosed comment or string") from error


def probe_offset(data: bytes, at: str, *, advance_bullet: bool = False) -> int:
    """Resolve a probe position, rejecting unclosed comments/strings and optionally stepping past a leading bullet."""
    offset = len(data) if at == "end" else byte_offset(data, at)
    require_closed_prefix(data, offset, at)
    if advance_bullet and at.isascii() and at.isdigit():
        line_end = data.find(b"\n", offset)
        line = data[offset:] if line_end == -1 else data[offset:line_end]
        if match := BULLET_LINE_RE.match(line):
            offset += match.end()
    return offset


DECLARATION_RE = re.compile(
    rf"\s*(?:(?:Time|Timeout\s+\d+)\s+)*{VERNAC_MODS}(?:Program\s+)?"
    r"(?P<kind>Module(?:\s+Type)?|End|Section|Theorem|Lemma|Fact|Remark|Corollary|"
    r"Proposition|Property|Example|Definition|Fixpoint|CoFixpoint|Inductive|"
    r"CoInductive|Variant|Record|Structure|Class|Instance|Axiom|Parameter|Conjecture|Ltac|"
    r"Notation|Infix)"
    r"""\s+(?:(?:Import|Export)\s+)?(?P<name>[\w']+|"[^"]*")"""
)
SENTENCE_END = re.compile(r"\.(?=\s|$)")
PROOF_START = re.compile(r"\s*Proof(?:\s+(?:using|with)\b|\s*\.)")
PROOF_END = re.compile(r"\s*(?:Qed|Defined|Admitted|Abort|Save)\b")
EOF_PROOF_END = re.compile(r"(?:(?:Time|Timeout\s+\d+)\s+)*(?:Qed|Defined|Admitted|Abort|Save)\b")
EOF_HEADER_RE = re.compile(
    r"^(?:(?:Local|Global)\s+)?"
    r"(?:(?:From\s+\S+\s+)?Require(?:\s+(?:Import|Export))?"
    r"|Import|Export|Open\s+Scope|Close\s+Scope|Set|Unset)\b"
)
EOF_HEADER_ANY_RE = re.compile(
    rf"^(?:(?:Time|Timeout\s+\d+)\s+)*{VERNAC_MODS}"
    r"(?:(?:From\s+\S+\s+)?Require(?:\s+(?:Import|Export))?"
    r"|Import|Export|Open\s+Scope|Close\s+Scope|Set|Unset)\b"
)
EOF_UNSAFE_TOP_RE = re.compile(
    rf"^(?:(?:Time|Timeout\s+\d+)\s+)*"
    rf"(?:"
    rf"(?:(?:#\[[^\]]*\]|Global|Polymorphic|Monomorphic)\s+)*(?:Local\b|#\[[^\]]*\blocal\b)"
    rf"|{VERNAC_MODS}(?:Let|Variables?|Hypothes(?:is|es)|Context)\b"
    rf"|{VERNAC_MODS}Module\s+Import\b"
    rf")"
)
EOF_TOP_LOCAL_DEF_RE = re.compile(
    rf"^(?:(?:Time|Timeout\s+\d+)\s+)*{VERNAC_MODS}(?:Program\s+)?"
    r"(?:Definition|Lemma|Theorem|Fact|Remark|Corollary|Proposition|Property|Example|"
    r"Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|"
    r"Axiom|Parameter|Conjecture)\b"
)
EOF_LOCAL_WHERE_RE = re.compile(r'\bwhere\s+"')
LOCAL = re.compile(r"\bLocal\b|#\[[^\]]*\blocal\b")
SEALED_MODULE_RE = re.compile(r"(?<!<):(?!=)")
INTERFACES = {"Notation", "Infix", "Inductive", "CoInductive", "Variant", "Record", "Structure", "Class"}
NON_KERNEL_KINDS = frozenset(("Notation", "Infix", "Ltac", "Module", "Module Type"))


def _loadpath(src: Path, maps: list[tuple[str, str, str]]) -> tuple[Path, str]:
    # Prefer the most specific physical load path, including a mapping of ".".
    matches = [(Path(folder), prefix) for _, folder, prefix in maps if src.is_relative_to(folder)]
    return max(matches, key=lambda item: len(item[0].parts), default=(Path("."), ""))


def logical_prefix(src: Path, maps: list[tuple[str, str, str]]) -> str:
    return _loadpath(src, maps)[1]


def library_name(src: Path, maps: list[tuple[str, str, str]]) -> str:
    folder, prefix = _loadpath(src, maps)
    return ".".join(filter(None, (prefix, *src.relative_to(folder).with_suffix("").parts)))


def signature_end(statement: str) -> int:
    # Binders and let expressions in a type may also contain :=.
    depth = lets = 0
    for token in re.finditer(r"[()\[\]{}]|:=|\blet\b", statement):
        if token[0] in "([{":
            depth += 1
        elif token[0] in ")]}":
            depth -= 1
        elif depth == 0:
            if token[0] == "let":
                lets += 1
            elif lets:
                lets -= 1
            else:
                return token.start()
    return len(statement)


MODULE_BODY_TOKEN_RE = re.compile(r"[()\[\]{}]|:=|\blet\b|\bwith\s+(?:Definition|Module)\b")


def _has_module_body(tail: str) -> bool:
    """Return True if a Module/Module Type header tail has a top-level `:=` definition."""
    depth = lets = 0
    with_clause = False
    for token in MODULE_BODY_TOKEN_RE.finditer(tail):
        tok = token[0]
        if tok in "([{":
            depth += 1
        elif tok in ")]}":
            if depth > 0:
                depth -= 1
        elif depth == 0:
            if tok == "let":
                lets += 1
            elif tok.startswith("with"):
                with_clause = True
            elif with_clause:
                with_clause = False
            elif lets:
                lets -= 1
            else:
                return True
    return False


def _module_scope(kind: str, tail: str, local: bool) -> str:
    if local:
        return "Local"
    if kind != "Module":
        return kind
    if "(" in tail:
        return "Functor"
    if SEALED_MODULE_RE.search(tail):
        return "Sealed"
    return "Module"


def _step_scope(
    scopes: list[tuple[str, str, str]],
    text: str,
    match: re.Match[str],
    end_pos: int,
    *,
    local: bool = False,
) -> bool:
    """Update `scopes` with `(scope_kind, name, access_kind)` for Section/Module/End sentences."""
    kind = " ".join(match.group("kind").split())
    identifier = match.group("name")
    if kind == "End":
        if scopes:
            scopes.pop()
        return True
    if kind == "Section":
        scopes.append(("section", identifier, "Section"))
        return True
    if kind.startswith("Module"):
        tail = text[match.end("name"):end_pos]
        if not _has_module_body(tail):
            scopes.append((kind.lower(), identifier, _module_scope(kind, tail, local)))
        return True
    return False


def unclosed_scopes(source: str) -> list[tuple[str, str]]:
    """Return remaining open `(kind, name)` scopes (`section`, `module`, `module type`) at EOF."""
    text = strip_comments_and_strings(source)
    scopes: list[tuple[str, str, str]] = []
    previous = 0
    for end in SENTENCE_END.finditer(text):
        begin, previous = previous, end.end()
        if match := DECLARATION_RE.match(text, begin, end.start()):
            _step_scope(scopes, text, match, end.start())
    return [(scope_kind, scope_name) for scope_kind, scope_name, _ in scopes]


def eof_import_header(source: str, *, allow_top_local_defs: bool = False) -> list[str] | None:
    """Return leading import/scope/option sentences when EOF can safely load a compiled `.vo`."""
    try:
        text = strip_comments_and_strings(source, strict=True)
    except ProofError:
        return None
    if unclosed_scopes(source):
        return None
    header: list[str] = []
    scopes: list[tuple[str, str, str]] = []
    seen_body = False
    in_proof = False
    previous = 0
    for end in SENTENCE_END.finditer(text):
        begin, previous = previous, end.end()
        masked_chunk = text[begin:end.end()]
        lead = len(masked_chunk) - len(masked_chunk.lstrip())
        masked_stmt = masked_chunk[lead:]
        if not masked_stmt or masked_stmt == ".":
            continue
        if in_proof:
            if EOF_PROOF_END.match(masked_stmt.lstrip("} \t\r\n")):
                in_proof = False
            continue
        if PROOF_START.match(masked_stmt):
            seen_body = True
            in_proof = True
            continue
        if scopes:
            if match := DECLARATION_RE.match(text, begin, end.start()):
                _step_scope(scopes, text, match, end.start())
            continue
        if EOF_HEADER_ANY_RE.match(masked_stmt):
            if not seen_body and EOF_HEADER_RE.match(masked_stmt):
                header.append(source[begin + lead:end.end()])
                continue
            return None
        if EOF_UNSAFE_TOP_RE.match(masked_stmt):
            if not (
                allow_top_local_defs
                and EOF_TOP_LOCAL_DEF_RE.match(masked_stmt)
                and not EOF_LOCAL_WHERE_RE.search(masked_stmt)
            ):
                return None
        seen_body = True
        if match := DECLARATION_RE.match(text, begin, end.start()):
            _step_scope(scopes, text, match, end.start())
    if scopes or in_proof or text[previous:].strip():
        return None
    return header


def _scan_declarations(
    source: str,
    library: str,
    name: re.Pattern | None = None,
    *,
    public: bool = False,
    include_local: bool = False,
):
    """Match on masked text, restoring quoted notation only after finding boundaries."""
    text = strip_comments_and_strings(source)
    scopes: list[tuple[str, str, str]] = []
    previous = 0
    proof = False
    for end in SENTENCE_END.finditer(text):
        begin, previous = previous, end.end()
        if public:
            if proof:
                proof = not PROOF_END.match(text, begin)
                continue
            if PROOF_START.match(text, begin):
                proof = True
                continue
        match = DECLARATION_RE.match(text, begin, end.start())
        if not match:
            continue
        start = match.start("kind")
        local = bool(LOCAL.search(text, match.start(), start))
        if _step_scope(scopes, text, match, end.start(), local=bool(public and local)):
            continue
        kind, identifier = match.groups()
        statement = text[start:end.start()]
        top_level = all(access in ("Module", "Sealed", "Section") for _, _, access in scopes)
        kernel_accessible = all(access in ("Module", "Section") for _, _, access in scopes)
        if public:
            if not top_level:
                continue
            if local and not (include_local and kernel_accessible and kind not in NON_KERNEL_KINDS):
                continue
        quoted = identifier.startswith('"')
        if name and (quoted or not name.search(identifier)):
            continue
        path = [scope_name for scope_kind, scope_name, _ in scopes if scope_kind != "section"]
        module = ".".join([library, *path])
        qualified = "-" if quoted else f"{module}.{identifier}"
        # Preserve public constructors, fields and notation expansions. Strip
        # definition bodies before restoring strings so quoted := is inert.
        if kind not in INTERFACES:
            statement = statement[:signature_end(statement)]
        if '"' in statement:
            statement = re.sub(r'"[^"]*"', lambda m: source[start + m.start():start + m.end()], statement)
        yield kind, module, qualified, top_level, kernel_accessible, local, start, " ".join(statement.split())


def declarations(source: str, library: str, name: re.Pattern | None = None, *, public: bool = False):
    """Match on masked text, restoring quoted notation only after finding boundaries."""
    for kind, _, qualified, top_level, _, _, start, statement in _scan_declarations(
        source, library, name, public=public,
    ):
        yield kind, qualified, top_level, start, statement


THEOREM_KINDS = frozenset(("Theorem", "Corollary"))
LEMMA_KINDS = frozenset(("Lemma", "Proposition", "Fact", "Remark"))


def _top_level_names(text: str, library: str, kinds: frozenset[str]) -> list[str]:
    return [name for kind, name, top_level, _, _ in declarations(text, library)
            if top_level and kind in kinds]


def theorem_names(text: str, library: str) -> list[str]:
    return _top_level_names(text, library, THEOREM_KINDS)


def lemma_names(text: str, library: str) -> list[str]:
    return _top_level_names(text, library, LEMMA_KINDS)


def kernel_declaration_names(text: str, library: str) -> list[str]:
    """Return source-declared kernel names, including Local declarations hidden from Search."""
    return [
        qualified
        for kind, _, qualified, _, kernel_accessible, _, _, _ in _scan_declarations(text, library)
        if kernel_accessible and kind not in NON_KERNEL_KINDS
    ]


def top_level_local_names(text: str, library: str) -> set[str]:
    """Return unqualified names of top-level Local declarations hidden from `Require Import`."""
    return {
        qualified.rpartition(".")[2]
        for _, module, qualified, _, _, local, _, _ in _scan_declarations(
            text, library, public=True, include_local=True,
        )
        if local and module == library and qualified != "-"
    }


def candidates(
    tree: Path,
    staged: list[Path],
    maps: list[tuple[str, str, str]],
    name: re.Pattern | None = None,
    *,
    public: bool = False,
    include_local: bool = False,
):
    for src in staged:
        text = (tree / src).read_text(encoding="utf-8")
        previous, line = 0, 1
        for kind, module, qualified, _, _, local, start, statement in _scan_declarations(
            text, library_name(src, maps), name, public=public, include_local=include_local,
        ):
            line += text.count("\n", previous, start)
            previous = start
            yield {
                "kind": kind,
                "file": str(src),
                "line": line,
                "module": module,
                "name": qualified,
                "statement": statement,
                "local": local,
            }


GOAL_SELECTOR_RE = re.compile(
    r"^(all|\d+(?:\s*-\s*\d+)?(?:\s*,\s*\d+(?:\s*-\s*\d+)?)*)\s*:(?!=)\s*(.+)$",
    re.S,
)
ONLY_SELECTOR_RE = re.compile(r"^only\b")


def split_tactic_sentences(tactic: str) -> list[str]:
    """Split a dot-chained tactic script at top-level sentence periods.

    Preserves periods inside comments, strings, qualified identifiers (Nat.add),
    ellipsis (..), and parenthesized/bracketed expressions.
    """
    masked = strip_comments_and_strings(tactic)
    sentences: list[str] = []
    depth = 0
    start = 0
    length = len(masked)
    for i, ch in enumerate(masked):
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif (
            ch == "."
            and depth == 0
            and (i == 0 or masked[i - 1] != ".")
            and (i + 1 == length or (masked[i + 1] != "." and masked[i + 1].isspace()))
        ):
            if not masked[start:i].strip():
                raise ProofError("empty sentence in --try tactic")
            sentences.append(tactic[start:i].strip())
            start = i + 1
    if masked[start:].strip():
        sentences.append(tactic[start:].strip())
    if not sentences:
        raise ProofError("empty --try tactic")
    return sentences


def compose_trial_tactic(tactic: str) -> str:
    """Compile a single or dot-chained tactic script into one Ltac1 expression.

    Uses `once ( ... )` and left-associated `; only 1: ( ... )` so dot-separated
    sentences match Rocq's sentence-commit and first-focused-goal semantics
    inside a single undoable trial.
    """
    sentences = split_tactic_sentences(tactic)

    def parse_sentence(sentence: str) -> tuple[str | None, str]:
        if match := GOAL_SELECTOR_RE.match(sentence):
            return match[1], match[2].strip()
        return None, sentence

    def format_first(sentence: str, *, commit: bool) -> str:
        selector, body = parse_sentence(sentence)
        if selector == "all":
            expr = body
        elif selector is not None:
            expr = f"only {selector}: ( {body} )"
        else:
            expr = body
        return f"once ( {expr} )" if commit else expr

    if len(sentences) == 1:
        return format_first(sentences[0], commit=False)

    expr = format_first(sentences[0], commit=True)
    for idx, sentence in enumerate(sentences[1:], 1):
        last = idx == len(sentences) - 1
        selector, body = parse_sentence(sentence)
        if selector == "all":
            step = f"( {body} )" if last else f"once ( {body} )"
            expr = f"( {expr} ); {step}"
        elif selector is not None:
            step = f"only {selector}: ( {body} )"
            expr = f"( {expr} ); {step if last else f'once ( {step} )'}"
        elif ONLY_SELECTOR_RE.match(body):
            expr = f"( {expr} ); ( {body} )" if last else f"( {expr} ); once ( {body} )"
        else:
            step = f"( {body} )" if last else f"once ( {body} )"
            expr = f"( {expr} ); only 1: {step}"
    return expr


def parse_trial(raw: str) -> Trial:
    expr = compose_trial_tactic(raw)
    label = raw.strip().removesuffix(".").rstrip()
    return Trial(label, expr)


def selected_sources(files: list[Path], staged: list[Path], option: str) -> list[Path]:
    available = set(staged)
    for src in files:
        if src not in available:
            raise ProofError(f"{option} {src}: expected a root-relative .v file in the project")
    return list(dict.fromkeys(files))
