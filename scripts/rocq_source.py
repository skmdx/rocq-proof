"""Static inspection of Rocq source declarations and statements."""

import re
from pathlib import Path

from rocq_diagnostics import ProofError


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
LOCAL = re.compile(r"\bLocal\b|#\[[^\]]*\blocal\b")
INTERFACES = {"Notation", "Infix", "Inductive", "CoInductive", "Variant", "Record", "Structure", "Class"}


def library_name(src: Path, maps: list[tuple[str, str, str]]) -> str:
    # Prefer the most specific physical load path, including a mapping of ".".
    matches = [(Path(folder), prefix) for _, folder, prefix in maps if src.is_relative_to(folder)]
    folder, prefix = max(matches, key=lambda item: len(item[0].parts), default=(Path("."), ""))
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


def declarations(source: str, library: str, name: re.Pattern | None = None, *, public: bool = False):
    """Match on masked text, restoring quoted notation only after finding boundaries."""
    text = strip_comments_and_strings(source)
    scopes: list[tuple[str, str]] = []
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
        kind, identifier = match.groups()
        if kind == "End":
            if scopes:
                scopes.pop()
            continue
        if kind == "Section":
            scopes.append((kind, ""))
            continue
        start = match.start("kind")
        statement = text[start:end.start()]
        local = public and LOCAL.search(text, match.start(), start)
        if kind.startswith("Module"):
            if ":=" not in statement:
                scopes.append(("Local" if local else kind, identifier))
            continue
        top_level = all(scope == "Module" for scope, _ in scopes)
        if public and (not top_level or local):
            continue
        if identifier.startswith('"'):
            identifier = source[match.start("name"):match.end("name")].strip('"')
        if name and not name.search(identifier):
            continue
        path = [module for _, module in scopes if module]
        qualified = ".".join([library, *path, identifier])
        # Preserve public constructors, fields and notation expansions. Strip
        # definition bodies before restoring strings so quoted := is inert.
        if kind not in INTERFACES:
            statement = statement[:signature_end(statement)]
        if '"' in statement:
            statement = re.sub(r'"[^"]*"', lambda m: source[start + m.start():start + m.end()], statement)
        yield kind, qualified, top_level, start, " ".join(statement.split())


def theorem_names(text: str, library: str) -> list[str]:
    return [name for kind, name, top_level, _, _ in declarations(text, library)
            if top_level and kind in ("Theorem", "Corollary")]


def candidates(tree: Path, staged: list[Path], maps: list[tuple[str, str, str]],
               name: re.Pattern | None = None, *, public: bool = False):
    for src in staged:
        text = (tree / src).read_text(encoding="utf-8")
        previous, line = 0, 1
        for kind, qualified, _, start, statement in declarations(text, library_name(src, maps), name, public=public):
            line += text.count("\n", previous, start)
            previous = start
            yield {
                "kind": kind,
                "file": str(src),
                "line": line,
                "name": qualified,
                "statement": statement,
            }


def selected_sources(files: list[Path], staged: list[Path], option: str) -> list[Path]:
    available = set(staged)
    for src in files:
        if src not in available:
            raise ProofError(f"{option} {src}: expected a root-relative .v file in the project")
    return list(dict.fromkeys(files))
