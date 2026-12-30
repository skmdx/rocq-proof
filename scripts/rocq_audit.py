"""Source-only first phase of verification. Never invokes Rocq."""

import argparse
import graphlib
import json
import re
from pathlib import Path

from rocq_diagnostics import ProofError
from rocq_source import SENTENCE_END, VERNAC_MODS, library_name, strip_comments_and_strings

COMMAND = re.compile(
    rf"\s*{VERNAC_MODS}(?:(?:Time|Timeout\s+\d+)\s+)*{VERNAC_MODS}"
    r"(?P<kind>Axioms?|Parameters?|Conjectures?|Admitted|Variables?|Hypothes[ie]s|Context|"
    r"(?:Export\s+)?Unset\s+(?:Guard|Positivity|Universe)\s+Checking|"
    r"(?:Export\s+)?(?:Set|Unset)\s+Default\s+Timeout|"
    r"Print\s+Assumptions|Module|Section|End|"
    r"(?:From\s+(?P<prefix>[\w'.]+)\s+)?Require|Ltac)\b"
)
BYPASS = re.compile(r"#\[[^\]]*bypass_check[^\]]*\]")
INLINE_ASSERT_RE = re.compile(r"\bassert\b(?!_(?:succeeds|fails)\b)")
GENERAL_ASSERT_RE = re.compile(r"\bassert\s*\([^.;]*?\bforall\b", re.S)
POSE_PROOF_RE = re.compile(r"\bpose\s+proof\b")
REDUNDANT_POSE_RE = re.compile(
    r"\bpose\s+proof\b[^.;]*?\bas\s+([A-Za-z_][\w']*)\s*[.;]\s*"
    r"(?:destruct|inversion|apply|eapply|rewrite|erewrite|exact)\s+\1\b",
    re.S,
)


def local_imports(body: str, prefix: str | None, modules: dict[str, Path]):
    """Resolve local Require targets without loading libraries or compiling."""
    for name in re.findall(r"[\w']+(?:\.[\w']+)*", re.sub(r"\([^)]*\)", "", body)):
        if name in ("Export", "Import"):
            continue
        full = f"{prefix}.{name}" if prefix else name
        if full in modules:
            yield modules[full]
        else:
            matches = [path for lib, path in modules.items()
                       if lib.endswith("." + name) and (not prefix or lib.startswith(prefix + "."))]
            if len(matches) == 1:
                yield matches[0]


def postulate_names(body: str) -> list[str]:
    """Axioms a b : T or Axioms (a : T) (b c : U)."""
    if not body.startswith("("):
        return body.partition(":")[0].split()
    names = []
    depth = 0
    for token in re.finditer(r"[()]", body):
        if token[0] == "(":
            if depth == 0:
                names.extend(body[token.end():].partition(":")[0].split())
            depth += 1
        else:
            depth -= 1
    return names


def scan(text: str, src: Path, modules: dict[str, Path], args: argparse.Namespace,
         violations: list[str], smells: list[str]) -> set[Path]:
    code = strip_comments_and_strings(text)
    raw = text.splitlines()
    imports = set()
    scopes = [library_name(src, args.maps)]
    prefixes = args.no_section_vars
    forbid = prefixes is not None and (not prefixes or any(src.is_relative_to(p) for p in prefixes))

    def record(items: list[str], kind: str, pos: int):
        line = code.count("\n", 0, pos) + 1
        items.append(f"{kind} {src}:{line}: {raw[line-1].strip()[:120]}")

    for pattern, kind in ((GENERAL_ASSERT_RE, "forall-assert"), (REDUNDANT_POSE_RE, "one-shot-pose-proof")):
        for match in pattern.finditer(code):
            record(smells, kind, match.start())
    for match in BYPASS.finditer(code):
        record(violations, "BYPASS", match.start())

    start = 0
    for end in SENTENCE_END.finditer(code):
        match = COMMAND.match(code, start, end.start())
        start = end.end()
        if not match:
            continue
        kind = match["kind"]
        pos = match.start("kind")
        body = code[match.end():end.start()].strip()
        if kind.endswith("Require"):
            imports.update(local_imports(body, match["prefix"], modules))
        elif kind == "Section":
            scopes.append("")
        elif kind == "Module":
            if ":=" not in body:
                name = re.match(r"(?:(?:Type|Export|Import)\s+)?([\w']+)", body)
                scopes.append(name[1] if name else "")
        elif kind == "End":
            if len(scopes) > 1:
                scopes.pop()
        elif kind.endswith("Timeout"):
            record(violations, "DEFAULT_TIMEOUT", pos)
        elif kind.endswith("Checking"):
            record(violations, "BYPASS", pos)
        elif kind.startswith("Print"):
            record(violations, "PRINT_ASSUMPTIONS", pos)
        elif kind.startswith(("Variable", "Hypothes", "Context")):
            if forbid:
                record(violations, "FORBIDDEN SECTION VAR", pos)
        elif kind == "Ltac":
            for pattern, label in ((INLINE_ASSERT_RE, "assert"), (POSE_PROOF_RE, "pose-proof")):
                if pattern.search(body):
                    record(smells, f"ltac-{label}", pos)
        else:
            # Match every name in a grouped declaration. Admitted is never allowed.
            names = postulate_names(body)
            module = ".".join(filter(None, scopes))
            if (kind == "Admitted" or not names or
                    any(f"{module}.{name}" not in args.allow_axiom for name in names)):
                record(violations, "POSTULATE", pos)
    return imports


def audit(tree: Path, staged: list[Path], args: argparse.Namespace) -> None:
    if not staged:
        raise ProofError("no .v sources found to verify")
    modules = {library_name(src, args.maps): src for src in staged}
    graph = {}
    loc = {}
    violations, smells = [], []
    for src in staged:
        text = (tree / src).read_text(encoding="utf-8")
        loc[str(src)] = len(text.splitlines())
        graph[src] = scan(text, src, modules, args, violations, smells)

    if args.entry:
        pending = list(args.entry)
        reachable = set()
        while pending:
            src = pending.pop()
            if src not in graph:
                raise ProofError(f"entry point outside staged sources: {src}")
            if src not in reachable:
                reachable.add(src)
                pending.extend(graph[src])
        violations.extend(f"unreachable {src}" for src in sorted(set(staged) - reachable))

    depths = {}
    try:
        for src in graphlib.TopologicalSorter(graph).static_order():
            depths[src] = 1 + max((depths[dep] for dep in graph[src]), default=0)
    except graphlib.CycleError as error:
        violations.append("dependency cycle: " + " -> ".join(map(str, error.args[1])))
    depth = max(depths.values(), default=0)
    files = len(staged)
    near = sum(100 <= size <= 130 for size in loc.values())
    warnings = []
    if files >= 10 and near / files >= .25:
        warnings.append(f"near-floor clustering: {near}/{files} files at 100-130 LOC")
    if files >= 10 and depth / files >= .45:
        warnings.append(f"deep serial chain: critical path {depth}/{files}")
    largest = [{"file": src, "loc": size}
               for src, size in sorted(loc.items(), key=lambda item: -item[1])[:10]]
    if args.json:
        print(json.dumps(dict(files=files, total_loc=sum(loc.values()), largest_files=largest,
                              critical_path_depth=depth, fragmentation_warnings=warnings,
                              smells=smells, violations=violations), ensure_ascii=False))
    else:
        print(f"{files} files, {sum(loc.values())} LOC, largest {largest[0]['file']} ({largest[0]['loc']}), "
              f"critical path {depth}, {len(smells)} smells, {len(violations)} violations")
        for warning in warnings:
            print(f"FRAGMENTATION WARNING: {warning}")
        for items in (violations, smells):
            for issue in items[:10]:
                print(issue)
            if len(items) > 10:
                print(f"… {len(items)-10} more (verify --static --json)")
    if violations:
        raise ProofError("static audit failed")
