"""Inspect declarations and combine source matches with Rocq queries."""

import secrets
import shutil
import re
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING

from rocq_diagnostics import IDENTIFIER, ProofError, RocqTimeout, compact_signature, qualified_names
from rocq_source import SENTENCE_END, candidates, library_name, strip_comments_and_strings

if TYPE_CHECKING:
    from rocq_proof import Project


NAME = re.compile(rf"{IDENTIFIER}(?:\.{IDENTIFIER})*")
STRING_LITERAL = re.compile(r'"(?:[^"]|"")*"')
ERROR = re.compile(r"^Error:.*", re.MULTILINE | re.DOTALL)
GLOB_DECL = re.compile(r"^(mod|def|prf|ind|constr|scheme) \d+:\d+ <> ([\w']+)$", re.MULTILINE)
SOFT_SEARCH_ERROR = re.compile(
    r"not found in the current environment|[Uu]nknown module|No module|"
    r"Module/Section .* not found|Cannot find a physical path"
)


@dataclass
class SearchQuery:
    items: list[str]
    semantic: bool
    checks: list[str]
    command: str
    names: list[dict] = field(default_factory=list)
    signatures: list[dict] = field(default_factory=list)
    hits: list[dict] | None = None
    error: str | None = None

    @property
    def label(self) -> str:
        return " ".join(item.strip() for item in self.items)


def search_command(queries: list[str], module: str | None) -> tuple[bool, list[str], str]:
    checks, items = [], []
    semantic = False
    for item in queries:
        item = item.strip()
        code = strip_comments_and_strings(item, strict=True).strip()
        if not code or SENTENCE_END.search(code):
            raise ProofError("expected a nonempty Search item without a terminating period")
        depth = 0
        for ch in code:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    break
        if depth:
            raise ProofError("unbalanced parentheses in search query")
        # Names containing underscores also need substring Search, e.g. add_succ.
        quoted = bool(STRING_LITERAL.fullmatch(code))
        pattern = (
            code.startswith("(")
            or any(op in code for op in ("_", "->", "=", "?"))
            or (not quoted and any(ch.isspace() for ch in code))
        )
        semantic |= pattern
        if NAME.fullmatch(item) and item != "_":
            item = f'"{item}"'
        elif pattern:
            if not code.startswith("("):
                item = f"({item})"
            if not re.search(r"\?\w", code):
                checks.append(f"Check {item}.")
        items.append(item)
    if module:
        items.extend(["inside", module])
    return semantic, checks, "Search " + " ".join(items) + "."


def _has_noinit(job: "Project") -> bool:
    return "-noinit" in getattr(job, "coq_args", getattr(job.args, "coq_args", ()))


def prelude(job: "Project", *, inspect: bool = False, module: str | None = None) -> Path:
    lines = ['Set Warnings "-all".', "Set Printing Width 100000."]
    if _has_noinit(job):
        if module:
            lines.append(f"Require Import {module}.")
        return environment(job, lines)
    if (job.coqlib / "user-contrib/Stdlib/All/All.vo").is_file():
        lines.append("From Stdlib.All Require All.")
    if inspect:
        lines.append("From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool ZArith.BinInt.")
    else:
        lines.extend([
            "From Stdlib Require Arith.PeanoNat Lists.List Bool.Bool ZArith.BinInt.",
            "Import Corelib.Init.Nat Stdlib.Lists.List.ListNotations Stdlib.ZArith.BinInt.",
            "Close Scope Z_scope. Open Scope list_scope. Open Scope bool_scope. Open Scope nat_scope.",
            'Add Search Blacklist "_as_OT" "_as_DT" "_as_UBE" "_as_DEC" '
            '"OrdersAlt" "Private" "_sind" "_rec" "_rect".',
        ])
    return environment(job, lines)


def environment(job: "Project", lines: list[str]) -> Path:
    path = Path(f"Inspect{secrets.token_hex(8)}.v")
    (job.tree / path).write_text("\n".join(lines) + "\n")
    return path


def compiled(job: "Project", target: Path) -> bool:
    """Stage existing objects for inspection only. Never publish them as verified."""
    try:
        keys = job.cache_keys(job.dependencies([target]))
    except RocqTimeout:
        raise
    except ProofError:
        # An unfinished file can still provide useful source signatures.
        return False
    for src, key in keys.items():
        if job.restore(src, key):
            continue
        obj = src.with_suffix(".vo")
        original = job.args.root / obj
        if not original.is_file() or original.stat().st_mtime_ns < (job.args.root / src).stat().st_mtime_ns:
            return False
        shutil.copyfile(original, job.tree / obj)
    return True


def parse_hits(output: str) -> Iterator[dict]:
    # A new result starts at column zero. Wrapped type lines are indented.
    for block in re.split(r"\n(?=\S)", output):
        if not block or block.startswith('(use "About"'):
            return
        name, colon, statement = block.partition(":")
        if not colon:
            raise ProofError(f"unexpected Search output: {block}")
        yield {"name": name, "statement": " ".join(statement.split())}


def library_index(coqlib: Path, libraries: set[str]) -> dict[str, set[str]]:
    """Index suffixes of loaded libraries and names shortened by the default imports."""
    index = defaultdict(set)
    for library in libraries:
        parts = library.split(".")
        for i in range(len(parts)):
            index[".".join(parts[i:]) + "."].add(library)

    core = coqlib / "theories"
    std = coqlib / "user-contrib/Stdlib"
    for path in [*core.glob("Init/*.glob"), core / "Numbers/BinNums.glob",
                 std / "ZArith/BinInt.glob", std / "PArith/BinPos.glob"]:
        if not path.is_file():
            continue
        data = path.read_text()
        header = re.search(r"^F(\S+)$", data, re.MULTILINE)
        if header and header[1] in libraries:
            for kind, name in GLOB_DECL.findall(data):
                index[name + ("." if kind == "mod" else "")].add(header[1])
    return index


def query(job: "Project", target: Path, commands: list[str]) -> list[str]:
    try:
        responses = job.query_each(target, commands)
    except ProofError as error:
        detail = ERROR.search(str(error))
        if detail:
            raise ProofError(detail.group()) from error
        raise
    for response in responses:
        if detail := ERROR.search(response):
            raise ProofError(detail.group())
    return responses


def local_module(src: Path, maps: list[tuple[str, str, str]]) -> str:
    if any(src.is_relative_to(folder) for _, folder, _ in maps):
        return library_name(src, maps)
    return src.stem


def resolve_libraries(job: "Project", target: Path, hits: list[dict], libraries: set[str],
                      local: Path | None = None) -> None:
    if local is None:
        # Extra imports can shadow even prelude names. Ask Rocq about all
        # ambiguous or missing entries together, including on glob-less installs.
        index = library_index(job.coqlib, libraries)
        unresolved = []
        for hit in hits:
            name = hit["name"]
            candidates = set(index.get(name, ()))
            for i, ch in enumerate(name):
                if ch == ".":
                    candidates.update(index.get(name[:i + 1], ()))
            if len(candidates) == 1:
                hit["library"] = candidates.pop()
            else:
                unresolved.append(hit)
    else:
        # User prefixes may import or shadow prelude names (e.g. PeanoNat.Nat);
        # ask Rocq directly instead of relying on prelude's glob index.
        unresolved = hits
    if not unresolved:
        return
    unique_names = list(dict.fromkeys(hit["name"] for hit in unresolved))
    qualified_names(unique_names)
    commands = [f"About {name}." for name in unique_names]
    if local is not None:
        commands = ['Set Warnings "-all".', *commands]
    responses = query(job, target, commands)
    if local is not None:
        responses = responses[1:]
    local_mod = local_module(local, job.args.maps) if local is not None else None
    all_libs = libraries | {local_mod} if local_mod is not None else libraries
    resolved = {}
    for name, response in zip(unique_names, responses, strict=True):
        # "Declared in library" can refer to the source of a functor,
        # whereas "Expands to" names the usable instance.
        path = re.search(r"^Expands to: \w+ (\S+)", response, re.MULTILINE)
        if not path:
            if local is not None and re.search(r"of the goal context\.$", response, re.MULTILINE):
                resolved[name] = str(local)
                continue
            raise ProofError(f"could not resolve {name} with About")
        if local is None:
            resolved[name] = containing_library(path[1], libraries)
        else:
            library = _find_library(path[1], all_libs)
            resolved[name] = str(local) if library in (None, local_mod) else library
    for hit in unresolved:
        hit["library"] = resolved[hit["name"]]


def _find_library(name: str, libraries: set[str]) -> str | None:
    library = name.rpartition(".")[0]
    while library and library not in libraries:
        library = library.rpartition(".")[0]
    return library or None


def containing_library(name: str, libraries: set[str]) -> str:
    library = _find_library(name, libraries)
    if not library:
        raise ProofError(f"no loaded library for {name}")
    return library


def parse_libraries(response: str) -> set[str]:
    header, _, paths = response.partition("\n")
    stripped = header.strip()
    if stripped == "Loaded library files: none" and not paths.strip():
        return set()
    if stripped != "Loaded library files:":
        raise ProofError("missing loaded library list")
    return set(paths.split())


def source_matches(items: list[dict], queries: list[str], module: str | None) -> tuple[list[dict], list[dict]]:
    names, signatures = [], []
    terms = [q.strip().strip('"').casefold() for q in queries]
    # Source matching is deliberately approximate. Ignore holes and pattern
    # variables but keep identifiers with embedded underscores intact.
    fragments = [re.findall(r"[\w']+|[^\w\s()]+", re.sub(r"\?\w+|\b_\b", " ", q)) for q in terms]
    for item in items:
        if module and f".{module}." not in f".{item['module']}.":
            continue
        name = "" if item["name"] == "-" else item["name"].rpartition(".")[2]
        statement = item["statement"].casefold()
        if name and all(q in name.casefold() for q in terms):
            names.append(item)
        elif all(q in statement or (parts and all(p in statement for p in parts))
                 for q, parts in zip(terms, fragments)):
            signatures.append(item)
    names.sort(key=lambda item: (item["name"].split(".")[-1].casefold() not in terms, len(item["name"])))
    return names, signatures


def semantic_search(job: "Project", entries: list[SearchQuery]) -> None:
    """Run all semantic Search commands in one Rocq invocation; isolate failures per query."""
    if not entries:
        return
    args = job.args
    prefix = bool(args.file and args.at)
    track_libs = not args.file or prefix
    target = args.file or prelude(job, module=args.module)
    libraries: set[str] | None = None

    def execute(batch: list[SearchQuery]) -> None:
        nonlocal libraries
        want_libs = track_libs and libraries is None
        commands = ['Set Warnings "-all". Set Printing Width 100000.'] if prefix else []
        if want_libs:
            commands.append("Print Libraries.")
        for entry in batch:
            commands.extend(entry.checks)
            commands.append(entry.command)
        try:
            responses = query(job, target, commands)
        except RocqTimeout:
            raise
        except ProofError as error:
            if len(batch) > 1:
                for entry in batch:
                    execute([entry])
                return
            batch[0].error = str(error)
            return
        pos = 1 if prefix else 0
        if want_libs:
            libraries = parse_libraries(responses[pos])
            pos += 1
        for entry in batch:
            pos += len(entry.checks)
            hits = []
            for hit in parse_hits(responses[pos]):
                hits.append(hit)
                if len(hits) > args.limit:
                    break
            entry.hits = hits
            pos += 1
        assert pos == len(responses)

    execute(entries)
    if track_libs and libraries is not None:
        visible = [
            hit
            for entry in entries
            if entry.hits
            for hit in entry.hits[:max(0, args.limit - len(entry.names))]
        ]
        if visible:
            resolve_libraries(job, target, visible, libraries, local=args.file)


def print_results(results: list[dict], limit: int, file: Path | None) -> None:
    for item in results[:limit]:
        statement = item["statement"]
        if len(statement) > 200:
            statement = statement[:199] + "…"
        if "file" in item:
            print(f"{item['file']}:{item['line']}  {item['name']}  {statement}")
        else:
            print(f"{item.get('library', file)}  {item['name']} : {statement}")
    if len(results) > limit:
        print(f"… more matches (limit {limit}, raise --limit)")
    if not results:
        print("No matching declarations")


def search(job: "Project", staged: list[Path]) -> None:
    args = job.args
    batched = bool(args.queries)
    groups = args.queries if batched else [args.query]
    entries = [SearchQuery(group, *search_command(group, args.module)) for group in groups]
    prefix = bool(args.file and args.at)
    if prefix:
        data = job.prefix(args.file, args.at)
        job.prepare(args.file)
        (job.tree / args.file).write_bytes(data)
        pending = entries
    else:
        project_items = list(candidates(job.tree, [args.file] if args.file else staged, args.maps))
        for entry in entries:
            entry.names, entry.signatures = source_matches(project_items, entry.items, args.module)
        if args.file:
            pending = [e for e in entries if e.semantic]
            if pending and not compiled(job, args.file):
                pending = []
        elif _has_noinit(job) and not args.module:
            pending = []
        else:
            pending = [e for e in entries if e.semantic or not e.names or args.module]
    semantic_search(job, pending)

    resolved: list[tuple[SearchQuery, str | None, list[dict]]] = []
    for entry in entries:
        source_results = entry.names + entry.signatures
        error = entry.error
        if error is not None and not args.file and source_results and SOFT_SEARCH_ERROR.search(error):
            error = None
        if error is not None and not batched:
            raise ProofError(error)
        if entry.hits is None:
            results = source_results
        elif args.file:
            results = entry.hits
        else:
            results = entry.names + entry.hits + entry.signatures
        resolved.append((entry, error, results))

    failed = any(error is not None for _, error, _ in resolved)
    try:
        for index, (entry, error, results) in enumerate(resolved):
            if batched:
                if index:
                    print()
                print(f"== {entry.label} ==")
            if error is not None:
                print(error if error.startswith("Error:") else f"Error: {error}")
                continue
            print_results(results, args.limit, args.file)
    except BrokenPipeError:
        if failed:
            raise SystemExit(1) from None
        raise
    if failed:
        raise SystemExit(1)


def locate(target: str) -> str:
    notation = target.removeprefix('"').removesuffix('"').replace('"', '""')
    return f'Locate "{notation}".'


def describe(job: "Project", context: Path, targets: list[str], *,
             standard: bool = False, universes: bool = False) -> list[tuple[str, str | None]]:
    """Inspect targets in one batch per context; isolate keyword syntax errors and batch redirects."""
    if not targets:
        return []

    libraries: set[str] | None = None
    results: list[tuple[str, str | None]] = [(name, None) for name in targets]
    redirects: list[tuple[int, str]] = []

    def format_info(info: str, *, with_require: bool = False) -> str:
        if not universes:
            info = compact_signature(info)
        if with_require and standard and libraries is not None:
            if match := re.search(r"^Expands to: \w+ (\S+)", info, re.M):
                if library := _find_library(match[1], libraries):
                    info += f"\nRequire Import {library}."
        return info

    def run(body: list[str], *, need_libs: bool) -> list[str]:
        nonlocal libraries
        commands = ["Set Printing Universes.", *body] if universes else list(body)
        if need_libs:
            commands.append("Print Libraries.")
        answers = query(job, context, commands)
        if universes:
            answers = answers[1:]
        if need_libs:
            libraries = parse_libraries(answers.pop())
        return answers

    def resolve(indices: list[int]) -> None:
        items = [(idx, targets[idx], bool(NAME.fullmatch(targets[idx]))) for idx in indices]
        has_name = any(is_name for _, _, is_name in items)
        commands: list[str] = []
        for _, name, is_name in items:
            if is_name:
                commands.append(f"About {name}.")
                commands.append(locate(name))
                if standard:
                    commands.append(f"Locate {name}.")
            else:
                commands.append(locate(name))
        try:
            answers = run(commands, need_libs=standard and libraries is None and has_name)
        except RocqTimeout:
            raise
        except ProofError:
            if len(indices) > 1 and has_name:
                mid = len(indices) // 2
                resolve(indices[:mid])
                resolve(indices[mid:])
                return
            if len(indices) == 1 and has_name:
                idx, name, _ = items[0]
                (notation,) = query(job, context, [locate(name)])
                if notation and "Unknown notation" not in notation:
                    results[idx] = (name, format_info(notation))
                return
            raise

        pos = 0
        for idx, name, is_name in items:
            if not is_name:
                notation = answers[pos]
                pos += 1
                if notation and "Unknown notation" not in notation:
                    results[idx] = (name, format_info(notation))
                continue
            info = answers[pos]
            notation = answers[pos + 1]
            pos += 2
            locations = answers[pos] if standard else ""
            if standard:
                pos += 1
            if info and "not a defined object" not in info:
                results[idx] = (name, format_info(info, with_require=True))
            elif notation and "Unknown notation" not in notation:
                results[idx] = (name, format_info(notation))
            elif standard:
                full = re.search(r"^(?:Constant|Inductive|Constructor) (\S+)", locations, re.M)
                if full and full[1] != name and NAME.fullmatch(full[1]):
                    redirects.append((idx, full[1]))
        assert pos == len(answers)

    resolve(list(range(len(targets))))
    if redirects:
        assert libraries is not None
        unique_full = list(dict.fromkeys(full for _, full in redirects))
        answers = run([f"About {full}." for full in unique_full], need_libs=False)
        resolved = {
            full: format_info(info, with_require=True) if info and "not a defined object" not in info else None
            for full, info in zip(unique_full, answers, strict=True)
        }
        for idx, full in redirects:
            results[idx] = (full, resolved[full])
    return results


def about(job: "Project", staged: list[Path]) -> None:
    args = job.args
    if args.file:
        prefix = job.prefix(args.file, args.at)
        job.prepare(args.file)
        (job.tree / args.file).write_bytes(prefix)
        items = []
    else:
        items = list(candidates(job.tree, staged, args.maps))
    project = defaultdict(list)
    remaining = []
    local_notation = set()
    for target in args.targets:
        ident = NAME.fullmatch(target)
        hits = [item for item in items if ident and item["name"] != "-"
                and ("." + item["name"]).endswith("." + target)]
        if hits:
            for hit in hits:
                project[Path(hit["file"])].append(hit)
            continue
        symbol = target.strip('"').strip("_ ")
        for item in items:
            if item["name"] == "-":
                pattern = item["statement"].partition('"')[2].partition('"')[0]
                if symbol in pattern.split():
                    print(f"{item['file']}:{item['line']}  {item['statement']}")
                    local_notation.add(target)
        remaining.append(target)

    failed = False
    for src, hits in project.items():
        if not compiled(job, src):
            for hit in hits:
                print(f"{src}:{hit['line']}  {hit['statement']} (source)")
            continue
        library = library_name(src, args.maps)
        prefix, _, module = library.rpartition(".")
        require = (f"From {prefix} " if prefix else "") + f"Require {module}."
        answers = describe(job, environment(job, [require]), [hit["name"] for hit in hits],
                           universes=args.universes)
        for hit, (name, info) in zip(hits, answers, strict=True):
            print(f"{src}:{hit['line']}  {name}")
            print(info or f"{hit['statement']} (source)")

    if remaining:
        context = args.file or prelude(job, inspect=True)
        answers = describe(job, context, remaining, standard=not args.file, universes=args.universes)
        failed = any(not info and name not in local_notation for name, info in answers)
        try:
            for name, info in answers:
                if info:
                    print(info)
                elif name not in local_notation:
                    print(f"{name}: not found")
        except BrokenPipeError:
            if failed:
                raise SystemExit(1) from None
            raise
    if failed:
        raise SystemExit(1)
