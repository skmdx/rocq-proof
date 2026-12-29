"""Inspect declarations and combine source matches with Rocq queries."""

import difflib
import secrets
import re
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import TYPE_CHECKING

from rocq_diagnostics import (
    IDENTIFIER,
    UNIVERSE_BLOCK_RE,
    ProofError,
    RocqTimeout,
    _UNIVERSE_TOKEN_RE,
    _compact_universe_constraints,
    compact_signature,
    qualified_names,
)
from rocq_recovery import suggestions
from rocq_source import (
    SENTENCE_END,
    candidates,
    eof_import_header,
    library_name,
    logical_prefix,
    probe_offset,
    strip_comments_and_strings,
    top_level_local_names,
)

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
    return job.restore_compiled(target)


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


def semantic_search(job: "Project", entries: list[SearchQuery], *, context: Path | None = None) -> None:
    """Run all semantic Search commands in one Rocq invocation; isolate failures per query."""
    if not entries:
        return
    args = job.args
    prefix = bool(args.file and args.at)
    track_libs = not args.file or prefix
    target = context or args.file or prelude(job, module=args.module)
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


def _prepare_file_context(job: "Project", target: Path, at: str) -> Path:
    if at == "end":
        data = (job.tree / target).read_bytes()
        probe_offset(data, at)
        if fast := job.eof_compiled_context(target, data):
            return fast
    prefix = job.prefix(target, at)
    job.prepare(target)
    (job.tree / target).write_bytes(prefix)
    return target


def search(job: "Project", staged: list[Path]) -> None:
    args = job.args
    batched = bool(args.queries)
    groups = args.queries if batched else [args.query]
    entries = [SearchQuery(group, *search_command(group, args.module)) for group in groups]
    prefix = bool(args.file and args.at)
    file_context: Path | None = None
    if prefix:
        file_context = _prepare_file_context(job, args.file, args.at)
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
    semantic_search(job, pending, context=file_context)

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


def _format_about_candidate(
    item: dict,
    query_name: str,
    target_file: Path | None,
    file_lib: str | None,
    maps: list[tuple[str, str, str]],
) -> str:
    full = item["name"]
    if target_file is not None and item["file"] == str(target_file) and file_lib and full.startswith(file_lib + "."):
        short = full[len(file_lib) + 1:]
        if short != query_name:
            return short
    if prefix := logical_prefix(Path(item["file"]), maps):
        if full.startswith(prefix + "."):
            short = full[len(prefix) + 1:]
            if short != query_name:
                return short
    return full


def _format_about_suggestion(display: str, item: dict) -> str:
    return f"{display} (local)" if item.get("local") else display


def _about_suggestions(
    name: str,
    project_candidates: list[dict],
    target_file: Path | None,
    maps: list[tuple[str, str, str]],
) -> list[str]:
    if not project_candidates or not NAME.fullmatch(name):
        return []
    file_lib = library_name(target_file, maps) if target_file is not None else None
    target_str = str(target_file) if target_file is not None else None
    by_name: dict[str, dict] = {}
    ranked: list[str] = []
    seen: set[str] = set()

    def add(display: str, item: dict) -> bool:
        if display == name or display in seen:
            return False
        seen.add(display)
        ranked.append(_format_about_suggestion(display, item))
        return len(ranked) == 5

    if "." in name:
        mod_part, _, leaf = name.rpartition(".")
        mod_token = f".{mod_part}."
        suffix = f".{name}"
        leaf_suffix = f".{leaf}"
        leaf_cf = leaf.casefold()
        matcher = difflib.SequenceMatcher(b=leaf_cf)
        exact_hits: list[tuple[tuple, str, dict]] = []
        same_mod_hits: list[tuple[tuple, str, dict]] = []
        leaf_hits: list[tuple[tuple, str, dict]] = []
        for item in project_candidates:
            full = item["name"]
            if full == "-":
                continue
            by_name.setdefault(full, item)
            display = _format_about_candidate(item, name, target_file, file_lib, maps)
            if display == name:
                continue
            is_local = 1 if item.get("local") else 0
            same_file_rank = 0 if (target_str is not None and item["file"] == target_str) else 1
            if ("." + full).endswith(suffix):
                exact_hits.append(((is_local, same_file_rank, display.count("."), len(display), display), display, item))
                continue
            if mod_token in f".{full}":
                mod_path, _, cand_leaf = full.rpartition(".")
                cand_cf = cand_leaf.casefold()
                mod_close = 0 if (mod_path == mod_part or mod_path.endswith("." + mod_part)) else 1
                if cand_cf == leaf_cf:
                    key = (0, is_local, mod_close, same_file_rank, display.count("."), len(display), display)
                    same_mod_hits.append((key, display, item))
                elif leaf_cf in cand_cf:
                    key = (
                        1, is_local, len(cand_cf) - len(leaf_cf), mod_close,
                        same_file_rank, display.count("."), len(display), display,
                    )
                    same_mod_hits.append((key, display, item))
                else:
                    matcher.set_seq1(cand_cf)
                    is_sub = len(cand_cf) >= 3 and cand_cf in leaf_cf
                    if is_sub or matcher.quick_ratio() >= 0.5:
                        score = matcher.ratio()
                        if is_sub or score >= 0.5:
                            key = (
                                2, -score, is_local, mod_close,
                                same_file_rank, display.count("."), len(display), display,
                            )
                            same_mod_hits.append((key, display, item))
                continue
            if ("." + full).endswith(leaf_suffix):
                leaf_hits.append(((is_local, same_file_rank, display.count("."), len(display), display), display, item))

        exact_hits.sort(key=lambda entry: entry[0])
        same_mod_hits.sort(key=lambda entry: entry[0])
        leaf_hits.sort(key=lambda entry: entry[0])
        for group in (exact_hits, same_mod_hits, leaf_hits):
            for _, display, item in group:
                if add(display, item):
                    return ranked

        fuzzy_pool = project_candidates
    else:
        suffix = "." + name
        same_file_pub: list[tuple[tuple, str, dict]] = []
        other_file_pub: list[tuple[tuple, str, dict]] = []
        exact_local: list[tuple[tuple, str, dict]] = []
        fuzzy_pool = []
        for item in project_candidates:
            full = item["name"]
            if full == "-":
                continue
            by_name.setdefault(full, item)
            is_local = bool(item.get("local"))
            if not is_local:
                fuzzy_pool.append(item)
            if ("." + full).endswith(suffix):
                display = _format_about_candidate(item, name, target_file, file_lib, maps)
                if display == name:
                    continue
                same_file = target_str is not None and item["file"] == target_str
                if is_local:
                    key = (0 if same_file else 1, display.count("."), len(display), display)
                    exact_local.append((key, display, item))
                elif same_file:
                    same_file_pub.append(((display.count("."), len(display), display), display, item))
                else:
                    other_file_pub.append(((display.count("."), len(display), display), display, item))

        same_file_pub.sort(key=lambda entry: entry[0])
        other_file_pub.sort(key=lambda entry: entry[0])
        exact_local.sort(key=lambda entry: entry[0])
        for group in (same_file_pub, other_file_pub, exact_local):
            for _, display, item in group:
                if add(display, item):
                    return ranked

    for entry in suggestions(name, fuzzy_pool):
        full = entry.partition(" ")[0]
        if item := by_name.get(full):
            display = _format_about_candidate(item, name, target_file, file_lib, maps)
            if add(display, item):
                break
    return ranked


_TRAILING_CONSTRAINTS_RE = re.compile(r"\s*(\(\*(?:(?!\*\)|\(\*)[\s\S])*?\*\))\s*$")


def _compress_universe_list(inner: str) -> str:
    flat = " ".join(inner.split())
    tokens = _UNIVERSE_TOKEN_RE.findall(flat)
    if len(flat) <= 80 and len(tokens) <= 8:
        return flat
    if len(tokens) > 4:
        return f"{' '.join(tokens[:3])} … ({len(tokens) - 4} more) … {tokens[-1]}"
    if len(tokens) >= 3:
        return f"{tokens[0]} … ({len(tokens) - 2} more) … {tokens[-1]}"
    return f"{flat[:40]} … {flat[-20:]}" if len(flat) > 80 else flat


def _compress_brief_universes(text: str) -> str:
    """Compress huge `@{...}` universe instance lists while leaving short lists intact."""
    if "@{" not in text:
        return text
    return UNIVERSE_BLOCK_RE.sub(lambda match: f"@{{{_compress_universe_list(match[1])}}}", text)


def _compact_brief_constraints(block: str) -> str:
    """Compact and bound a trailing `(* ... *)` universe constraints block separately from the signature."""
    stripped = block.strip()
    if stripped.startswith("(*") and stripped.endswith("*)"):
        body = stripped[2:-2]
        if "|=" in body:
            lhs, _, rhs = body.partition("|=")
            lhs_compact = _compress_universe_list(lhs)
            rhs_lines = [line.strip() for line in rhs.splitlines() if line.strip()]
            if len(rhs_lines) > 5:
                rhs_compact = " ".join([
                    *rhs_lines[:3],
                    f"… ({len(rhs_lines) - 5} more constraint lines) …",
                    *rhs_lines[-2:],
                ])
            else:
                rhs_compact = " ".join(rhs_lines)
            if len(rhs_compact) > 200:
                rhs_compact = rhs_compact[:100] + " … " + rhs_compact[-80:]
            prefix = f"{lhs_compact} |=" if lhs_compact else "|="
            return f"(* {prefix} {rhs_compact} *)" if rhs_compact else f"(* {prefix} *)"
    compacted = " ".join(_compact_universe_constraints(block).split())
    if len(compacted) > 280:
        return compacted[:140] + " … " + compacted[-100:]
    return compacted


def _group_wrapped_lines(text: str) -> list[str]:
    """Join indented continuation lines onto their leading entry."""
    entries: list[str] = []
    for raw in text.splitlines():
        if not raw.strip():
            continue
        if raw[0].isspace() and entries:
            entries[-1] = f"{entries[-1]} {raw.strip()}"
        else:
            entries.append(raw.strip())
    return entries


def brief_about(info: str) -> str:
    """Distill Rocq `About`/`Locate` output to concise signature, Arguments, and location."""
    text = info.strip()
    if not text:
        return text
    head, sep, tail = text.partition("\n\n")
    head_lines = _group_wrapped_lines(_compact_universe_constraints(head))
    if not sep and head_lines and (head_lines[0].startswith("Notation ") or head_lines[0].startswith('"')):
        has_declared = any(entry.startswith("Declared in ") for entry in head_lines)
        out = [
            " ".join(entry.split())
            for entry in head_lines
            if entry.startswith(("Notation ", '"', "Arguments ", "Declared in ", "Require Import "))
            or (not has_declared and entry.startswith("Expands to: "))
        ]
        return "\n".join(out) if out else "\n".join(head_lines)

    sig_raw = head
    constraints_raw: str | None = None
    if match := _TRAILING_CONSTRAINTS_RE.search(head):
        if head[:match.start()].strip():
            sig_raw = head[:match.start()]
            constraints_raw = match[1]

    sig = " ".join(_compress_brief_universes(sig_raw).split())
    if len(sig) > 600:
        prefix, sep_colon, body = sig.partition(" : ")
        if sep_colon and len(prefix) > 360:
            sig = f"{prefix[:200]} … {prefix[-60:]} : {body}"
        if len(sig) > 600:
            sig = sig[:420] + " … " + sig[-160:]
    out = [sig]
    if constraints_raw is not None:
        out.append(_compact_brief_constraints(constraints_raw))
    meta_entries = _group_wrapped_lines(tail) if sep else []
    arguments_lines: list[str] = []
    declared_lines: list[str] = []
    expands_lines: list[str] = []
    require_lines: list[str] = []
    for entry in meta_entries:
        compact = " ".join(entry.split())
        if compact.startswith("Arguments "):
            if len(compact) > 280:
                compact = compact[:240] + " …"
            arguments_lines.append(compact)
        elif compact.startswith("Declared in "):
            declared_lines.append(compact)
        elif compact.startswith("Expands to: "):
            expands_lines.append(compact)
        elif compact.startswith("Require Import "):
            require_lines.append(compact)
    out.extend(arguments_lines)
    out.extend(declared_lines or expands_lines)
    out.extend(require_lines)
    return "\n".join(out)


def about(job: "Project", staged: list[Path]) -> None:
    args = job.args
    brief = bool(getattr(args, "brief", False))
    file_context: Path | None = None
    resolved_answers: list[tuple[str, str | None]] | None = None
    if args.file:
        if args.at == "end":
            data = (job.tree / args.file).read_bytes()
            probe_offset(data, args.at)
            file_context = job.eof_compiled_context(args.file, data)
            if file_context is None and args.targets:
                text = data.decode("utf-8")
                header = eof_import_header(text, allow_top_local_defs=True)
                if header is not None:
                    lib = library_name(args.file, args.maps)
                    top_locals = top_level_local_names(text, lib)
                    if not any(target in top_locals for target in args.targets) and job.restore_compiled(args.file):
                        prefix, _, module = lib.rpartition(".")
                        require_self = (f"From {prefix} " if prefix else "") + f"Require Import {module}."
                        relaxed_context = environment(job, [*header, require_self])
                        relaxed_answers = describe(
                            job, relaxed_context, list(args.targets), standard=False, universes=args.universes,
                        )
                        if all(info for _, info in relaxed_answers):
                            resolved_answers = relaxed_answers
        if file_context is None and resolved_answers is None:
            file_context = _prepare_file_context(job, args.file, args.at)
        items = []
    else:
        items = list(candidates(job.tree, staged, args.maps))
    project = defaultdict(list)
    remaining = []
    local_notation = set()
    printed = False
    found_count = 0
    missing_names: list[str] = []

    def emit_block(text: str) -> None:
        nonlocal printed
        if printed:
            print()
        print(text)
        printed = True

    def format_entry(info: str) -> str:
        return brief_about(info) if brief else info

    for target in args.targets:
        ident = NAME.fullmatch(target)
        hits = [item for item in items if ident and item["name"] != "-"
                and ("." + item["name"]).endswith("." + target)]
        if hits:
            for hit in hits:
                project[Path(hit["file"])].append(hit)
            continue
        symbol = target.strip('"').strip("_ ")
        notation_lines = [
            f"{item['file']}:{item['line']}  {item['statement']}"
            for item in items
            if item["name"] == "-" and symbol in item["statement"].partition('"')[2].partition('"')[0].split()
        ]
        if notation_lines:
            emit_block("\n".join(notation_lines))
            local_notation.add(target)
            found_count += 1
        remaining.append(target)

    failed = False
    for src, hits in project.items():
        if not compiled(job, src):
            for hit in hits:
                emit_block(f"{src}:{hit['line']}  {hit['statement']} (source)")
                found_count += 1
            continue
        library = library_name(src, args.maps)
        prefix, _, module = library.rpartition(".")
        require = (f"From {prefix} " if prefix else "") + f"Require {module}."
        answers = describe(job, environment(job, [require]), [hit["name"] for hit in hits],
                           universes=args.universes)
        for hit, (name, info) in zip(hits, answers, strict=True):
            body = format_entry(info) if info else f"{hit['statement']} (source)"
            emit_block(f"{src}:{hit['line']}  {name}\n{body}")
            found_count += 1

    if remaining:
        if resolved_answers is not None:
            answers = resolved_answers
        else:
            context = file_context or prelude(job, inspect=True)
            answers = describe(job, context, remaining, standard=not args.file, universes=args.universes)
        failed = any(not info and name not in local_notation for name, info in answers)
        project_candidates: list[dict] | None = None
        try:
            for name, info in answers:
                if info:
                    emit_block(format_entry(info))
                    found_count += 1
                elif name not in local_notation:
                    missing_names.append(name)
                    lines = [f"{name}: not found"]
                    if project_candidates is None:
                        project_candidates = list(
                            candidates(job.tree, staged, args.maps, public=True, include_local=True)
                        )
                    if hints := _about_suggestions(name, project_candidates, args.file, args.maps):
                        lines.append(f"  did you mean: {', '.join(hints)}")
                    emit_block("\n".join(lines))
            if found_count > 0 and missing_names:
                emit_block(f"missing ({len(missing_names)}): {', '.join(missing_names)}")
        except BrokenPipeError:
            if failed:
                raise SystemExit(1) from None
            raise
    if failed:
        raise SystemExit(1)
