#!/usr/bin/env python3
"""Check and inspect Rocq proofs in isolated source trees with reusable compiled objects."""

import argparse
import collections
import concurrent.futures
import errno
import functools
import graphlib
import hashlib
import json
import math
import os
import re
import secrets
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterable, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path

try:
    import fcntl
except ImportError:
    fcntl = None

from rocq_assumptions import (
    AssumptionQueries, DeclarationAliasQueries, ModuleDeclarationQueries,
    filter_canonical_declarations, parse_kernel_context, require_safe_context,
)
from rocq_recovery import count_admitted, explain, format_timeout_command, pending_proof_name, timeout_context
from rocq_source import (
    SENTENCE_END, eof_import_header, kernel_declaration_names, lemma_names, library_name, parse_trial,
    probe_offset, selected_sources, strip_comments_and_strings, theorem_names,
)
from rocq_diagnostics import (
    IDENTIFIER, Compilation, ProofError, Report, RocqTimeout, Step, Trial, bounded, byte_offset,
    clean_command_error, compact_diagnostic_universes, compact_signature, failure_offset, format_axioms,
    is_eof_diagnostic, location, marker_text, parse_show_goals, qualified_names, read_trials,
    render_selected_goals, trace, trial_commands,
)


def project_path(path: Path) -> Path:
    if path.is_absolute() or ".." in path.parts or re.search(r"[\s:#$\\]", str(path)):
        raise ProofError(f"expected a project-relative path without Make metacharacters: {path}")
    return path


def _failure_offset(
    source: bytes,
    result: Compilation,
    output: Report,
    *,
    user_data: bytes | None = None,
) -> int:
    view = source if user_data is None else user_data
    if result.timeout and not result.spans:
        output.command = format_timeout_command(view, 0)
    offset = failure_offset(source, result, output)
    if offset <= len(view):
        if result.timeout:
            output.command = format_timeout_command(view, offset)
        elif not any(s.start == offset for s in result.spans):
            if cmd := format_timeout_command(view, offset):
                output.command = cmd
    return offset


DEFAULT_TIMEOUT = 120.0


class _Unset:
    pass


_UNSET = _Unset()

PRINT_ASSUMPTIONS_RE = re.compile(r"\bPrint\s+Assumptions\b")
PRINT_UNIVERSES_RE = re.compile(r"\bSet\s+Printing\s+(?:Universes|All)\b")
LINE_OR_END_RE = re.compile(r"end|[1-9][0-9]*")
QUALID = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
MOD_QUALID = rf"(?!(?:Import|Export)\b){QUALID}"
REQUIRE_SENTENCE_RE = re.compile(
    rf"^(?:(?:Time|Timeout\s+\d+|#\[[^\]]*\])\s+)*"
    rf"(?P<stmt>(?:From\s+{QUALID}\s+)?Require"
    rf"(?:\s+(?:Import|Export)(?:\s+-?\([^()]*\))?)?"
    rf"(?:\s+{MOD_QUALID}(?:\s*\([^()]*\))?)+\s*\.)$"
)
# Earlier stamps did not identify which object passed the assumptions audit.
VERIFIED_SUFFIX = ".verified-v3"
COMPILED_SUFFIX = ".compiled"
KERNEL_COQ_ARGS = frozenset({"-indices-matter", "-impredicative-set", "-boot"})
SEMANTIC_COQ_ARGS = frozenset({"-noinit", *KERNEL_COQ_ARGS})
CACHE_ENTRY_RE = re.compile(r"^([0-9a-f]{64})\..+$")
CACHE_KEY_RE = re.compile(r"^[0-9a-f]{64}$")
SESSION_DIR_PREFIX = ".session-"
LSP_INDEX_DIR = ".lsp-index"
LSP_POINTER_DIR = ".cache-pointers"
LOCK_DIR = ".locks"
LSP_INDEX_VERSION = 2
LSP_POINTER_VERSION = 1
CACHE_PRUNE_INTERVAL = 3600
CACHE_MAX_AGE = 7 * 86400
CACHE_MAX_BYTES = 256 * 1024 * 1024
CACHE_TARGET_BYTES = 192 * 1024 * 1024
PRUNE_STAMP_NAME = ".prune-stamp"


def _reject_print_assumptions_commands(commands: Iterable[str]) -> None:
    for cmd in commands:
        if PRINT_ASSUMPTIONS_RE.search(strip_comments_and_strings(cmd)):
            raise ProofError(
                "manual Print Assumptions in probe -e is forbidden "
                "(use `check --closed` or `verify --closed`)"
            )


def _short_command(command: str, limit: int = 60) -> str:
    compact = " ".join(command.split())
    return compact if len(compact) <= limit else compact[:limit - 1] + "…"


def _extract_requires(commands: Iterable[str]) -> list[str]:
    """Extract top-level Require sentences from probe -e commands for rocq dep."""
    requires: list[str] = []
    for command in commands:
        masked = strip_comments_and_strings(command)
        start = 0
        for end in SENTENCE_END.finditer(masked):
            sentence = masked[start:end.end()].strip()
            start = end.end()
            if match := REQUIRE_SENTENCE_RE.match(sentence):
                requires.append(match["stmt"])
    return requires


def default_jobs() -> int:
    nproc = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count()
    return min(8, nproc or 1)


@dataclass(frozen=True)
class CoqProject:
    maps: list[tuple[str, str, str]] = field(default_factory=list)
    external_maps: list[tuple[str, str, str]] = field(default_factory=list)
    coq_args: list[str] = field(default_factory=list)

    def __iter__(self):
        return iter(self.maps)


def _split_coq_arg(raw: str, source: str) -> list[str]:
    try:
        return shlex.split(raw)
    except ValueError as error:
        raise ProofError(f"invalid {source} argument {raw!r}: {error}") from error


def classify_loadpaths(
    root: Path,
    entries: Iterable[tuple[str, str, str, Path]],
) -> tuple[list[tuple[str, str, str]], list[tuple[str, str, str]]]:
    """Classify (flag, folder, logical, base) entries into local and external maps."""
    resolved_root = root.resolve()
    maps: list[tuple[str, str, str]] = []
    external_maps: list[tuple[str, str, str]] = []
    seen_local: set[tuple[str, str, str]] = set()
    seen_external: set[tuple[str, str, str]] = set()
    for flag, folder, logical, base in entries:
        raw = Path(folder)
        resolved = (raw if raw.is_absolute() else base / raw).resolve()
        if not resolved.is_dir():
            raise ProofError(f"missing library directory: {folder}")
        if resolved.is_relative_to(resolved_root):
            rel = resolved.relative_to(resolved_root)
            rel_str = "." if rel == Path(".") else str(project_path(rel))
            entry = (flag, rel_str, logical)
            if entry not in seen_local:
                seen_local.add(entry)
                maps.append(entry)
        else:
            entry = (flag, str(resolved), logical)
            if entry not in seen_external:
                seen_external.add(entry)
                external_maps.append(entry)
    return maps, external_maps


def discover_root(
    anchor: Path,
    cli_maps: Iterable[tuple[str, str, str]] = (),
    cli_base: Path | None = None,
) -> Path:
    for directory in (anchor, *anchor.parents):
        if (directory / "_CoqProject").is_file():
            return directory
    if cli_maps:
        base = (cli_base or Path.cwd()).resolve()
        ancestors = []
        for _, folder, _ in cli_maps:
            raw = Path(folder)
            resolved = (raw if raw.is_absolute() else base / raw).resolve()
            if resolved.is_dir() and anchor.is_relative_to(resolved):
                ancestors.append(resolved)
        if ancestors:
            return min(ancestors, key=lambda p: len(p.parts))
    return anchor


def load_coqproject(
    root: Path,
    cli_maps: Iterable[tuple[str, str, str]] = (),
    cli_args: Iterable[str] = (),
    *,
    cli_base: Path | None = None,
) -> CoqProject:
    resolved_root = root.resolve()
    raw_entries: list[tuple[str, str, str, Path]] = []
    coq_args: list[str] = []
    cfg = resolved_root / "_CoqProject"
    if cfg.is_file():
        tokens: list[str] = []
        for raw in cfg.read_text(encoding="utf-8").splitlines():
            try:
                tokens.extend(shlex.split(raw, comments=True))
            except ValueError as error:
                raise ProofError(f"invalid _CoqProject syntax: {error}") from error
        i = 0
        while i < len(tokens):
            tok = tokens[i]
            if tok in ("-Q", "-R"):
                if i + 2 >= len(tokens):
                    raise ProofError(f"incomplete {tok} entry in _CoqProject")
                raw_entries.append((tok, tokens[i + 1], tokens[i + 2], resolved_root))
                i += 3
            elif tok == "-arg":
                if i + 1 >= len(tokens):
                    raise ProofError("incomplete -arg entry in _CoqProject")
                coq_args.extend(_split_coq_arg(tokens[i + 1], "_CoqProject -arg"))
                i += 2
            else:
                i += 1
    base = (cli_base or Path.cwd()).resolve()
    for flag, folder, logical in cli_maps:
        raw_entries.append((flag, folder, logical, base))
    for raw in cli_args:
        coq_args.extend(_split_coq_arg(raw, "--arg"))
    maps, external_maps = classify_loadpaths(resolved_root, raw_entries)
    return CoqProject(maps=maps, external_maps=external_maps, coq_args=coq_args)


def local_sources(root: Path, mappings: list[tuple[str, str, str]]) -> list[Path]:
    """Collect root-relative local .v sources using local loadpath and exclusion rules."""
    for _, folder, _ in mappings:
        if folder != "." and not (root / project_path(Path(folder))).is_dir():
            raise ProofError(f"missing library directory: {folder}")
    sources = {p for p in root.glob("*.v") if not p.name.startswith(".")}
    for _, folder, _ in mappings:
        base = root if folder == "." else root / folder
        for candidate in base.rglob("*.v"):
            rel_parts = candidate.relative_to(root).parts
            if not any(part.startswith(".") or part == "_build" for part in rel_parts):
                sources.add(candidate)
    return [project_path(src.relative_to(root)) for src in sorted(sources)]


def stage(root: Path, tree: Path, mappings: list[tuple[str, str, str]]) -> list[Path]:
    """Copy local sources only. Never import an old .vo from the checkout."""
    staged = local_sources(root, mappings)
    for rel in staged:
        dest = tree / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, dest)
    return staged


def _scratch_ancestor(path: Path) -> Path | None:
    """Return the `.scratch` ancestor directory if `path` lies inside a scratch tree."""
    for candidate in (path, *path.parents):
        if candidate.name == ".scratch":
            return candidate
    return None


def _shared_fallback_base(hint: Path) -> Path:
    """Pick a stable shared volatile/temp base outside a per-job scratch directory."""
    if marker := _scratch_ancestor(hint):
        sibling = marker.parent / "volatile"
        if sibling.is_dir() and not sibling.is_symlink() and os.access(sibling, os.W_OK | os.X_OK):
            return sibling
    for candidate in (Path("/tmp"), Path("/var/tmp")):
        if candidate.is_dir() and os.access(candidate, os.W_OK | os.X_OK):
            return candidate
    return Path(tempfile.gettempdir())


def cache_path() -> Path:
    """Resolve the shared cache directory path without creating it."""
    if explicit := os.getenv("ROCQ_PROOF_CACHE_DIR"):
        return Path(os.path.abspath(os.path.expanduser(explicit)))
    raw_tmp = os.getenv("TMPDIR") or os.getenv("TEMP") or os.getenv("TMP")
    base = Path(raw_tmp) if raw_tmp else Path(tempfile.gettempdir())
    resolved_base = base.resolve()
    scratch_env = os.getenv("SCRATCH_DIR")
    resolved_scratch = Path(scratch_env).resolve() if scratch_env else None
    if resolved_scratch is not None:
        if resolved_base.is_relative_to(resolved_scratch):
            base = _shared_fallback_base(resolved_base)
    elif _scratch_ancestor(resolved_base) is not None:
        base = _shared_fallback_base(resolved_base)
    return base / f"rocq-proof-{os.getuid()}"


def _private_dir_problem(path: Path) -> str | None:
    info = path.lstat()
    if stat.S_ISLNK(info.st_mode):
        return f"{path} is a symlink"
    if not stat.S_ISDIR(info.st_mode):
        return f"{path} is not a directory"
    uid = os.getuid()
    if info.st_uid != uid:
        return f"{path} is owned by uid {info.st_uid}, expected uid {uid}"
    if info.st_mode & 0o077:
        mode = stat.S_IMODE(info.st_mode)
        return (
            f"{path} has mode {mode:04o} "
            f"(must be owner-only, e.g. 0700; run `chmod 700 {shlex.quote(str(path))}`)"
        )
    return None


def _is_private_dir(path: Path) -> bool:
    try:
        return _private_dir_problem(path) is None
    except OSError:
        return False


def _is_owned_regular_file(path: Path, *, nonempty: bool = False) -> bool:
    try:
        info = path.lstat()
    except OSError:
        return False
    return (
        not stat.S_ISLNK(info.st_mode)
        and stat.S_ISREG(info.st_mode)
        and info.st_uid == os.getuid()
        and (not nonempty or info.st_size > 0)
    )


def _stamp_evidence(vo: Path, stamps: Sequence[str]) -> set[bytes]:
    evidence: set[bytes] = set()
    for suffix in stamps:
        stamp = vo.with_suffix(suffix)
        if not _is_owned_regular_file(stamp):
            continue
        try:
            evidence.add(stamp.read_bytes())
        except OSError:
            continue
    return evidence


def _validate_private_cache(cache: Path) -> None:
    if problem := _private_dir_problem(cache):
        raise ProofError(f"expected a private, owned cache directory: {problem}")


def cache_dir() -> Path:
    # Scratch belongs to one job. Keep compiled dependencies across jobs.
    cache = cache_path()
    try:
        cache.mkdir(mode=0o700, parents=True, exist_ok=True)
    except FileExistsError:
        pass
    _validate_private_cache(cache)
    return cache


def work_dir(override: Path | None = None) -> Path | None:
    """Resolve the parent directory for isolated staging trees."""
    candidates: tuple[tuple[str, Path | str | None], ...] = (
        ("--work-dir", override),
        ("ROCQ_PROOF_WORK_DIR", os.getenv("ROCQ_PROOF_WORK_DIR")),
        ("SCRATCH_DIR", os.getenv("SCRATCH_DIR")),
    )
    for source, raw in candidates:
        if raw is None or raw == "":
            continue
        path = Path(os.path.abspath(os.path.expanduser(str(raw))))
        if not path.exists():
            raise ProofError(f"invalid {source}: directory does not exist: {path}")
        if not path.is_dir():
            raise ProofError(f"invalid {source}: not a directory: {path}")
        if not os.access(path, os.W_OK | os.X_OK):
            raise ProofError(f"invalid {source}: directory is not writable: {path}")
        return path
    return None


@dataclass(frozen=True)
class CacheStatus:
    path: Path
    exists: bool
    total_bytes: int
    vo_count: int
    vo_bytes: int
    active_sessions: int
    active_session_bytes: int
    stale_sessions: int
    stale_session_bytes: int


def _session_dir_is_live(path: Path) -> bool | None:
    """Return True if a live daemon holds flock on `path`, False if stale, None if unavailable."""
    if fcntl is None:
        return False
    flags = os.O_RDONLY | os.O_DIRECTORY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(path, flags)
    except OSError:
        return None
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except OSError as exc:
            if exc.errno in (errno.EAGAIN, errno.EACCES, errno.EWOULDBLOCK):
                return True
            return None
        try:
            st = os.fstat(fd)
        except OSError:
            return None
        return None if st.st_nlink == 0 else False
    finally:
        os.close(fd)


def cache_status(cache: Path) -> CacheStatus:
    """Inspect cache statistics read-only without creating or mutating files."""
    if not cache.exists() and not cache.is_symlink():
        return CacheStatus(cache, False, 0, 0, 0, 0, 0, 0, 0)
    _validate_private_cache(cache)
    total_bytes = vo_count = vo_bytes = 0
    active_sessions = active_session_bytes = stale_sessions = stale_session_bytes = 0
    with os.scandir(cache) as it:
        for entry in it:
            try:
                is_dir = entry.is_dir(follow_symlinks=False)
                is_file = entry.is_file(follow_symlinks=False)
            except OSError:
                continue
            if is_dir and entry.name.startswith(SESSION_DIR_PREFIX):
                live = _session_dir_is_live(Path(entry.path))
                if live is None:
                    continue
                _, sbytes = _dir_usage(Path(entry.path))
                total_bytes += sbytes
                if live:
                    active_sessions += 1
                    active_session_bytes += sbytes
                else:
                    stale_sessions += 1
                    stale_session_bytes += sbytes
            elif is_dir:
                _, dbytes = _dir_usage(Path(entry.path))
                total_bytes += dbytes
            elif is_file:
                try:
                    size = entry.stat(follow_symlinks=False).st_size
                except OSError:
                    continue
                total_bytes += size
                if CACHE_ENTRY_RE.match(entry.name) and entry.name.endswith(".vo"):
                    vo_count += 1
                    vo_bytes += size
    return CacheStatus(
        path=cache,
        exists=True,
        total_bytes=total_bytes,
        vo_count=vo_count,
        vo_bytes=vo_bytes,
        active_sessions=active_sessions,
        active_session_bytes=active_session_bytes,
        stale_sessions=stale_sessions,
        stale_session_bytes=stale_session_bytes,
    )


def format_cache_status(status: CacheStatus) -> str:
    mb = 1024 * 1024
    suffix = "" if status.exists else " (not created)"
    return "\n".join([
        f"cache: {status.path}{suffix}",
        f"size: {status.total_bytes / mb:.1f} MB ({status.total_bytes} bytes)",
        f"objects: {status.vo_count} .vo ({status.vo_bytes / mb:.1f} MB)",
        f"sessions: {status.active_sessions} active ({status.active_session_bytes / mb:.1f} MB), "
        f"{status.stale_sessions} stale ({status.stale_session_bytes / mb:.1f} MB)",
    ])


def prune_stale_sessions(
    cache: Path,
    *,
    max_age_seconds: float | None = 0.0,
) -> tuple[int, int, int]:
    """Remove unlocked (non-running) `.session-*` directories without touching `.vo` cache."""
    if not cache.exists():
        return 0, 0, 0
    _validate_private_cache(cache)
    now = time.time()
    removed_sessions = removed_files = removed_bytes = 0
    try:
        with os.scandir(cache) as it:
            for entry in it:
                if not entry.name.startswith(SESSION_DIR_PREFIX):
                    continue
                try:
                    is_dir = entry.is_dir(follow_symlinks=False)
                except OSError:
                    continue
                if not is_dir:
                    continue
                files, nbytes = _prune_session_dir(
                    Path(entry.path),
                    now=now,
                    max_age_seconds=max_age_seconds,
                    force=True,
                )
                if files:
                    removed_sessions += 1
                    removed_files += files
                    removed_bytes += nbytes
    except OSError:
        return removed_sessions, removed_files, removed_bytes
    return removed_sessions, removed_files, removed_bytes


def _dir_usage(root: Path) -> tuple[int, int]:
    """Count regular files and bytes inside root without following symlinks."""
    files = 0
    nbytes = 0
    for dirpath, _, filenames in os.walk(root, followlinks=False):
        for name in filenames:
            try:
                st = os.lstat(os.path.join(dirpath, name))
            except OSError:
                continue
            if stat.S_ISREG(st.st_mode):
                files += 1
                nbytes += st.st_size
    return files, nbytes


def _prune_session_dir(
    path: Path,
    *,
    now: float,
    max_age_seconds: float | None,
    force: bool,
) -> tuple[int, int]:
    """Remove an unlocked (dead) `.session-*` directory if eligible; skip live locked ones."""
    if fcntl is None:
        return 0, 0
    flags = os.O_RDONLY | os.O_DIRECTORY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(path, flags)
    except OSError:
        return 0, 0
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            # BlockingIOError means a live daemon holds the lock.
            return 0, 0
        try:
            st = os.fstat(fd)
        except OSError:
            return 0, 0
        if st.st_nlink == 0:
            return 0, 0
        if force and max_age_seconds is not None and max_age_seconds > 0:
            if now - st.st_mtime <= max_age_seconds:
                return 0, 0
        dir_files, dir_bytes = _dir_usage(path)
        shutil.rmtree(path, ignore_errors=True)
    finally:
        os.close(fd)
    if path.exists():
        return 0, 0
    return dir_files or 1, dir_bytes


def _prune_lock_dir(cache: Path, *, now: float, max_age_seconds: float | None) -> None:
    """Remove expired unlocked build lock files without disturbing active holders."""
    if fcntl is None or max_age_seconds is None:
        return
    lock_dir = cache / LOCK_DIR
    if not lock_dir.is_dir() or lock_dir.is_symlink():
        return
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        with os.scandir(lock_dir) as it:
            for entry in it:
                if not entry.name.endswith(".lock"):
                    continue
                try:
                    if not entry.is_file(follow_symlinks=False):
                        continue
                    fd = os.open(entry.path, flags)
                except OSError:
                    continue
                try:
                    try:
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except OSError:
                        continue
                    try:
                        st = os.fstat(fd)
                    except OSError:
                        continue
                    if st.st_nlink == 0:
                        continue
                    if max_age_seconds <= 0 or now - st.st_mtime > max_age_seconds:
                        try:
                            os.unlink(entry.path)
                        except OSError:
                            continue
                finally:
                    os.close(fd)
    except OSError:
        return


def prune_cache(
    cache: Path,
    *,
    max_age_seconds: float | None = CACHE_MAX_AGE,
    max_bytes: int | None = CACHE_MAX_BYTES,
    target_bytes: int | None = CACHE_TARGET_BYTES,
    force: bool = False,
) -> tuple[int, int]:
    """Evict expired/oldest hash-stem cache groups and dead `.session-*` dirs."""
    now = time.time()
    if not force:
        stamp = cache / PRUNE_STAMP_NAME
        try:
            if 0 <= now - stamp.stat().st_mtime < CACHE_PRUNE_INTERVAL:
                return 0, 0
        except OSError:
            pass
        try:
            stamp.touch()
        except OSError:
            pass

    removed_files = 0
    removed_bytes = 0
    groups: dict[str, list[tuple[Path, int, float]]] = {}
    try:
        with os.scandir(cache) as it:
            for entry in it:
                if entry.name.startswith(SESSION_DIR_PREFIX):
                    try:
                        is_dir = entry.is_dir(follow_symlinks=False)
                    except OSError:
                        continue
                    if is_dir:
                        dir_files, dir_bytes = _prune_session_dir(
                            Path(entry.path),
                            now=now,
                            max_age_seconds=max_age_seconds,
                            force=force,
                        )
                        removed_files += dir_files
                        removed_bytes += dir_bytes
                    continue
                match = CACHE_ENTRY_RE.match(entry.name)
                if not match:
                    continue
                try:
                    if not entry.is_file(follow_symlinks=False):
                        continue
                    st = entry.stat(follow_symlinks=False)
                except OSError:
                    continue
                groups.setdefault(match[1], []).append((Path(entry.path), st.st_size, st.st_mtime))
    except OSError:
        return removed_files, removed_bytes

    def evict(members: list[tuple[Path, int, float]]) -> None:
        nonlocal removed_files, removed_bytes
        for path, size, _ in members:
            try:
                path.unlink()
            except OSError:
                continue
            removed_files += 1
            removed_bytes += size

    survivors: list[tuple[float, int, list[tuple[Path, int, float]]]] = []
    total_bytes = 0
    for members in groups.values():
        newest = max(mtime for _, _, mtime in members)
        size = sum(item_size for _, item_size, _ in members)
        if max_age_seconds is not None and (max_age_seconds <= 0 or now - newest > max_age_seconds):
            evict(members)
        else:
            survivors.append((newest, size, members))
            total_bytes += size

    if max_bytes is not None and total_bytes > max_bytes:
        limit = max_bytes if target_bytes is None else min(target_bytes, max_bytes)
        survivors.sort(key=lambda item: item[0])
        for _, size, members in survivors:
            if total_bytes <= limit:
                break
            evict(members)
            total_bytes -= size

    if force and max_age_seconds is not None and max_age_seconds <= 0:
        index_dir = cache / LSP_INDEX_DIR
        if index_dir.is_dir() and not index_dir.is_symlink():
            for entry in index_dir.glob("*.json"):
                try:
                    entry.unlink()
                except OSError:
                    continue

    _prune_lock_dir(cache, now=now, max_age_seconds=max_age_seconds)
    return removed_files, removed_bytes


def _semantic_args(coq_args: Iterable[str]) -> frozenset[str]:
    return frozenset(arg for arg in coq_args if arg in SEMANTIC_COQ_ARGS)


def _lsp_index_file(cache: Path, root: Path) -> Path:
    key = hashlib.sha256(os.fsencode(root.resolve())).hexdigest()
    return cache / LSP_INDEX_DIR / f"{key}.json"


def lsp_pointer_dir() -> Path:
    """Return the owner-only directory mapping project roots to their latest cache directory."""
    cache_home = os.getenv("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(os.path.abspath(os.path.expanduser(cache_home))) / "rocq-lsp" / LSP_POINTER_DIR


def _lsp_pointer_file(root: Path) -> Path:
    key = hashlib.sha256(os.fsencode(root.resolve())).hexdigest()
    return lsp_pointer_dir() / f"{key}.json"


def _record_lsp_pointer(resolved_root: Path, cache: Path) -> None:
    """Record `resolved_root -> cache` so `rocq_lsp.py` locates custom `ROCQ_PROOF_CACHE_DIR` builds."""
    if not _is_private_dir(cache):
        return
    ptr_dir = lsp_pointer_dir()
    if ptr_dir.parent.is_symlink():
        return
    try:
        ptr_dir.parent.mkdir(parents=True, exist_ok=True)
        ptr_dir.mkdir(mode=0o700, exist_ok=True)
    except OSError:
        return
    if not _is_private_dir(ptr_dir):
        return
    target = _lsp_pointer_file(resolved_root)
    payload = {
        "version": LSP_POINTER_VERSION,
        "root": str(resolved_root),
        "cache_dir": str(cache.resolve()),
        "updated_at": time.time(),
    }
    try:
        fd, tmp_name = tempfile.mkstemp(dir=ptr_dir, prefix=".ptr-", suffix=".tmp")
    except OSError:
        return
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as stream:
            json.dump(payload, stream, sort_keys=True)
        tmp_path.replace(target)
    except OSError:
        pass
    finally:
        tmp_path.unlink(missing_ok=True)


def _ext_map_set(entries: object) -> frozenset[tuple[str, str, str]]:
    if not isinstance(entries, (list, tuple)):
        return frozenset()
    return frozenset(
        (str(m[0]), str(m[1]), str(m[2]))
        for m in entries
        if isinstance(m, (list, tuple)) and len(m) == 3
    )


def _read_lsp_pointer(ptr_file: Path, *, expected_root: Path | None = None) -> tuple[Path, float] | None:
    """Validate and parse a pointer file, returning `(cache_dir, updated_at)` or None."""
    try:
        st = ptr_file.lstat()
    except OSError:
        return None
    if (
        stat.S_ISLNK(st.st_mode)
        or not stat.S_ISREG(st.st_mode)
        or st.st_uid != os.getuid()
        or (st.st_mode & 0o077)
    ):
        return None
    try:
        data = json.loads(ptr_file.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(data, dict) or data.get("version") != LSP_POINTER_VERSION:
        return None
    raw_root = data.get("root")
    if not isinstance(raw_root, str) or not os.path.isabs(raw_root):
        return None
    if expected_root is not None and raw_root != str(expected_root):
        return None
    raw_cache = data.get("cache_dir")
    if not isinstance(raw_cache, str) or not os.path.isabs(raw_cache):
        return None
    pointed = Path(raw_cache)
    if not _is_private_dir(pointed):
        return None
    raw_ts = data.get("updated_at", 0.0)
    updated_at = float(raw_ts) if isinstance(raw_ts, (int, float)) and math.isfinite(raw_ts) else 0.0
    return pointed, updated_at


def resolve_lsp_pointer(root: Path) -> Path | None:
    """Return the latest recorded private cache directory for `root`, or None if missing/invalid."""
    ptr_dir = lsp_pointer_dir()
    if ptr_dir.parent.is_symlink() or not _is_private_dir(ptr_dir):
        return None
    resolved_root = root.resolve()
    parsed = _read_lsp_pointer(_lsp_pointer_file(resolved_root), expected_root=resolved_root)
    return None if parsed is None else parsed[0]


def _peer_lsp_pointers(exclude_file: Path) -> list[Path]:
    """Return other valid private cache directories from `.cache-pointers/`, newest first."""
    ptr_dir = lsp_pointer_dir()
    if ptr_dir.parent.is_symlink() or not _is_private_dir(ptr_dir):
        return []
    found: list[tuple[float, Path]] = []
    try:
        entries = list(ptr_dir.glob("*.json"))
    except OSError:
        return []
    for ptr_file in entries:
        if ptr_file == exclude_file:
            continue
        parsed = _read_lsp_pointer(ptr_file)
        if parsed is not None:
            pointed, updated_at = parsed
            found.append((updated_at, pointed))
    found.sort(key=lambda item: item[0], reverse=True)
    return [path for _, path in found]


def resolve_lsp_caches(root: Path, *, shared_cache: Path | None = None) -> list[Path]:
    """Return candidate shared cache directories in priority order for `rocq_lsp.py`."""
    if shared_cache is not None:
        return [shared_cache]
    if os.getenv("ROCQ_PROOF_CACHE_DIR"):
        return [cache_path()]
    candidates: list[Path] = []
    seen: set[Path] = set()

    def add(path: Path | None) -> None:
        if path is None:
            return
        resolved = path.resolve()
        if resolved not in seen:
            seen.add(resolved)
            candidates.append(path)

    resolved_root = root.resolve()
    add(resolve_lsp_pointer(resolved_root))
    add(cache_path())
    for peer in _peer_lsp_pointers(_lsp_pointer_file(resolved_root)):
        add(peer)
    return candidates


def _norm_coqlib(coqlib: str | Path) -> str:
    return str(Path(coqlib).resolve())


def _current_external_digest(ext_path: str) -> str | None:
    path = Path(ext_path)
    if not path.is_absolute() or not path.is_file():
        return None
    try:
        return object_digest(path).hex()
    except OSError:
        return None


def _external_digests_valid(
    info: dict,
    ext_digest: Callable[[str], str | None],
) -> bool:
    raw = info.get("external_digests")
    if not isinstance(raw, dict):
        return False
    for ext_path, expected in raw.items():
        if not isinstance(ext_path, str) or not isinstance(expected, str):
            return False
        if ext_digest(ext_path) != expected:
            return False
    return True


def _pointer_has_objects(cache: Path, resolved_root: Path) -> bool:
    rec = _load_lsp_record(_lsp_index_file(cache, resolved_root))
    if not rec:
        return False
    for info in rec.get("objects", {}).values():
        if isinstance(info, dict):
            key = info.get("key")
            if (
                isinstance(key, str)
                and CACHE_KEY_RE.fullmatch(key)
                and _is_owned_regular_file(cache / f"{key}.vo", nonempty=True)
            ):
                return True
    return False


def record_lsp_index(
    cache: Path,
    root: Path,
    maps: Sequence[tuple[str, str, str]],
    external_maps: Sequence[tuple[str, str, str]],
    coq_args: Sequence[str],
    entries: dict[str, dict[str, object]],
    *,
    coqlib: str | Path,
    rocq_version: str,
) -> None:
    """Persist lightweight project-root metadata so rocq_lsp.py resolves shared cache objects."""
    if not entries and not external_maps:
        return
    resolved_root = root.resolve()
    index_dir = cache / LSP_INDEX_DIR
    index_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
    target = _lsp_index_file(cache, resolved_root)
    maps_list = [list(m) for m in maps]
    ext_list = [list(m) for m in external_maps]
    args_list = list(coq_args)
    ext_set = _ext_map_set(ext_list)
    sem_args = _semantic_args(args_list)
    coqlib_str = _norm_coqlib(coqlib)
    version_str = rocq_version.strip()

    lock_fd: int | None = None
    live: dict[str, dict[str, object]] = {}
    try:
        if fcntl is not None:
            lock_fd = os.open(index_dir / ".lock", os.O_CREAT | os.O_RDWR, 0o600)
            fcntl.flock(lock_fd, fcntl.LOCK_EX)
        merged: dict[str, dict[str, object]] = {}
        if target.is_file():
            try:
                existing = json.loads(target.read_text(encoding="utf-8"))
                if (
                    isinstance(existing, dict)
                    and existing.get("version") == LSP_INDEX_VERSION
                    and existing.get("coqlib") == coqlib_str
                    and existing.get("rocq_version") == version_str
                    and existing.get("maps") == maps_list
                    and _ext_map_set(existing.get("external_maps")) == ext_set
                    and _semantic_args(existing.get("coq_args") or ()) == sem_args
                    and isinstance(existing.get("objects"), dict)
                ):
                    merged = dict(existing["objects"])
            except (OSError, ValueError):
                merged = {}
        merged.update(entries)
        live = {
            rel: info
            for rel, info in merged.items()
            if isinstance(info, dict)
            and isinstance(info.get("key"), str)
            and (cache / f"{info['key']}.vo").is_file()
        }
        payload = {
            "version": LSP_INDEX_VERSION,
            "root": str(resolved_root),
            "coqlib": coqlib_str,
            "rocq_version": version_str,
            "maps": maps_list,
            "external_maps": ext_list,
            "coq_args": args_list,
            "updated_at": time.time(),
            "objects": live,
        }
        fd, tmp_name = tempfile.mkstemp(dir=index_dir, prefix=".idx-", suffix=".tmp")
        tmp_path = Path(tmp_name)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as stream:
                json.dump(payload, stream, sort_keys=True)
            tmp_path.replace(target)
        finally:
            tmp_path.unlink(missing_ok=True)
    finally:
        if lock_fd is not None:
            os.close(lock_fd)
    prev_cache = resolve_lsp_pointer(resolved_root)
    if (
        live
        or prev_cache is None
        or prev_cache.resolve() == cache.resolve()
        or not _pointer_has_objects(prev_cache, resolved_root)
    ):
        _record_lsp_pointer(resolved_root, cache)


def _load_lsp_record(path: Path) -> dict | None:
    if not _is_owned_regular_file(path):
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(data, dict) or data.get("version") != LSP_INDEX_VERSION:
        return None
    if not isinstance(data.get("objects"), dict):
        return None
    return data


def _record_compatible(
    record: dict,
    cfg: CoqProject,
    *,
    coqlib: str | None = None,
    rocq_version: str | None = None,
) -> bool:
    rec_coqlib = record.get("coqlib")
    rec_version = record.get("rocq_version")
    if (
        not isinstance(rec_coqlib, str)
        or not rec_coqlib
        or not isinstance(rec_version, str)
        or not rec_version
    ):
        return False
    if coqlib is not None and _norm_coqlib(rec_coqlib) != _norm_coqlib(coqlib):
        return False
    if rocq_version is not None and rec_version.strip() != rocq_version.strip():
        return False
    rec_maps = [tuple(m) for m in record.get("maps", ()) if isinstance(m, list) and len(m) == 3]
    if rec_maps != list(cfg.maps):
        return False
    rec_args = [str(a) for a in record.get("coq_args", ())]
    if _semantic_args(rec_args) != _semantic_args(cfg.coq_args):
        return False
    rec_ext = [tuple(m) for m in record.get("external_maps", ()) if isinstance(m, list) and len(m) == 3]
    for _, folder, _ in rec_ext:
        if not Path(folder).is_dir():
            return False
    if cfg.external_maps and not set(cfg.external_maps).issubset(rec_ext):
        return False
    return True


def _valid_cached_vo(cache: Path, key: str) -> bool:
    """Return True iff `cache/{key}.vo` is an owned non-empty regular file attested by a valid stamp."""
    if not CACHE_KEY_RE.fullmatch(key):
        return False
    vo = cache / f"{key}.vo"
    if not _is_owned_regular_file(vo, nonempty=True):
        return False
    evidence = _stamp_evidence(vo, (VERIFIED_SUFFIX, COMPILED_SUFFIX))
    if not evidence:
        return False
    try:
        return object_digest(vo) in evidence
    except OSError:
        return False


def _consistent_objects(
    objects: dict[str, object],
    cache: Path,
    local_set: set[str],
    *,
    vo_valid: Callable[[str], bool] | None = None,
    ext_digest: Callable[[str], str | None] | None = None,
) -> dict[str, dict]:
    check_vo = vo_valid if vo_valid is not None else lambda key: _valid_cached_vo(cache, key)
    check_ext = ext_digest if ext_digest is not None else _current_external_digest
    selected: dict[str, dict] = {}
    for rel, info in objects.items():
        if rel not in local_set or not isinstance(info, dict):
            continue
        key = info.get("key")
        if not isinstance(key, str) or not check_vo(key):
            continue
        if not _external_digests_valid(info, check_ext):
            continue
        selected[rel] = info
    while True:
        dropped = [
            rel for rel, info in selected.items()
            if any(
                dep not in selected or selected[dep].get("key") != dep_key
                for dep, dep_key in (info.get("deps") or {}).items()
            )
        ]
        if not dropped:
            break
        for rel in dropped:
            selected.pop(rel)
    return selected


def _sync_vo_symlinks(target_dir: Path, desired: dict[Path, Path]) -> bool:
    """Synchronize `target_dir` symlinks to `desired` relative `.vo` -> cache `.vo` targets."""
    if not desired:
        if target_dir.is_dir() and not target_dir.is_symlink():
            shutil.rmtree(target_dir, ignore_errors=True)
        return False
    target_dir.mkdir(parents=True, exist_ok=True)
    wanted = {target_dir / rel for rel in desired}
    for dirpath, dirnames, filenames in os.walk(target_dir, topdown=False, followlinks=False):
        base = Path(dirpath)
        for name in filenames:
            path = base / name
            if path not in wanted:
                path.unlink(missing_ok=True)
        for name in dirnames:
            sub = base / name
            try:
                sub.rmdir()
            except OSError:
                pass
    for rel, src_vo in desired.items():
        link = target_dir / rel
        link.parent.mkdir(parents=True, exist_ok=True)
        try:
            if link.is_symlink() and os.readlink(link) == str(src_vo):
                continue
        except OSError:
            pass
        link.unlink(missing_ok=True)
        link.symlink_to(src_vo)
    return True


def resolve_lsp_objects(
    root: Path,
    cfg: CoqProject,
    shared_cache: Path,
    target_vo_dir: Path | None,
    *,
    coqlib: str | None = None,
    rocq_version: str | None = None,
) -> tuple[bool, list[tuple[str, str, str]]]:
    """Resolve consistent `.vo` objects and external maps from `shared_cache` for `root`."""
    if not _is_private_dir(shared_cache):
        return False, []
    index_dir = shared_cache / LSP_INDEX_DIR
    if not index_dir.is_dir() or index_dir.is_symlink():
        return False, []

    resolved_root = root.resolve()
    try:
        local_set = {str(rel) for rel in local_sources(resolved_root, cfg.maps)}
    except ProofError:
        local_set = set()

    source_hashes: dict[str, str | None] = {}
    vo_valid_cache: dict[str, bool] = {}
    ext_digest_cache: dict[str, str | None] = {}

    def source_sha256(rel: str) -> str | None:
        if rel not in source_hashes:
            try:
                source_hashes[rel] = hashlib.sha256((resolved_root / rel).read_bytes()).hexdigest()
            except OSError:
                source_hashes[rel] = None
        return source_hashes[rel]

    def vo_valid(key: str) -> bool:
        if key not in vo_valid_cache:
            vo_valid_cache[key] = _valid_cached_vo(shared_cache, key)
        return vo_valid_cache[key]

    def current_ext_digest(ext_path: str) -> str | None:
        if ext_path not in ext_digest_cache:
            ext_digest_cache[ext_path] = _current_external_digest(ext_path)
        return ext_digest_cache[ext_path]

    def consistent(objects: dict[str, object]) -> dict[str, dict]:
        return _consistent_objects(
            objects, shared_cache, local_set, vo_valid=vo_valid, ext_digest=current_ext_digest
        )

    def object_set_rank(objs: dict[str, dict]) -> tuple[int, int]:
        verified = sum(
            1 for rel, entry in objs.items()
            if (cur_sha := source_sha256(rel)) and entry.get("source_sha256") == cur_sha
        )
        return verified, len(objs)

    chosen: dict | None = None
    chosen_objects: dict[str, dict] = {}
    exact_file = _lsp_index_file(shared_cache, resolved_root)
    exact_rec: dict | None = None
    if exact_file.is_file():
        rec = _load_lsp_record(exact_file)
        if rec is not None and _record_compatible(rec, cfg, coqlib=coqlib, rocq_version=rocq_version):
            exact_rec = rec

    def best_peer_record(required_ext: list | None = None) -> tuple[dict | None, dict[str, dict]]:
        best_rec: dict | None = None
        best_objs: dict[str, dict] = {}
        best_rank: tuple[int, float] = (0, 0.0)
        for path in index_dir.glob("*.json"):
            if path == exact_file:
                continue
            rec = _load_lsp_record(path)
            if rec is None or not _record_compatible(rec, cfg, coqlib=coqlib, rocq_version=rocq_version):
                continue
            if required_ext is not None and _ext_map_set(rec.get("external_maps")) != _ext_map_set(required_ext):
                continue
            matched: dict[str, object] = {
                rel: entry
                for rel, entry in rec.get("objects", {}).items()
                if isinstance(entry, dict)
                and (cur_sha := source_sha256(rel))
                and entry.get("source_sha256") == cur_sha
            }
            peer_consistent = consistent(matched)
            if not peer_consistent:
                continue
            rank = (len(peer_consistent), float(rec.get("updated_at", 0.0)))
            if rank > best_rank:
                best_rank = rank
                best_rec = rec
                best_objs = peer_consistent
        return best_rec, best_objs

    if exact_rec is not None:
        chosen = exact_rec
        exact_objs = consistent(exact_rec.get("objects", {}))
        _, peer_objs = best_peer_record(required_ext=exact_rec.get("external_maps"))
        if peer_objs:
            exact_first = consistent({**peer_objs, **exact_objs})
            peer_first = consistent({**exact_objs, **peer_objs})
            chosen_objects = max((exact_first, peer_first), key=object_set_rank)
        else:
            chosen_objects = exact_objs
    else:
        chosen, chosen_objects = best_peer_record()

    if chosen is None:
        if target_vo_dir is not None:
            _sync_vo_symlinks(target_vo_dir, {})
        return False, []

    rec_ext = [
        (str(flag), str(folder), str(logical))
        for flag, folder, logical in chosen.get("external_maps", ())
    ]
    if target_vo_dir is None:
        return bool(chosen_objects), rec_ext

    desired = {
        Path(rel).with_suffix(".vo"): (shared_cache / f"{entry['key']}.vo").resolve()
        for rel, entry in chosen_objects.items()
    }
    materialized = _sync_vo_symlinks(target_vo_dir, desired)
    return materialized, rec_ext


def object_digest(obj: Path) -> bytes:
    with obj.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").digest()


def _closure_summary(count: int, used_axioms: list[str], *, all_declarations: bool) -> str:
    noun = "declaration" if all_declarations else "theorem"
    plural = "" if count == 1 else "s"
    return f"closed assumptions verified: {count} {noun}{plural} (axioms: {format_axioms(used_axioms)})"


def new_marker() -> str:
    return "RocqProof" + secrets.token_hex(10)


class Project:
    def __init__(self, tree: Path, cache: Path, args: argparse.Namespace):
        self.tree, self.cache, self.args = tree, cache, args
        self.external_maps: list[tuple[str, str, str]] = [
            (flag, folder, logical) for flag, folder, logical in getattr(args, "external_maps", ())
        ]
        self.coq_args: list[str] = list(getattr(args, "coq_args", ()))
        self._external_dirs = tuple(Path(folder).resolve() for _, folder, _ in self.external_maps)
        self.local_flags = [item for mapping in args.maps for item in mapping]
        self.loadpath_flags = [item for mapping in (*args.maps, *self.external_maps) for item in mapping]
        self.compile_flags = [*self.loadpath_flags, *self.coq_args]
        self.kernel_flags = [
            *self.loadpath_flags,
            *dict.fromkeys(arg for arg in self.coq_args if arg in KERNEL_COQ_ARGS),
        ]
        self.external_deps: dict[Path, list[Path]] = {}
        self._external_digests: dict[Path, bytes] = {}
        self.built = self.reused = 0
        self.target_key: str | None = None
        self._reuse_target = False
        self.target_reused = False
        self._target_deps: dict[str, str] = {}

    def _record_lsp_index(self, entries: dict[Path, tuple[str, dict[str, str]]]) -> None:
        root = getattr(self.args, "root", None)
        if root is None:
            return
        resolved_root = Path(root).resolve()
        records: dict[str, dict[str, object]] = {}
        for src, (key, deps) in entries.items():
            if not (resolved_root / src).is_file():
                continue
            staged_src = self.tree / src
            if not staged_src.is_file():
                continue
            records[str(src)] = {
                "key": key,
                "source_sha256": hashlib.sha256(staged_src.read_bytes()).hexdigest(),
                "deps": deps,
                "external_digests": {
                    ext_path: digest.hex() for ext_path, digest in self.external_digests(src)
                },
            }
        if not records and not self.external_maps:
            return
        record_lsp_index(
            self.cache,
            resolved_root,
            self.args.maps,
            self.external_maps,
            self.coq_args,
            records,
            coqlib=self.coqlib,
            rocq_version=self._version,
        )

    def _is_external_path(self, path: Path) -> bool:
        if not self._external_dirs or not path.is_absolute():
            return False
        resolved = path.resolve()
        return any(resolved.is_relative_to(folder) for folder in self._external_dirs)

    def _external_digest(self, ext_vo: Path) -> bytes:
        digest = self._external_digests.get(ext_vo)
        if digest is None:
            if not ext_vo.is_file():
                raise ProofError(f"missing external compiled object: {ext_vo}")
            digest = object_digest(ext_vo)
            self._external_digests[ext_vo] = digest
        return digest

    def external_digests(self, src: Path) -> tuple[tuple[str, bytes], ...]:
        return tuple(
            (str(ext_vo), self._external_digest(ext_vo))
            for ext_vo in sorted(set(self.external_deps.get(src, ())))
        )

    @functools.cached_property
    def rocq(self) -> str:
        rocq = shutil.which("rocq")
        if not rocq:
            raise ProofError("rocq is not on PATH")
        return rocq

    def run(self, *args: str, allow_failure: bool = False, label: str | None = None,
            timeout: float | None | _Unset = _UNSET) -> subprocess.CompletedProcess:
        limit = self.args.timeout if isinstance(timeout, _Unset) else timeout
        try:
            result = subprocess.run([self.rocq, *args], cwd=self.tree, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    timeout=limit)
        except subprocess.TimeoutExpired as error:
            target = args[-1] if label is None else label
            message = f"timeout after {limit}s: rocq {args[0]} {target}"
            raise RocqTimeout(message, error.stdout or b"") from error
        if result.returncode and not allow_failure:
            raise ProofError(result.stdout.strip() or f"rocq {args[0]} exited {result.returncode}")
        return result

    def dependencies(self, targets: list[Path]) -> dict[Path, list[Path]]:
        # Restrict warnings and the parsed Make rules to the targets' closure.
        # Pass local load paths only to `dep -sort`: external .vo-only libraries
        # trigger a Rocq dep -sort Sys_error anomaly when .v sources are absent,
        # and external libraries cannot depend on local project sources.
        target_args = [str(t) for t in targets]
        order = self.run("dep", "-sort", "-w", "-module-not-found", *self.local_flags, *target_args).stdout.split()
        paths = [
            project_path(Path(item))
            for item in order
            if not self._is_external_path(Path(item))
        ]
        if not paths or any(t not in paths for t in targets) or any(p.suffix != ".v" for p in paths):
            raise ProofError("unexpected rocq dep -sort output: " + " ".join(order))
        graph = self.dependency_rules(paths)
        if set(paths) != graph.keys():
            raise ProofError("dependency rules disagree with rocq dep -sort")
        return {p: graph[p] for p in paths}

    def dependency_rules(self, sources: list[Path], *, discovery: bool = False) -> dict[Path, list[Path]]:
        # Let the compiler report unresolved imports per branch during verify.
        # A global dep error would prevent even independent builds from running.
        rules = self.run("dep", "-w", "-module-not-found", *self.loadpath_flags, *map(str, sources)).stdout
        graph = {}
        for line in rules.splitlines():
            left, _, right = line.partition(": ")
            if not left.split() or not left.split()[0].endswith(".vo"):
                if line:
                    print(line, file=sys.stderr)
                continue
            src = Path(left.split()[0]).with_suffix(".v")
            inputs = [Path(word) for word in right.split()]
            if not discovery and any(f.suffix == ".v" and f != src for f in inputs):
                raise ProofError(f"Load dependencies are unsupported: {src}")
            local_deps: list[Path] = []
            ext_deps: list[Path] = []
            for p in inputs:
                if p.suffix != ".vo":
                    continue
                if self._is_external_path(p):
                    ext_deps.append(p.resolve())
                else:
                    local_deps.append(p.with_suffix(".v"))
            graph[src] = local_deps
            self.external_deps[src] = ext_deps
        return graph

    def dependents(self, staged: list[Path]) -> list[Path]:
        seeds = selected_sources(self.args.dependents, staged, "--dependents")
        graph = self.dependency_rules(staged, discovery=True)
        if set(staged) != graph.keys():
            raise ProofError("dependency rules disagree with staged sources")
        consumers = collections.defaultdict(list)
        for src, imports in graph.items():
            for dep in imports:
                consumers[dep].append(src)
        selected = set(seeds)
        pending = collections.deque(seeds)
        while pending:
            for src in consumers[pending.popleft()]:
                if src not in selected:
                    selected.add(src)
                    pending.append(src)
        return sorted(selected)

    def compile(self, path: Path, *, include_command: bool = False) -> Compilation:
        try:
            result = self.run("compile", "-q", *self.compile_flags, "-time", str(path), allow_failure=True)
        except RocqTimeout as error:
            log, spans = trace(error.output)
            if spans or include_command:
                data = (self.tree / path).read_bytes()
                offset = spans[-1].end if spans else 0
                if spans:
                    last, _ = timeout_context(data, offset)
                    if last:
                        log += f"\nlast completed: {last}"
                if include_command and (cmd := format_timeout_command(data, offset)):
                    log += f"\ncommand: {cmd}"
            return Compilation(124, f"{log}\n{error}", spans, timeout=True)
        return Compilation(result.returncode, *trace(result.stdout))

    @functools.cached_property
    def _version(self) -> str:
        return self.run("--print-version").stdout

    @functools.cached_property
    def coqlib(self) -> Path:
        for line in self.run("c", "-config").stdout.splitlines():
            key, _, value = line.partition("=")
            if key == "COQLIB" and value:
                return Path(value)
        raise ProofError("rocq c -config did not report COQLIB")

    def cache_keys(self, graph: dict[Path, list[Path]]) -> dict[Path, str]:
        settings = (self.rocq, self._version, self.compile_flags, os.getenv("ROCQPATH"), os.getenv("COQPATH"))
        keys: dict[Path, str] = {}
        for src, deps in graph.items():
            unknown = [dep for dep in deps if dep not in keys]
            if unknown:
                raise ProofError(f"unresolved local dependencies of {src}: {unknown}")
            inputs = (settings, str(src), [keys[dep] for dep in deps], self.external_digests(src))
            keys[src] = hashlib.sha256(repr(inputs).encode() + (self.tree / src).read_bytes()).hexdigest()
        return keys

    def _restore_digest(self, src: Path, key: str, stamps: Sequence[str]) -> bytes | None:
        item = self.cache / f"{key}.vo"
        if getattr(self.args, "rebuild", False) or not _is_owned_regular_file(item, nonempty=True):
            return None
        evidence = _stamp_evidence(item, stamps)
        if not evidence:
            return None
        obj = self.tree / src.with_suffix(".vo")
        try:
            shutil.copyfile(item, obj)
        except OSError:
            obj.unlink(missing_ok=True)
            return None
        digest = object_digest(obj)
        # A concurrent check may have republished the same key without auditing.
        if digest not in evidence:
            obj.unlink(missing_ok=True)
            return None
        return digest

    def restore(self, src: Path, key: str, *, verified: bool = False) -> bool:
        stamps = (VERIFIED_SUFFIX,) if verified else (VERIFIED_SUFFIX, COMPILED_SUFFIX)
        return self._restore_digest(src, key, stamps) is not None

    def _write_stamp(self, key: str, suffix: str, digest: bytes) -> None:
        fd, tmp_name = tempfile.mkstemp(dir=self.cache, prefix=f".{key[:12]}-", suffix=suffix)
        tmp_path = Path(tmp_name)
        try:
            with os.fdopen(fd, "wb") as stream:
                stream.write(digest)
            tmp_path.replace(self.cache / f"{key}{suffix}")
        finally:
            tmp_path.unlink(missing_ok=True)

    def _promote_compiled(self, src: Path, key: str) -> bool:
        """Promote a verified-clean source's `.compiled` object to `VERIFIED_SUFFIX` under the build lock."""
        digest = self._restore_digest(src, key, (COMPILED_SUFFIX,))
        if digest is None:
            return False
        self._write_stamp(key, VERIFIED_SUFFIX, digest)
        return True

    def _publish_cache(self, src: Path, key: str, *, audited: bool) -> None:
        obj = self.tree / src.with_suffix(".vo")
        if not obj.is_file() or not obj.stat().st_size:
            raise ProofError(f"missing object for {src}")
        # Publish atomically even when Scratch is on another filesystem.
        with tempfile.TemporaryDirectory(dir=self.cache) as staging:
            pending = Path(staging) / f"{key}.vo"
            shutil.copyfile(obj, pending)
            pending.replace(self.cache / pending.name)
            stamp = pending.with_suffix(VERIFIED_SUFFIX if audited else COMPILED_SUFFIX)
            stamp.write_bytes(object_digest(obj))
            stamp.replace(self.cache / stamp.name)
        prune_cache(self.cache)

    @contextmanager
    def _cache_build_lock(self, src: Path, key: str) -> Iterator[None]:
        if fcntl is None:
            yield
            return
        lock_dir = self.cache / LOCK_DIR
        lock_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        lock_path = lock_dir / f"{key}.lock"
        limit = self.args.timeout
        deadline = None if limit is None else time.monotonic() + limit
        flags = os.O_CREAT | os.O_RDWR | getattr(os, "O_NOFOLLOW", 0)
        fd: int | None = None
        try:
            while True:
                fd = os.open(lock_path, flags, 0o600)
                while True:
                    try:
                        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        break
                    except OSError as exc:
                        if exc.errno not in (errno.EAGAIN, errno.EACCES, errno.EWOULDBLOCK):
                            raise
                        if deadline is not None and time.monotonic() >= deadline:
                            raise RocqTimeout(
                                f"timeout after {limit}s waiting for cached build of {src}"
                            ) from None
                        sleep_for = 0.1 if deadline is None else min(0.1, max(0.0, deadline - time.monotonic()))
                        if sleep_for > 0:
                            time.sleep(sleep_for)
                # Verify lock_path still names this locked inode (guards against concurrent prune_cache).
                try:
                    st_fd = os.fstat(fd)
                    st_path = os.stat(lock_path)
                except OSError:
                    os.close(fd)
                    fd = None
                    continue
                if st_fd.st_nlink > 0 and (st_fd.st_dev, st_fd.st_ino) == (st_path.st_dev, st_path.st_ino):
                    try:
                        os.utime(fd, None)
                    except OSError:
                        pass
                    break
                os.close(fd)
                fd = None
            yield
        finally:
            if fd is not None:
                os.close(fd)

    def _compile_and_publish(self, src: Path, key: str, audit_assumptions: bool) -> float:
        start = time.monotonic()
        result = self.compile(src, include_command=True)
        elapsed = time.monotonic() - start
        if result.returncode:
            label = "module" if audit_assumptions else "dependency"
            failure = RocqTimeout if result.timeout else ProofError
            raise failure(f"{label} {src} failed\n{result.log}")
        self._publish_cache(src, key, audited=audit_assumptions)
        return elapsed

    def _build_one(self, src: Path, key: str, audit_assumptions: bool) -> float | None:
        if audit_assumptions:
            stripped = strip_comments_and_strings((self.tree / src).read_text(encoding="utf-8"))
            if PRINT_ASSUMPTIONS_RE.search(stripped):
                raise ProofError(f"{src}: manual Print Assumptions in source is forbidden (use --closed)")
        if getattr(self.args, "rebuild", False):
            return self._compile_and_publish(src, key, audit_assumptions)
        if self.restore(src, key, verified=audit_assumptions):
            return None
        with self._cache_build_lock(src, key):
            if self.restore(src, key, verified=audit_assumptions):
                return None
            if audit_assumptions and self._promote_compiled(src, key):
                return None
            return self._compile_and_publish(src, key, audit_assumptions)

    def build_graph(self, graph: dict[Path, list[Path]], *,
                    exclude: set[Path] | None = None,
                    keys: dict[Path, str] | None = None,
                    audit_assumptions: bool = False) -> list[tuple[float, Path]]:
        if keys is None:
            keys = self.cache_keys(graph)
        sorter = graphlib.TopologicalSorter({s: deps for s, deps in graph.items() if not exclude or s not in exclude})
        sorter.prepare()
        timings: list[tuple[float, Path]] = []
        succeeded: list[Path] = []
        failures: dict[Path, str] = {}
        blocked: dict[Path, Path] = {}
        ready = collections.deque(sorter.get_ready())
        jobs = min(self.args.jobs, len(graph))
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            inflight = {}
            while sorter.is_active():
                while ready and len(inflight) < jobs:
                    src = ready.popleft()
                    cause = next((d for d in graph[src] if d in failures or d in blocked), None)
                    if cause:
                        blocked[src] = cause
                        sorter.done(src)
                        ready.extend(sorter.get_ready())
                    else:
                        inflight[pool.submit(self._build_one, src, keys[src], audit_assumptions)] = src
                if not inflight:
                    break
                done, _ = concurrent.futures.wait(inflight, return_when=concurrent.futures.FIRST_COMPLETED)
                for fut in done:
                    src = inflight.pop(fut)
                    try:
                        elapsed = fut.result()
                    except ProofError as err:
                        message = bounded(str(err))
                        if not audit_assumptions:
                            raise type(err)(message) from None
                        failures[src] = message
                    else:
                        succeeded.append(src)
                        if elapsed is None:
                            self.reused += 1
                        else:
                            self.built += 1
                            timings.append((elapsed, src))
                    sorter.done(src)
                ready.extend(sorter.get_ready())

        self._record_lsp_index({
            src: (keys[src], {str(dep): keys[dep] for dep in graph[src]})
            for src in succeeded
        })
        if failures:
            limit = 10
            try:
                for src in sorted(failures)[:limit]:
                    print(failures[src], file=sys.stderr)
                for src in sorted(blocked)[:limit]:
                    print(f"BLOCKED {src} by {blocked[src]}", file=sys.stderr)
            except BrokenPipeError:
                pass
            raise ProofError(f"{len(failures)} failed, {len(blocked)} blocked, "
                             f"{self.built} built, {self.reused} cached")
        return timings

    def restore_compiled(self, target: Path) -> bool:
        """Stage existing compiled objects for inspection only. Never publish them as verified."""
        try:
            graph = self.dependencies([target])
            keys = self.cache_keys(graph)
        except RocqTimeout:
            raise
        except ProofError:
            # An unfinished file can still provide useful source signatures.
            return False
        src_mtime: dict[Path, int] = {}

        def max_src_mtime(node: Path) -> int:
            if node not in src_mtime:
                src_mtime[node] = max(
                    ((self.args.root / node).stat().st_mtime_ns, *(max_src_mtime(dep) for dep in graph[node])),
                )
            return src_mtime[node]

        disk_copies: list[tuple[Path, Path]] = []
        for src in graph:
            if self.restore(src, keys[src]):
                continue
            obj = src.with_suffix(".vo")
            original = self.args.root / obj
            if not original.is_file() or original.stat().st_mtime_ns < max_src_mtime(src):
                return False
            disk_copies.append((original, self.tree / obj))
        for original, dest in disk_copies:
            shutil.copyfile(original, dest)
        return True

    def eof_compiled_context(
        self,
        target: Path,
        data: bytes,
        *,
        extra_commands: Iterable[str] = (),
    ) -> Path | None:
        """Build a fast compiled-`.vo` context for `:end` queries when statically safe."""
        header = eof_import_header(data.decode("utf-8"))
        if header is None or not self.restore_compiled(target):
            return None
        extra_requires = _extract_requires(extra_commands)
        if extra_requires:
            deps_stub = Path(f"ProbeDeps{secrets.token_hex(8)}.v")
            (self.tree / deps_stub).write_text("\n".join(extra_requires) + "\n")
            try:
                self.prepare(deps_stub)
            finally:
                (self.tree / deps_stub).unlink(missing_ok=True)
        lib = library_name(target, self.args.maps)
        prefix, _, module = lib.rpartition(".")
        require_self = (f"From {prefix} " if prefix else "") + f"Require Import {module}."
        context = Path(f"Inspect{secrets.token_hex(8)}.v")
        (self.tree / context).write_text("\n".join([*header, require_self]) + "\n")
        return context

    def prefix(self, target: Path, at: str | None, *, advance_bullet: bool = False) -> bytes:
        path = self.tree / target
        data = path.read_bytes()
        if at is not None:
            data = data[:probe_offset(data, at, advance_bullet=advance_bullet)]
        # Only rocq dep needs a terminator after a trailing proof bullet; also append
        # Require sentences from probe -e so prepare() builds referenced project modules.
        extra = "".join(f"{stmt}\n" for stmt in _extract_requires(getattr(self.args, "commands", ())))
        path.write_bytes(data + f"\nShow.\n{extra}".encode())
        return data

    def prepare(self, target: Path) -> None:
        graph = self.dependencies([target])
        names = [] if getattr(self.args, "closed_all", False) else getattr(self.args, "closed", ())
        cache_target = self.args.mode == "check" and not names
        self._reuse_target = cache_target and not self.args.slow
        if len(graph) == 1 and not cache_target:
            self.external_digests(target)
            self._record_lsp_index({})
            return
        keys = self.cache_keys(graph)
        self.target_key = keys[target] if cache_target else None
        self._target_deps = {str(dep): keys[dep] for dep in graph[target]} if cache_target else {}
        self.build_graph(graph, exclude={target}, keys=keys)

    def compile_check(self, target: Path) -> Compilation:
        if self.target_key is None:
            return self.compile(target)
        if self._reuse_target and self.restore(target, self.target_key):
            self.target_reused = True
            self._record_lsp_index({target: (self.target_key, self._target_deps)})
            return Compilation(0, "", [])
        result = self.compile(target)
        if not result.returncode:
            self._publish_cache(target, self.target_key, audited=False)
            self._record_lsp_index({target: (self.target_key, self._target_deps)})
        return result

    def check_kernel(self, sources: Iterable[Path], output: Report | None = None) -> None:
        vos = [str(p.with_suffix(".vo")) for p in sources]
        label = vos[0] if len(vos) == 1 else f"{len(vos)} modules"
        result = self.run("check", "-silent", "-o", *self.kernel_flags, *vos, label=label)
        context = parse_kernel_context(result.stdout)
        allowed = [*self.args.allow_axiom, *getattr(self.args, "allow_kernel_axiom", ())]
        require_safe_context(context, allowed)
        if output is not None:
            output.kernel_axioms = list(context["axioms"])
        else:
            print(f"rocq check succeeded (axioms: {format_axioms(context['axioms'])})")

    def all_declarations(self, sources: list[Path]) -> dict[Path, list[str]]:
        """Collect all kernel declarations for compiled `.v` files without `.glob`."""
        ordered = list(dict.fromkeys(sources))
        libs = [library_name(src, self.args.maps) for src in ordered]
        query_spec = ModuleDeclarationQueries(new_marker(), tuple(libs))
        query = Path(f"{query_spec.marker}Decls.v")
        (self.tree / query).write_text(query_spec.commands(), encoding="utf-8")
        result = self.run("c", "-q", *self.compile_flags, str(query), label="declaration queries")
        searched = query_spec.parse(result.stdout)
        all_searched = list(dict.fromkeys(name for lib in libs for name in searched[lib]))
        aliases: dict[str, str] = {}
        if all_searched:
            alias_spec = DeclarationAliasQueries(new_marker(), tuple(libs), tuple(all_searched))
            alias_query = Path(f"{alias_spec.marker}Locate.v")
            (self.tree / alias_query).write_text(alias_spec.commands(), encoding="utf-8")
            alias_result = self.run(
                "c", "-q", *self.compile_flags, str(alias_query), label="declaration alias queries",
            )
            aliases = alias_spec.parse(alias_result.stdout)
        collected: dict[Path, list[str]] = {}
        for src, lib in zip(ordered, libs, strict=True):
            text = (self.tree / src).read_text(encoding="utf-8")
            merged = filter_canonical_declarations(
                searched[lib], kernel_declaration_names(text, lib), lib, aliases,
            )
            if not merged:
                raise ProofError(f"--closed-all {src}: no declarations found")
            collected[src] = merged
        return collected

    def _run_assumption_queries(
        self,
        names: list[str],
        modules: tuple[str, ...],
        *,
        locate: Iterable[str] = (),
        import_modules: bool = True,
    ) -> tuple[list[str], list[str]]:
        """Run Print Assumptions against compiled `.vo` modules using only `--allow-axiom`."""
        queries = AssumptionQueries(
            new_marker(), names, self.args.allow_axiom, modules, import_modules=import_modules,
        )
        query = Path(f"{queries.marker}Queries.v")
        (self.tree / query).write_text(queries.commands(locate=locate), encoding="utf-8")
        result = self.run("c", "-q", *self.compile_flags, str(query),
                          allow_failure=True, label="assumption queries")
        _, failures = queries.parse(result.stdout, failed=bool(result.returncode))
        return queries.used_axioms, failures

    def verify_closed(self, targets: list[Path], graph: dict[Path, list[Path]]) -> None:
        names = self.args.closed.copy()
        imports = list(targets) if names else []
        for src in self.args.closed_files:
            if src not in graph:
                raise ProofError(f"--closed {src}: expected a .v file in the verified graph")
            text = (self.tree / src).read_text(encoding="utf-8")
            lib = library_name(src, self.args.maps)
            found = theorem_names(text, lib)
            if not found:
                message = f"--closed {src}: no top-level Theorem or Corollary declarations"
                if others := lemma_names(text, lib):
                    shown = ", ".join(others[:5])
                    if len(others) > 5:
                        shown += f", … {len(others) - 5} more"
                    message += (
                        f"\nhint: found top-level Lemma/Proposition/Fact/Remark: {shown} "
                        "(promote to Theorem/Corollary or pass explicit names to --closed)"
                    )
                raise ProofError(message)
            names.extend(found)
            imports.append(src)
        closed_all_sources: list[Path] = []
        for src in self.args.closed_all_files:
            if src not in graph:
                raise ProofError(f"--closed-all {src}: expected a .v file in the verified graph")
            closed_all_sources.append(src)
        for directory in self.args.closed_all_dirs:
            matched = [src for src in graph if src.is_relative_to(directory)]
            if not matched:
                raise ProofError(f"--closed-all {directory}: no .v files in the verified graph")
            closed_all_sources.extend(matched)
        if self.args.closed_all_enabled and not self.args.closed_all_files and not self.args.closed_all_dirs:
            closed_all_sources = list(targets)
        closed_all_sources = list(dict.fromkeys(closed_all_sources))
        if closed_all_sources:
            per_file = self.all_declarations(closed_all_sources)
            for src in closed_all_sources:
                names.extend(per_file[src])
            imports.extend(closed_all_sources)
        names = list(dict.fromkeys(names))
        modules = tuple(library_name(src, self.args.maps) for src in dict.fromkeys(imports))
        used_axioms, failures = self._run_assumption_queries(
            names, modules, locate=self.args.closed, import_modules=bool(self.args.closed),
        )
        if failures:
            raise ProofError("assumption check failed\n" + "\n".join(failures))
        print(_closure_summary(len(names), used_axioms, all_declarations=bool(closed_all_sources)))

    def verify(self, targets: list[Path], *, full: bool) -> None:
        start = time.monotonic()
        graph = self.dependencies(targets)
        timings = self.build_graph(graph, audit_assumptions=True)
        closure = (
            self.args.closed
            or self.args.closed_files
            or self.args.closed_all_enabled
            or self.args.closed_all_files
            or self.args.closed_all_dirs
        )
        if full or closure:
            self.check_kernel(graph)
        if closure:
            self.verify_closed(targets, graph)
        if self.args.export_vo:
            out_dir = self.args.export_vo.resolve()
            for p in graph:
                vo_rel = p.with_suffix(".vo")
                dest = out_dir / vo_rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(self.tree / vo_rel, dest)
        if self.args.slow:
            for elapsed, src in sorted(timings, key=lambda x: -x[0])[:self.args.slow]:
                print(f"{elapsed:7.2f}s  {src}")
        print(f"verified {len(graph)} modules: {self.built} built, {self.reused} cached "
              f"({time.monotonic() - start:.2f}s)")

    def _run_repl(self, target: Path, script: list[str], marker: str,
                  timeout: float | None | _Unset = _UNSET) -> subprocess.CompletedProcess:
        query = self.tree / f"{marker}.v"
        query.write_text("\n".join(script) + "\n")
        # Bare filenames can resolve to a library source (e.g. Syntax.v).
        return self.run("repl", "-q", "-batch", *self.compile_flags, "-topfile", str(target),
                        "-l", f"./{target}", "-l", f"./{query.name}",
                        allow_failure=True, label=f"prefix {target}", timeout=timeout)

    def query(self, target: Path, lines: list[str], marker: str,
              steps: list[Trial] | None = None,
              timeout: float | None | _Unset = _UNSET) -> tuple[str, list[Step]]:
        """Load the prefix once, separating its output from the query responses."""
        limit = self.args.timeout if isinstance(timeout, _Unset) else timeout
        script = [f"About {marker}.", *lines, *trial_commands(steps or [], marker)]
        timed_out = False
        try:
            result = self._run_repl(target, script, marker, timeout=timeout)
            raw, failed = result.stdout, bool(result.returncode)
        except RocqTimeout as error:
            if marker_text(marker) not in error.output:
                raise RocqTimeout(
                    f"timeout after {limit}s while loading prefix {target}",
                    error.output.encode(),
                ) from error
            if not steps or marker_text(marker + "Step") not in error.output:
                raise
            raw, failed, timed_out = f"{error.output}\ntimeout after {limit}s", True, True
        _, sep, after = raw.partition(marker_text(marker))
        if not sep:
            raise ProofError(compact_diagnostic_universes(raw.strip()) or "prefix failed")
        if steps:
            return read_trials(after, steps, marker, failed, timed_out)
        if failed:
            raise ProofError(after.strip() or "query failed")
        return after.strip(), []

    def query_each(self, target: Path, commands: list[str],
                   timeout: float | None | _Unset = _UNSET) -> list[str]:
        """Keep individual responses separate, including empty and multiline ones."""
        marker = new_marker()
        lines = f"\nAbout {marker}Next.\n".join(commands)
        text, _ = self.query(target, [lines], marker, timeout=timeout)
        responses = text.split(marker_text(marker + "Next"))
        if len(responses) != len(commands):
            raise ProofError("missing response separator in Rocq query")
        return [response.strip() for response in responses]

    def check(self, target: Path, data: bytes, staged: list[Path], output: Report) -> None:
        closed_all = bool(getattr(self.args, "closed_all", False))
        names = [] if closed_all else self.args.closed
        queries = AssumptionQueries(new_marker(), names, self.args.allow_axiom)
        if names:
            # Only the throwaway copy receives these commands. Keep their output
            # separate from the file's own (possibly unrelated) declarations.
            with (self.tree / target).open("ab") as handle:
                handle.write(f"\n{queries.commands()}".encode())
        phase = "compile_with_assumptions" if names else "compile"
        compile_start = time.monotonic()
        with output.phase(phase):
            result = self.compile_check(target)
        compile_elapsed = time.monotonic() - compile_start
        if result.timeout:
            output.timeout_phase = phase
        output.target_reused = self.target_reused
        if self.args.slow:
            timed = [span for span in result.spans if span.end <= len(data)]
            for span in sorted(timed, key=lambda s: -s.seconds)[:self.args.slow]:
                command = " ".join(data[span.start:span.end].decode().split())
                output.slow.append(dict(phase=phase, start=location(data, span.start),
                                        command=command[:110], seconds=span.seconds))
        if result.returncode:
            source = data
            if names:
                # Hide generated queries. EOF diagnostics (pending proofs, unclosed
                # scopes) need the position in the original source.
                before, sep, checks = result.log.partition(marker_text(queries.marker))
                if sep:
                    last = checks.rsplit(marker_text(queries.marker + "Next"), 1)[-1]
                    result = Compilation(result.returncode, before + last, result.spans, result.timeout)
                if not is_eof_diagnostic(result.log):
                    source = (self.tree / target).read_bytes()
            pending = "pending proofs in file" in result.log
            offset = _failure_offset(source, result, output, user_data=data)
            if offset > len(data):
                output.command = None
                raise ProofError("assumption query failed")
            output.at = location(data, offset)
            output.pending_proof = pending
            prefix_time = sum(s.seconds for s in result.spans if s.end <= offset)
            if self.args.timeout is None:
                explain_timeout = None
            elif result.timeout:
                explain_timeout = min(self.args.timeout * 0.25, 5.0)
            else:
                explain_timeout = min(max(0.0, self.args.timeout - compile_elapsed), 15.0)
            explain(self, target, staged, data, offset, result, output,
                    explain_timeout=explain_timeout, prefix_time=prefix_time)
            if pending and not output.proof:
                output.proof = pending_proof_name(data)
            raise ProofError(f"{target}:{output.at}: check failed")
        log = result.log
        if names:
            log, failures = queries.parse(log)
            if failures:
                output.diagnostics.append(dict(severity="error", message="\n".join(failures)))
                raise ProofError("assumption check failed")
        if "Warning:" in log or "Axioms:" in log:
            output.diagnostics.append(dict(severity="warning" if "Warning:" in log else "info", message=log))
        kernel_axioms = getattr(self.args, "allow_kernel_axiom", ())
        if self.args.closed or closed_all or self.args.allow_axiom or kernel_axioms:
            with output.phase("kernel"):
                self.check_kernel([target], output)
        if names:
            output.closed = names
            output.closed_axioms = list(queries.used_axioms)
        if closed_all:
            with output.phase("assumptions"):
                all_names = list(dict.fromkeys([
                    *self.args.closed,
                    *self.all_declarations([target])[target],
                ]))
                lib = library_name(target, self.args.maps)
                used_axioms, failures = self._run_assumption_queries(
                    all_names, (lib,), locate=self.args.closed, import_modules=bool(self.args.closed),
                )
            if failures:
                output.diagnostics.append(dict(severity="error", message="\n".join(failures)))
                raise ProofError("assumption check failed")
            if self.args.closed:
                output.closed = self.args.closed
            output.closed_summary = _closure_summary(len(all_names), used_axioms, all_declarations=True)
        if not (self.args.closed or closed_all):
            output.admitted = count_admitted(data)

    def _probe_commands(self, target: Path, output: Report, *, context: Path | None = None) -> None:
        commands = self.args.commands
        _reject_print_assumptions_commands(commands)
        keep_universes = any(
            PRINT_UNIVERSES_RE.search(strip_comments_and_strings(cmd)) for cmd in commands
        )
        load_target = context or target
        remaining_tactics = self.args.tactics
        succeeded: list[str] = []
        outputs: list[str] = []
        errors: list[str] = []
        pos = 0

        try:
            while pos < len(commands) or remaining_tactics:
                marker = new_marker()
                pending = commands[pos:]
                # Replay prior succeeded commands before the start marker so their
                # state stays active while suppressing duplicate output.
                script = [*succeeded, f"About {marker}."]
                if pending:
                    script.append(f"\nAbout {marker}Next.\n".join(pending))
                if remaining_tactics:
                    script.extend(trial_commands(remaining_tactics, marker))

                timed_out = False
                try:
                    result = self._run_repl(load_target, script, marker)
                    raw, failed = result.stdout, bool(result.returncode)
                except RocqTimeout as error:
                    if marker_text(marker) not in error.output:
                        raise RocqTimeout(
                            f"timeout after {self.args.timeout}s while loading prefix {target}",
                            error.output.encode(),
                        ) from error
                    raw, failed, timed_out = error.output, True, True

                _, sep, after = raw.partition(marker_text(marker))
                if not sep:
                    raw_err = raw.strip()
                    raise ProofError(
                        (raw_err if keep_universes else compact_diagnostic_universes(raw_err)) or "prefix failed"
                    )

                evars_marker = marker_text(marker + "Evars")
                if remaining_tactics and evars_marker in after:
                    cmd_text, _, trial_tail = after.partition(evars_marker)
                    if pending:
                        parts = cmd_text.split(marker_text(marker + "Next"))
                        if len(parts) != len(pending):
                            raise ProofError("missing response separator in Rocq query")
                        succeeded.extend(pending)
                        outputs.extend(part.strip() for part in parts)
                        pos = len(commands)
                    if marker_text(marker + "Step") not in trial_tail:
                        if timed_out:
                            raise RocqTimeout(f"timeout after {self.args.timeout}s", raw.encode())
                        errors.append(clean_command_error(trial_tail, marker, compact_universes=not keep_universes))
                        break
                    trial_input = evars_marker + trial_tail
                    if timed_out:
                        trial_input = f"{trial_input}\ntimeout after {self.args.timeout}s"
                    _, trials = read_trials(
                        trial_input, remaining_tactics, marker, failed, timed_out,
                        compact_universes=not keep_universes,
                    )
                    output.steps.extend(trials)
                    remaining_tactics = remaining_tactics[len(trials):]
                    continue

                if not pending:
                    raise ProofError("missing initial proof state")

                parts = after.split(marker_text(marker + "Next"))
                if not failed:
                    if len(parts) != len(pending):
                        raise ProofError("missing response separator in Rocq query")
                    succeeded.extend(pending)
                    outputs.extend(part.strip() for part in parts)
                    pos = len(commands)
                    continue

                if len(parts) > len(pending):
                    raise ProofError("unexpected response separator in Rocq query")
                passed = len(parts) - 1
                succeeded.extend(pending[:passed])
                outputs.extend(part.strip() for part in parts[:passed])
                failed_index = pos + passed
                failed_cmd = pending[passed]
                detail = (f"timeout after {self.args.timeout}s" if timed_out
                          else clean_command_error(parts[passed], marker, compact_universes=not keep_universes))
                errors.append(f"-e {failed_index + 1} ({_short_command(failed_cmd)}): {detail}")
                pos = failed_index + 1
                if timed_out:
                    if pos < len(commands):
                        if pos + 1 == len(commands):
                            errors.append(f"-e {pos + 1} ({_short_command(commands[pos])}): skipped after timeout")
                        else:
                            errors.append(f"-e {pos + 1}..{len(commands)}: skipped after timeout")
                    if remaining_tactics:
                        errors.append("--try: skipped after timeout")
                    break
        finally:
            output.outputs = [
                text if keep_universes else compact_signature(text)
                for text in outputs if text
            ]

        if errors:
            raise ProofError("\n".join(errors))

    def probe(self, target: Path, data: bytes, output: Report, *, context: Path | None = None) -> None:
        offset = len(data)
        if self.args.at is None:
            result = self.compile(target)
            if result.returncode:
                offset = _failure_offset(data, result, output)
                (self.tree / target).write_bytes(data[:offset])
        output.at = location(data, offset)
        if self.args.goals:
            answers = self.query_each(target, ["Show.", *(f"Show {n}." for n in self.args.goals)])
            parsed_all = parse_show_goals(answers[0])
            total = len(parsed_all[1]) if parsed_all else 0
            items = []
            for index, response in zip(self.args.goals, answers[1:], strict=True):
                parsed = parse_show_goals(response)
                if parsed is None:
                    raise ProofError(f"goal {index} out of range (only {total} focused goal(s))")
                items.append((index, parsed[0], parsed[1][0]))
            output.goals = render_selected_goals(total, items)
            return
        if self.args.commands:
            self._probe_commands(target, output, context=context)
            return
        marker = new_marker()
        # A syntax error or timeout aborts rocq repl. Resume only untried
        # candidates, re-running the same prefix.
        remaining = self.args.tactics
        while True:
            try:
                response, trials = self.query(target, ["Show."], marker, remaining)
            except ProofError as error:
                if not remaining and "This command requires an open proof" in str(error):
                    output.goals = "no open proof"
                    return
                raise
            if not output.steps:
                output.goals = response
            output.steps.extend(trials)
            remaining = remaining[len(trials):]
            if not remaining:
                break


class _LoadPathAction(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        assert option_string is not None and isinstance(values, list) and len(values) == 2
        items = list(getattr(namespace, self.dest, None) or [])
        items.append((option_string, values[0], values[1]))
        setattr(namespace, self.dest, items)


def add_coq_options(cmd: argparse.ArgumentParser) -> None:
    cmd.add_argument("-Q", dest="cli_maps", action=_LoadPathAction, nargs=2, default=[],
                     metavar=("DIR", "LOGICAL"),
                     help="map physical DIR to logical path LOGICAL (repeatable)")
    cmd.add_argument("-R", dest="cli_maps", action=_LoadPathAction, nargs=2, default=[],
                     metavar=("DIR", "LOGICAL"),
                     help="recursively map physical DIR to logical path LOGICAL (repeatable)")
    cmd.add_argument("--arg", dest="cli_args", action="append", default=[], metavar="FLAG",
                     help="pass an extra compiler flag to Rocq (repeatable)")


def _normalize_arg_flags(argv: list[str]) -> list[str]:
    """Rewrite `--arg FLAG` to `--arg=FLAG` so dash-prefixed flags are accepted."""
    out: list[str] = []
    i = 0
    while i < len(argv):
        tok = argv[i]
        if tok == "--":
            out.extend(argv[i:])
            break
        if tok == "--arg" and i + 1 < len(argv):
            out.append(f"--arg={argv[i + 1]}")
            i += 2
        else:
            out.append(tok)
            i += 1
    return out


class _EnvFlagParser(argparse.ArgumentParser):
    def error(self, message: str):
        raise ProofError(f"invalid ROCQ_PROOF_FLAGS: {message}")


class _ClosedAllAction(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        namespace.closed_all_enabled = True
        items = list(getattr(namespace, self.dest, ()))
        items.extend(values or ())
        setattr(namespace, self.dest, items)


def parse_env_flags(raw: str | None = None) -> tuple[list[tuple[str, str, str]], list[str]]:
    """Parse ROCQ_PROOF_FLAGS, accepting only -Q, -R, and --arg."""
    if raw is None:
        raw = os.getenv("ROCQ_PROOF_FLAGS", "")
    if not raw:
        return [], []
    try:
        tokens = shlex.split(raw)
    except ValueError as error:
        raise ProofError(f"invalid ROCQ_PROOF_FLAGS: {error}") from error
    if not tokens:
        return [], []
    normalized = _normalize_arg_flags(tokens)
    if "--" in normalized:
        raise ProofError("invalid ROCQ_PROOF_FLAGS: unrecognized arguments: --")
    env_parser = _EnvFlagParser(prog="ROCQ_PROOF_FLAGS", add_help=False, allow_abbrev=False)
    add_coq_options(env_parser)
    parsed = env_parser.parse_args(normalized)
    return parsed.cli_maps, parsed.cli_args


def arguments(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(prog="rocq-proof", description=__doc__, allow_abbrev=False)
    sub = parser.add_subparsers(dest="mode", required=True)
    outline = sub.add_parser("outline", help="list public source signatures", allow_abbrev=False)
    outline.add_argument("files", type=Path, nargs="*", metavar="DIR|FILE.v")
    outline.add_argument("--kind", dest="kinds", action="append", default=[], metavar="KIND",
                         help="filter declarations by kind, e.g. Theorem or Definition (repeatable)")

    about = sub.add_parser("about", help="inspect types, arguments and notation scopes", allow_abbrev=False)
    about.add_argument("targets", nargs="+", metavar="TARGET")
    about.add_argument("--in", dest="context", metavar="FILE.v[:LINE|:end]")
    about.add_argument("--universes", action="store_true", help="print universe levels and constraints")
    about.add_argument("--brief", action="store_true",
                       help="print concise signature, Arguments, and location")
    search = sub.add_parser("search", help="find declarations by name or type", allow_abbrev=False)
    search.add_argument("query", nargs="*", metavar="QUERY")
    search.add_argument("-q", "--query", dest="queries", action="append", nargs="+", metavar="QUERY",
                        help="query group to execute in a batched search (repeatable)")
    search.add_argument("--in", dest="context", metavar="FILE.v[:LINE|:end]|MODULE")
    search.add_argument("--limit", type=int, default=15, metavar="N")

    check = sub.add_parser("check", help="check a file and explain its first error", allow_abbrev=False)
    check.add_argument("file", type=Path, metavar="FILE.v")
    check.add_argument("--closed-all", action="store_true",
                       help="check kernel safety and assumptions of all declarations in the file")
    check.add_argument("--slow", action="store_const", const=5, help="profile phases and the five slowest sentences")
    probe = sub.add_parser("probe", help="inspect a goal or try tactics at a prefix", allow_abbrev=False)
    probe.add_argument("position", metavar="FILE.v[:LINE[:BYTE]|:end]")
    probe.add_argument("--goal", dest="goals", action="append", type=int, default=[], metavar="N",
                       help="inspect full hypotheses of focused subgoal N (repeatable)")
    probe.add_argument("--try", dest="tactics", action="append", default=[], metavar="TACTIC")
    probe.add_argument("-e", dest="commands", action="append", default=[], metavar="VERNAC")

    verify = sub.add_parser("verify", help="audit and verify a project or build selected modules", allow_abbrev=False)
    verify.set_defaults(closed_all_enabled=False)
    verify.add_argument("files", type=Path, nargs="*", metavar="DIR|FILE.v")
    verify.add_argument("--closed-all", action=_ClosedAllAction, nargs="*", default=[], type=Path,
                        metavar="FILE.v|DIR",
                        help="check kernel safety and assumptions of all declarations "
                             "(omit paths to audit verified targets or the full project; "
                             "passing paths without positional targets runs full-project verification)")
    verify.add_argument("--dependents", action="extend", nargs="+", default=[], type=Path, metavar="FILE.v",
                        help="build these files and their transitive consumers")
    verify.add_argument("--entry", action="extend", nargs="+", default=[], type=Path, metavar="FILE.v",
                        help="require every source to be reachable from these entry points")
    verify.add_argument("--no-section-vars", nargs="*", metavar="PREFIX")
    verify.add_argument("--static", action="store_true", help="only audit project sources, without running Rocq")
    verify.add_argument("--json", action="store_true", help="emit the static audit as JSON")
    verify.add_argument("--export-vo", type=Path, metavar="DIR")
    verify.add_argument("--slow", type=int, nargs="?", const=5, metavar="N", help="report slowest modules (default 5)")
    verify.add_argument("-j", dest="jobs", type=int, metavar="N")
    for cmd in (check, verify):
        cmd.add_argument("--closed", action="extend", nargs="+", default=[],
                         metavar="NAME" if cmd is check else "FILE.v|NAME",
                         help="check kernel safety and assumptions")
        cmd.add_argument("--allow-axiom", action="extend", nargs="+", default=[], metavar="NAME",
                         help="allow these fully qualified axioms")
        cmd.add_argument("--allow-kernel-axiom", action="extend", nargs="+", default=[], metavar="NAME",
                         help="allow these fully qualified axioms in rocq check only")
        cmd.add_argument("--rebuild", action="store_true", help="ignore cached objects")
    stop = sub.add_parser("stop", help="stop the project's rocq-lsp daemon", allow_abbrev=False)
    stop.add_argument("--all", action="store_true", help="stop all running rocq-lsp sessions")
    clean = sub.add_parser("clean", help="inspect or remove cached compiled objects", allow_abbrev=False)
    clean.add_argument("--max-age-days", type=float, metavar="DAYS",
                       help="remove cache entries older than DAYS (default: remove all)")
    clean.add_argument("--status", action="store_true",
                       help="report cache path, size, .vo count, and active/stale sessions without deleting")
    clean.add_argument("--stale-sessions", action="store_true",
                       help="remove only non-running orphan .session-* directories without touching .vo cache")
    for cmd in (outline, about, search, check, probe, verify, stop):
        add_coq_options(cmd)
    for cmd in (about, search, check, probe, verify):
        cmd.add_argument("--timeout", type=float, metavar="SEC", help="per invocation, 0 for unlimited")
        cmd.add_argument(
            "--work-dir",
            type=Path,
            metavar="DIR",
            help="parent directory for isolated staging trees (default: ROCQ_PROOF_WORK_DIR or SCRATCH_DIR)",
        )
    for cmd in (outline, about, search, check, probe, verify, stop):
        cmd.add_argument("--root", type=Path, metavar="DIR", help="project root (default: nearest _CoqProject)")
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    args = parser.parse_args(_normalize_arg_flags(raw_argv))
    if args.mode not in ("stop", "clean"):
        env_maps, env_args = parse_env_flags()
        args.cli_maps = [*env_maps, *args.cli_maps]
        args.cli_args = [*env_args, *args.cli_args]
    if args.mode == "outline":
        if not args.files:
            if args.root is not None:
                args.files = [Path(".")]
            else:
                parser.error("the following arguments are required: DIR|FILE.v")
        return args
    if args.mode == "clean":
        if args.status and (args.stale_sessions or args.max_age_days is not None):
            parser.error("--status cannot be combined with --stale-sessions or --max-age-days")
        if args.max_age_days is not None and (not math.isfinite(args.max_age_days) or args.max_age_days < 0):
            parser.error("--max-age-days must be finite and nonnegative")
        return args
    if args.mode == "probe" and args.goals:
        if any(n < 1 for n in args.goals):
            parser.error("--goal must be positive")
        if args.commands or args.tactics:
            parser.error("--goal cannot be combined with -e or --try")
        args.goals = list(dict.fromkeys(args.goals))
    if args.mode == "search":
        if args.limit < 1:
            parser.error("--limit must be positive")
        if args.query and args.queries:
            parser.error("cannot combine positional QUERY with -q/--query")
        if not args.query and not args.queries:
            parser.error("expected QUERY or at least one -q/--query")
    if args.mode == "verify":
        if args.json and not args.static:
            parser.error("--json requires --static")
        if args.slow is not None and args.slow < 1:
            parser.error("--slow must be positive")
        args.closed_files = [Path(x) for x in args.closed if x.endswith(".v")]
        args.closed = [x for x in args.closed if not x.endswith(".v")]
    if args.mode in ("check", "verify"):
        qualified_names(args.closed)
        qualified_names(args.allow_axiom, "axiom")
        qualified_names(args.allow_kernel_axiom, "axiom")
    if args.mode == "stop":
        args.root = None if args.all else project_root(args.root, None, args.cli_maps)
        return args
    if getattr(args, "timeout", None) is None:
        try:
            args.timeout = float(os.getenv("ROCQ_PROOF_TIMEOUT", str(DEFAULT_TIMEOUT)))
        except ValueError:
            parser.error("invalid ROCQ_PROOF_TIMEOUT")
    if not math.isfinite(args.timeout) or args.timeout < 0:
        parser.error("timeout must be finite and nonnegative")
    args.timeout = args.timeout or None
    if getattr(args, "jobs", None) is None:
        try:
            args.jobs = int(os.getenv("ROCQ_PROOF_JOBS", str(default_jobs())))
        except ValueError:
            parser.error("invalid ROCQ_PROOF_JOBS")
    if args.jobs < 1:
        parser.error("jobs must be positive")
    normalize_paths(args)
    return args


def project_root(
    override: Path | None,
    anchor: Path | None = None,
    cli_maps: Iterable[tuple[str, str, str]] = (),
) -> Path:
    root = override.resolve() if override else discover_root((anchor or Path.cwd()).resolve(), cli_maps)
    if not root.is_dir():
        raise ProofError(f"missing project directory: {root}")
    return root


def resolve_under_root(path: Path, root: Path, base: Path) -> Path:
    """Resolve a path relative to `base`, falling back to CWD when already inside `root`."""
    if path.is_absolute():
        return path
    candidate = base / path
    if candidate.exists():
        return candidate
    cwd_candidate = (Path.cwd() / path).resolve()
    if cwd_candidate.exists() and cwd_candidate.is_relative_to(root):
        return cwd_candidate
    return candidate


def source_path(file: Path, root: Path) -> Path:
    path = file.resolve()
    if not path.is_file() or path.suffix != ".v" or not path.is_relative_to(root):
        raise ProofError(f"expected an existing .v file under {root}: {file}")
    return project_path(path.relative_to(root))


def closed_all_path(target: Path, root: Path) -> tuple[bool, Path]:
    path = target.resolve()
    if not path.is_relative_to(root):
        raise ProofError(f"expected an existing .v file or directory under {root}: {target}")
    if path.is_dir():
        rel = path.relative_to(root)
        return True, Path(".") if rel == Path(".") else project_path(rel)
    if path.is_file() and path.suffix == ".v":
        return False, project_path(path.relative_to(root))
    raise ProofError(f"expected an existing .v file or directory under {root}: {target}")


def normalize_paths(args: argparse.Namespace) -> None:
    override = getattr(args, "root", None)
    cli_maps = getattr(args, "cli_maps", ())
    cli_args = getattr(args, "cli_args", ())
    args.at = None
    if args.mode == "verify":
        directory = None
        if len(args.files) == 1 and args.files[0].is_dir():
            directory = args.files.pop()
        paths = args.files + args.dependents + args.entry + args.closed_files + args.closed_all
        anchor = directory or (
            (paths[0].resolve() if paths[0].is_dir() else paths[0].resolve().parent)
            if paths else None
        )
        args.root = project_root(override, anchor, cli_maps)
        base = args.root if override else directory or Path.cwd()
        for group in (args.files, args.dependents, args.entry, args.closed_files):
            group[:] = [source_path(resolve_under_root(f, args.root, base), args.root) for f in group]
        args.closed_all_files = []
        args.closed_all_dirs = []
        for item in args.closed_all:
            is_dir, rel = closed_all_path(resolve_under_root(item, args.root, base), args.root)
            (args.closed_all_dirs if is_dir else args.closed_all_files).append(rel)
        if (args.files or args.dependents) and (args.static or args.entry or args.no_section_vars is not None):
            raise ProofError("--static, --entry and --no-section-vars require full-project verification")
    else:
        if args.mode == "probe":
            _reject_print_assumptions_commands(args.commands)
            filename, colon, at = args.position.partition(":")
            if colon and not at:
                raise ProofError("expected FILE.v:LINE[:BYTE] or FILE.v:end")
            args.file, args.at = Path(filename), at or None
            args.tactics = [parse_trial(t) for t in args.tactics]
        elif args.mode == "about":
            args.file = None
            if args.context:
                filename, colon, at = args.context.partition(":")
                if colon and (not filename.endswith(".v") or not LINE_OR_END_RE.fullmatch(at)):
                    raise ProofError("expected FILE.v[:LINE|:end]")
                args.file, args.at = Path(filename), at or "end"
        elif args.mode == "search":
            args.file = args.module = None
            if args.context:
                filename, colon, at = args.context.partition(":")
                if colon:
                    if not filename.endswith(".v") or not LINE_OR_END_RE.fullmatch(at):
                        raise ProofError("expected FILE.v[:LINE|:end] or MODULE")
                    args.file, args.at = Path(filename), at
                elif args.context.endswith(".v"):
                    args.file = Path(args.context)
                else:
                    qualified_names([args.context], "module")
                    args.module = args.context
        args.root = project_root(override, args.file.resolve().parent if args.file else None, cli_maps)
        if args.file:
            target = resolve_under_root(args.file, args.root, args.root) if override else args.file
            args.file = source_path(target, args.root)
    config = load_coqproject(args.root, cli_maps, cli_args)
    args.maps = config.maps
    args.external_maps = config.external_maps
    args.coq_args = config.coq_args


def use_lsp(args: argparse.Namespace) -> bool:
    if args.mode == "check":
        batch = (
            args.closed
            or args.closed_all
            or args.allow_axiom
            or args.allow_kernel_axiom
            or args.slow
            or args.rebuild
        )
    elif args.mode == "probe":
        batch = args.commands or args.tactics
    else:
        return False
    return (not batch and sys.platform.startswith("linux") and os.getenv("ROCQ_PROOF_NO_LSP") != "1"
            and shutil.which("rocq-lsp") is not None)


def run_file(job: Project, staged: list[Path]) -> None:
    args = job.args
    target = args.file
    path = job.tree / target
    output = Report(args.mode, str(target))
    if args.mode == "check" and args.slow:
        output.profile = {}
    try:
        fast_context: Path | None = None
        if (
            args.mode == "probe"
            and args.at == "end"
            and args.commands
            and not args.tactics
            and not args.goals
        ):
            data = path.read_bytes()
            probe_offset(data, args.at)
            with output.phase("dependencies"):
                fast_context = job.eof_compiled_context(target, data, extra_commands=args.commands)
                if fast_context is None:
                    data = job.prefix(target, args.at)
                    job.prepare(target)
        else:
            data = (job.prefix(target, args.at, advance_bullet=bool(args.tactics))
                    if args.mode == "probe" else path.read_bytes())
            with output.phase("dependencies"):
                job.prepare(target)
        if args.mode == "check":
            job.check(target, data, staged, output)
        else:
            if fast_context is None:
                path.write_bytes(data)
            job.probe(target, data, output, context=fast_context)
    except BrokenPipeError:
        raise
    except (OSError, ProofError, UnicodeError) as error:
        output.error = str(error)
    try:
        output.emit()
    except BrokenPipeError:
        if output.error is not None:
            raise SystemExit(1) from None
        raise
    if output.error is not None:
        raise SystemExit(1)


def main() -> None:
    args = arguments()
    if args.mode == "outline":
        from rocq_source import candidates

        kinds = {kind.lower() for kind in args.kinds}
        fixed_root = project_root(args.root, None, args.cli_maps) if args.root is not None else None
        fixed_cfg = load_coqproject(fixed_root, args.cli_maps, args.cli_args) if fixed_root is not None else None
        for file in args.files:
            if fixed_root is not None:
                assert fixed_cfg is not None
                root = fixed_root
                cfg = fixed_cfg
                is_dir, rel = closed_all_path(resolve_under_root(file, root, root), root)
                if is_dir:
                    sources = [src for src in local_sources(root, cfg.maps) if src.is_relative_to(rel)]
                    if not sources:
                        raise ProofError(f"no .v sources found in {file}")
                else:
                    sources = [rel]
            elif file.is_dir():
                directory = file.resolve()
                root = discover_root(directory, args.cli_maps)
                cfg = load_coqproject(root, args.cli_maps, args.cli_args)
                rel_dir = directory.relative_to(root)
                sources = [src for src in local_sources(root, cfg.maps) if src.is_relative_to(rel_dir)]
                if not sources:
                    raise ProofError(f"no .v sources found in {file}")
            else:
                root = discover_root(file.resolve().parent, args.cli_maps)
                sources = [source_path(file, root)]
                cfg = load_coqproject(root, args.cli_maps, args.cli_args)
            for item in candidates(root, sources, cfg.maps, public=True):
                if kinds and item["kind"].lower() not in kinds:
                    continue
                print(f"{item['file']}:{item['line']}  {item['name']}  {item['statement']}")
        return
    if args.mode == "clean":
        if args.status:
            print(format_cache_status(cache_status(cache_path())))
            return
        max_age = 0.0 if args.max_age_days is None else args.max_age_days * 86400
        if args.stale_sessions:
            sessions, _, nbytes = prune_stale_sessions(cache_path(), max_age_seconds=max_age)
            if sessions:
                noun = "session" if sessions == 1 else "sessions"
                print(f"removed {sessions} stale {noun} ({nbytes / (1024 * 1024):.1f} MB)")
            else:
                print("no stale sessions" if args.max_age_days is None else "no matching stale sessions")
            return
        files, nbytes = prune_cache(
            cache_dir(), max_age_seconds=max_age, max_bytes=None, target_bytes=None, force=True,
        )
        if files:
            noun = "file" if files == 1 else "files"
            print(f"removed {files} cache {noun} ({nbytes / (1024 * 1024):.1f} MB)")
        else:
            print("cache already empty" if args.max_age_days is None else "no matching cache files")
        return
    if args.mode == "stop":
        import rocq_session

        rocq_session.run(args)
        return
    stage_parent = work_dir(getattr(args, "work_dir", None))
    if use_lsp(args):
        import rocq_session

        if rocq_session.run(args) is not False:
            return
    with tempfile.TemporaryDirectory(dir=stage_parent) as workspace:
        tree = Path(workspace)
        staged = stage(args.root, tree, args.maps)
        if args.mode == "verify":
            from rocq_audit import audit

            scoped = args.files or args.dependents
            if not scoped:
                audit(tree, staged, args)
                if args.static:
                    return
            job = Project(tree, cache_dir(), args)
            targets = selected_sources(args.files, staged, "verify")
            if args.dependents:
                targets = sorted(set(targets).union(job.dependents(staged)))
            job.verify(targets or staged, full=not scoped)
            return
        if args.file and args.file not in staged:
            raise ProofError(f"{args.file} is outside the load paths in _CoqProject")
        job = Project(tree, cache_dir(), args)
        if args.mode in ("about", "search"):
            from rocq_stdlib import about, search

            return (about if args.mode == "about" else search)(job, staged)
        run_file(job, staged)


def _silence_broken_streams() -> None:
    """Redirect stdout and stderr fds to devnull so Python shutdown flush exits cleanly."""
    devnull = os.open(os.devnull, os.O_WRONLY)
    try:
        for stream in (sys.stdout, sys.stderr):
            if stream is None:
                continue
            try:
                os.dup2(devnull, stream.fileno())
            except (OSError, ValueError):
                pass
    finally:
        os.close(devnull)


def _run_cli() -> int:
    code = 0
    try:
        main()
    except SystemExit as exc:
        if exc.code is None:
            code = 0
        elif isinstance(exc.code, int):
            code = int(exc.code)
        else:
            code = 1
            try:
                print(exc.code, file=sys.stderr)
            except BrokenPipeError:
                _silence_broken_streams()
    except BrokenPipeError:
        _silence_broken_streams()
        return 0
    except (OSError, ProofError, UnicodeError) as exc:
        code = 1
        try:
            print(f"rocq-proof: {exc}", file=sys.stderr)
        except BrokenPipeError:
            _silence_broken_streams()
    for stream in (sys.stdout, sys.stderr):
        if stream is None:
            continue
        try:
            stream.flush()
        except BrokenPipeError:
            _silence_broken_streams()
    return code


if __name__ == "__main__":
    sys.exit(_run_cli())
