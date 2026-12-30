"""Launch Symbols' Rocq server with the project's exported proof objects."""

import os
import subprocess
import sys
from pathlib import Path

from rocq_diagnostics import ProofError
from rocq_proof import (
    load_coqproject,
    parse_env_flags,
    resolve_lsp_caches,
    resolve_lsp_objects,
)
from rocq_rpc import raise_oom_score_adj


def discover_lsp_root(anchor: Path) -> Path:
    """Walk upward from `anchor` and stop at the nearest `_RocqProject` or `_CoqProject`."""
    resolved = anchor.resolve()
    for directory in (resolved, *resolved.parents):
        if (directory / "_RocqProject").exists() or (directory / "_CoqProject").is_file():
            return directory
    return resolved


def lsp_command(
    root: Path,
    cache: Path,
    coqlib: str,
    *,
    shared_cache: Path | None = None,
    rocq_version: str | None = None,
) -> list[str]:
    args = ["rocq-lsp", "--coqlib", coqlib]
    # rocq-proof verify --export-vo "${XDG_CACHE_HOME:-$HOME/.cache}/rocq-lsp$PWD/vo"
    if (root / "_RocqProject").exists():
        return args
    env_maps, env_args = parse_env_flags()
    cfg = load_coqproject(root, env_maps, env_args, cli_base=root)
    exported = (cache / "vo").resolve()
    candidates = resolve_lsp_caches(root, shared_cache=shared_cache)
    shared_ext: list[tuple[str, str, str]] = []
    if exported.is_dir():
        vo_root: Path | None = exported
        for shared in candidates:
            _, ext = resolve_lsp_objects(
                root, cfg, shared, None, coqlib=coqlib, rocq_version=rocq_version
            )
            if ext:
                shared_ext = ext
                break
    else:
        shared_vo = (cache / "shared-vo").resolve()
        vo_root = None
        fallback_ext: list[tuple[str, str, str]] = []
        for shared in candidates:
            has_vo, ext = resolve_lsp_objects(
                root, cfg, shared, shared_vo, coqlib=coqlib, rocq_version=rocq_version
            )
            if has_vo:
                vo_root = shared_vo
                shared_ext = ext
                break
            if ext and not fallback_ext:
                fallback_ext = ext
        if vo_root is None:
            shared_ext = fallback_ext

    if vo_root is not None:
        if cfg.maps:
            for flag, folder, logical in cfg.maps:
                path = (vo_root / folder).resolve()
                if path.is_relative_to(vo_root) and path.is_dir():
                    args.extend([flag, f"{path},{logical}"])
        elif any(vo_root.glob("*.vo")):
            args.extend(["-Q", f"{vo_root},"])

    seen_ext: set[tuple[str, str, str]] = set()
    for flag, folder, logical in (*cfg.external_maps, *shared_ext):
        entry = (flag, folder, logical)
        if entry not in seen_ext:
            seen_ext.add(entry)
            args.extend([flag, f"{folder},{logical}"])
    return args


def main() -> None:
    root = discover_lsp_root(Path.cwd().resolve())
    cache_home = os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    cache = Path(cache_home) / "rocq-lsp" / root.relative_to(root.anchor)
    cache.mkdir(parents=True, exist_ok=True)

    # Objects built by rocq-proof must use the same Corelib as the host compiler.
    coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
    rocq_version = subprocess.check_output(["rocq", "--print-version"], text=True).strip()
    args = lsp_command(root, cache, coqlib, rocq_version=rocq_version)

    # LSP supplies the workspace URI. Keep tactic caches outside the checkout.
    os.chdir(cache)
    raise_oom_score_adj()
    os.execvp(args[0], args)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ProofError, UnicodeError) as e:
        sys.exit(f"rocq-lsp: {e}")
