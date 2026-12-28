"""Launch Symbols' Rocq server with the project's exported proof objects."""

import os
import subprocess
import sys
from pathlib import Path

from rocq_diagnostics import ProofError
from rocq_proof import load_coqproject, parse_env_flags


def lsp_command(root: Path, cache: Path, coqlib: str) -> list[str]:
    args = ["rocq-lsp", "--coqlib", coqlib]
    # rocq-proof verify --export-vo "${XDG_CACHE_HOME:-$HOME/.cache}/rocq-lsp$PWD/vo"
    objects = (cache / "vo").resolve()
    if not (root / "_RocqProject").exists():
        env_maps, env_args = parse_env_flags()
        cfg = load_coqproject(root, env_maps, env_args, cli_base=root)
        if objects.is_dir():
            for flag, folder, logical in cfg.maps:
                path = (objects / folder).resolve()
                if path.is_relative_to(objects) and path.is_dir():
                    args.extend([flag, f"{path},{logical}"])
        for flag, folder, logical in cfg.external_maps:
            args.extend([flag, f"{folder},{logical}"])
    return args


def main() -> None:
    root = Path.cwd()
    cache_home = os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    cache = Path(cache_home) / "rocq-lsp" / root.relative_to(root.anchor)
    cache.mkdir(parents=True, exist_ok=True)

    # Objects built by rocq-proof must use the same Corelib as the host compiler.
    coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
    args = lsp_command(root, cache, coqlib)

    # LSP supplies the workspace URI. Keep tactic caches outside the checkout.
    os.chdir(cache)
    os.execvp(args[0], args)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ProofError, UnicodeError) as e:
        sys.exit(f"rocq-lsp: {e}")
