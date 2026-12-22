"""Launch Symbols' Rocq server with the project's exported proof objects."""

import os
import subprocess
from pathlib import Path

from rocq_proof import load_coqproject


def main() -> None:
    root = Path.cwd()
    cache_home = os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    cache = Path(cache_home) / "rocq-lsp" / root.relative_to(root.anchor)
    cache.mkdir(parents=True, exist_ok=True)

    # Objects built by rocq-proof must use the same Corelib as the host compiler.
    coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
    args = ["rocq-lsp", "--coqlib", coqlib]
    # rocq-proof verify --export-vo "${XDG_CACHE_HOME:-$HOME/.cache}/rocq-lsp$PWD/vo"
    objects = (cache / "vo").resolve()
    if objects.is_dir() and not (root / "_RocqProject").exists():
        for flag, folder, logical in load_coqproject(root):
            path = (objects / folder).resolve()
            if path.is_relative_to(objects) and path.is_dir():
                args.extend([flag, f"{path},{logical}"])

    # LSP supplies the workspace URI. Keep tactic caches outside the checkout.
    os.chdir(cache)
    os.execvp(args[0], args)


if __name__ == "__main__":
    main()
