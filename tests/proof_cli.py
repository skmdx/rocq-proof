"""Run the real CLI with an isolated project and a per-test cache."""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


TOOL = Path(__file__).resolve().parents[1] / "scripts" / "rocq_proof.py"


class ProofCLI(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR"))
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.tmpdir = self.root / "volatile"
        self.tmpdir.mkdir()
        self.file = self.root / "Example.v"
        self.env = dict(
            os.environ,
            TMPDIR=str(self.tmpdir),
            XDG_CACHE_HOME=str(self.root / "xdg-cache"),
            ROCQ_PROOF_NO_LSP="1",
        )
        self.env.pop("ROCQ_PROOF_CACHE_DIR", None)
        self.env.pop("ROCQ_PROOF_WORK_DIR", None)

    def invoke(self, *args: str, ok: bool = True) -> str:
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            result = subprocess.run([sys.executable, TOOL, *args], cwd=self.root, env=env,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertEqual(list(Path(scratch).iterdir()), [])
        self.assertEqual(result.returncode == 0, ok, result.stdout)
        self.assertNotIn("Traceback", result.stdout)
        return result.stdout
