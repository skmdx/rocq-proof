"""The same editing workflow with the real daemon and the batch backend."""

import shutil
import sys
import unittest

from proof_cli import ProofCLI


HAS_LSP = sys.platform.startswith("linux") and shutil.which("rocq-lsp")


class FailureContextTests(ProofCLI):
    def exercise(self):
        prefix = "Goal forall x : nat, x=x /\\ True.\nProof. intro x. pose (y:=x). split.\n"
        self.file.write_text(prefix + "exact O.\nQed.\n")
        error = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: nat → x = x", error)
        self.assertIn("Example.v", error)
        self.assertIn("3:", error)
        for out in (error, self.invoke("probe", "Example.v"), self.invoke("probe", "Example.v:3")):
            for part in ("2 focused goal(s)", "x : nat", "y := x : nat", "⊢ x = x", "subgoal 2: ⊢ True"):
                self.assertIn(part, out)
        self.file.write_text(prefix + "exact missing_lemma.\n")
        self.invoke("check", "Example.v", ok=False)
        (self.root / "Library.v").write_text("Lemma missing_lemma : True. exact I. Qed.\n")
        again = self.invoke("check", "Example.v", ok=False)
        self.assertIn("suggestions:", again)
        self.assertIn("Library.missing_lemma", again)
        self.assertIn("subgoal 2: ⊢ True", again)
        self.file.write_text(prefix + "exact (Nat.pred 0 0).\n")
        out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature:", out)
        self.assertIn("nat -> nat", out)
        self.assertIn("subgoal 2: ⊢ True", out)
        self.file.write_text("Definition ident (n:nat) := n.\nGoal nat. Proof. exact (ident true).\n")
        mismatch = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: bool → nat", mismatch)
        self.assertIn("signature: Example.ident", mismatch)
        self.assertIn("⊢ nat", mismatch)
        self.file.write_text(prefix + "reflexivity. exact I. Qed.\n")
        return self.invoke("check", "Example.v")

    def test_force_batch(self):
        self.assertNotIn("rocq-lsp", self.exercise())
        self.assertIn("reused target", self.invoke("check", "Example.v"))
        self.assertIn("no open proof", self.invoke("probe", "Example.v:end"))

    @unittest.skipUnless(HAS_LSP, "requires Linux and rocq-lsp")
    def test_automatic_lsp(self):
        self.env.pop("ROCQ_PROOF_NO_LSP")
        self.addCleanup(self.invoke, "stop")
        self.assertIn("rocq-lsp", self.exercise())
        self.assertIn("no open proof", self.invoke("probe", "Example.v:end"))

    def test_no_lsp_on_path(self):
        self.env.pop("ROCQ_PROOF_NO_LSP")
        rocq = shutil.which("rocq")
        assert rocq
        (self.root / "rocq").symlink_to(rocq)
        self.env["PATH"] = str(self.root)
        self.file.write_text("Goal True. exact I. Qed.\n")
        self.assertIn("checked Example.v", self.invoke("check", "Example.v"))


@unittest.skipUnless(HAS_LSP, "requires Linux and rocq-lsp")
class SessionTest(ProofCLI):
    def setUp(self):
        super().setUp()
        self.env.pop("ROCQ_PROOF_NO_LSP")
        self.addCleanup(self.invoke, "stop")

    def test_utf8_edits_and_stop(self):
        prefix = "(* 🐬例 *) intro n. "
        source = f"Lemma example : forall n : nat, n = n.\nProof.\n{prefix}exact missing.\nQed.\n"
        self.file.write_text(source)
        self.assertIn("session stopped", self.invoke("stop"))
        bad = self.invoke("check", "Example.v", ok=False)
        self.assertIn(f"3:{len((prefix + 'exact ').encode())}", bad)
        goal = self.invoke("probe", f"Example.v:3:{len(prefix.encode())}")
        self.assertIn("⊢ n = n", goal)
        self.assertIn("forall n", self.invoke("probe", "Example.v:3"))
        good = source.replace("exact missing.", "reflexivity.")
        self.file.write_text(good)
        self.assertIn("rocq-lsp", self.invoke("check", "Example.v"))
        self.assertEqual(self.file.read_text(), good)
        self.assertEqual(list(self.root.glob("Example.*")), [self.file])
        self.assertIn("UTF-8", self.invoke("probe", "Example.v:3:4", ok=False))
        self.assertIn("rocq-lsp", self.invoke("check", "Example.v"))
        self.assertTrue(list(self.tmpdir.rglob("*.v")))
        self.invoke("stop", "--root", str(self.root))
        self.assertEqual(list(self.tmpdir.rglob("*.v")), [])

    def test_subtree_and_dependency_edits(self):
        (self.root / "_CoqProject").write_text("-Q . Outer\n")
        sub = self.root / "project"
        sub.mkdir()
        (sub / "_CoqProject").write_text("-Q . Inner\n")
        self.addCleanup(self.invoke, "stop", "--root", "project")
        base = sub / "Base.v"
        base.write_text("Definition answer := 42.\n")
        (sub / "Alias.v").write_text("From Inner Require Export Base.\n")
        target = sub / "Test.v"
        target.write_text("From Inner Require Import Alias.\nGoal answer = 42.\nreflexivity. Qed.\n")
        self.assertIn("answer = 42", self.invoke("probe", f"{target}:3"))
        self.assertIn("rocq-lsp", self.invoke("check", str(target)))
        base.write_text("Definition answer := 43.\n")
        self.assertIn("answer", self.invoke("check", str(target), ok=False))
        base.write_text("Definition answer := missing.\n")
        self.assertIn("dependency Base.v", self.invoke("check", str(target), ok=False))
        self.assertEqual(list(self.tmpdir.rglob("*.v")), [])
        self.assertEqual(list(sub.glob("*.vo")), [])

    def test_batch_intents_do_not_start_a_daemon(self):
        self.file.write_text("Lemma ok : True.\nProof.\nexact I. Qed.\n")
        for option in (("--closed", "ok"), ("--slow",), ("--rebuild",), ("--allow-axiom", "Example.ax")):
            self.assertNotIn("rocq-lsp", self.invoke("check", "Example.v", *option))
        self.assertIn("solved", self.invoke("probe", "Example.v:3", "--try", "exact I."))
        self.assertIn("True", self.invoke("probe", "Example.v:3", "-e", "Show."))
        self.assertEqual(list(self.tmpdir.rglob("*.v")), [])

    def test_empty_and_unfinished_documents(self):
        self.file.write_text("")
        self.invoke("check", "Example.v")
        self.file.write_text("Goal True.\nProof.\n-")
        self.assertIn("⊢ True", self.invoke("probe", "Example.v:end"))
        self.assertIn("⊢ True", self.invoke("check", "Example.v", ok=False))
        self.file.write_text("Goal True.\nProof. apply .\n")
        out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("Syntax error", out)
        self.assertIn("⊢ True", out)
