"""Compiler failures, prefix replay and tactic isolation against installed Rocq."""

import re

from proof_cli import ProofCLI


class DiagnosticTests(ProofCLI):
    def test_exact_prefix_and_minimal_type_diff_without_explicit_proof(self):
        text = ("Lemma mismatch : forall n : nat, option (list bool).\n"
                "(* 例 *) intros n. exact\n  (@None (list nat)).\n")
        self.file.write_text(text)
        before = self.file.stat()
        out = self.invoke("check", "Example.v", "--slow", ok=False)
        self.assertIn(f"2:{len('(* 例 *) intros n. '.encode())}", out)
        for part in ("proof: mismatch", "command: exact\n  (@None (list nat)).",
                     "n : nat", "⊢ option (list bool)", "type diff: nat → bool", "explain="):
            self.assertIn(part, out)
        self.assertEqual(self.file.read_text(), text)
        self.assertEqual(self.file.stat().st_mtime_ns, before.st_mtime_ns)
        self.assertEqual(list(self.root.glob("Example.*")), [self.file])

    def test_replay_on_syntax_errors_inside_proof_only(self):
        self.file.write_text("Definition bad : True := O.\n")
        out = self.invoke("check", "Example.v", "--slow", ok=False)
        self.assertIn("expected to have type", out)
        self.assertNotIn("explain=", out)
        self.file.write_text("Goal True. Proof. apply .\n")
        syntax = self.invoke("check", "Example.v", ok=False)
        self.assertIn("Syntax error", syntax)
        self.assertIn("⊢ True", syntax)

    def test_application_hints_and_suggestions(self):
        self.file.write_text("Definition ident (x : nat) : nat := x.\nGoal nat. Proof. exact (ident 0 0).\n")
        out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature: Example.ident (Example.v:1): Definition ident (x : nat) : nat", out)
        self.assertIn("⊢ nat", out)
        self.file.write_text("Definition broken := nil.\n")
        self.assertIn("Arguments nil", self.invoke("check", "Example.v", ok=False))
        (self.root / "Library.v").write_text(
            "Module M. Lemma found_it : True. exact I. Qed. End M.\n"
            "Definition found_it_alt : nat := 1.\nDefinition unrelated := not_compilable.\n")
        self.file.write_text("Goal True. Proof. exact found_it.\n")
        out = self.invoke("check", "Example.v", ok=False)
        self.assertLess(out.index("Library.M.found_it"), out.index("found_it_alt"))
        self.assertIn("⊢ True", out)

    def test_timeout_and_slow_profile(self):
        self.env["ROCQ_PROOF_TIMEOUT"] = "1"
        self.file.write_text("Goal True.\nProof.\ndo 10000000 idtac.\n")
        out = self.invoke("check", "Example.v", "--slow", ok=False)
        for part in ("timeout during compile", "last completed: 2:0", "Example.v:2:6",
                     "command: do 10000000 idtac.", "⊢ True", "profile: dependencies=", "explain="):
            self.assertIn(part, out)
        probe = self.invoke("probe", "Example.v")
        self.assertIn("2:6", probe)
        self.assertIn("⊢ True", probe)
        self.file.rename(self.root / "Slow.v")
        self.file.write_text("Require Import Slow.\n")
        out = self.invoke("check", "Example.v", "--slow", ok=False)
        self.assertIn("timeout during dependencies", out)
        self.assertNotIn("compile=", out)

    def test_slow_recompiles_and_includes_only_executed_phases(self):
        self.file.write_text("Lemma good : True /\\ True. Proof. split. exact I. exact I. Qed.\n")
        self.invoke("check", "Example.v")
        out = self.invoke("check", "Example.v", "--slow", "--closed", "good")
        self.assertNotIn("reused target", out)
        self.assertIn("compile_with_assumptions=", out)
        self.assertIn("kernel=", out)
        self.assertEqual(len(re.findall(r"(?m)^ *\d+\.\d+s  \d+:\d+", out)), 5)

    def test_trials_recover_after_syntax_error_and_timeout(self):
        self.env["ROCQ_PROOF_TIMEOUT"] = "1"
        self.file.write_text("Goal True /\\ True.\nProof.\n")
        out = self.invoke("probe", "Example.v:end", "--try", "split.", "--try", "exact O",
                          "--try", "idtac", "--try", "now split", "--try", "exact",
                          "--try", "do 10000000 idtac", "--try", "split; trivial.")
        self.assertEqual(re.findall(r"(?m)^try \d+ (\w+)", out),
                         ["progress", "failed", "unchanged", "solved", "failed", "timeout", "solved"])
        self.assertIn("2 focused goal(s)", out)
        self.assertIn("Syntax error", out)

    def test_context_changes_rollback_and_shelved_goals_are_not_solved(self):
        self.file.write_text("Goal True -> True.\nProof.\n")
        out = self.invoke("probe", "Example.v:end", "-e", "intro h.",
                          "--try", "clear h", "--try", "exact h", "--try", "shelve", "--try", "exact h")
        self.assertEqual(re.findall(r"(?m)^try \d+ (\w+)", out), ["progress", "solved", "progress", "solved"])
        self.assertNotIn("h : True", out.split("try 2")[0])
        self.file.write_text("Goal True /\\ True. Proof. split.\n")
        out = self.invoke("probe", "Example.v:end", "--try", "admit", "--try", "exact I", "--try", "shelve")
        self.assertEqual(re.findall(r"(?m)^try \d+ (\w+)", out), ["progress", "solved", "progress"])
        self.assertIn("given up", out)

    def test_bounded_vernacular_and_invalid_position(self):
        self.file.write_text("Goal True.\nProof.\n")
        out = self.invoke("probe", "Example.v:end", "-e", "Print nat. " * 100)
        self.assertLess(len(out), 1100)
        self.assertIn("…", out)
        self.invoke("probe", "Example.v:99:0", ok=False)
        self.invoke("check", "Missing.v", ok=False)
