"""Compiler failures, prefix replay and tactic isolation against installed Rocq."""

import importlib
import io
import re
import sys
import unittest
from unittest.mock import patch

from proof_cli import ProofCLI, TOOL

with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
    diag = importlib.import_module("rocq_diagnostics")
    recovery = importlib.import_module("rocq_recovery")
    rpc = importlib.import_module("rocq_rpc")
    source = importlib.import_module("rocq_source")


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
        self.env["ROCQ_PROOF_TIMEOUT"] = "8"
        self.file.write_text("Goal True.\nProof.\ndo 100000000 idtac.\n")
        out = self.invoke("check", "Example.v", "--slow", ok=False)
        for part in ("timeout during compile", "last completed: 2:0", "Example.v:2:6",
                     "command: do 100000000 idtac.", "⊢ True", "profile: dependencies=", "explain="):
            self.assertIn(part, out)
        probe = self.invoke("probe", "Example.v")
        self.assertIn("2:6", probe)
        self.assertIn("⊢ True", probe)
        self.env["ROCQ_PROOF_TIMEOUT"] = "1"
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
        self.assertNotIn("RocqProof", out)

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

    def test_existentials_shown_on_incomplete_proof_term(self):
        self.file.write_text("Goal exists n : nat, n = 0.\nProof. eexists. shelve. Qed.\n")
        shelf_out = self.invoke("check", "Example.v", ok=False)
        for part in ("0 focused goal(s)", "shelf (2):", "⊢ ?n : nat", "⊢ ?n = 0"):
            self.assertIn(part, shelf_out)
        self.assertNotIn("given up", shelf_out)

        self.file.write_text("Goal True /\\ True.\nProof. split. - admit. - exact I. Qed.\n")
        admit_out = self.invoke("check", "Example.v", ok=False)
        for part in ("0 focused goal(s)", "given up (1):", "⊢ True"):
            self.assertIn(part, admit_out)
        self.assertNotIn("shelf (", admit_out)

    def test_probe_try_dot_chained_tactics_and_sentence_semantics(self):
        self.file.write_text(
            "Definition alias_t := True.\n"
            "Goal alias_t /\\ (0 = 0).\n"
            "Proof.\n"
        )
        out = self.invoke(
            "probe", "Example.v:end",
            "--try", "unfold alias_t. split. exact I. reflexivity",
            "--try", "unfold alias_t. split. exact I.",
            "--try", "split. 2: reflexivity.",
            "--try", "idtac. idtac.",
            "--try", "* exact I",
            "--try", "split; [> unfold alias_t | .. ]. exact I. reflexivity.",
        )
        self.assertEqual(
            re.findall(r"(?m)^try \d+ (\w+)", out),
            ["solved", "progress", "progress", "unchanged", "failed", "solved"],
        )
        self.assertIn("try 1 solved: unfold alias_t. split. exact I. reflexivity", out)
        self.assertIn("⊢ 0 = 0", out.split("try 3")[0])
        self.assertIn("⊢ alias_t", out.split("try 4")[0])

        # Dot-separated sentences commit (no backtracking across `.`), unlike `;`.
        self.file.write_text("Goal 1 = 0 \\/ 0 = 0.\nProof.\n")
        out = self.invoke(
            "probe", "Example.v:end",
            "--try", "constructor. reflexivity.",
            "--try", "constructor; reflexivity.",
        )
        self.assertEqual(re.findall(r"(?m)^try \d+ (\w+)", out), ["failed", "solved"])

        # Focused-goal isolation: dot-chained trial does not spill into outer sibling goals.
        self.file.write_text("Goal True /\\ True.\nProof. split.\n")
        out = self.invoke("probe", "Example.v:end", "--try", "exact I. exact I.", "--try", "exact I")
        self.assertEqual(re.findall(r"(?m)^try \d+ (\w+)", out), ["failed", "solved"])

        # Shelving inside a dot-chained script still reports progress (not solved).
        self.file.write_text("Goal exists n : nat, n = 0 /\\ True.\nProof.\n")
        out = self.invoke("probe", "Example.v:end", "--try", "eexists. split. shelve. exact I.")
        self.assertIn("try 1 progress:", out)
        self.assertIn("shelved", out)

        # Empty or empty-sentence --try inputs fail fast.
        self.invoke("probe", "Example.v:end", "--try", "", ok=False)
        self.invoke("probe", "Example.v:end", "--try", "split. . exact I", ok=False)

    def test_batch_probe_selected_subgoals_and_validation(self):
        self.file.write_text(
            "Lemma branches (n : nat) : (forall x : nat, x = x) /\\ (forall b : bool, b = b) /\\ (forall p : Prop, p -> p).\n"
            "Proof.\n"
            "  split; [intro x | split; [intro b | intros p Hp]].\n"
        )
        out = self.invoke("probe", "Example.v:end", "--goal", "2", "--goal", "3", "--goal", "2")
        for part in ("3 focused goal(s)", "goal 2:", "b : bool", "⊢ b = b",
                     "goal 3:", "p : Prop", "Hp : p", "⊢ p"):
            self.assertIn(part, out)
        self.assertNotIn("x : nat", out)
        self.assertEqual(out.count("goal 2:"), 1)
        self.invoke("probe", "Example.v:end", "--goal", "4", ok=False)
        self.invoke("probe", "Example.v:end", "--goal", "0", ok=False)
        self.invoke("probe", "Example.v:end", "--goal", "2", "--try", "reflexivity", ok=False)
        self.invoke("probe", "Example.v:end", "--goal", "2", "-e", "Show.", ok=False)

        self.file.write_text("Lemma done : True. exact I. Qed.\n")
        self.invoke("probe", "Example.v:end", "--goal", "1", ok=False)

        self.file.write_text("Lemma open_goal : True.\nProof. Qed.\n")
        plain_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("1 focused goal(s)", plain_out)
        self.assertNotIn("shelf (", plain_out)
        self.assertNotIn("given up (", plain_out)

    def test_ltac_iff_apply_and_already_used_hints(self):
        self.file.write_text(
            "From Stdlib Require Import Arith.\n"
            "Goal forall n m : nat, (n =? m) = false -> n = m.\n"
            "Proof. intros n m H. apply Nat.eqb_eq in H. Qed.\n"
        )
        iff_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: false → true", iff_out)
        for part in ("hint:", "rewrite", "apply ->", "apply <-"):
            self.assertIn(part, iff_out)

        self.file.write_text(
            "Lemma L (A B : Prop) : A <-> B. Admitted.\n"
            "Goal forall C : Prop, C -> True.\n"
            "Proof. intros C H. apply L in H. Qed.\n"
        )
        no_diff_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("apply ->", no_diff_out)
        self.assertNotIn("type diff:", no_diff_out)

        self.file.write_text("Lemma dup (A H : True) : True -> True.\nProof. intro H. exact H. Qed.\n")
        dup_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("hint: colliding hypothesis: A, H : True", dup_out)

        self.file.write_text("Lemma dup2 (x : nat) : True.\nProof. pose (x := 1). exact I. Qed.\n")
        pose_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("hint: colliding hypothesis: x : nat", pose_out)

    def test_eof_pending_proof_and_admitted_note(self):
        self.file.write_text("Lemma done : True. exact I. Qed.\nLemma wip : True /\\ False.\nProof. split.\n")
        pending = self.invoke("check", "Example.v", ok=False)
        for part in ("pending proof wip (all preceding declarations checked)",
                     "2 focused goal(s)", "⊢ True", "subgoal 2: ⊢ False"):
            self.assertIn(part, pending)
        self.assertNotIn("check failed", pending)

        self.file.write_text("Lemma wip_evar : exists n : nat, n = 0.\nProof. eexists. shelve.\n")
        pending_shelf = self.invoke("check", "Example.v", ok=False)
        self.assertIn("pending proof wip_evar (all preceding declarations checked)", pending_shelf)
        self.assertIn("shelf (2):", pending_shelf)

        self.file.write_text(
            "From Stdlib Require Import String.\nOpen Scope string_scope.\n"
            "(* (* Lemma fake : False. Admitted. *) *)\n"
            "Definition s := \"Admitted.\".\n"
            "Lemma ok : True. exact I. Qed.\n"
            "Lemma todo1 : False. Admitted.\n"
            "Lemma todo2 : False. Proof. { admit. } Admitted.\n"
        )
        first = self.invoke("check", "Example.v")
        cached = self.invoke("check", "Example.v")
        for out in (first, cached):
            self.assertIn("checked Example.v", out)
            self.assertIn("note: 2 Admitted proofs remaining", out)
        closed_fail = self.invoke("check", "Example.v", "--closed", "ok", ok=False)
        self.assertNotIn("note:", closed_fail)

        self.file.write_text("Lemma ok : True. exact I. Qed.\n")
        clean = self.invoke("check", "Example.v")
        self.assertIn("checked Example.v", clean)
        self.assertNotIn("Admitted", clean)
        self.assertNotIn("note:", clean)

    def test_keyword_heads_do_not_trigger_about_in_batch(self):
        self.file.write_text("Definition bad : nat -> nat := fun x => true.\n")
        out = self.invoke("check", "Example.v", "--slow", ok=False)
        self.assertIn("type diff: bool → nat", out)
        self.assertNotIn("explain=", out)
        self.assertNotIn("explanation unavailable", out)
        self.assertNotIn("signature unavailable", out)

    def test_probe_unclosed_prefix_and_bullet_line_try(self):
        self.file.write_text(
            "Goal True.\n"
            "Proof.\n"
            "(* multi-line\n"
            "   comment body\n"
            "*)\n"
            "  exact I.\n"
            "Qed.\n"
        )
        for extra in ((), ("--try", "exact I")):
            err = self.invoke("probe", "Example.v:4", *extra, ok=False)
            self.assertIn("position 4 lands inside an unclosed comment or string", err)
            self.assertNotIn("Unterminated comment", err)
        self.assertIn("⊢ True", self.invoke("probe", "Example.v:6"))

        self.file.write_text(
            "From Stdlib Require Import String.\n"
            "Open Scope string_scope.\n"
            'Definition s := "line1\n'
            'line2".\n'
        )
        str_err = self.invoke("probe", "Example.v:4", ok=False)
        self.assertIn("position 4 lands inside an unclosed comment or string", str_err)
        self.assertNotIn("Unterminated", str_err)

        self.file.write_text(
            "Goal True /\\ (0 = 0).\n"
            "Proof. split.\n"
            "  - exact I.\n"
            "  - exact I.\n"
            "Qed.\n"
        )
        before_bullet = self.invoke("probe", "Example.v:4")
        self.assertIn("Example.v:4:0", before_bullet)
        self.assertNotIn("⊢ 0 = 0", before_bullet)

        try_bullet = self.invoke("probe", "Example.v:4", "--try", "reflexivity")
        self.assertIn("Example.v:4:4", try_bullet)
        self.assertIn("⊢ 0 = 0", try_bullet)
        self.assertIn("try 1 solved: reflexivity", try_bullet)

        explicit_zero = self.invoke("probe", "Example.v:4:0", "--try", "reflexivity")
        self.assertIn("Example.v:4:0", explicit_zero)
        self.assertNotIn("try 1 solved", explicit_zero)

        self.file.write_text(
            "Goal (True /\\ 1 = 1) /\\ (2 = 2 /\\ True).\n"
            "Proof. split.\n"
            "- split.\n"
            "  + exact I.\n"
            "  + reflexivity.\n"
            "- split.\n"
            "  {\n"
            "    reflexivity.\n"
            "  }\n"
            "  * exact O.\n"
            "Qed.\n"
        )
        plus_try = self.invoke("probe", "Example.v:5", "--try", "reflexivity")
        self.assertIn("Example.v:5:4", plus_try)
        self.assertIn("⊢ 1 = 1", plus_try)
        self.assertIn("try 1 solved: reflexivity", plus_try)

        brace_try = self.invoke("probe", "Example.v:7", "--try", "reflexivity")
        self.assertIn("Example.v:7:3", brace_try)
        self.assertIn("⊢ 2 = 2", brace_try)
        self.assertIn("try 1 solved: reflexivity", brace_try)

        star_try = self.invoke("probe", "Example.v:10", "--try", "exact I")
        self.assertIn("Example.v:10:4", star_try)
        self.assertIn("⊢ True", star_try)
        self.assertIn("try 1 solved: exact I", star_try)

    def test_unification_diff_stream_ordering_and_local_hyp_dedup(self):
        self.file.write_text(
            "Lemma u (a b : nat) (H : a + 1 = b + 2) : a + 2 = b + 2.\n"
            "Proof.\n  apply H.\nQed.\n"
        )
        unify = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: 1 ↔ 2", unify)
        self.assertNotIn("signature:", unify)
        self.assertLess(unify.index("1 focused goal(s)"), unify.index("rocq-proof:"))

        self.file.write_text(
            "Lemma h (f : nat -> nat) : nat.\n"
            "Proof.\n  exact (f true).\nQed.\n"
        )
        hyp = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: bool → nat", hyp)
        self.assertIn("f : nat -> nat", hyp)
        self.assertIn("1 focused goal(s)", hyp)
        self.assertNotIn("signature:", hyp)
        self.assertNotIn("Hypothesis of the goal context.", hyp)
        self.assertLess(hyp.index("1 focused goal(s)"), hyp.index("rocq-proof:"))

        self.file.write_text("Goal True.\nProof.\n  exact I.\nQed.\n")
        probe_err = self.invoke("probe", "Example.v:3", "--goal", "5", ok=False)
        self.assertIn("Example.v:3:0", probe_err)
        self.assertIn("rocq-proof:", probe_err)
        self.assertLess(probe_err.index("Example.v:3:0"), probe_err.index("rocq-proof:"))

    def test_batch_primary_error_dedups_environment_and_keeps_inner_binders(self):
        a_binders = " ".join(f"a{i}" for i in range(1, 26))
        b_binders = " ".join(f"b{i}" for i in range(1, 26))
        self.file.write_text(
            f"Lemma big ({a_binders} : nat) ({b_binders} : bool)\n"
            "  (H1 : forall x y : nat, x + y = y + x)\n"
            "  (H2 : forall x y z : nat, (x + y) + z = x + (y + z)) : option (list nat).\n"
            "Proof.\n"
            "  pose (k := fun x : nat => x + 1).\n"
            "  exact (@None (list bool)).\n"
            "Qed.\n"
        )
        big = self.invoke("check", "Example.v", "--slow", ok=False)
        err_part, goal_part = big.split("1 focused goal(s)", 1)
        self.assertNotIn("In environment", err_part)
        self.assertNotIn("…", err_part)
        self.assertNotIn("a25", err_part)
        self.assertIn("type diff: bool → nat", err_part)
        self.assertIn("a25 : nat", goal_part)
        self.assertIn("b25 : bool", goal_part)
        self.assertIn("k := fun x : nat => x + 1 : nat -> nat", goal_part)

        self.file.write_text(
            "Definition h (A : Type) (x : A) := x.\n"
            f"Lemma ev ({a_binders} : nat) : nat.\n"
            "Proof.\n  exact (h _ _).\nQed.\n"
        )
        evar = self.invoke("check", "Example.v", ok=False)
        evar_err, evar_goal = evar.split("1 focused goal(s)", 1)
        self.assertNotIn("In environment", evar_err)
        self.assertNotIn("a25", evar_err)
        self.assertIn("Could not find an instance for the following existential variables:", evar_err)
        self.assertIn("a25 : nat", evar_goal)

        self.file.write_text(
            f"Lemma ph ({a_binders} : nat) : nat.\n"
            "Proof.\n  exact _.\nQed.\n"
        )
        ph = self.invoke("check", "Example.v", ok=False)
        ph_err, ph_goal = ph.split("1 focused goal(s)", 1)
        self.assertIn('Cannot infer this placeholder of type "nat"', ph_err)
        self.assertNotIn("environment:", ph_err)
        self.assertNotIn("a25", ph_err)
        self.assertIn("a25 : nat", ph_goal)

        self.file.write_text(
            f"Lemma ph_in ({a_binders} : nat) : nat.\n"
            "Proof.\n  pose (f := fun (i : nat) => i + _).\n  exact 0.\nQed.\n"
        )
        ph_in = self.invoke("check", "Example.v", ok=False)
        ph_in_err, ph_in_goal = ph_in.split("1 focused goal(s)", 1)
        self.assertIn("environment:", ph_in_err)
        self.assertIn("i : nat", ph_in_err)
        self.assertNotIn("a25", ph_in_err)
        self.assertIn("a25 : nat", ph_in_goal)

        self.file.write_text(
            f"Lemma inner ({a_binders} : nat) : bool -> nat.\n"
            "Proof.\n  exact (fun (z : bool) => let w := 0 in (true : nat)).\nQed.\n"
        )
        inner = self.invoke("check", "Example.v", ok=False)
        inner_err, inner_goal = inner.split("1 focused goal(s)", 1)
        self.assertIn("In environment", inner_err)
        self.assertIn("z : bool", inner_err)
        self.assertIn("w := 0 : nat", inner_err)
        self.assertIn("type diff: bool → nat", inner_err)
        self.assertNotIn("a25", inner_err)
        self.assertIn("a25 : nat", inner_goal)

        self.file.write_text("Definition outside (a b : nat) : nat := true.\n")
        outside = self.invoke("check", "Example.v", ok=False)
        self.assertIn("In environment", outside)
        self.assertIn("a : nat", outside)
        self.assertIn("b : nat", outside)
        self.assertIn("type diff: bool → nat", outside)

    def test_batch_check_compacts_diagnostic_universes_and_asymmetric_infix_diff(self):
        # Verbose @{...} in non-universe type errors compacts after env dedup and keeps clean type_diff.
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            "Set Printing Universes.\n"
            "Parameter Poly : forall (A0 A1 A2 A3 A4 : Type), nat -> Type.\n"
            "Lemma bad : forall (A0 A1 A2 A3 A4 : Type) (H : Poly A0 A1 A2 A3 A4 0),\n"
            "  Poly A0 A1 A2 A3 A4 1.\n"
            "Proof.\n"
            "  intros A0 A1 A2 A3 A4 H.\n"
            "  exact H.\n"
            "Qed.\n"
        )
        out = self.invoke("check", "Example.v", ok=False)
        err_part, _ = out.split("1 focused goal(s)", 1)
        self.assertIn("Poly@{...}", err_part)
        self.assertIn("type diff: 0 → 1", err_part)
        self.assertNotIn("In environment", err_part)

        # Real pure universe-level mismatch keeps explicit universe names and exact type_diff verbatim.
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            "Set Printing Universes.\n"
            "Monomorphic Universe u0 u1 u2 u3 u4 u5.\n"
            "Monomorphic Constraint u0 < u5.\n"
            "Parameter Poly : forall (A0 A1 A2 A3 A4 : Type), Type.\n"
            "Definition bad (x : Poly@{u0 u1 u2 u3 u4 u5} nat nat nat nat nat)\n"
            "  : Poly@{u5 u1 u2 u3 u4 u0} nat nat nat nat nat := x.\n"
        )
        pure_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("Poly@{u0 u1 u2 u3 u4 u5}", pure_err)
        self.assertIn("type diff: u0 u1 u2 u3 u4 u5 → u5 u1 u2 u3 u4 u0", pure_err)
        self.assertNotIn("@{...}", pure_err)

        # Real Universe inconsistency keeps verbose @{...} blocks in the diagnostic verbatim.
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            "Set Printing Universes.\n"
            "Monomorphic Universe u0 u1 u2 u3 u4 u5.\n"
            "Monomorphic Constraint u0 < u5.\n"
            "Parameter Poly : forall (A0 A1 A2 A3 A4 : Type), Type.\n"
            "Definition bad : Type@{u0} := Poly@{u5 u1 u2 u3 u4 u5} nat nat nat nat nat.\n"
        )
        univ_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("universe inconsistency", univ_err.lower())
        self.assertIn("Poly@{u5 u1 u2 u3 u4 u5}", univ_err)
        self.assertNotIn("@{...}", univ_err)

        # Asymmetric prefix-overlap across top-level arrow keeps full operands in type_diff.
        self.file.write_text(
            "Parameter Full : nat -> nat -> nat -> nat -> Prop.\n"
            "Lemma arrow_overlap (a t c r s : nat) (H : Full a t c r -> Full a t c s) : Full a t c s.\n"
            "Proof. exact H. Qed.\n"
        )
        arrow_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: Full a t c r -> Full a t c s → Full a t c s", arrow_err)


class DiagnosticHelperTests(unittest.TestCase):
    def test_render_goals_and_existential_parsing(self):
        plain = diag.render_goals(["x : nat"], ["x = x"])
        self.assertEqual(plain, "1 focused goal(s)\n  x : nat\n  ⊢ x = x")
        rich = diag.render_goals(
            [], [],
            stack=[f"S{i}" for i in range(6)],
            shelf=["?n : nat"],
            given_up=["False"],
        )
        for part in ("0 focused goal(s)", "stack (6):", "⊢ S0", "… 1 more", "shelf (1):", "⊢ ?n : nat",
                     "given up (1):", "⊢ False"):
            self.assertIn(part, rich)
        evars = (
            "Existential 1 = ?Goal : [x : nat |- True]\n"
            "Existential 2 =\n?n :\n  [x : nat\n  |- nat] (shelved)\n"
            "Existential 3 = ?Goal0 : [ |- False] (given up)\n"
        )
        self.assertEqual(diag.parse_existentials(evars), (["?n : nat"], ["False"]))
        self.assertEqual(diag.pending_goals(evars), 2)
        self.assertIn("shelf (1):", diag.show_goals("All the remaining goals are on the shelf.", evars))
        self.assertEqual(diag.show_goals("No more goals."), "0 focused goal(s)")

    def test_iff_and_hypothesis_hint_helpers(self):
        d1 = {"message": 'Unable to apply lemma of type "forall n : nat, P n -> (n = 0 <-> n + 0 = 0)" '
                         'on hypothesis of type "n + 1 = 0".'}
        diag.annotate_types(d1)
        self.assertEqual(d1["type_diff"], "1 → 0")
        self.assertTrue(any("apply ->" in h and "apply <-" in h and "rewrite" in h for h in d1["hints"]))

        for non_iff in ('(A <-> B) -> C', 'A <-> B -> C', 'forall n, n = 0 -> 0 = n'):
            d = {"message": f'Unable to apply lemma of type "{non_iff}" on hypothesis of type "C".'}
            diag.annotate_types(d)
            self.assertNotIn("hints", d)
            self.assertNotIn("type_diff", d)

        d2 = {"message": "Error: The variable H is already declared."}
        diag.annotate_context_hints(d2, ["H1 : nat", "A, H : True", "y := H : True"])
        self.assertEqual(d2["hints"], ["colliding hypothesis: A, H : True (choose a fresh name or clear H)"])

    def test_proof_scanning_and_subsequent_error_filtering(self):
        src = (
            "(* 例 *)\n"
            "Definition bad : True := O.\n"
            "Definition bad2 : nat := true.\n"
            "Lemma l1 : True. Proof. intro H. exact O. Qed.\n"
            "Lemma l2 : True. Proof. Qed.\n"
            "Lemma l3 : True. Proof I.\n"
            "Lemma l4 : True. Proof. exact 1. Qed.\n"
            "Lemma l5 : True. Proof. exact 2. Qed.\n"
            "Lemma l6 : True. Proof. exact 3. Qed.\n"
            "Lemma l7 : True. Proof. exact 4. Qed.\n"
            "Lemma wip : True. Proof.\n"
        ).encode()
        self.assertEqual(recovery.count_admitted(src), 0)
        self.assertEqual(recovery.pending_proof_name(src), "wip")

        def err(line: int, col: int, message: str) -> dict:
            return {"severity": "error", "start": f"{line}:{col}", "message": message}

        diags = [
            err(2, 25, "bad def"),
            err(3, 25, "second top-level def error"),
            err(4, 24, "err in l1"),
            err(4, 33, "cascading tactic err in l1"),
            err(4, 42, "(in proof l1): Attempt to save an incomplete proof"),
            err(5, 24, "(in proof l2): Attempt to save an incomplete proof"),
            err(7, 24, "err in l4"),
            err(7, 33, "(in proof l4): Attempt to save an incomplete proof"),
            err(8, 24, "err in l5"),
            err(8, 33, "(in proof l5): Attempt to save an incomplete proof"),
            err(9, 24, "err in l6"),
            err(10, 24, "err in l7"),
        ]
        more, omitted = recovery.subsequent_errors(src, diags)
        self.assertEqual([e["message"] for e in more], [
            "second top-level def error",
            "err in l1",
            "(in proof l2): Attempt to save an incomplete proof",
            "err in l4",
        ])
        self.assertEqual(omitted, 3)

    def test_split_and_compose_trial_tactic(self):
        script = "unfold foo, bar, baz. simplify_all. cbn. repeat rewrite step_eq. repeat f_equal"
        self.assertEqual(
            source.split_tactic_sentences(script),
            ["unfold foo, bar, baz", "simplify_all", "cbn", "repeat rewrite step_eq", "repeat f_equal"],
        )
        self.assertEqual(
            source.split_tactic_sentences('rewrite Nat.add_comm (* a. (* b. *) *). idtac "x. y". split; [> exact I | .. ]. (* done *)'),
            ['rewrite Nat.add_comm (* a. (* b. *) *)', 'idtac "x. y"', 'split; [> exact I | .. ]'],
        )
        self.assertEqual(source.compose_trial_tactic("split."), "split")
        self.assertEqual(source.compose_trial_tactic("1: split."), "only 1: ( split )")
        self.assertEqual(
            source.compose_trial_tactic("split. 2: reflexivity. exact I."),
            "( ( once ( split ) ); once ( only 2: ( reflexivity ) ) ); only 1: ( exact I )",
        )
        self.assertEqual(
            source.compose_trial_tactic("split. all: try reflexivity."),
            "( once ( split ) ); ( try reflexivity )",
        )
        self.assertIn("( * exact I )", source.compose_trial_tactic("idtac. * exact I"))
        for bad in ("", "   ", ".", "split. . exact I", "(* only comment *)"):
            with self.assertRaises(diag.ProofError):
                source.split_tactic_sentences(bad)

    def test_source_hints_excludes_reserved_keywords_and_wildcard(self):
        import os
        import tempfile
        from pathlib import Path

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as tmp:
            tree = Path(tmp)
            target = Path("Example.v")
            maps = [("-Q", ".", "")]

            def check_case(text: str, marker: str, message: str | None = None):
                (tree / target).write_text(text)
                data = text.encode()
                offset = data.index(marker.encode())
                issue = {
                    "start": diag.location(data, offset),
                    "message": message or 'The term "true" has type "bool" while it is expected to have type "nat".',
                }
                diag.annotate_types(issue)
                return recovery.source_hints(issue, data, tree, [target], maps), issue

            keyword_cases = [
                ("Definition bad : nat -> nat := fun x => true.\n", "true"),
                ("Goal nat -> nat. Proof. exact (fun x => true). Qed.\n", "true"),
                ("Definition bad : nat := (_ true).\n", "true"),
                ("Definition bad : nat := let y := 0 in true.\n", "true"),
                ("Definition bad (n : nat) : nat := match n with O => true | S _ => 0 end.\n", "true"),
                ("Definition bad (b : bool) : nat := if b then true else 0.\n", "true"),
                ("Definition bad : Prop := forall x : nat, true.\n", "true"),
                ("Definition bad : Prop := exists x : nat, true.\n", "true"),
                ("Definition bad : nat := (fix f (n : nat) := true) 0.\n", "true"),
                ("Definition bad : nat := (cofix f : nat := true).\n", "true"),
                ("Definition bad : Type := (Type true).\n", "true"),
                ("Definition bad : Type := (Prop true).\n", "true"),
                ("Definition bad : Type := (Set true).\n", "true"),
                ("Definition bad : Type := (SProp true).\n", "true"),
            ]
            for text, marker in keyword_cases:
                about, issue = check_case(text, marker)
                self.assertIsNone(about, text)
                self.assertNotIn("signature", issue, text)

            app_about, app_issue = check_case(
                "Definition bad := (fun x : nat => x) 0 1.\n",
                "(fun",
                'Illegal application: The expression "fun x : nat => x" of type "nat -> nat" cannot be applied.',
            )
            self.assertIsNone(app_about)
            self.assertNotIn("signature", app_issue)

            local_about, local_issue = check_case(
                "Definition ident (n : nat) := n.\nGoal nat. Proof. exact (ident true). Qed.\n",
                "true",
            )
            self.assertIsNone(local_about)
            self.assertIn("Example.ident", local_issue.get("signature", ""))

            ext_about, ext_issue = check_case(
                "Goal nat. Proof. exact (Nat.add true 0). Qed.\n",
                "true",
            )
            self.assertEqual(ext_about, "Nat.add")
            self.assertNotIn("signature", ext_issue)

    def test_concise_error_strips_leading_environment_preamble(self):
        env_err = (
            "In environment\n"
            "a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,\n"
            "a18, a19, a20, α, β : nat\n"
            "H1 :\n"
            "  forall a b c : nat,\n"
            "  a + b = c -> b + a = c\n"
            "x := fun a b : nat => a + b\n"
            "  : nat -> nat -> nat\n"
            "y :=\n"
            "  1 + 2 + 3 : nat\n"
            'The term "true" has type "bool" while it is expected to have type\n'
            ' "nat".'
        )
        self.assertEqual(
            diag.concise_error(env_err),
            'The term "true" has type "bool" while it is expected to have type "nat".',
        )

        long_body = 'The term "x" has type "' + ("nat -> " * 30) + 'nat" while it is expected to have type "bool".'
        bounded_env = diag.concise_error("In environment\na, b, c : nat\n" + long_body)
        self.assertLessEqual(len(bounded_env), 180)
        self.assertTrue(bounded_env.startswith('The term "x"'))
        self.assertIn(" … ", bounded_env)
        self.assertNotIn("In environment", bounded_env)

        plain = " (in proof empty): Attempt to save an incomplete proof\n(there are remaining open goals)."
        self.assertEqual(
            diag.concise_error(plain),
            "(in proof empty): Attempt to save an incomplete proof (there are remaining open goals).",
        )
        rec = "Recursive definition of f is ill-formed.\nIn environment\nf : nat -> nat\nRecursive call to f..."
        self.assertTrue(diag.concise_error(rec).startswith("Recursive definition of f is ill-formed."))
        self.assertEqual(diag.concise_error("In environment\nx : nat"), "In environment x : nat")

    def test_timeout_context_and_file_progress_tracking(self):
        src = b"Goal True.\nProof.\ndo 10000000 idtac.\n"
        self.assertEqual(
            recovery.timeout_context(src, diag.byte_offset(src, "2:6")),
            ("2:0  Proof.", "do 10000000 idtac."),
        )
        same_line = b"Goal True. Proof. idtac. spin. Qed.\n"
        self.assertEqual(
            recovery.timeout_context(same_line, diag.byte_offset(same_line, "1:24")),
            ("1:18  idtac.", "spin."),
        )
        commented = b"Goal True.\nProof.\n  (* slow step *)\n  spin.\n"
        self.assertEqual(
            recovery.timeout_context(commented, diag.byte_offset(commented, "2:6")),
            ("2:0  Proof.", "spin."),
        )
        bulleted = b"Goal True /\\ True.\nProof. split.\n- spin.\n"
        self.assertEqual(
            recovery.timeout_context(bulleted, diag.byte_offset(bulleted, "3:1")),
            ("3:0  -", "spin."),
        )
        first = b"Eval vm_compute in (Nat.pow 2 30).\n"
        self.assertEqual(recovery.timeout_context(first, 0), (None, "Eval vm_compute in (Nat.pow 2 30)."))

        utf8 = "(* 🐬例 *) Goal True.\nProof.\n  spin.\n".encode()
        doc = rpc.Document.__new__(rpc.Document)
        doc.uri = "file:///Example.v"
        doc.version = 2
        doc.request_id = 0
        doc.items = None
        doc.progress = None
        messages = iter([
            {"method": "$/coq/fileProgress", "params": {
                "textDocument": {"uri": doc.uri, "version": 1},
                "processing": [{"range": {"start": {"line": 0, "character": 0}}}],
            }},
            {"method": "$/coq/fileProgress", "params": {
                "textDocument": {"uri": "file:///Other.v", "version": 2},
                "processing": [{"range": {"start": {"line": 0, "character": 0}}}],
            }},
            {"method": "$/coq/fileProgress", "params": {
                "textDocument": {"uri": doc.uri, "version": 2},
                "processing": [{"range": {"start": {"line": 0, "character": 20}}}],
            }},
            {"method": "$/coq/fileProgress", "params": {
                "textDocument": {"uri": doc.uri, "version": 2},
                "processing": [],
            }},
            {"method": "$/coq/fileProgress", "params": {
                "textDocument": {"uri": doc.uri, "version": 2},
                "processing": [{"range": {"start": {"line": 1, "character": 6}}}],
            }},
            {"method": "textDocument/publishDiagnostics", "params": {
                "uri": doc.uri, "version": 2, "diagnostics": [],
            }},
            {"id": 1, "result": {"textDocument": {"uri": doc.uri, "version": 2}, "goals": None}},
        ])
        doc.send = lambda *args, **kwargs: None
        doc.receive = lambda: next(messages)
        doc.request("proof/goals", {})
        offset = doc.progress_offset(utf8)
        self.assertEqual(offset, diag.byte_offset(utf8, "2:6"))
        self.assertEqual(recovery.timeout_context(utf8, offset), ("2:0  Proof.", "spin."))

    def test_probe_offset_unclosed_prefix_and_bullet_advancement(self):
        comment_src = (
            b"Goal True.\n"
            b"Proof.\n"
            b"(* outer\n"
            b"  (* inner *)\n"
            b"  - fake bullet\n"
            b"*)\n"
            b"  exact I.\n"
        )
        for at in ("4", "5", "6", "3:2"):
            with self.subTest(at=at), self.assertRaises(diag.ProofError) as ctx:
                source.probe_offset(comment_src, at, advance_bullet=True)
            self.assertIn(f"position {at} lands inside an unclosed comment or string", str(ctx.exception))
        self.assertEqual(source.probe_offset(comment_src, "7"), diag.byte_offset(comment_src, "7"))

        str_src = b'Definition a := "(* not a comment".\nDefinition b := "multi\nline".\n'
        self.assertEqual(source.probe_offset(str_src, "2"), diag.byte_offset(str_src, "2"))
        with self.assertRaises(diag.ProofError) as ctx:
            source.probe_offset(str_src, "3")
        self.assertIn("position 3 lands inside an unclosed comment or string", str(ctx.exception))

        unclosed_eof = b"Goal True. (* oops"
        with self.assertRaises(diag.ProofError) as ctx:
            source.probe_offset(unclosed_eof, "end")
        self.assertIn("position end lands inside an unclosed comment or string", str(ctx.exception))

        utf8_comment = "(* 🐬 *) Goal True.\n".encode()
        with self.assertRaises(diag.ProofError) as ctx:
            source.probe_offset(utf8_comment, "1:4")
        self.assertIn("UTF-8", str(ctx.exception))
        with self.assertRaises(diag.ProofError) as ctx:
            source.probe_offset(utf8_comment, "1:3")
        self.assertIn("unclosed comment or string", str(ctx.exception))

        bullets = (
            b"Goal True.\n"
            b"  - exact I.\n"
            b"\t++\texact I.\n"
            b"  *** exact I.\n"
            b"  { exact I.\n"
            b"  -\n"
            b"  {\r\n"
            b"  - (* note *) exact I.\n"
            b"  -exact I.\n"
            b"  {x : nat | x = 0}.\n"
            b"  } exact I.\n"
            b"  exact I.\n"
        )
        expected_cols = {
            "2": 4, "3": 4, "4": 6, "5": 4, "6": 3, "7": 3, "8": 4,
            "9": 0, "10": 0, "11": 0, "12": 0,
        }
        for line_no, col in expected_cols.items():
            base = diag.byte_offset(bullets, line_no)
            self.assertEqual(source.probe_offset(bullets, line_no, advance_bullet=False), base, line_no)
            self.assertEqual(source.probe_offset(bullets, f"{line_no}:0", advance_bullet=True), base, line_no)
            self.assertEqual(source.probe_offset(bullets, line_no, advance_bullet=True), base + col, line_no)

    def test_lemma_names_filters_top_level_proof_declarations(self):
        text = (
            "Definition helper := 1.\n"
            "Section S. Lemma in_section : True. exact I. Qed. End S.\n"
            "Module Type Sig. Proposition in_sig : True. exact I. Qed. End Sig.\n"
            "Module Fun (X : Sig). Lemma in_functor : True. exact I. Qed. End Fun.\n"
            "(* Lemma commented : True. exact I. Qed. *)\n"
            "Lemma l1 : True. exact I. Qed.\n"
            "Time Proposition p1 : True. exact I. Qed.\n"
            "Module Inner.\n"
            "  #[local] Fact f1 : True. exact I. Qed.\n"
            "  Remark r1 : True. exact I. Qed.\n"
            "End Inner.\n"
            "Example ex : True. exact I. Qed.\n"
            "Theorem thm : True. exact I. Qed.\n"
            "Corollary cor : True. exact I. Qed.\n"
        )
        self.assertEqual(source.theorem_names(text, "Demo.Mod"), ["Demo.Mod.thm", "Demo.Mod.cor"])
        self.assertEqual(
            source.lemma_names(text, "Demo.Mod"),
            ["Demo.Mod.in_section", "Demo.Mod.l1", "Demo.Mod.p1", "Demo.Mod.Inner.f1", "Demo.Mod.Inner.r1"],
        )

    def test_concise_error_strips_colon_and_trailing_environment(self):
        colon_env = (
            "In environment:\n"
            "a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 : nat\n"
            "Could not find an instance for the following existential variables:\n"
            "?x : nat"
        )
        self.assertEqual(
            diag.concise_error(colon_env),
            "Could not find an instance for the following existential variables: ?x : nat",
        )
        self.assertEqual(diag.concise_error("In environment:\nx : nat"), "In environment: x : nat")

        many = ", ".join(f"a{i}" for i in range(1, 40)) + " : nat"
        placeholder = f'Cannot infer this placeholder of type "nat" in\nenvironment:\n{many}'
        self.assertEqual(diag.concise_error(placeholder), 'Cannot infer this placeholder of type "nat"')

        same_line = f'Cannot infer this placeholder of type "bool" in environment:\n{many}'
        self.assertEqual(diag.concise_error(same_line), 'Cannot infer this placeholder of type "bool"')

        nested = (
            "The following term contains unresolved implicit arguments:\n"
            "  (fun a1 a2 => ?y)\n"
            "More precisely:\n"
            '- ?y: Cannot infer this placeholder of type "?T" in\n'
            "  environment:\n"
            f"  {many}"
        )
        summary = diag.concise_error(nested)
        self.assertNotIn("environment:", summary)
        self.assertNotIn("a39", summary)
        self.assertTrue(summary.endswith('Cannot infer this placeholder of type "?T"'))

    def test_symmetric_unification_diff(self):
        d1 = {
            "message": (
                "Error: In environment\na, b : nat\n"
                'Unable to unify "a + 1 = b + 2" with "a + 2 = b + 2".'
            )
        }
        diag.annotate_types(d1)
        self.assertEqual(d1.get("type_diff"), "1 ↔ 2")
        self.assertNotIn("actual_type", d1)
        self.assertNotIn("expected_type", d1)

        d2 = {"message": 'Some error\n(cannot unify "option (list\n  nat)" and "option (list bool)")'}
        diag.annotate_types(d2)
        self.assertEqual(d2.get("type_diff"), "nat ↔ bool")
        self.assertNotIn("actual_type", d2)
        self.assertNotIn("expected_type", d2)

        for msg in (
            'Unable to unify "nat" with "bool".',
            '(cannot unify "nat" and "bool")',
            'Unable to unify "nat -> nat" with "nat -> nat".',
            '(cannot unify "nat -> nat" and "nat -> nat")',
            'Unable to apply lemma of type "A -> B" on hypothesis of type "C" (cannot unify "list nat" and "list bool").',
        ):
            d = {"message": msg}
            diag.annotate_types(d)
            self.assertNotIn("type_diff", d, msg)
            self.assertNotIn("actual_type", d, msg)
            self.assertNotIn("expected_type", d, msg)

        d_dir = {
            "message": (
                'The term "eq_refl" has type "a + 1 = a + 1" while it is expected to have type '
                '"a + 1 = a + b"\n(cannot unify "a + 1" and "a + b").'
            )
        }
        diag.annotate_types(d_dir)
        self.assertEqual(d_dir["actual_type"], "a + 1 = a + 1")
        self.assertEqual(d_dir["expected_type"], "a + 1 = a + b")
        self.assertEqual(d_dir["type_diff"], "1 → b")

    def test_subsequent_errors_suppresses_no_proof_and_decl_cascades(self):
        src = (
            "Definition broken_a : nat := true.\n"
            "Qed.\n"
            "Definition broken_b : nat := broken_a.\n"
            "Definition broken_c : nat := broken_b.\n"
            "Lemma bad_stmt : missing_ty.\n"
            "Proof. exact I. Qed.\n"
            "Lemma uses_bad_stmt : True.\n"
            "Proof. exact bad_stmt. Qed.\n"
            "Module M.\n"
            "  Definition bad_m : nat := true.\n"
            "  Definition uses_m_local := bad_m.\n"
            "End M.\n"
            "Definition uses_m_qual := M.bad_m.\n"
            "Definition self_ref : nat := self_ref.\n"
            "Definition unknown_ref : nat := truly_missing.\n"
            "Lemma indep : bool.\n"
            "Proof. exact 0. Qed.\n"
        ).encode()

        def err(line: int, col: int, message: str) -> dict:
            return {"severity": "error", "start": f"{line}:{col}", "message": message}

        diags = [
            err(1, 29, 'The term "true" has type "bool" while it is expected to have type "nat".'),
            err(2, 0, "Command not supported (No proof-editing in progress)."),
            err(3, 29, "The reference broken_a was not found in the current environment."),
            err(4, 29, "The reference broken_b was not found in the current environment."),
            err(5, 17, "The reference missing_ty was not found in the current environment."),
            err(6, 0, "Command not supported (No proof-editing in progress)."),
            err(6, 7, "Syntax error: illegal begin of vernac."),
            err(6, 16, "Command not supported (No proof-editing in progress)."),
            err(8, 13, "The variable bad_stmt was not found in the current environment."),
            err(8, 23, "(in proof uses_bad_stmt): Attempt to save an incomplete proof"),
            err(10, 28, 'The term "true" has type "bool" while it is expected to have type "nat".'),
            err(11, 29, "The reference bad_m was not found in the current environment."),
            err(13, 26, "The reference M.bad_m was not found in the current environment."),
            err(14, 29, "The reference self_ref was not found in the current environment."),
            err(15, 32, "The reference truly_missing was not found in the current environment."),
            err(17, 13, 'The term "0" has type "nat" while it is expected to have type "bool".'),
            err(17, 16, "(in proof indep): Attempt to save an incomplete proof"),
        ]
        more, omitted = recovery.subsequent_errors(src, diags, limit=10)
        self.assertEqual(omitted, 0)
        self.assertEqual(
            [e["start"] for e in more],
            ["5:17", "10:28", "14:29", "15:32", "17:13"],
        )

    def test_report_emit_flushes_stdout_before_stderr(self):
        events: list[tuple[str, str, str]] = []

        class RecordingStream:
            def __init__(self, name: str):
                self.name = name

            def write(self, text: str) -> int:
                if text:
                    events.append((self.name, "write", text))
                return len(text)

            def flush(self) -> None:
                events.append((self.name, "flush", ""))

        report = diag.Report(
            mode="probe",
            file="Example.v",
            at="3:0",
            goals="1 focused goal(s)\n  ⊢ True",
            error="goal 5 out of range",
        )
        with patch.object(sys, "stdout", RecordingStream("stdout")), patch.object(
            sys, "stderr", RecordingStream("stderr")
        ):
            report.emit()

        rendered = "".join(text for _, kind, text in events if kind == "write")
        self.assertLess(rendered.index("Example.v:3:0"), rendered.index("rocq-proof:"))
        self.assertLess(rendered.index("1 focused goal(s)"), rendered.index("rocq-proof:"))
        first_err = next(i for i, (stream, kind, _) in enumerate(events) if stream == "stderr" and kind == "write")
        self.assertEqual(events[first_err - 1], ("stdout", "flush", ""))
        self.assertEqual(events[-1], ("stderr", "flush", ""))

    def test_should_attach_signature_dedups_local_hypotheses(self):
        hyp = "f:(nat -> nat)\n\nHypothesis of the goal context."
        let_hyp = "g:(nat -> nat)\n\nConstant (let in) of the goal context."
        global_sig = "Nat.pred : nat -> nat\n\nExpands to: Constant Corelib.Init.Nat.pred"
        self.assertFalse(recovery.should_attach_signature("f", hyp, showing_goals=True))
        self.assertTrue(recovery.should_attach_signature("f", hyp, showing_goals=False))
        self.assertFalse(recovery.should_attach_signature("g", let_hyp, showing_goals=True))
        self.assertTrue(recovery.should_attach_signature("Nat.pred", global_sig, showing_goals=True))
        self.assertFalse(recovery.should_attach_signature("missing", diag.marker_text("missing"), showing_goals=False))

    def test_dedup_environment_and_report_emit_display_dedup(self):
        # Empty hypotheses leave messages untouched.
        raw_leading = 'In environment\na, b : nat\nThe term "true" has type "bool" while it is expected to have type "nat".'
        self.assertEqual(diag.dedup_environment(raw_leading, ()), raw_leading)
        raw_trailing = 'Cannot infer this placeholder of type "nat" in\nenvironment:\na, b : nat'
        self.assertEqual(diag.dedup_environment(raw_trailing, []), raw_trailing)

        # Wrapped multi-line names, multi-line types, let bindings, and batch headers.
        hyps = [
            ", ".join(f"a{i}" for i in range(1, 21)) + " : nat",
            "H : forall x y : nat, x + y = y + x",
            "k := fun x : nat => x + 1 : nat -> nat",
        ]
        lsp_msg = (
            "In environment\n"
            "a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,\n"
            "a18, a19, a20 : nat\n"
            "H :\n"
            "  forall x y : nat,\n"
            "  x + y = y + x\n"
            "k :=\n"
            "  fun x : nat => x + 1\n"
            "  : nat -> nat\n"
            'The term "true" has type "bool" while it is expected to have type "nat".'
        )
        self.assertEqual(
            diag.dedup_environment(lsp_msg, hyps),
            'The term "true" has type "bool" while it is expected to have type "nat".',
        )

        batch_msg = 'File "Example.v", line 5, characters 8-12:\nError:\n' + lsp_msg
        self.assertEqual(
            diag.dedup_environment(batch_msg, hyps),
            'File "Example.v", line 5, characters 8-12:\nError:\n'
            'The term "true" has type "bool" while it is expected to have type "nat".',
        )

        batch_same_line = (
            'File "Example.v", line 4, characters 8-9:\n'
            "Error: In environment\n"
            "a1, a2 : nat\n"
            'Unable to unify "a1 = a2" with "a2 = a1".'
        )
        self.assertEqual(
            diag.dedup_environment(batch_same_line, ["a1, a2 : nat"]),
            'File "Example.v", line 4, characters 8-9:\n'
            'Error: Unable to unify "a1 = a2" with "a2 = a1".',
        )

        colon_msg = (
            "In environment:\n"
            "a1, a2 : nat\n"
            "Could not find an instance for the following existential variables:\n"
            "?x : nat"
        )
        self.assertEqual(
            diag.dedup_environment(colon_msg, ["a1 : nat", "a2 : nat"]),
            "Could not find an instance for the following existential variables:\n?x : nat",
        )

        # Partial group filtering, extra inner binders, and shadowed binders with differing type/value.
        shadow_msg = (
            "In environment\n"
            "a1, a2, i : nat\n"
            "a3 : bool\n"
            "k := fun x : nat => x + 2 : nat -> nat\n"
            "k2 : nat\n"
            "z : bool\n"
            "w := 0 : nat\n"
            'The term "true" has type "bool" while it is expected to have type "nat".'
        )
        self.assertEqual(
            diag.dedup_environment(shadow_msg, [*hyps, "k2 := 1 : nat"]),
            "In environment\n"
            "i : nat\n"
            "a3 : bool\n"
            "k := fun x : nat => x + 2 : nat -> nat\n"
            "k2 : nat\n"
            "z : bool\n"
            "w := 0 : nat\n"
            'The term "true" has type "bool" while it is expected to have type "nat".',
        )

        # Mid-message In environment (recursive definition) keeps inner f and n, drops goal hyps.
        rec_msg = (
            "Recursive definition of f is ill-formed.\n"
            "In environment\n"
            "a1, a2 : nat\n"
            "f : nat -> nat\n"
            "n : nat\n"
            'Recursive call to f has principal argument equal to "n".'
        )
        self.assertEqual(
            diag.dedup_environment(rec_msg, ["a1, a2 : nat"]),
            "Recursive definition of f is ill-formed.\n"
            "In environment\n"
            "f : nat -> nat\n"
            "n : nat\n"
            'Recursive call to f has principal argument equal to "n".',
        )

        # Trailing `in environment:` variants (same line, split `in\nenvironment:`, own line, multi-bullet).
        self.assertEqual(
            diag.dedup_environment(raw_trailing, ["a, b : nat"]),
            'Cannot infer this placeholder of type "nat"',
        )
        self.assertEqual(
            diag.dedup_environment('Could not find an instance for "C nat" in environment:\na, b : nat\n', ["a, b : nat"]),
            'Could not find an instance for "C nat"',
        )
        self.assertEqual(
            diag.dedup_environment('Cannot infer this placeholder of type "0 = 0"\nin environment:\na, b : nat', ["a, b : nat"]),
            'Cannot infer this placeholder of type "0 = 0"',
        )
        self.assertEqual(
            diag.dedup_environment(
                'Cannot infer this placeholder of type "nat" in\nenvironment:\na, b, i : nat',
                ["a, b : nat"],
            ),
            'Cannot infer this placeholder of type "nat" in\nenvironment:\ni : nat',
        )
        multi_bullet = (
            "More precisely:\n"
            '- ?n: Cannot infer this placeholder of type "nat" in\n'
            "  environment:\n"
            "  a, b, i : nat\n"
            '- ?m: Cannot infer this placeholder of type "bool" in\n'
            "  environment:\n"
            "  a, b : nat"
        )
        self.assertEqual(
            diag.dedup_environment(multi_bullet, ["a, b : nat"]),
            "More precisely:\n"
            '- ?n: Cannot infer this placeholder of type "nat" in\n'
            "  environment:\n"
            "  i : nat\n"
            '- ?m: Cannot infer this placeholder of type "bool"',
        )

        # Leading In environment with no trailing error body is not erased.
        self.assertEqual(diag.dedup_environment("In environment\nx : nat", ["x : nat"]), "In environment\nx : nat")

        # parse_show_goals joins wrapped grouped hypothesis lines.
        wrapped_show = (
            "1 goal\n  \n"
            "  a1, a2, a3,\n"
            "  a4, a5 : nat\n"
            "  k :=\n"
            "    1 + 2 : nat\n"
            "  ============================\n"
            "  nat\n"
        )
        self.assertEqual(
            diag.parse_show_goals(wrapped_show),
            (["a1, a2, a3, a4, a5 : nat", "k := 1 + 2 : nat"], ["nat"]),
        )

        # Report.emit() deduplicates at display time without mutating diagnostic['message'] and avoids truncation.
        many_names = ", ".join(f"h{i}" for i in range(1, 200))
        huge_msg = (
            'File "Example.v", line 5, characters 8-12:\nError:\nIn environment\n'
            f"{many_names} : nat\n"
            'The term "true" has type "bool" while it is expected to have type "nat".'
        )
        self.assertGreater(len(huge_msg), 980)
        diagnostic = {"severity": "error", "message": huge_msg}
        diag.annotate_types(diagnostic)
        report = diag.Report(
            mode="check",
            file="Example.v",
            diagnostics=[diagnostic],
            goals=f"1 goal\n  \n  {many_names} : nat\n  ============================\n  nat\n",
        )
        out_buf, err_buf = io.StringIO(), io.StringIO()
        with patch.object(sys, "stdout", out_buf), patch.object(sys, "stderr", err_buf):
            report.emit()
        self.assertEqual(diagnostic["message"], huge_msg)
        self.assertNotIn("In environment", err_buf.getvalue())
        self.assertNotIn("…", err_buf.getvalue())
        self.assertIn('The term "true" has type "bool"', err_buf.getvalue())
        self.assertIn("type diff: bool → nat", err_buf.getvalue())

        no_goal_report = diag.Report(mode="check", file="Example.v", diagnostics=[{"severity": "error", "message": raw_leading}])
        out_buf2, err_buf2 = io.StringIO(), io.StringIO()
        with patch.object(sys, "stdout", out_buf2), patch.object(sys, "stderr", err_buf2):
            no_goal_report.emit()
        self.assertIn("In environment", err_buf2.getvalue())

    def test_report_emit_bounds_probe_outputs_independently(self):
        long_a = "HEAD_A " + ("a" * 1200) + " TAIL_A"
        long_b = "HEAD_B " + ("b" * 1200) + " TAIL_B"
        report = diag.Report(
            mode="probe",
            file="Example.v",
            outputs=[long_a, "", "nat\n     : Set", long_b, "bool\n     : Set"],
        )
        out_buf, err_buf = io.StringIO(), io.StringIO()
        with patch.object(sys, "stdout", out_buf), patch.object(sys, "stderr", err_buf):
            report.emit()
        rendered = out_buf.getvalue()
        parts = rendered.strip().split("\n\n")
        self.assertEqual(len(parts), 4)
        self.assertTrue(parts[0].startswith("HEAD_A ") and parts[0].endswith(" TAIL_A"))
        self.assertIn("…", parts[0])
        self.assertEqual(parts[1], "nat\n     : Set")
        self.assertTrue(parts[2].startswith("HEAD_B ") and parts[2].endswith(" TAIL_B"))
        self.assertIn("…", parts[2])
        self.assertEqual(parts[3], "bool\n     : Set")

        empty_report = diag.Report(mode="probe", file="Example.v", outputs=[""])
        empty_out = io.StringIO()
        with patch.object(sys, "stdout", empty_out):
            empty_report.emit()
        self.assertEqual(empty_out.getvalue(), "")

    def test_clean_command_error_and_read_trials_strip_synthetic_locations(self):
        marker = "RocqProofDeadBeef0123"
        raw_err = (
            f'File "./{marker}.v", line 12, characters 20-25:\n'
            "Error: The reference missing_tac was not found in the current environment.\n"
        )
        self.assertEqual(
            diag.clean_command_error(raw_err, marker),
            "Error: The reference missing_tac was not found in the current environment.",
        )
        syntax_only = (
            f'File "./{marker}.v", line 8, characters 4-9:\n'
            "Syntax error: [ltac_expr] expected after 'exact'.\n"
        )
        self.assertEqual(
            diag.clean_command_error(syntax_only, marker),
            "Syntax error: [ltac_expr] expected after 'exact'.",
        )
        self.assertEqual(diag.clean_command_error("   ", marker), "command failed")

        steps = [diag.Trial("exact", "exact")]
        trial_failed = (
            f"{diag.marker_text(marker + 'Evars')}\nNo existential variables.\n"
            f"{diag.marker_text(marker + 'Step')}\n"
            + raw_err
        )
        _, res_failed = diag.read_trials(trial_failed, steps, marker, failed=True, timeout=False)
        self.assertEqual(len(res_failed), 1)
        self.assertEqual(res_failed[0].status, "failed")
        self.assertEqual(
            res_failed[0].message,
            "Error: The reference missing_tac was not found in the current environment.",
        )
        self.assertNotIn(marker, res_failed[0].message)
        self.assertNotIn('File "./', res_failed[0].message)

        trial_timeout = (
            f"{diag.marker_text(marker + 'Evars')}\nNo existential variables.\n"
            f"{diag.marker_text(marker + 'Step')}\n"
            "timeout after 1.0s\n"
        )
        _, res_timeout = diag.read_trials(trial_timeout, steps, marker, failed=True, timeout=True)
        self.assertEqual(len(res_timeout), 1)
        self.assertEqual(res_timeout[0].status, "timeout")
        self.assertEqual(res_timeout[0].message, "timeout after 1.0s")

    def test_dedup_environment_alpha_canonicalization(self):
        # Dependent forall/fun/exists/implicit binders match up to alpha-renaming.
        hyps = [
            "Hdep : forall (m : nat) (a : Arr m n), f m a = g m a",
            "Hfun := fun (x : nat) (y : Vec x) => h x y : forall x : nat, Vec x -> nat",
            "Hex : exists (x : nat) (y : nat), x + y = n",
            "Himp : forall {A : Type} (x y : A), x = y",
            "Hshad : forall x : nat, (fun x : bool => x) true = true -> x = 0",
            "Houter : forall (x : P x), Q x",
            "Hqual : forall add : nat, Nat.add add 0 = add",
            "Hproj : forall fld : nat, r.(fld) = fld",
            "Hpair : (fun x : nat => x, x) = p",
            "Hlet : forall x : nat, let x : nat := 1 in x = 1",
        ]
        env_msg = (
            "In environment\n"
            "Hdep : forall (m0 : nat) (a0 : Arr m0 n), f m0 a0 = g m0 a0\n"
            "Hfun := fun (x0 : nat) (y0 : Vec x0) => h x0 y0 : forall x1 : nat, Vec x1 -> nat\n"
            "Hex : exists (a : nat) (b : nat), a + b = n\n"
            "Himp : forall {B : Type} (u v : B), u = v\n"
            "Hshad : forall a : nat, (fun b : bool => b) true = true -> a = 0\n"
            "Houter : forall (x0 : P x), Q x0\n"
            "Hqual : forall k : nat, Nat.add k 0 = k\n"
            "Hproj : forall k : nat, r.(fld) = k\n"
            "Hpair : (fun y : nat => y, x) = p\n"
            "Hlet : forall x0 : nat, let y : nat := 1 in y = 1\n"
            'The term "true" has type "bool" while it is expected to have type "nat".'
        )
        self.assertEqual(
            diag.dedup_environment(env_msg, hyps),
            'The term "true" has type "bool" while it is expected to have type "nat".',
        )

        # No false positives when binder types, free variables, variable order, or shadowing differ.
        non_matches = [
            "Hdep : forall (m0 : bool) (a0 : Arr m0 n), f m0 a0 = g m0 a0",
            "Hdep : forall (m0 : nat) (a0 : Arr m0 k), f m0 a0 = g m0 a0",
            "Hdep : forall (m0 : nat) (a0 : Arr m0 n), f a0 m0 = g m0 a0",
            "Houter : forall (x0 : P x0), Q x0",
            "Hshad : forall a : nat, (fun b : bool => a) true = true -> a = 0",
            "Hproj : forall k : nat, r.(k) = k",
            "Hpair : (fun y : nat => y, y) = p",
            "Hlet : forall x0 : nat, let y : nat := 1 in x0 = 1",
        ]
        for binding in non_matches:
            with self.subTest(binding=binding):
                msg = f"In environment\n{binding}\nError body."
                self.assertEqual(diag.dedup_environment(msg, hyps), msg)

    def test_type_difference_balances_delimiters_and_avoids_dangling_ops(self):
        # Unbalanced prefix/suffix trims back off so both sides have balanced ()[]{}.
        self.assertEqual(
            diag.type_difference("((?x0 ⊑ ?x0) * A)", "((lo, false) ⊑ B)"),
            "(?x0 ⊑ ?x0) * A → (lo, false) ⊑ B",
        )
        self.assertEqual(
            diag.type_difference("F (pos (cap U) (dropI (e lo)))", "F (pos (cap V) (?e lo))"),
            "(cap U) (dropI (e lo)) → (cap V) (?e lo)",
        )
        self.assertEqual(
            diag.type_difference("F (pos (cap U) (dropI (e lo)))", "F (other (?e lo))"),
            "pos (cap U) (dropI (e lo)) → other (?e lo)",
        )
        self.assertEqual(diag.type_difference("((a b))", "((a) b)"), "(a b) → (a) b")
        self.assertEqual(diag.type_difference("f (a) (b)", "f (a b)"), "(a) (b) → (a b)")
        self.assertEqual(diag.type_difference("g [a; (b c)]", "g [a; (d) c]"), "(b c) → (d) c")
        self.assertEqual(diag.type_difference("h {x : nat | P x}", "h {x : nat | Q x}"), "P → Q")

        # Dangling trailing arrows/infix operators back off cleanly.
        self.assertEqual(diag.type_difference("A -> B", "B"), "A -> B → B")
        self.assertEqual(diag.type_difference("nat -> bool", "list bool"), "nat -> bool → list bool")
        self.assertEqual(diag.type_difference("nat -> bool -> nat", "nat -> nat"), "bool -> nat → nat")
        self.assertEqual(diag.type_difference("f (A -> B)", "f (C B)"), "A -> B → C B")
        self.assertEqual(diag.type_difference("a + b", "b"), "a + b → b")

        # Pure operator differences and balanced minimal diffs stay concise.
        self.assertEqual(diag.type_difference("A -> B", "A <-> B"), "-> → <->")
        self.assertEqual(diag.type_difference("a + b", "a * b"), "+ → *")
        self.assertEqual(diag.type_difference("option (list nat)", "option (list bool)"), "nat → bool")
        self.assertEqual(diag.type_difference("a + 1 = b + 2", "a + 2 = b + 2"), "1 → 2")

        # Unify annotation drops full-string repeats when backoff reaches 0 shared tokens.
        d_full = {"message": 'Unable to unify "nat -> bool" with "list bool".'}
        diag.annotate_types(d_full)
        self.assertNotIn("type_diff", d_full)
        d_nested = {"message": 'Unable to unify "F (nat -> bool)" with "F (list bool)".'}
        diag.annotate_types(d_nested)
        self.assertEqual(d_nested.get("type_diff"), "nat -> bool ↔ list bool")

    def test_report_phase_preserves_first_timeout_phase(self):
        report = diag.Report(mode="check", file="A.v", profile={})
        with self.assertRaises(diag.RocqTimeout):
            with report.phase("compile"):
                raise diag.RocqTimeout("compile timed out")
        self.assertEqual(report.timeout_phase, "compile")

        with self.assertRaises(diag.RocqTimeout):
            with report.phase("explain"):
                raise diag.RocqTimeout("explain timed out")
        self.assertEqual(report.timeout_phase, "compile")
        self.assertIn("compile", report.profile)
        self.assertIn("explain", report.profile)

        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(sys, "stdout", stdout), patch.object(sys, "stderr", stderr):
            report.emit()
        self.assertIn("timeout during compile", stderr.getvalue())
        self.assertNotIn("timeout during explain", stderr.getvalue())

        fresh = diag.Report(mode="probe", file="A.v")
        with self.assertRaises(diag.RocqTimeout):
            with fresh.phase("explain"):
                raise diag.RocqTimeout("explain timed out")
        self.assertEqual(fresh.timeout_phase, "explain")

    def test_render_goals_compacts_oversized_hypotheses_only(self):
        big_body = "{| " + "; ".join(f"f{i} := {i}" for i in range(150)) + " |}"
        self.assertGreater(len(big_body), 200)
        let_hyp = f"r := {big_body} : MyRec"
        big_concl = "P " + "x " * 400 + "= true"
        rendered = diag.render_goals([let_hyp], [big_concl])
        expected_body = f"{big_body[:80].rstrip()} … {big_body[-40:].lstrip()}"
        self.assertEqual(
            rendered,
            f"1 focused goal(s)\n  r := {expected_body} : MyRec\n  ⊢ {big_concl}",
        )

        # `forall` binder `:` inside the type does not hijack the `val : typ` split.
        forall_let = f"f := {big_body} : forall x : nat, P x"
        self.assertEqual(
            diag.render_goals([forall_let], ["True"]),
            f"1 focused goal(s)\n  f := {expected_body} : forall x : nat, P x\n  ⊢ True",
        )

        # Oversized type on a `:=` hypothesis is compacted while short body stays verbatim.
        big_type = " -> ".join(f"T{i}" for i in range(100))
        self.assertGreater(len(big_type), 400)
        big_type_hyp = f"g := short_val : {big_type}"
        rendered_big_type = diag.render_goals([big_type_hyp], ["True"])
        self.assertIn("  g := short_val : ", rendered_big_type)
        self.assertIn(" … ", rendered_big_type)
        self.assertLess(len(rendered_big_type), len(big_type_hyp))

        # Non-`:=` hypotheses exceeding 600 chars compact to head 260 + ` … ` + tail 260.
        big_plain = "H : " + " -> ".join(f"P{i}" for i in range(150))
        self.assertGreater(len(big_plain), 600)
        self.assertEqual(
            diag.render_goals([big_plain], ["True"]),
            f"1 focused goal(s)\n  {big_plain[:260].rstrip()} … {big_plain[-260:].lstrip()}\n  ⊢ True",
        )

        # Ordinary hypotheses (including boundary lengths and `:=` inside a `:` type) stay verbatim.
        boundary_let = f"b := {'a' * 200} : {'T' * 400}"
        boundary_plain = "H : " + "b" * 596
        let_in_type = "Hlet : let r := {| a := " + "x" * 250 + " |} in r = r"
        self.assertEqual(len(boundary_plain), 600)
        self.assertEqual(
            diag.render_goals([boundary_let, boundary_plain, let_in_type], ["True"]),
            f"1 focused goal(s)\n  {boundary_let}\n  {boundary_plain}\n  {let_in_type}\n  ⊢ True",
        )

        # Explicit `render_selected_goals` keeps unabridged bodies.
        selected = diag.render_selected_goals(1, [(1, [let_hyp, big_plain], "True")])
        self.assertIn(f"  {let_hyp}\n", selected)
        self.assertIn(f"  {big_plain}\n", selected)

        # Report.emit dedups raw hypotheses before compacting them for goal rendering.
        show_out = f"1 goal\n\n  {let_hyp}\n============================\n  True"
        report = diag.Report(
            mode="check",
            file="A.v",
            diagnostics=[{"severity": "error", "message": f"In environment\n{let_hyp}\nError body."}],
            goals=show_out,
        )
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(sys, "stdout", stdout), patch.object(sys, "stderr", stderr):
            report.emit()
        self.assertEqual(stderr.getvalue().strip(), "Error body.")
        self.assertIn(f"  r := {expected_body} : MyRec", stdout.getvalue())
        self.assertNotIn(big_body, stdout.getvalue())

    def test_type_difference_treats_evars_as_single_token(self):
        self.assertEqual(
            diag.type_difference(
                "run ?q (run f s) = run ?q (run f s)",
                "run ?q (run f s) = run ?p s",
            ),
            "?q (run f s) → ?p s",
        )
        self.assertEqual(diag.type_difference("f ?x", "f ?y"), "?x → ?y")
        self.assertEqual(diag.type_difference("f ?x' 0", "f ?y' 0"), "?x' → ?y'")
        self.assertEqual(diag.type_difference("g (?x0 + 1)", "g (?x1 + 1)"), "?x0 → ?x1")
        d = {"message": 'Unable to unify "run ?q (run f s)" with "run ?p s".'}
        diag.annotate_types(d)
        self.assertEqual(d.get("type_diff"), "?q (run f s) ↔ ?p s")

    def test_dedup_environment_normalizes_let_value_outer_parens(self):
        goal_hyp = "h := (a.1; leq_pred' (leq_trans p b.2)) : Ord n : Ord n"
        err_paren = "h := ((a.1; leq_pred' (leq_trans p b.2)) : Ord n) : Ord n"
        self.assertEqual(
            diag.dedup_environment(f"In environment\n{err_paren}\nError body.", [goal_hyp]),
            "Error body.",
        )
        self.assertEqual(
            diag.dedup_environment(f"In environment\n{goal_hyp}\nError body.", [err_paren]),
            "Error body.",
        )
        self.assertEqual(
            diag.dedup_environment(
                "In environment\nk := ((x + 1)) : nat\nError body.",
                ["k := x + 1 : nat"],
            ),
            "Error body.",
        )
        self.assertEqual(
            diag.dedup_environment(
                "In environment\nHfun := (fun (x0 : nat) => f x0) : forall y : nat, P x y\nError body.",
                ["Hfun := fun (x : nat) => f x : forall z : nat, P x z"],
            ),
            "Error body.",
        )

        # Distinct values, distinct types, non-`:=` bindings, and binder/free pairs stay distinct.
        non_matches = [
            ("h := ((a.1; leq_pred' (leq_trans q b.2)) : Ord n) : Ord n", [goal_hyp]),
            ("h := ((a.1; leq_pred' (leq_trans p b.2)) : Ord n) : Ord m", [goal_hyp]),
            ("H : (x = y)", ["H : x = y"]),
            (
                "Hpair := (fun y : nat => y, y) : (nat -> nat) * nat",
                ["Hpair := (fun x : nat => x, x) : (nat -> nat) * nat"],
            ),
        ]
        for binding, hyps in non_matches:
            with self.subTest(binding=binding):
                msg = f"In environment\n{binding}\nError body."
                self.assertEqual(diag.dedup_environment(msg, hyps), msg)

    def test_read_trials_cleans_pre_trial_and_post_end_failures(self):
        marker = "RocqProofDeadBeef0123"
        steps = [diag.Trial("reflexivity", "reflexivity")]
        pre_trial_err = (
            f"{diag.marker_text(marker + 'Evars')}\n"
            f'File "./{marker}.v", line 5, characters 0-18:\n'
            "Error: This command requires an open proof.\n"
        )
        with self.assertRaises(diag.ProofError) as ctx:
            diag.read_trials(pre_trial_err, steps, marker, failed=True, timeout=False)
        self.assertEqual(str(ctx.exception), "Error: This command requires an open proof.")
        self.assertIn("This command requires an open proof", str(ctx.exception))
        self.assertNotIn(marker, str(ctx.exception))
        self.assertNotIn('File "./', str(ctx.exception))

        post_end_err = (
            f"{diag.marker_text(marker + 'Evars')}\nNo existential variables.\n"
            f"{diag.marker_text(marker + 'Step')}\n"
            f"{diag.marker_text(marker + 'Goals')}\nNo more goals.\n"
            f"{diag.marker_text(marker + 'Evars')}\nNo existential variables.\n"
            f"{diag.marker_text(marker + 'End')}\n"
            f'File "./{marker}.v", line 19, characters 0-5:\n'
            "Error: Unexpected trailing command failure.\n"
        )
        with self.assertRaises(diag.ProofError) as ctx:
            diag.read_trials(post_end_err, steps, marker, failed=True, timeout=False)
        self.assertEqual(str(ctx.exception), "Error: Unexpected trailing command failure.")
        self.assertNotIn(marker, str(ctx.exception))

        with self.assertRaises(diag.ProofError) as ctx:
            diag.read_trials("   ", steps, marker, failed=True, timeout=False)
        self.assertEqual(str(ctx.exception), "trial batch failed before the first tactic")

    def test_failure_offset_handles_unclosed_scopes_at_eof(self):
        data = b"Module Foo.\nDefinition x := 1.\n"
        eof = diag.location(data, len(data))
        messages = (
            "Error: The section S needs to be closed.",
            "Error: The module Foo needs to be closed.",
            "Error: The module type T needs to be closed.",
            "Error: The section S and module Foo need to be closed.",
            "Error: The section C, module B and module A need to be closed.",
            "Error: The section S and module type T need to be closed.",
        )
        for message in messages:
            with self.subTest(message=message):
                self.assertTrue(diag.is_eof_diagnostic(message))
                report = diag.Report("check", "Example.v")
                result = diag.Compilation(1, message + "\n", [])
                self.assertEqual(diag.failure_offset(data, result, report), len(data))
                self.assertEqual(report.diagnostics[-1]["start"], eof)
                self.assertEqual(report.diagnostics[-1]["end"], eof)

        self.assertTrue(diag.is_eof_diagnostic("Error: There are pending proofs in file Example.v: L."))
        unknown = "Error: Unexpected positionless failure."
        self.assertFalse(diag.is_eof_diagnostic(unknown))
        with self.assertRaises(diag.ProofError) as ctx:
            diag.failure_offset(data, diag.Compilation(1, unknown, []), diag.Report("check", "Example.v"))
        self.assertEqual(str(ctx.exception), "no source position in diagnostic; use probe FILE.v:LINE[:BYTE]")

    def test_type_difference_preserves_universe_instance_delimiters(self):
        self.assertEqual(
            diag.type_difference("BiInv@{U1 U2} (A = B)", "BiInv@{U3 U4} ?A"),
            "@{U1 U2} (A = B) → @{U3 U4} ?A",
        )
        self.assertEqual(
            diag.type_difference("BiInv@{U1 U2} A", "BiInv@{U3 U4} B"),
            "@{U1 U2} A → @{U3 U4} B",
        )
        self.assertEqual(
            diag.type_difference("BiInv@{U1 U2} A", "BiInv@{U1 U3} B"),
            "@{U1 U2} A → @{U1 U3} B",
        )
        self.assertEqual(
            diag.type_difference("f A@{U1 U2}", "f B@{U3 U2}"),
            "A@{U1 U2} → B@{U3 U2}",
        )
        self.assertEqual(
            diag.type_difference("Type@{u}", "Type@{v} -> Type@{v}"),
            "@{u} → @{v} -> Type@{v}",
        )
        self.assertEqual(
            diag.type_difference("BiInv@{U1 U2} A", "BiInv@{U1 U3} A"),
            "U2 → U3",
        )
        # Universe levels inside @{...} stay distinct from bound term variables and let-binding colons.
        self.assertEqual(
            diag.dedup_environment(
                "In environment\nH : forall (u : Type), Foo@{u} u\nError body.",
                ["H : forall (v : Type), Foo@{u} v"],
            ),
            "Error body.",
        )
        self.assertEqual(
            diag.dedup_environment(
                "In environment\nh := (Foo@{u v}) : Type@{u}\nError body.",
                ["h := Foo@{u v} : Type@{u}"],
            ),
            "Error body.",
        )

    def test_compact_diagnostic_universes_and_annotate_types(self):
        univ_a = " ".join(["u", *(f"u{i}" for i in range(60))])
        univ_b = " ".join(["v", *(f"v{i}" for i in range(60))])
        wrapped_a = "\n".join(univ_a[i:i + 72] for i in range(0, len(univ_a), 72))
        wrapped_b = "\n".join(univ_b[i:i + 72] for i in range(0, len(univ_b), 72))

        # Non-universe mismatch compacts verbose @{...} in display, type_diff, concise_error, clean_command_error.
        mismatch = (
            'Error: The term "t" has type '
            f'"Foo@{{{wrapped_a}}} nat" while it is expected to have type '
            f'"Foo@{{{wrapped_b}}} bool".'
        )
        compacted = diag.compact_diagnostic_universes(mismatch)
        self.assertIn('"Foo@{...} nat"', compacted)
        self.assertIn('"Foo@{...} bool"', compacted)
        self.assertNotIn("u50", compacted)
        self.assertNotIn("v50", compacted)

        d_mis = {"message": mismatch}
        diag.annotate_types(d_mis)
        self.assertEqual(d_mis["type_diff"], "nat → bool")

        concise = diag.concise_error(mismatch)
        self.assertEqual(
            concise,
            'Error: The term "t" has type "Foo@{...} nat" while it is expected to have type "Foo@{...} bool".',
        )
        self.assertNotIn("…", concise)

        marker = "RocqProofDeadBeef9999"
        raw_cmd = f'File "./{marker}.v", line 3, characters 0-4:\n{mismatch}\n'
        self.assertIn("Foo@{...} nat", diag.clean_command_error(raw_cmd, marker))
        self.assertNotIn("u50", diag.clean_command_error(raw_cmd, marker))
        self.assertIn("u50", diag.clean_command_error(raw_cmd, marker, compact_universes=False))
        self.assertNotIn("@{...}", diag.clean_command_error(raw_cmd, marker, compact_universes=False))

        # Report.emit runs dedup_environment BEFORE universe compaction so raw hyp matching stays exact.
        env_msg = (
            "In environment\n"
            f"Hdup : Foo@{{{univ_a}}} nat\n"
            f"Hkeep : Bar@{{{univ_b}}} bool\n"
            f"{mismatch}"
        )
        report = diag.Report(
            mode="check",
            file="Example.v",
            diagnostics=[{"severity": "error", "message": env_msg, "type_diff": "nat → bool"}],
            goals=f"1 goal\n\n  Hdup : Foo@{{{univ_a}}} nat\n============================\n  Foo@{{{univ_b}}} bool",
        )
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(sys, "stdout", stdout), patch.object(sys, "stderr", stderr):
            report.emit()
        emitted_err = stderr.getvalue()
        self.assertNotIn("Hdup", emitted_err)
        self.assertIn("Hkeep : Bar@{...} bool", emitted_err)
        self.assertIn('has type "Foo@{...} nat"', emitted_err)
        self.assertNotIn("u50", emitted_err)

        # Non-universe Unable to unify and Unable to apply iff also compact verbose universes in type_diff.
        d_unify = {"message": f'Error: Unable to unify "Foo@{{{univ_a}}} nat" with "Foo@{{{univ_b}}} bool".'}
        diag.annotate_types(d_unify)
        self.assertEqual(d_unify.get("type_diff"), "nat ↔ bool")
        d_iff = {
            "message": (
                f'Error: Unable to apply lemma of type "Foo@{{{univ_a}}} nat <-> Bar@{{{univ_a}}} bool" '
                f'on hypothesis of type "Foo@{{{univ_b}}} bool".'
            )
        }
        diag.annotate_types(d_iff)
        self.assertEqual(d_iff.get("type_diff"), "bool → nat")

        # Real Universe inconsistency stays 100% verbatim across all helpers.
        inconsistency = (
            f'Error: Universe inconsistency: Cannot enforce u50 < v50 in '
            f'has type "Foo@{{{univ_a}}} nat" while it is expected to have type "Foo@{{{univ_b}}} bool".'
        )
        self.assertEqual(diag.compact_diagnostic_universes(inconsistency), inconsistency)
        d_inc = {"message": inconsistency}
        diag.annotate_types(d_inc)
        self.assertIn("u50", d_inc["type_diff"])
        self.assertNotIn("@{...}", d_inc["type_diff"])
        self.assertNotIn("@{...}", diag.concise_error(inconsistency))
        self.assertEqual(
            diag.clean_command_error(f'File "./{marker}.v", line 1, characters 0-1:\n{inconsistency}\n', marker),
            inconsistency,
        )

        # Pure universe-level mismatches (same compacted form, different raw terms) stay 100% verbatim.
        univ_a_one = " ".join(["u", *(f"u{i}" for i in range(59)), "u59"])
        univ_b_one = " ".join(["u", *(f"u{i}" for i in range(59)), "v59"])
        pure_cases = (
            (
                f'Error: The term "t" has type "Foo@{{{wrapped_a}}} nat" '
                f'while it is expected to have type "Foo@{{{univ_b}}} nat".',
                "u50",
            ),
            (
                f'Error: The term "t" has type "Foo@{{{univ_a_one}}} nat" '
                f'while it is expected to have type "Foo@{{{univ_b_one}}} nat".',
                "u59 → v59",
            ),
            (
                f'Error: Unable to unify "Foo@{{{univ_a_one}}} nat" with "Foo@{{{univ_b_one}}} nat".',
                "u59 ↔ v59",
            ),
            (
                f'Error: The term "t" has type "A" while it is expected to have type "B" '
                f'(cannot unify "Foo@{{{univ_a_one}}}" and "Foo@{{{univ_b_one}}}").',
                "A → B",
            ),
            (
                f'Error: Unable to apply lemma of type "Foo@{{{univ_a_one}}} <-> Bar" '
                f'on hypothesis of type "Foo@{{{univ_b_one}}}".',
                "v59 → u59",
            ),
            (
                f'Error: Unable to apply lemma of type "Foo@{{{univ_a_one}}}" '
                f'on hypothesis of type "Foo@{{{univ_b_one}}}".',
                None,
            ),
        )
        for msg, expected_diff in pure_cases:
            with self.subTest(msg=msg[:60]):
                self.assertEqual(diag.compact_diagnostic_universes(msg), msg)
                self.assertNotIn("@{...}", diag.concise_error(msg))
                self.assertEqual(
                    diag.clean_command_error(f'File "./{marker}.v", line 1, characters 0-1:\n{msg}\n', marker),
                    msg,
                )
                d = {"message": msg}
                diag.annotate_types(d)
                if expected_diff is not None:
                    self.assertIn(expected_diff, d["type_diff"])
                    self.assertNotIn("@{...}", d["type_diff"])

        # Short universe lists (<=40 chars and <=4 tokens) stay untouched.
        short = 'Error: The term "t" has type "Foo@{u0 u1} nat" while it is expected to have type "Foo@{v0 v1} bool".'
        self.assertEqual(diag.compact_diagnostic_universes(short), short)

    def test_type_difference_asymmetric_infix_and_dangling_prefix(self):
        # Asymmetric prefix-overlap across top-level infix operators backs off to structural boundaries.
        self.assertEqual(
            diag.type_difference("Full a t c r -> Full a t c s", "Full a t c s"),
            "Full a t c r -> Full a t c s → Full a t c s",
        )
        self.assertEqual(
            diag.type_difference("Full a t c s", "Full a t c r -> Full a t c s"),
            "Full a t c s → Full a t c r -> Full a t c s",
        )
        self.assertEqual(
            diag.type_difference("F (Full a t c r -> Full a t c s)", "F (Full a t c s)"),
            "Full a t c r -> Full a t c s → Full a t c s",
        )
        self.assertEqual(
            diag.type_difference("H -> Full a t c r -> Full a t c s", "H -> Full a t c s"),
            "Full a t c r -> Full a t c s → Full a t c s",
        )
        self.assertEqual(
            diag.type_difference("Full a t c r -> Full a t c s -> Z", "Full a t c s -> Z"),
            "Full a t c r -> Full a t c s → Full a t c s",
        )
        self.assertEqual(
            diag.type_difference("F (Full a (b r) -> Full a (b s))", "F (Full a (b s))"),
            "Full a (b r) -> Full a (b s) → Full a (b s)",
        )

        # Dangling leading infix operators back off cleanly.
        self.assertEqual(diag.type_difference("nat -> nat", "nat"), "nat -> nat → nat")
        self.assertEqual(diag.type_difference("Full a -> Full a", "Full a"), "Full a -> Full a → Full a")
        self.assertEqual(
            diag.type_difference("H -> Full a -> Full a", "H -> Full a"),
            "Full a -> Full a → Full a",
        )
        self.assertEqual(diag.type_difference("f (B -> A)", "f (B C)"), "B -> A → B C")
        self.assertEqual(diag.type_difference("a + b", "a"), "a + b → a")
        self.assertEqual(diag.type_difference("A -> B", "A -> B -> C"), "B → B -> C")

        # Non-infix extra arguments remain concise.
        self.assertEqual(diag.type_difference("f (a + b) c", "f c"), "(a + b) → ∅")
        self.assertEqual(diag.type_difference("f a b", "f a"), "b → ∅")

        # Unify annotation drops full-string repeats when asymmetric backoff reaches 0 shared tokens.
        d_top = {"message": 'Unable to unify "Full a t c r -> Full a t c s" with "Full a t c s".'}
        diag.annotate_types(d_top)
        self.assertNotIn("type_diff", d_top)
        d_inner = {"message": 'Unable to unify "F (Full a t c r -> Full a t c s)" with "F (Full a t c s)".'}
        diag.annotate_types(d_inner)
        self.assertEqual(d_inner.get("type_diff"), "Full a t c r -> Full a t c s ↔ Full a t c s")

    def test_bounded_output_and_universe_constraints(self):
        # bounded() keeps its 980-char (300 head + 640 tail) contract for error diagnostics.
        raw_err = "PREFIX " + ("x" * 600) + " MIDDLE " + ("y" * 600) + " Error: tail_reason"
        b_err = diag.bounded(raw_err)
        self.assertEqual(b_err, raw_err[:300] + "\n…\n" + raw_err[-640:])

        # Oversized multi-line (* ... |= ... *) constraints summarize independently so the type survives.
        header_vars = " ".join(f"Top.{i}" for i in range(60))
        self.assertGreater(len(header_vars), 240)
        constraint_lines = [
            f"(* {header_vars} |=",
            *(f"   Top.{i} <= Top.{i + 1}" for i in range(60)),
            "   Top.60 <= Top.61 *)",
        ]
        check_with_univs = (
            "Capacity.chain@{Top.0 Top.1 Top.2 Top.3 Top.4}\n"
            "     : forall (A : Type@{Top.0}) (B : Type@{Top.1}),\n"
            "       chain_head A B -> chain_mid A B -> chain_tail A B\n"
            + "\n".join(constraint_lines)
        )
        self.assertGreater(len(check_with_univs), 1600)
        report = diag.Report(mode="probe", file="Example.v", outputs=[check_with_univs])
        out_buf = io.StringIO()
        with patch.object(sys, "stdout", out_buf):
            report.emit()
        # Raw Report.outputs is never mutated by emit().
        self.assertEqual(report.outputs, [check_with_univs])
        emitted = out_buf.getvalue().strip()
        self.assertIn("Capacity.chain@{Top.0 Top.1 Top.2 Top.3 Top.4}", emitted)
        self.assertIn("chain_head A B -> chain_mid A B -> chain_tail A B", emitted)
        self.assertIn("… (57 more constraint lines) …", emitted)
        self.assertIn("Top.0 <= Top.1", emitted)
        self.assertIn("Top.60 <= Top.61 *)", emitted)
        self.assertNotIn("Top.30 <= Top.31", emitted)
        # Oversized header line (>240 chars) inside the constraint comment is compacted too.
        header_line = next(line for line in emitted.splitlines() if line.startswith("(* Top.0"))
        self.assertLessEqual(len(header_line), 240)
        self.assertIn(" … ", header_line)
        self.assertTrue(header_line.endswith("|="))

        # Few-line (<=6 lines) constraint blocks stay verbatim at <=320 chars and compact at >320 chars.
        short_block = "foo : Type\n(* u v |= u <= v *)"
        self.assertEqual(diag.bounded_output(short_block), short_block)
        wide_single = f"foo : Type\n(* {header_vars} |= Top.0 <= Top.1 *)"
        self.assertGreater(len(wide_single.splitlines()[1]), 320)
        compacted_wide = diag.bounded_output(wide_single)
        self.assertIn("foo : Type\n(* Top.0", compacted_wide)
        self.assertIn(" … ", compacted_wide)
        self.assertTrue(compacted_wide.endswith("Top.0 <= Top.1 *)"))
        self.assertLess(len(compacted_wide), 300)

        # Comments without |= and earlier literal "(*" never hijack universe-constraint matching.
        regular_comment = "(* " + ("plain comment line\n" * 10) + "*)\nfoo : nat"
        self.assertEqual(diag.bounded_output(regular_comment), regular_comment)
        after_str_open = 'Definition s := "(*".\n' + "\n".join(constraint_lines)
        compacted_after = diag.bounded_output(after_str_open)
        self.assertTrue(compacted_after.startswith('Definition s := "(*".\n(* Top.0'))
        self.assertIn("… (57 more constraint lines) …", compacted_after)

        # ~1100-char Check output (and exact 1200-char boundary) stays untruncated; 1201+ bounds head-first.
        medium_check = "Capacity.chain : " + " -> ".join(f"Stage{i} x" for i in range(85))
        self.assertGreater(len(medium_check), 1050)
        self.assertLess(len(medium_check), 1200)
        self.assertEqual(diag.bounded_output(medium_check), medium_check)
        boundary_1200 = "x" * 1200
        self.assertEqual(diag.bounded_output(boundary_1200), boundary_1200)
        oversized = ("H" * 600) + "HEAD_MARKER_AT_600" + ("M" * 600) + ("T" * 400) + "TAIL_END"
        self.assertGreater(len(oversized), 1500)
        bounded_big = diag.bounded_output(oversized)
        self.assertEqual(bounded_big, oversized[:720] + "\n…\n" + oversized[-320:])
        self.assertIn("HEAD_MARKER_AT_600", bounded_big)
        self.assertTrue(bounded_big.endswith("TAIL_END"))

    def test_render_goals_bounds_conclusions_universes_and_secondary_goals(self):
        univs = " ".join(f"u{i}" for i in range(120))
        self.assertGreater(len(univs), 400)

        # Verbose @{...} collapses in hypotheses and conclusions before length checks; short @{u v} stays.
        hyp_plain = f"H : Foo@{{{univs}}} nat -> Bar@{{u v}} nat"
        hyp_let = f"r := mk@{{{univs}}} 0 : Foo@{{{univs}}} nat"
        univ_heavy_concl = f"Eq@{{{univs}}} (f@{{{univs}}} x) (g@{{{univs}}} y) = true"
        self.assertGreater(len(univ_heavy_concl), 1200)
        rendered_univ = diag.render_goals([hyp_plain, hyp_let], [univ_heavy_concl])
        self.assertIn("  H : Foo@{...} nat -> Bar@{u v} nat", rendered_univ)
        self.assertIn("  r := mk@{...} 0 : Foo@{...} nat", rendered_univ)
        self.assertIn("  ⊢ Eq@{...} (f@{...} x) (g@{...} y) = true", rendered_univ)
        self.assertNotIn(" … ", rendered_univ)
        self.assertNotIn("u40", rendered_univ)

        # 808-char and 1200-char focused conclusions stay verbatim; >1200-char HoTT conclusion caps at 560+560.
        concl_1200 = "L" * 1200
        self.assertIn(f"  ⊢ {concl_1200}", diag.render_goals([], [concl_1200]))
        giant_concl = "LHS_START " + ("a" * 700) + " = " + ("b" * 700) + " RHS_END"
        self.assertGreater(len(giant_concl), 1400)
        subgoal2 = "SUB2_HEAD " + ("s" * 300) + f" Foo@{{{univs}}} " + "SUB2_TAIL"
        stack_item = "STACK_HEAD\n  " + ("k" * 300) + f" Bar@{{{univs}}}\n  STACK_TAIL"
        shelf_item = "?s : SHELF_HEAD " + ("f" * 300) + " SHELF_TAIL"
        given_up_item = "GIVEN_HEAD " + ("g" * 300) + " GIVEN_TAIL"
        short_240 = "q" * 240

        rendered = diag.render_goals(
            [],
            [giant_concl, subgoal2, short_240],
            stack=[stack_item],
            shelf=[shelf_item],
            given_up=[given_up_item],
        )
        lines = rendered.splitlines()
        concl_line = next(line for line in lines if line.startswith("  ⊢ LHS_START "))
        self.assertEqual(concl_line, f"  ⊢ {giant_concl[:560].rstrip()} … {giant_concl[-560:].lstrip()}")
        sub2_line = next(line for line in lines if line.startswith("subgoal 2: ⊢ "))
        self.assertLessEqual(len(sub2_line.removeprefix("subgoal 2: ⊢ ")), 240)
        self.assertIn("SUB2_HEAD", sub2_line)
        self.assertIn(" … ", sub2_line)
        self.assertIn("@{...}", sub2_line)
        self.assertTrue(sub2_line.endswith("SUB2_TAIL"))
        self.assertIn(f"subgoal 3: ⊢ {short_240}", lines)
        for prefix, tail in (("STACK_HEAD", "STACK_TAIL"), ("?s : SHELF_HEAD", "SHELF_TAIL"), ("GIVEN_HEAD", "GIVEN_TAIL")):
            item_line = next(line for line in lines if line.startswith(f"  ⊢ {prefix}"))
            body = item_line.removeprefix("  ⊢ ")
            self.assertLessEqual(len(body), 240)
            self.assertIn(" … ", body)
            self.assertTrue(body.endswith(tail))
        self.assertNotIn("u40", rendered)

        # Explicit render_selected_goals() stays verbatim (no @{...} collapse or conclusion truncation).
        selected = diag.render_selected_goals(2, [(1, [hyp_plain], giant_concl), (2, [], subgoal2)])
        self.assertIn(f"  {hyp_plain}\n", selected)
        self.assertIn(f"  ⊢ {giant_concl}\n", selected)
        self.assertIn(f"  ⊢ {subgoal2}", selected)

    def test_oversized_universe_inconsistency_selective_compaction_and_type_diff(self):
        base = [f"HoTT.Basics.Overture.{i}" for i in range(1, 121)]
        unrelated = " ".join(base)
        actual_univs = " ".join([*base[:40], "Top.42", *base[40:80], "Top.42", *base[80:]])
        expected_univs = " ".join([*base[:40], "Top.99", *base[40:]])
        clause = "(universe inconsistency: Cannot enforce Top.42 <= Top.99 because Top.99 < Top.42)."
        oversized = (
            'File "Example.v", line 42, characters 4-10:\n'
            'Error:\n'
            f'The term "Carrier@{{{unrelated}}} x" has type '
            f'"Functor@{{{actual_univs}}} (Type@{{Top.0}}) C" '
            f'while it is expected to have type '
            f'"Functor@{{{expected_univs}}} (Type@{{Top.0}}) C"\n'
            f'{clause}'
        )
        self.assertGreater(len(oversized), 980)

        compacted = diag.compact_diagnostic_universes(oversized)
        self.assertIn('The term "Carrier@{...} x"', compacted)
        self.assertIn('"Functor@{... Top.42 ...} (Type@{Top.0}) C"', compacted)
        self.assertIn('"Functor@{... Top.99 ...} (Type@{Top.0}) C"', compacted)
        self.assertTrue(compacted.endswith(clause))
        self.assertNotIn("HoTT.Basics.Overture.50", compacted)
        self.assertLessEqual(len(compacted), 980)
        # bounded() keeps actual type, expected type, and inconsistency clause intact with no truncation.
        self.assertEqual(diag.bounded(compacted), compacted)

        # Algebraic tokens referencing a level survive in order while built-in sorts (Set) are not kept.
        alg_univs = " ".join(["Set", *base[:50], "Top.42+1", *base[50:80], "Top.99", *base[80:]])
        alg_clause = "(universe inconsistency: Cannot enforce Set <= Top.42 because Top.42 < Top.99 <= Set)."
        alg_msg = (
            f'Error: The term "Carrier@{{Set {unrelated}}} x" has type "F@{{{alg_univs}}}" '
            f'while it is expected to have type "F@{{{expected_univs}}}" {alg_clause}'
        )
        self.assertGreater(len(alg_msg), 980)
        alg_compacted = diag.compact_diagnostic_universes(alg_msg)
        self.assertIn('"Carrier@{...} x"', alg_compacted)
        self.assertIn('"F@{... Top.42+1 Top.99 ...}"', alg_compacted)
        self.assertTrue(alg_compacted.endswith(alg_clause))

        # Exact <=980-char universe inconsistency stays 100% verbatim.
        short_univs = " ".join(f"u{i}" for i in range(60))
        short_base = (
            f'Error: The term "t" has type "F@{{{short_univs}}}" '
            f'while it is expected to have type "F@{{{short_univs}}}" '
            '(universe inconsistency: Cannot enforce u1 <= u2 because u2 < u1).'
        )
        short_980 = short_base + (" " * (980 - len(short_base)))
        self.assertEqual(len(short_980), 980)
        self.assertEqual(diag.compact_diagnostic_universes(short_980), short_980)

        # Oversized pure-universe inconsistency omits noisy type_diff while preserving actual/expected types.
        d_pure = {"message": oversized}
        diag.annotate_types(d_pure)
        self.assertEqual(d_pure["actual_type"], f"Functor@{{{actual_univs}}} (Type@{{Top.0}}) C")
        self.assertEqual(d_pure["expected_type"], f"Functor@{{{expected_univs}}} (Type@{{Top.0}}) C")
        self.assertNotIn("type_diff", d_pure)

        # Oversized pure-universe Unable to unify inconsistency also omits type_diff.
        unify_inc = (
            f'Error: Unable to unify "Functor@{{{actual_univs}}} C" '
            f'with "Functor@{{{expected_univs}}} C" {clause}'
        )
        self.assertGreater(len(unify_inc), 980)
        d_unify_inc = {"message": unify_inc}
        diag.annotate_types(d_unify_inc)
        self.assertNotIn("type_diff", d_unify_inc)

        # Oversized universe inconsistency with a concise non-universe diff keeps type_diff.
        same_univs = " ".join(base)
        non_pure = (
            f'Error: The term "t" has type "Functor@{{{same_univs}}} nat" '
            f'while it is expected to have type "Functor@{{{same_univs}}} bool" {clause}'
        )
        self.assertGreater(len(non_pure), 980)
        d_non_pure = {"message": non_pure}
        diag.annotate_types(d_non_pure)
        self.assertEqual(d_non_pure["type_diff"], "nat → bool")

    def test_annotate_types_caps_oversized_type_diff_preserving_types(self):
        # Exact 600-char type_diff stays intact; 601-char diff is omitted while actual/expected survive.
        left_600 = "A" * 298
        right_600 = "B" * 299
        self.assertEqual(len(f"{left_600} → {right_600}"), 600)
        d_600 = {
            "message": f'Error: The term "t" has type "F {left_600}" while it is expected to have type "F {right_600}".'
        }
        diag.annotate_types(d_600)
        self.assertEqual(d_600["actual_type"], f"F {left_600}")
        self.assertEqual(d_600["expected_type"], f"F {right_600}")
        self.assertEqual(d_600["type_diff"], f"{left_600} → {right_600}")

        left_601 = "A" * 299
        right_601 = "B" * 299
        self.assertEqual(len(f"{left_601} → {right_601}"), 601)
        d_601 = {
            "message": f'Error: The term "t" has type "F {left_601}" while it is expected to have type "F {right_601}".'
        }
        diag.annotate_types(d_601)
        self.assertEqual(d_601["actual_type"], f"F {left_601}")
        self.assertEqual(d_601["expected_type"], f"F {right_601}")
        self.assertNotIn("type_diff", d_601)

        # Oversized unification and iff-apply diffs are omitted while concise diffs and hints stay intact.
        d_unify_big = {"message": f'Error: Unable to unify "F {left_601}" with "F {right_601}".'}
        diag.annotate_types(d_unify_big)
        self.assertNotIn("type_diff", d_unify_big)

        d_cannot_big = {
            "message": f'Error: Failed (cannot unify "F {left_601}" and "F {right_601}").'
        }
        diag.annotate_types(d_cannot_big)
        self.assertNotIn("type_diff", d_cannot_big)

        d_unify_ok = {"message": f'Error: Unable to unify "F {left_600}" with "F {right_600}".'}
        diag.annotate_types(d_unify_ok)
        self.assertEqual(d_unify_ok["type_diff"], f"{left_600} ↔ {right_600}")

        d_iff_big = {
            "message": (
                f'Error: Unable to apply lemma of type "F {left_601} <-> Bar" '
                f'on hypothesis of type "F {right_601}".'
            )
        }
        diag.annotate_types(d_iff_big)
        self.assertTrue(any("equivalence (<->)" in h for h in d_iff_big.get("hints", ())))
        self.assertNotIn("type_diff", d_iff_big)

    def test_bounded_output_summarizes_oversized_universe_blocks_only_above_limit(self):
        head_univs = " ".join(f"HoTT.{i}" for i in range(120))
        self.assertGreater(len(head_univs), 200)
        long_8 = " ".join(f"VeryLongModuleName.UniverseLevel{i:02d}" for i in range(8))
        self.assertGreater(len(long_8), 200)
        short_10 = " ".join(f"w{i}" for i in range(10))
        self.assertLessEqual(len(short_10), 200)
        constraints = "\n".join([
            f"(* {head_univs} |=",
            *(f"   HoTT.{i} <= HoTT.{i + 1}" for i in range(138)),
            "   HoTT.138 <= HoTT.139 *)",
        ])
        check_out = (
            f"@q@{{{head_univs}}}\n"
            "     : forall (A : Type@{Top.0}),\n"
            f"       PS@{{u0 u1 u2 u3 u4 u5}} A -> Eight@{{{long_8}}} A -> Short10@{{{short_10}}} A\n"
            f"{constraints}"
        )
        self.assertGreater(len(diag._compact_universe_constraints(check_out)), 1200)

        bounded = diag.bounded_output(check_out)
        self.assertIn("@q@{HoTT.0 HoTT.1 … (116 more) … HoTT.118 HoTT.119}", bounded)
        self.assertIn("PS@{u0 u1 u2 u3 u4 u5}", bounded)
        self.assertIn(f"Eight@{{{long_8}}}", bounded)
        self.assertIn(f"Short10@{{{short_10}}}", bounded)
        self.assertIn("… (135 more constraint lines) …", bounded)
        self.assertNotIn("\n…\n", bounded)
        self.assertLessEqual(len(bounded), 1200)

        # <=1200-char output stays 100% verbatim even with an oversized >200-char >8-token @{...} block.
        under_limit = f"@q@{{{head_univs}}}\n     : PS@{{u0 u1 u2 u3 u4 u5}} nat"
        self.assertLessEqual(len(under_limit), 1200)
        self.assertEqual(diag.bounded_output(under_limit), under_limit)

        # Output still >1200 chars after summarizing @{...} falls back to outer 720+320 truncation.
        still_huge = f"@q@{{{head_univs}}}\n     : " + ("X" * 1300) + " TAIL_MARK"
        bounded_huge = diag.bounded_output(still_huge)
        self.assertIn("@q@{HoTT.0 HoTT.1 … (116 more) … HoTT.118 HoTT.119}", bounded_huge)
        self.assertIn("\n…\n", bounded_huge)
        self.assertTrue(bounded_huge.endswith("TAIL_MARK"))

    def test_render_goals_bounds_hypothesis_list_budget(self):
        # Boundary: <=16 hypotheses AND <=1400 total compacted chars render 100% verbatim.
        boundary_hyps = [f"H{i:02d} : " + ("p" * (82 if i < 8 else 81)) for i in range(16)]
        self.assertEqual(sum(len(h) for h in boundary_hyps), 1400)
        self.assertEqual(
            diag.render_goals(boundary_hyps, ["True"]),
            "\n".join(["1 focused goal(s)", *(f"  {h}" for h in boundary_hyps), "  ⊢ True"]),
        )

        # Universe-heavy hypotheses whose compacted total stays <=1400 keep all entries.
        univs = " ".join(f"u{i}" for i in range(120))
        univ_hyps = [f"U{i} : Foo@{{{univs}}} nat" for i in range(10)]
        self.assertGreater(sum(len(h) for h in univ_hyps), 1400)
        rendered_univ = diag.render_goals(univ_hyps, ["True"])
        self.assertNotIn("more hypotheses", rendered_univ)
        for i in range(10):
            self.assertIn(f"  U{i} : Foo@{{...}} nat", rendered_univ)

        # >16 hypotheses (25 normal hyps) keep first 2 + omission marker + last 10.
        hyps_25 = [f"H{i} : P{i} nat" for i in range(25)]
        rendered_25 = diag.render_goals(hyps_25, ["Goal"])
        self.assertEqual(
            rendered_25,
            "\n".join([
                "1 focused goal(s)",
                f"  {hyps_25[0]}",
                f"  {hyps_25[1]}",
                "  … (13 more hypotheses; probe with --goal 1)",
                *(f"  {h}" for h in hyps_25[15:]),
                "  ⊢ Goal",
            ]),
        )

        # 22 long HoTT hypotheses totaling >2000 chars keep first 2 + omission marker + bounded recent tail.
        hott_hyps = [
            "A : Type",
            "B : Type",
            *(
                f"H{i:02d} : forall (x : A) (y : B), Equiv (F{i:02d} x) (G{i:02d} x) -> "
                f"Path (transport P (p{i:02d} x y) (u{i:02d} x)) (v{i:02d} x y) -> B"
                for i in range(2, 22)
            ),
        ]
        self.assertGreater(sum(len(h) for h in hott_hyps), 2000)
        rendered_hott = diag.render_goals(hott_hyps, ["Goal"])
        hott_lines = rendered_hott.splitlines()
        self.assertEqual(hott_lines[1], "  A : Type")
        self.assertEqual(hott_lines[2], "  B : Type")
        self.assertEqual(hott_lines[3], "  … (12 more hypotheses; probe with --goal 1)")
        self.assertEqual(hott_lines[4:-1], [f"  {h}" for h in hott_hyps[-8:]])
        self.assertEqual(hott_lines[-1], "  ⊢ Goal")
        self.assertNotIn(hott_hyps[2], rendered_hott)
        self.assertNotIn(hott_hyps[10], rendered_hott)
        self.assertLessEqual(len(rendered_hott), 1000)

        # <=16 hypotheses exceeding 1400 chars still compact while keeping head + recent tail.
        hyps_12_long = [f"L{i:02d} : " + ("q" * 150) for i in range(12)]
        self.assertGreater(sum(len(h) for h in hyps_12_long), 1800)
        rendered_12 = diag.render_goals(hyps_12_long, ["True"])
        self.assertIn(f"  {hyps_12_long[0]}", rendered_12)
        self.assertIn(f"  {hyps_12_long[1]}", rendered_12)
        self.assertIn("  … (5 more hypotheses; probe with --goal 1)", rendered_12)
        self.assertIn(f"  {hyps_12_long[-1]}", rendered_12)
        self.assertNotIn(hyps_12_long[3], rendered_12)

        # Very large tail hypotheses still preserve at least the last 3 local hypotheses.
        hyps_20_huge = [f"M{i:02d} : " + ("z" * 440) for i in range(20)]
        rendered_huge = diag.render_goals(hyps_20_huge, ["True"])
        self.assertEqual(
            rendered_huge,
            "\n".join([
                "1 focused goal(s)",
                "  … (17 more hypotheses; probe with --goal 1)",
                *(f"  {h}" for h in hyps_20_huge[-3:]),
                "  ⊢ True",
            ]),
        )

        # Small counts (3-4 long hypotheses >1400 total chars) never emit `0 more` or `1 more`.
        for count in (3, 4):
            few_long = [f"S{i} : " + ("w" * 515) for i in range(count)]
            self.assertGreater(sum(len(h) for h in few_long), 1500)
            rendered_few = diag.render_goals(few_long, ["True"])
            self.assertNotIn("more hypotheses", rendered_few)
            self.assertNotIn("0 more", rendered_few)
            self.assertEqual(
                rendered_few,
                "\n".join(["1 focused goal(s)", *(f"  {h}" for h in few_long), "  ⊢ True"]),
            )

        # Explicit render_selected_goals() (`probe --goal N`) keeps all 25 hypotheses verbatim.
        selected = diag.render_selected_goals(1, [(1, hyps_25, "Goal")])
        self.assertNotIn("more hypotheses", selected)
        for hyp in hyps_25:
            self.assertIn(f"  {hyp}\n", selected)

        # Report.emit still dedups against all raw hypotheses while bounding rendered goal output.
        show_25 = "1 goal\n\n" + "\n".join(f"  {h}" for h in hyps_25) + "\n============================\n  Goal"
        report = diag.Report(
            mode="check",
            file="A.v",
            diagnostics=[{"severity": "error", "message": "In environment\n" + "\n".join(hyps_25) + "\nError body."}],
            goals=show_25,
        )
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(sys, "stdout", stdout), patch.object(sys, "stderr", stderr):
            report.emit()
        self.assertEqual(stderr.getvalue().strip(), "Error body.")
        self.assertIn("  … (13 more hypotheses; probe with --goal 1)", stdout.getvalue())
        self.assertNotIn(f"  {hyps_25[5]}\n", stdout.getvalue())

    def test_non_universe_unification_reasons_and_universe_inconsistency_forms(self):
        univ_a = " ".join(f"Top.{i}" for i in range(40))
        univ_b = " ".join(f"Top.{i}" for i in range(40, 80))

        # pr_explicit artifact explained by CannotSolveConstraint + ConversionFailed compacts @{...}
        # and emits the real inner `cannot unify` diff instead of a universe-level type_diff.
        span_msg = (
            'Error:\n'
            f'The term "e@{{{univ_a}}}" has type\n'
            f' "Span@{{{univ_a}}} C x"\n'
            'while it is expected to have type\n'
            f' "Span@{{{univ_b}}} C x"\n'
            '(cannot satisfy constraint "first 0 = j" == "?Goal";\n'
            ' cannot unify "first 0 = j" and "s (first k) = j").'
        )
        compacted = diag.compact_diagnostic_universes(span_msg)
        self.assertIn('"Span@{...} C x"', compacted)
        self.assertIn('"e@{...}"', compacted)
        self.assertNotIn("Top.20", compacted)
        self.assertNotIn("Top.60", compacted)
        self.assertIn('cannot unify "first 0 = j" and "s (first k) = j"', compacted)
        self.assertNotIn("Top.20", diag.concise_error(span_msg))

        d_span = {"message": span_msg}
        diag.annotate_types(d_span)
        self.assertEqual(d_span["actual_type"], f"Span@{{{univ_a}}} C x")
        self.assertEqual(d_span["expected_type"], f"Span@{{{univ_b}}} C x")
        self.assertEqual(d_span.get("type_diff"), "first 0 ↔ s (first k)")

        # Short @{u}/@{v} outer pr_explicit artifact and Unable-to-unify outer pair also fall through.
        short_span = {
            "message": (
                'Error: The term "e" has type "Span@{u} C x" '
                'while it is expected to have type "Span@{v} C x" '
                '(cannot satisfy constraint "first 0 = j" == "?Goal"; '
                'cannot unify "first 0 = j" and "s (first k) = j").'
            )
        }
        diag.annotate_types(short_span)
        self.assertEqual(short_span.get("type_diff"), "first 0 ↔ s (first k)")

        unify_outer = {
            "message": (
                f'Error: Unable to unify "Span@{{{univ_a}}} C x" with "Span@{{{univ_b}}} C x" '
                '(cannot satisfy constraint "first 0 = j" == "?Goal"; '
                'cannot unify "first 0 = j" and "s (first k) = j").'
            )
        }
        self.assertIn('"Span@{...} C x"', diag.compact_diagnostic_universes(unify_outer["message"]))
        diag.annotate_types(unify_outer)
        self.assertEqual(unify_outer.get("type_diff"), "first 0 ↔ s (first k)")

        # Non-universe explain_unification_error reasons without `cannot unify` compact @{...}
        # and omit bogus universe-level type_diff while retaining actual/expected types.
        non_univ_reasons = (
            '(cannot define "?x" with term "f ?x" that would depend on itself)',
            '(cannot instantiate "?x" because "y" is not in its scope: available arguments are "a" "b")',
            '(unable to find a well-typed instantiation for "?x": "f" is expected to have a functional type but it has type "nat")',
            '(unable to find a well-typed instantiation for "?x" of type "nat")',
            '(unable to find a well-typed instantiation for "?x": cannot ensure that "nat" is a subtype of "bool")',
            '(cannot satisfy constraint "first 0 = j" == "s (first k) = j")',
            '("?x" has otherwise to unify with "0" which is incompatible with "1")',
            '(instance for "?x" refers to a metavariable - please report your exampleat bugtracker.)',
        )
        for reason in non_univ_reasons:
            msg = (
                f'Error: The term "t" has type "Span@{{{univ_a}}} C" '
                f'while it is expected to have type "Span@{{{univ_b}}} C" {reason}.'
            )
            with self.subTest(reason=reason[:45]):
                self.assertIn('"Span@{...} C"', diag.compact_diagnostic_universes(msg))
                self.assertNotIn("Top.20", diag.compact_diagnostic_universes(msg))
                d = {"message": msg}
                diag.annotate_types(d)
                self.assertEqual(d["actual_type"], f"Span@{{{univ_a}}} C")
                self.assertEqual(d["expected_type"], f"Span@{{{univ_b}}} C")
                self.assertNotIn("type_diff", d)

        # Zero false positives: no unification reason still preserves pure-universe mismatch.
        no_reason = (
            f'Error: The term "t" has type "Foo@{{{univ_a}}} nat" '
            f'while it is expected to have type "Foo@{{{univ_b}}} nat".'
        )
        self.assertEqual(diag.compact_diagnostic_universes(no_reason), no_reason)
        d_no_reason = {"message": no_reason}
        diag.annotate_types(d_no_reason)
        self.assertIn("Top.0", d_no_reason["type_diff"])
        self.assertNotIn("@{...}", d_no_reason["type_diff"])

        # Zero false positives: inner pure-universe comparisons preserve @{...} (short or long).
        inner_univ_cases = (
            '(cannot unify "Foo@{u}" and "Foo@{v}")',
            '(cannot satisfy constraint "Foo@{u}" == "Foo@{v}")',
            '(cannot satisfy constraint "x" == "?G"; cannot unify "Foo@{u}" and "Foo@{v}")',
            '(unable to find a well-typed instantiation for "?x": cannot ensure that "Foo@{u}" is a subtype of "Foo@{v}")',
            '("?x" has otherwise to unify with "Foo@{u}" which is incompatible with "Foo@{v}")',
        )
        for reason in inner_univ_cases:
            msg = (
                f'Error: The term "t" has type "Bar@{{{univ_a}}}" '
                f'while it is expected to have type "Bar@{{{univ_b}}}" {reason}.'
            )
            with self.subTest(inner_reason=reason[:45]):
                self.assertEqual(diag.compact_diagnostic_universes(msg), msg)

        # CannotSolveConstraint wrapping UnifUnivInconsistency still runs universe-inconsistency handling first.
        base = [f"HoTT.Basics.Overture.{i}" for i in range(90)]
        actual_u = " ".join([*base[:30], "Top.42", *base[30:]])
        expected_u = " ".join([*base[:30], "Top.99", *base[30:]])
        wrapped_inc_tail = "; universe inconsistency: Cannot enforce Top.42 <= Top.99 because Top.99 < Top.42)."
        wrapped_inc = (
            f'Error: The term "t" has type "F@{{{actual_u}}}" '
            f'while it is expected to have type "F@{{{expected_u}}}" '
            f'(cannot satisfy constraint "G@{{{actual_u}}}" == "G@{{{expected_u}}}"{wrapped_inc_tail}'
        )
        self.assertGreater(len(wrapped_inc), 980)
        compacted_wrapped = diag.compact_diagnostic_universes(wrapped_inc)
        self.assertIn('"F@{... Top.42 ...}"', compacted_wrapped)
        self.assertIn('"F@{... Top.99 ...}"', compacted_wrapped)
        self.assertIn('"G@{... Top.42 ...}"', compacted_wrapped)
        self.assertTrue(compacted_wrapped.endswith(wrapped_inc_tail))
        self.assertNotIn("HoTT.Basics.Overture.50", compacted_wrapped)
        d_wrapped_inc = {"message": wrapped_inc}
        diag.annotate_types(d_wrapped_inc)
        self.assertNotIn("type_diff", d_wrapped_inc)

        # Module subtyping `the universe constraints are inconsistent` (himsg.ml:1196) preserves levels.
        mod_tail = "the universe constraints are inconsistent: Cannot enforce Top.42 <= Top.99 because Top.99 < Top.42."
        mod_short = (
            f'Error: Signature components for label Foo do not match: '
            f'"F@{{{univ_a}}}" {mod_tail}'
        )
        self.assertLessEqual(len(mod_short), 980)
        self.assertEqual(diag.compact_diagnostic_universes(mod_short), mod_short)

        mod_long = (
            f'Error: Signature components for label Foo do not match: '
            f'The term "t" has type "F@{{{actual_u}}}" while it is expected to have type "F@{{{expected_u}}}" '
            f'{mod_tail}'
        )
        self.assertGreater(len(mod_long), 980)
        compacted_mod = diag.compact_diagnostic_universes(mod_long)
        self.assertIn('"F@{... Top.42 ...}"', compacted_mod)
        self.assertIn('"F@{... Top.99 ...}"', compacted_mod)
        self.assertTrue(compacted_mod.endswith(mod_tail))
        self.assertNotIn("HoTT.Basics.Overture.50", compacted_mod)
        d_mod_long = {"message": mod_long}
        diag.annotate_types(d_mod_long)
        self.assertNotIn("type_diff", d_mod_long)

    def test_source_hints_reason_narrowing_prefix_scan_locals_and_hypotheses(self):
        import os
        import tempfile
        from pathlib import Path
        from types import SimpleNamespace

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as tmp:
            tree = Path(tmp)
            main_path = Path("Main.v")
            other_path = Path("Other.v")
            maps = [("-Q", ".", "")]

            (tree / other_path).write_text(
                "Local Definition z : nat := 0.\n"
                "Definition pub_x (n : nat) : nat := n.\n"
                "Definition marked (n : nat) : nat := n.\n"
                "Inductive Vec (A : Type) : nat -> Type :=.\n"
                "Lemma seal : True. Proof. Definition hidden : nat := 0. exact I. Qed.\n"
            )
            (tree / main_path).write_text(
                "Local Definition helper (n : nat) : nat := n.\n"
                "Definition ident (n : nat) : nat := n.\n"
            )
            staged = [other_path, main_path]

            # 1. `Reason is:` narrowing extracts `marked`, not `u` from `Abstracting over the term "u"`.
            abs_issue = {
                "message": (
                    'Error:\nAbstracting over the term "u" leads to a term "fun u => @marked u"\n'
                    'which is ill-typed.\n'
                    'Reason is: Illegal application:\n'
                    'The term "@marked" of type "nat -> nat"\n'
                    'cannot be applied to the term\n "true" : "bool"\n'
                    'This term has type "bool" which should be a subtype of "nat".'
                ),
            }
            about = recovery.source_hints(abs_issue, b"", tree, staged, maps, target=main_path)
            self.assertIsNone(about)
            self.assertIn("Other.marked", abs_issue.get("signature", ""))

            # `Not enough arguments applied to the "<name>"` (himsg.ml:1406) extracts `Vec`.
            ind_issue = {
                "message": 'Error: Not enough arguments applied to the "Vec" in "Vec nat".',
            }
            about = recovery.source_hints(ind_issue, b"", tree, staged, maps, target=main_path)
            self.assertIsNone(about)
            self.assertIn("Other.Vec", ind_issue.get("signature", ""))

            # 2. `Cannot infer` only extracts implicit-parameter patterns (direct + SubEvar) and never `term "..."`.
            non_impl_issue = {
                "message": (
                    'Error: Cannot infer an internal placeholder of type "nat" '
                    'in environment: term "marked" is unrelated.'
                ),
            }
            self.assertIsNone(recovery.source_hints(non_impl_issue, b"", tree, staged, maps, target=main_path))
            self.assertNotIn("signature", non_impl_issue)

            direct_impl = {
                "message": 'Error: Cannot infer the implicit parameter A of marked whose type is "Type".',
            }
            self.assertIsNone(recovery.source_hints(direct_impl, b"", tree, staged, maps, target=main_path))
            self.assertIn("Other.marked", direct_impl.get("signature", ""))

            sub_evar_impl = {
                "message": (
                    'Error: Cannot infer ?A in the partial instance "ident ?A" '
                    'found for the implicit parameter x of marked whose type is "nat".'
                ),
            }
            self.assertIsNone(recovery.source_hints(sub_evar_impl, b"", tree, staged, maps, target=main_path))
            self.assertIn("Other.marked", sub_evar_impl.get("signature", ""))

            # 3. Tightened actual_type prefix scan rejects binder/tuple/equation delimiters
            #    while preserving real application heads.
            def check_prefix(src: str, marker: str):
                data = src.encode()
                offset = data.index(marker.encode())
                issue = {
                    "start": diag.location(data, offset),
                    "message": 'Error: The term "bad" has type "bool" while it is expected to have type "nat".',
                }
                diag.annotate_types(issue)
                return recovery.source_hints(issue, data, tree, staged, maps, target=main_path), issue

            for src, marker in (
                ("Goal nat. Proof. pose (z := (v; g; gg) : T). Qed.\n", "(v; g; gg)"),
                ("Goal nat. Proof. pose (z := (v; g; gg) : T). Qed.\n", "gg"),
                ("Goal nat. Proof. assert (z : bad). Qed.\n", "bad"),
                ("Goal nat. Proof. exact (v; g; bad). Qed.\n", "bad"),
                ("Goal nat. Proof. exact (a, bad). Qed.\n", "bad"),
                ("Goal nat. Proof. exact (f a = bad). Qed.\n", "bad"),
                ("Goal nat. Proof. exact (x => bad). Qed.\n", "bad"),
            ):
                with self.subTest(prefix_reject=src):
                    res_about, res_issue = check_prefix(src, marker)
                    self.assertIsNone(res_about)
                    self.assertNotIn("signature", res_issue)

            for src, marker, expected_sig, expected_about in (
                ("Goal nat. Proof. exact (ident true). Qed.\n", "true", "Main.ident", None),
                ("Goal nat. Proof. exact (Nat.add true 0). Qed.\n", "true", None, "Nat.add"),
                ("Definition bad : nat := ident true.\n", "true", "Main.ident", None),
                ("Goal nat. Proof. pose (z := ident bad). Qed.\n", "bad", "Main.ident", None),
                ("Goal nat. Proof. exact (f a true). Qed.\n", "true", None, "f"),
            ):
                with self.subTest(prefix_accept=src):
                    res_about, res_issue = check_prefix(src, marker)
                    self.assertEqual(res_about, expected_about)
                    if expected_sig:
                        self.assertIn(expected_sig, res_issue.get("signature", ""))
                    else:
                        self.assertNotIn("signature", res_issue)

            # 4. Cross-file Local exclusion vs same-file Local and qualified Other.z; no proof-internal leak.
            unqual_z = {
                "message": 'Error: Illegal application: The term "z" of type "nat" cannot be applied.',
            }
            about_z = recovery.source_hints(unqual_z, b"", tree, staged, maps, target=main_path)
            self.assertEqual(about_z, "z")
            self.assertNotIn("signature", unqual_z)

            # Even without target=, multi-file staged excludes Local declarations from fast-path attachment.
            unqual_z_no_target = {
                "message": 'Error: Illegal application: The term "z" of type "nat" cannot be applied.',
            }
            self.assertEqual(recovery.source_hints(unqual_z_no_target, b"", tree, staged, maps), "z")
            self.assertNotIn("signature", unqual_z_no_target)

            # Proof-internal definition in Other.v is excluded by public=True.
            hidden_issue = {
                "message": 'Error: Illegal application: The term "hidden" of type "nat" cannot be applied.',
            }
            self.assertEqual(recovery.source_hints(hidden_issue, b"", tree, staged, maps, target=main_path), "hidden")
            self.assertNotIn("signature", hidden_issue)

            # Same-file Local Definition helper still attaches in Main.v (and single-file target=None).
            local_helper = {
                "message": 'Error: Illegal application: The term "helper" of type "nat -> nat" cannot be applied.',
            }
            self.assertIsNone(recovery.source_hints(local_helper, b"", tree, staged, maps, target=main_path))
            self.assertIn("Main.helper", local_helper.get("signature", ""))

            local_helper_single = {
                "message": 'Error: Illegal application: The term "helper" of type "nat -> nat" cannot be applied.',
            }
            self.assertIsNone(recovery.source_hints(local_helper_single, b"", tree, [main_path], maps))
            self.assertIn("Main.helper", local_helper_single.get("signature", ""))

            # Qualified Other.z still attaches.
            qual_z = {
                "message": 'Error: Illegal application: The term "Other.z" of type "nat" cannot be applied.',
            }
            self.assertIsNone(recovery.source_hints(qual_z, b"", tree, staged, maps, target=main_path))
            self.assertIn("Other.z", qual_z.get("signature", ""))

            # 5. Local hypothesis suppression: direct source_hints(..., hypotheses=...) and batch explain().
            hyp_issue = {
                "message": 'Error: Illegal application: The term "pub_x" of type "bool -> nat" cannot be applied.',
            }
            self.assertIsNone(
                recovery.source_hints(
                    hyp_issue, b"", tree, staged, maps, target=main_path, hypotheses=("pub_x : bool -> nat",),
                )
            )
            self.assertNotIn("signature", hyp_issue)

            # Qualified Other.pub_x is NOT suppressed by a local hypothesis named pub_x.
            qual_hyp_issue = {
                "message": 'Error: Illegal application: The term "Other.pub_x" of type "nat -> nat" cannot be applied.',
            }
            self.assertIsNone(
                recovery.source_hints(
                    qual_hyp_issue, b"", tree, staged, maps, target=main_path, hypotheses=("pub_x : bool -> nat",),
                )
            )
            self.assertIn("Other.pub_x", qual_hyp_issue.get("signature", ""))

            # Batch explain(): source_hints attaches fast-path Other.pub_x before Show.,
            # and explain() strips it once Show. reveals `pub_x` is a local hypothesis.
            proof_src = (
                "Lemma shadow (pub_x : bool -> nat) : nat.\n"
                "Proof.\n"
                "  exact (pub_x 0).\n"
                "Qed.\n"
            )
            proof_data = proof_src.encode()
            (tree / main_path).write_bytes(proof_data)
            err_offset = proof_data.index(b"0")
            batch_diag = {
                "severity": "error",
                "start": diag.location(proof_data, err_offset),
                "message": 'Error: The term "0" has type "nat" while it is expected to have type "bool".',
            }
            diag.annotate_types(batch_diag)
            report = diag.Report("check", str(main_path), diagnostics=[batch_diag])
            show_goals = (
                "1 goal\n\n"
                "  pub_x : bool -> nat\n"
                "============================\n"
                "  nat\n"
            )
            called_commands: list[list[str]] = []

            def fake_query(_t, cmds, timeout=None):
                called_commands.append(list(cmds))
                return ["shadow", show_goals]

            fake_project = SimpleNamespace(
                tree=tree,
                args=SimpleNamespace(maps=maps),
                query_each=fake_query,
            )
            proof_start = proof_data.index(b"Proof.")
            exact_start = proof_data.index(b"  exact")
            comp = diag.Compilation(
                1,
                batch_diag["message"],
                [
                    diag.Sentence(0, proof_start, 0.0),
                    diag.Sentence(proof_start, exact_start, 0.0),
                ],
                timeout=False,
            )
            recovery.explain(fake_project, main_path, staged, proof_data, exact_start, comp, report)
            self.assertEqual(called_commands, [["Show Conjectures.", "Show."]])
            self.assertNotIn("signature", batch_diag)
            self.assertEqual(report.goals, show_goals)

    def test_eof_import_header_safe_and_unsafe_cases(self):
        # Safe module-wrapped file with leading headers, comments, strings, closed scopes, and proofs.
        safe_src = (
            "(* file header comment *)\n"
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "Local Open Scope nat_scope.\n"
            'Set Warnings "-notation-overridden".\n'
            "Global Set Implicit Arguments.\n"
            "Unset Universe Polymorphism.\n"
            "Module Wrapped.\n"
            "  Local Definition priv := 1.\n"
            "  Variable inner_v : nat.\n"
            "  Lemma ok : priv = 1.\n"
            "  Proof.\n"
            "    { reflexivity. }\n"
            "  Time Qed.\n"
            "End Wrapped.\n"
            "Section S.\n"
            "  Variable a : nat.\n"
            "  Definition f := a.\n"
            "End S.\n"
            "Module Alias := Wrapped.\n"
            "Module Export PubMod.\n"
            "  Definition pub_val := 2.\n"
            "End PubMod.\n"
            "(* Local Definition commented_out := 3. *)\n"
        )
        self.assertEqual(
            source.eof_import_header(safe_src),
            [
                "From Stdlib Require Import Arith.PeanoNat.",
                "Local Open Scope nat_scope.",
                'Set Warnings "-notation-overridden".',
                "Global Set Implicit Arguments.",
                "Unset Universe Polymorphism.",
            ],
        )

        # Safe minimal / no-header / binder-named-Local cases.
        self.assertEqual(source.eof_import_header(""), [])
        self.assertEqual(source.eof_import_header("(* only comments *)\n"), [])
        self.assertEqual(
            source.eof_import_header("(* Local *) Definition id (Local : nat) := let x := Local in x.\n"),
            [],
        )

        # Unsafe cases must return None for conservative fallback to full replay.
        unsafe_cases = [
            ("unclosed_section", "Section S.\nVariable x : nat.\n"),
            ("unclosed_module", "Module M.\nDefinition x := 1.\n"),
            ("unclosed_module_type", "Module Type T.\nParameter x : nat.\n"),
            ("unclosed_proof", "Lemma pending : True.\nProof.\n  exact I.\n"),
            ("unclosed_comment", "Definition x := 1.\n(* dangling\n"),
            ("unclosed_string", 'Definition x := "dangling.\n'),
            ("top_local_def", "Local Definition secret := 1.\n"),
            ("top_local_lemma", "Local Lemma l : True. Proof. exact I. Qed.\n"),
            ("top_local_notation", 'Local Notation "x ++ y" := (x + y).\n'),
            ("top_local_infix", 'Local Infix "++" := Nat.add.\n'),
            ("top_local_instance", "Local Instance inst : True := I.\n"),
            ("top_local_coercion", "Local Coercion id : nat >-> nat.\n"),
            ("top_local_hint", "Local Hint Resolve eq_refl : core.\n"),
            ("top_local_ltac", "Local Ltac mytac := idtac.\n"),
            ("top_local_arguments", "Local Arguments id {A} x.\n"),
            ("top_local_canonical", "Local Canonical Structure s := tt.\n"),
            ("top_local_existing", "Local Existing Instance inst.\n"),
            ("top_local_opaque", "Local Opaque id.\n"),
            ("top_local_transparent", "Local Transparent id.\n"),
            ("top_local_module", "Local Module M. Definition x := 1. End M.\n"),
            ("top_local_module_alias", "Local Module Alias := Other.\n"),
            ("top_attr_local_lemma", "#[local] Lemma l : True. Proof. exact I. Qed.\n"),
            ("top_attr_multi_local", "#[universes(polymorphic), local] Definition p := Type.\n"),
            ("top_attr_local_scope", "#[local] Open Scope nat_scope.\n"),
            ("top_time_header", "Time From Stdlib Require Import Arith.\nDefinition x := 1.\n"),
            ("top_let", "Let x := 1.\n"),
            ("top_variable", "Variable A : Type.\n"),
            ("top_variables", "Variables A B : Type.\n"),
            ("top_hypothesis", "Hypothesis H : True.\n"),
            ("top_hypotheses", "Hypotheses H1 H2 : True.\n"),
            ("top_context", "Context (A : Type).\n"),
            ("top_module_import", "Module Import M. Definition x := 1. End M.\n"),
            ("top_module_import_alias", "Module Import Alias := Other.\n"),
            ("late_require", "Definition x := 1.\nFrom Stdlib Require Import Arith.\n"),
            ("late_import", "Definition x := 1.\nImport Nat.\n"),
            ("late_export", "Definition x := 1.\nExport Nat.\n"),
            ("late_open_scope", "Definition x := 1.\nOpen Scope nat_scope.\n"),
            ("late_close_scope", "Definition x := 1.\nClose Scope nat_scope.\n"),
            ("late_local_scope", "Definition x := 1.\nLocal Open Scope nat_scope.\n"),
            ("late_set", "Definition x := 1.\nSet Implicit Arguments.\n"),
            ("late_unset", "Definition x := 1.\nUnset Universe Polymorphism.\n"),
            ("trailing_garbage", "Definition x := 1.\nDefinition incomplete"),
        ]
        for label, src in unsafe_cases:
            with self.subTest(case=label):
                self.assertIsNone(source.eof_import_header(src))
