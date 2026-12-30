"""The same editing workflow with the real daemon and the batch backend."""

import fcntl
import hashlib
import importlib
import os
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

from proof_cli import ProofCLI, TOOL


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
        stopped_idle = self.invoke("stop")
        self.assertIn("no running session", stopped_idle)
        self.assertNotIn("session stopped", stopped_idle)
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
        self.assertIn("session stopped", self.invoke("stop", "--root", str(self.root)))
        self.assertEqual(list(self.tmpdir.rglob("*.v")), [])
        self.assertIn("no running session", self.invoke("stop", "--root", str(self.root)))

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

    def test_lsp_shelf_stack_and_given_up_goals(self):
        self.file.write_text(
            "Goal exists n : nat, n = 0.\n"
            "Proof. unshelve eexists ?[my_n]. - shelve. - shelve. Qed.\n"
        )
        shelf_out = self.invoke("check", "Example.v", ok=False)
        for part in ("0 focused goal(s)", "shelf (2):", "⊢ ?my_n : nat", "⊢ ?my_n = 0"):
            self.assertIn(part, shelf_out)
        self.assertNotIn("stack (", shelf_out)
        self.assertNotIn("given up (", shelf_out)

        self.file.write_text(
            "Goal (True /\\ True) /\\ (True /\\ False).\n"
            "Proof. split.\n- split.\n  + exact I.\n  + exact O.\n- split; exact I.\nQed.\n"
        )
        stack_out = self.invoke("check", "Example.v", ok=False)
        for part in ("1 focused goal(s)", "⊢ True", "stack (1):", "⊢ True /\\ False"):
            self.assertIn(part, stack_out)
        self.assertNotIn("shelf (", stack_out)
        probe_before_bullet = self.invoke("probe", "Example.v:5")
        self.assertIn("stack (2):", probe_before_bullet)
        self.assertIn("⊢ True /\\ False", probe_before_bullet)
        probe_after_bullet = self.invoke("probe", "Example.v:5:4")
        self.assertIn("stack (1):", probe_after_bullet)
        self.assertIn("⊢ True /\\ False", probe_after_bullet)

        self.file.write_text("Goal True /\\ True.\nProof. split. - admit. - exact I. Qed.\n")
        given_up_out = self.invoke("check", "Example.v", ok=False)
        for part in ("0 focused goal(s)", "given up (1):", "⊢ True"):
            self.assertIn(part, given_up_out)

        self.file.write_text("Goal True /\\ False.\nProof. split.\n- exact I.\n- exact I.\nQed.\n")
        empty_extra = self.invoke("check", "Example.v", ok=False)
        self.assertNotIn("stack (", empty_extra)
        self.assertNotIn("shelf (", empty_extra)
        self.assertNotIn("given up (", empty_extra)

    def test_lsp_multi_error_summary_and_cascading_suppression(self):
        self.file.write_text("Lemma single : True.\nProof. exact O. Qed.\n")
        single = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: nat → True", single)
        self.assertNotIn("additional errors:", single)
        self.assertNotIn("Attempt to save an incomplete proof", single)

        self.file.write_text(
            "Lemma l1 : True.\nProof. exact O. Qed.\n"
            "Lemma l2 : nat.\nProof. exact true. Qed.\n"
            "Lemma l3 : True.\nProof. Qed.\n"
            "Lemma l4 : bool.\nProof. exact 0. Qed.\n"
            "Lemma l5 : True.\nProof. exact 1. Qed.\n"
            "Lemma l6 : True.\nProof. exact 2. Qed.\n"
            "Lemma l7 : True.\nProof. exact 3. Qed.\n"
        )
        multi = self.invoke("check", "Example.v", ok=False)
        for part in ("type diff: nat → True", "additional errors:", "4:13", "(in proof l3): Attempt to save",
                     "8:13", "10:13", "… 2 more error(s)"):
            self.assertIn(part, multi)
        for suppressed in ("(in proof l1)", "(in proof l2)", "(in proof l4)", "(in proof l5)"):
            self.assertNotIn(suppressed, multi)

        self.file.write_text("Definition bad : True := O.\nLemma empty : True. Proof. Qed.\n")
        def_then_empty = self.invoke("check", "Example.v", ok=False)
        self.assertIn("additional errors:", def_then_empty)
        self.assertIn("(in proof empty): Attempt to save an incomplete proof", def_then_empty)

        dup_lemma = (
            "Lemma dup_h (H : nat) (a b : bool) : nat -> True.\n"
            "Proof.\n  intro H.\n  exact I.\nQed.\n"
        )
        self.file.write_text(dup_lemma)
        same_proof_cascade = self.invoke("check", "Example.v", ok=False)
        self.assertIn("hint: colliding hypothesis: H : nat", same_proof_cascade)
        self.assertNotIn("additional errors:", same_proof_cascade)
        self.assertNotIn("nat -> True", same_proof_cascade.split("1 focused goal", 1)[0])

        self.file.write_text(dup_lemma + "Lemma second : nat.\nProof. exact true. Qed.\n")
        cross_proof = self.invoke("check", "Example.v", ok=False)
        self.assertIn("hint: colliding hypothesis: H : nat", cross_proof)
        self.assertIn("additional errors:", cross_proof)
        self.assertIn("7:13:", cross_proof)
        self.assertNotIn("4:8:", cross_proof)
        self.assertNotIn("Attempt to save an incomplete proof", cross_proof)

    def test_lsp_ltac_hints_eof_pending_and_admitted_note(self):
        self.file.write_text(
            "From Stdlib Require Import Arith.\n"
            "Goal forall n m : nat, (n =? m) = false -> n = m.\n"
            "Proof. intros n m H. apply Nat.eqb_eq in H. Qed.\n"
        )
        iff_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: false → true", iff_out)
        for part in ("hint:", "rewrite", "apply ->", "apply <-"):
            self.assertIn(part, iff_out)
        self.assertNotIn("additional errors:", iff_out)

        self.file.write_text("Lemma dup (H : True) : True -> True.\nProof. intro H. exact H. Qed.\n")
        dup_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("hint: colliding hypothesis: H : True", dup_out)
        self.assertNotIn("additional errors:", dup_out)
        self.assertNotIn("Attempt to save an incomplete proof", dup_out)

        self.file.write_text("Lemma done : True. exact I. Qed.\nLemma wip : True /\\ False.\nProof. split.\n")
        pending = self.invoke("check", "Example.v", ok=False)
        for part in ("pending proof wip (all preceding declarations checked)",
                     "2 focused goal(s)", "⊢ True", "subgoal 2: ⊢ False"):
            self.assertIn(part, pending)
        self.assertNotIn("unfinished proof", pending)

        self.file.write_text(
            "(* Lemma fake : False. Admitted. *)\n"
            "Lemma ok : True. exact I. Qed.\n"
            "Lemma todo : False. Admitted.\n"
        )
        admitted = self.invoke("check", "Example.v")
        self.assertIn("checked Example.v (rocq-lsp)", admitted)
        self.assertIn("note: 1 Admitted proof remaining", admitted)

        self.file.write_text("Lemma ok : True. exact I. Qed.\n")
        clean = self.invoke("check", "Example.v")
        self.assertIn("checked Example.v (rocq-lsp)", clean)
        self.assertNotIn("Admitted", clean)
        self.assertNotIn("note:", clean)

    def test_lsp_probe_selected_subgoals(self):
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
        self.assertIn("out of range", self.invoke("probe", "Example.v:end", "--goal", "4", ok=False))

        self.file.write_text("Lemma done : True. exact I. Qed.\n")
        self.assertIn("no open proof", self.invoke("probe", "Example.v:end", "--goal", "1", ok=False))

    def test_lsp_keyword_hints_and_environment_free_additional_errors(self):
        for bad_src in (
            "Definition bad : nat -> nat := fun x => true.\n",
            "Goal nat -> nat.\nProof. exact (fun x => true). Qed.\n",
            "Definition bad_wild : nat := (_ true).\n",
            "Example bad_wild_ex : nat := (_ true).\n",
        ):
            self.file.write_text(bad_src)
            out = self.invoke("check", "Example.v", ok=False)
            self.assertNotIn("signature unavailable", out, bad_src)
            if "bad_wild" not in bad_src:
                self.assertIn("type diff: bool → nat", out, bad_src)

        self.file.write_text(
            "Definition ident (n : nat) := n.\n"
            "Goal nat. Proof. exact (ident true). Qed.\n"
        )
        sig_out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature: Example.ident", sig_out)

        self.file.write_text(
            "Definition first_err : True := O.\n"
            "Lemma many_hyps\n"
            "  (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : nat)\n"
            "  (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : bool) : nat.\n"
            "Proof.\n"
            "  exact b1.\n"
            "Qed.\n"
        )
        multi = self.invoke("check", "Example.v", ok=False)
        self.assertIn("additional errors:", multi)
        extra_section = multi.split("additional errors:", 1)[1]
        self.assertIn('The term "b1" has type "bool" while it is expected to have type "nat".', extra_section)
        self.assertNotIn("In environment", extra_section)

    def test_lsp_timeout_reports_progress_and_recovers(self):
        slow_header = "Ltac spin := match goal with _ => idtac; spin end.\nGoal True.\nProof.\n"
        good_src = slow_header + "  exact I.\nQed.\n"
        hung_src = slow_header + "  spin.\nQed.\n"

        # Warm session -> timeout on edit -> clean teardown -> recovery.
        self.file.write_text(good_src)
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))
        self.file.write_text(hung_src)
        self.env["ROCQ_PROOF_TIMEOUT"] = "1"
        warm_timeout = self.invoke("check", "Example.v", ok=False)
        for part in ("rocq-lsp timeout after 1s", "Example.v:3:6", "last completed: 3:0  Proof.", "command: spin. (at 4:2)"):
            self.assertIn(part, warm_timeout)
        self.assertEqual(list(self.tmpdir.rglob("*.v")), [])
        self.env.pop("ROCQ_PROOF_TIMEOUT")
        self.file.write_text(good_src)
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))

        # Cold start timeout -> clean teardown -> recovery.
        self.invoke("stop")
        self.file.write_text(hung_src)
        self.env["ROCQ_PROOF_TIMEOUT"] = "1"
        cold_timeout = self.invoke("check", "Example.v", ok=False)
        for part in ("rocq-lsp timeout after 1s", "Example.v:3:6", "last completed: 3:0  Proof.", "command: spin. (at 4:2)"):
            self.assertIn(part, cold_timeout)
        self.assertEqual(list(self.tmpdir.rglob("*.v")), [])
        self.env.pop("ROCQ_PROOF_TIMEOUT")
        self.file.write_text(good_src)
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))

    def test_lsp_probe_unclosed_prefix_and_bullet_try(self):
        self.file.write_text(
            "Goal True.\n"
            "Proof.\n"
            "(* multi-line\n"
            "   comment body\n"
            "*)\n"
            "  exact I.\n"
            "Qed.\n"
        )
        err = self.invoke("probe", "Example.v:4", ok=False)
        self.assertIn("position 4 lands inside an unclosed comment or string", err)
        self.assertIn("⊢ True", self.invoke("probe", "Example.v:6"))
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))

        self.file.write_text(
            "From Stdlib Require Import String.\n"
            "Open Scope string_scope.\n"
            'Definition s := "line1\n'
            'line2".\n'
        )
        str_err = self.invoke("probe", "Example.v:4", ok=False)
        self.assertIn("position 4 lands inside an unclosed comment or string", str_err)

        self.file.write_text(
            "Goal True /\\ (0 = 0).\n"
            "Proof. split.\n"
            "  - exact I.\n"
            "  - exact I.\n"
            "Qed.\n"
        )
        lsp_before = self.invoke("probe", "Example.v:4")
        self.assertIn("Example.v:4:0", lsp_before)
        self.assertIn("0 focused goal(s)", lsp_before)
        self.assertIn("stack (1):", lsp_before)
        self.assertIn("⊢ 0 = 0", lsp_before)

        lsp_after = self.invoke("probe", "Example.v:4:4")
        self.assertIn("Example.v:4:4", lsp_after)
        self.assertIn("1 focused goal(s)", lsp_after)
        self.assertIn("⊢ 0 = 0", lsp_after)

        batch_try = self.invoke("probe", "Example.v:4", "--try", "reflexivity")
        self.assertIn("Example.v:4:4", batch_try)
        self.assertIn("1 focused goal(s)", batch_try)
        self.assertIn("try 1 solved: reflexivity", batch_try)

        batch_explicit = self.invoke("probe", "Example.v:4:0", "--try", "reflexivity")
        self.assertIn("Example.v:4:0", batch_explicit)
        self.assertNotIn("try 1 solved", batch_explicit)

    def test_lsp_unification_diff_local_hyp_dedup_and_cascades(self):
        self.file.write_text(
            "Lemma u (a b : nat) (H : a + 1 = b + 2) : a + 2 = b + 2.\n"
            "Proof.\n  apply H.\nQed.\n"
        )
        unify = self.invoke("check", "Example.v", ok=False)
        self.assertIn("type diff: 1 ↔ 2", unify)
        self.assertNotIn("signature:", unify)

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

        self.file.write_text(
            "Definition h (A : Type) (x : A) := x.\n"
            "Lemma bad_stmt : missing_ty.\n"
            "Proof.\n  exact I.\nQed.\n"
            "Lemma uses_bad_stmt : True.\n"
            "Proof. exact bad_stmt. Qed.\n"
            "Definition broken_def : nat := true.\n"
            "Definition uses_broken_def : nat := broken_def.\n"
            "Lemma evar_colon (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : nat) : nat.\n"
            "Proof. exact (h _ _). Qed.\n"
            "Lemma placeholder_env (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : nat) : nat.\n"
            "Proof. exact _. Qed.\n"
            "Lemma indep : bool.\n"
            "Proof. exact 0. Qed.\n"
        )
        cascade = self.invoke("check", "Example.v", ok=False)
        self.assertIn("additional errors:", cascade)
        extra = cascade.split("additional errors:", 1)[1]
        self.assertIn('The term "true" has type "bool" while it is expected to have type "nat".', extra)
        self.assertIn("Could not find an instance for the following existential variables:", extra)
        self.assertIn('Cannot infer this placeholder of type "nat"', extra)
        self.assertIn('The term "0" has type "nat" while it is expected to have type "bool".', extra)
        for suppressed in (
            "No proof-editing in progress",
            "bad_stmt was not found",
            "broken_def was not found",
            "Attempt to save an incomplete proof",
            "In environment:",
            "in environment:",
            "a15",
        ):
            self.assertNotIn(suppressed, extra)

        self.file.write_text(
            "Definition broken : nat := true.\n"
            "Qed.\n"
            "Lemma indep : bool.\n"
            "Proof. exact 0. Qed.\n"
        )
        stray_qed = self.invoke("check", "Example.v", ok=False)
        self.assertIn("additional errors:", stray_qed)
        stray_extra = stray_qed.split("additional errors:", 1)[1]
        self.assertIn('The term "0" has type "nat" while it is expected to have type "bool".', stray_extra)
        self.assertNotIn("No proof-editing in progress", stray_extra)

    def test_lsp_coqproject_noinit_external_lib_and_restart_on_config_change(self):
        import subprocess

        def build_ext(ext_dir, logical: str, unit_name: str, val_name: str, extra: str = "") -> None:
            ext_dir.mkdir(parents=True, exist_ok=True)
            (ext_dir / "ExtBase.v").write_text(
                'Declare ML Module "rocq-runtime.plugins.ltac".\n'
                'Global Set Default Proof Mode "Classic".\n'
                f"Inductive {unit_name} : Type := {val_name} : {unit_name}.\n"
                "Inductive paths {A : Type} (a : A) : forall _ : A, Type := idpath : paths a a.\n"
            )
            (ext_dir / "ExtMod.v").write_text(
                f"From {logical} Require Export ExtBase.\n"
                f"Definition id_val (x : {unit_name}) : {unit_name} := x.\n"
                + extra
            )
            for name in ("ExtBase.v", "ExtMod.v"):
                subprocess.run(
                    ["rocq", "compile", "-q", "-Q", str(ext_dir), logical,
                     "-noinit", "-indices-matter", str(ext_dir / name)],
                    check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                )

        ext1 = self.root / "ext1"
        ext2 = self.root / "ext2"
        build_ext(ext1, "ExtLib1", "Unit1", "tt1")
        build_ext(ext2, "ExtLib2", "Unit2", "tt2")

        proj = self.root / "proj"
        proj.mkdir()
        self.addCleanup(self.invoke, "stop", "--root", str(proj))
        coqproject = proj / "_CoqProject"
        coqproject.write_text(
            "-Q ../ext1 ExtLib1\n"
            "-arg -noinit\n"
            "-arg -indices-matter\n"
            '-arg "-w -notation-overridden"\n'
        )
        main = proj / "Main.v"
        main.write_text(
            "From ExtLib1 Require Import ExtMod.\n"
            "Theorem ok1 : paths (id_val tt1) tt1.\n"
            "Proof.\n"
            "  exact (idpath tt1).\n"
            "Qed.\n"
        )
        self.assertIn("checked Main.v (rocq-lsp)", self.invoke("check", str(main)))
        self.assertIn("paths (id_val tt1) tt1", self.invoke("probe", f"{main}:4"))

        # -noinit rejects Prelude nat inside rocq-lsp.
        main.write_text("From ExtLib1 Require Import ExtMod.\nDefinition bad := nat.\n")
        self.assertIn("nat was not found", self.invoke("check", str(main), ok=False))

        # -indices-matter rejects Type-indexed Set inductive inside rocq-lsp.
        main.write_text("Inductive idx (A : Type) : forall _ : A, Set := .\n")
        self.assertIn("Universe inconsistency", self.invoke("check", str(main), ok=False))

        # Removing -noinit restarts the session cleanly so Prelude nat is accepted.
        coqproject.write_text("-Q ../ext1 ExtLib1\n")
        main.write_text("Definition ok_nat : nat := 0.\n")
        self.assertIn("checked Main.v (rocq-lsp)", self.invoke("check", str(main)))

        # Changing coq_args and external_maps restarts the session cleanly.
        coqproject.write_text(
            "-Q ../ext2 ExtLib2\n"
            "-arg -noinit\n"
            "-arg -indices-matter\n"
        )
        main.write_text(
            "From ExtLib2 Require Import ExtMod.\n"
            "Definition ok2 : Unit2 := id_val tt2.\n"
        )
        self.assertIn("checked Main.v (rocq-lsp)", self.invoke("check", str(main)))

        # Rebuilding an external .vo restarts the warm rocq-lsp session via external digest identity.
        build_ext(ext2, "ExtLib2", "Unit2", "tt2", extra="Definition extra_tt2 : Unit2 := tt2.\n")
        main.write_text(
            "From ExtLib2 Require Import ExtMod.\n"
            "Definition ok_extra : Unit2 := extra_tt2.\n"
        )
        self.assertIn("checked Main.v (rocq-lsp)", self.invoke("check", str(main)))
        self.assertEqual(list(proj.glob("*.vo")), [])

    def test_lsp_primary_error_dedups_environment_and_keeps_inner_binders(self):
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
        big = self.invoke("check", "Example.v", ok=False)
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
        self.assertIn("no open proof", outside)
        self.assertIn("In environment", outside)
        self.assertIn("a : nat", outside)
        self.assertIn("b : nat", outside)
        self.assertIn("type diff: bool → nat", outside)

    def test_lsp_unclosed_scopes_rejected_by_check_but_allowed_by_probe(self):
        # Unclosed Section: check rejects at EOF while probe still works inside it.
        self.file.write_text("Section S.\nDefinition x := 1.\n")
        sec_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("error: The section S needs to be closed.", sec_err)
        self.assertIn("no open proof", sec_err)
        self.assertNotIn("checked Example.v", sec_err)
        self.assertIn("no open proof", self.invoke("probe", "Example.v:end"))

        self.file.write_text("Section S.\nLemma wip : True.\nProof.\n")
        self.assertIn("⊢ True", self.invoke("probe", "Example.v:end"))

        # Unclosed Module and Module Type are rejected by check; probe remains usable.
        self.file.write_text("Module M.\nDefinition x := 1.\n")
        mod_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("error: The module M needs to be closed.", mod_err)
        self.assertNotIn("checked Example.v", mod_err)
        self.assertIn("no open proof", self.invoke("probe", "Example.v:end"))

        self.file.write_text("Module Type T.\nParameter x : nat.\n")
        mt_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("error: The module type T needs to be closed.", mt_err)
        self.assertNotIn("checked Example.v", mt_err)
        self.assertIn("no open proof", self.invoke("probe", "Example.v:end"))

        # Nested open scopes report the innermost unclosed scope.
        self.file.write_text("Module M.\nSection S.\nDefinition x := 1.\n")
        nested_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("error: The section S needs to be closed.", nested_err)

        # Closing all scopes and adding module aliases passes cleanly via rocq-lsp.
        self.file.write_text(
            "Module Type T.\n  Parameter x : nat.\nEnd T.\n"
            "Module M : T.\n  Section S.\n    Definition x := 0.\n  End S.\nEnd M.\n"
            "Module Alias := M.\n"
        )
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))

    def test_lsp_signature_hint_compacts_long_universes(self):
        # Two modules make `big` ambiguous to source lookup so LSP runs `About big.`.
        self.file.write_text(
            "Module A.\n"
            "  Polymorphic Definition big (T0 T1 T2 T3 T4 : Type) (x : T0) : T0 := x.\n"
            "End A.\n"
            "Module B.\n"
            "  Polymorphic Definition big (T0 T1 T2 T3 T4 : Type) (x : T0) : T0 := x.\n"
            "End B.\n"
            "Import A.\n"
            "Definition bad := big nat nat nat nat nat true.\n"
        )
        out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature:", out)
        self.assertIn("big@{...} :", out)
        self.assertNotIn("u0 u1 u2 u3", out)
        self.assertIn("forall T0 : Type", out)

    def test_lsp_diagnostic_universe_compaction_and_inconsistency_preservation(self):
        # Primary and additional errors compact verbose @{...} after env dedup, keeping clean type_diff.
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            "Set Printing Universes.\n"
            "Parameter Poly : forall (A0 A1 A2 A3 A4 : Type), nat -> Type.\n"
            "Lemma bad1 : forall (A0 A1 A2 A3 A4 : Type) (H : Poly A0 A1 A2 A3 A4 0),\n"
            "  Poly A0 A1 A2 A3 A4 1.\n"
            "Proof.\n"
            "  intros A0 A1 A2 A3 A4 H.\n"
            "  exact H.\n"
            "Qed.\n"
            "Definition bad2 (H : Poly nat nat nat nat nat 0) : Poly nat nat nat nat nat 1 := H.\n"
        )
        out = self.invoke("check", "Example.v", ok=False)
        primary, rest = out.split("1 focused goal(s)", 1)
        self.assertIn("Poly@{...}", primary)
        self.assertIn("type diff: 0 → 1", primary)
        self.assertNotIn("In environment", primary)
        self.assertIn("additional errors:", rest)
        self.assertIn("Poly@{...}", rest.split("additional errors:", 1)[1])

        # Real pure universe-level mismatch stays verbatim in rocq-lsp check.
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

        # Real Universe inconsistency stays verbatim in rocq-lsp check.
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

    def _sigkill_session_daemon(self) -> None:
        root_arg = os.fsencode(self.root)
        pids = []
        for entry in Path("/proc").iterdir():
            if not entry.name.isdigit():
                continue
            try:
                argv = (entry / "cmdline").read_bytes().split(b"\0")
            except OSError:
                continue
            if len(argv) >= 3 and os.path.basename(argv[1]) == b"rocq_session.py" and argv[2] == root_arg:
                pids.append(int(entry.name))
        self.assertEqual(len(pids), 1, f"expected 1 session daemon for test root, found {pids}")
        os.kill(pids[0], signal.SIGKILL)
        key = hashlib.sha256(root_arg).hexdigest()
        address = f"\0rocq-proof-{os.geteuid()}-{key}"
        deadline = time.monotonic() + 5.0
        while time.monotonic() < deadline:
            with socket.socket(socket.AF_UNIX) as probe:
                try:
                    probe.connect(address)
                except ConnectionRefusedError:
                    return
            time.sleep(0.01)
        self.fail("session daemon socket stayed bound after SIGKILL")

    def test_live_session_flock_preserved_and_dead_session_cleaned_after_sigkill(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")

        self.file.write_text("Lemma ok : True. exact I. Qed.\n")
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        live_dirs = [p for p in cache.iterdir() if p.name.startswith(proof.SESSION_DIR_PREFIX) and p.is_dir()]
        self.assertEqual(len(live_dirs), 1)
        session_dir = live_dirs[0]

        # Live daemon holds flock on its .session-* dir: clean and forced prune preserve it.
        self.assertEqual(self.invoke("clean").strip(), "cache already empty")
        self.assertEqual(proof.prune_cache(cache, max_age_seconds=0, force=True), (0, 0))
        self.assertTrue(session_dir.is_dir())
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))

        # SIGKILL leaves .session-* on disk with flock released; clean sweeps it completely.
        self._sigkill_session_daemon()
        self.assertTrue(session_dir.is_dir())
        clean_out = self.invoke("clean")
        self.assertRegex(clean_out, r"removed [1-9]\d* cache files? \(\d+\.\d+ MB\)")
        self.assertFalse(session_dir.exists())

        # Start a fresh session, SIGKILL it, and verify opportunistic auto-prune sweeps the fresh dead dir.
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))
        live_dirs2 = [p for p in cache.iterdir() if p.name.startswith(proof.SESSION_DIR_PREFIX) and p.is_dir()]
        self.assertEqual(len(live_dirs2), 1)
        dead_dir2 = live_dirs2[0]
        self._sigkill_session_daemon()
        self.assertTrue(dead_dir2.is_dir())
        stamp = cache / proof.PRUNE_STAMP_NAME
        if stamp.exists():
            stamp.unlink()
        removed, _ = proof.prune_cache(cache, max_age_seconds=7 * 86400)
        self.assertGreaterEqual(removed, 1)
        self.assertFalse(dead_dir2.exists())

    def test_lsp_check_populates_shared_index_and_clean_status_tracks_daemon(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")
            lsp = importlib.import_module("rocq_lsp")

        (self.root / "_CoqProject").write_text("-Q . Demo\n")
        (self.root / "Base.v").write_text("Definition base_val : nat := 42.\n")
        self.file.write_text("From Demo Require Import Base.\nLemma ok : base_val = 42. reflexivity. Qed.\n")
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"

        # Live daemon is reported as active by clean --status and Base.vo is indexed for rocq_lsp.py.
        status_live = self.invoke("clean", "--status")
        self.assertIn(f"cache: {cache}\n", status_live)
        self.assertIn("objects: 1 .vo (", status_live)
        self.assertIn("sessions: 1 active (", status_live)
        self.assertIn("0 stale (0.0 MB)", status_live)

        coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
        lsp_cache = self.root / "lsp-cache"
        with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(cache), "ROCQ_PROOF_FLAGS": ""}):
            cmd = lsp.lsp_command(self.root, lsp_cache, coqlib)
        shared_vo = (lsp_cache / "shared-vo").resolve()
        self.assertEqual(cmd, ["rocq-lsp", "--coqlib", coqlib, "-Q", f"{shared_vo},Demo"])
        self.assertTrue((shared_vo / "Base.vo").is_symlink())

        # After SIGKILL, clean --status sees 1 stale session and clean --stale-sessions removes only it.
        self._sigkill_session_daemon()
        status_dead = self.invoke("clean", "--status")
        self.assertIn("objects: 1 .vo (", status_dead)
        self.assertIn("sessions: 0 active (0.0 MB), 1 stale (", status_dead)

        stale_out = self.invoke("clean", "--stale-sessions")
        self.assertRegex(stale_out, r"removed 1 stale session \(\d+\.\d+ MB\)")
        status_after = self.invoke("clean", "--status")
        self.assertIn("objects: 1 .vo (", status_after)
        self.assertIn("sessions: 0 active (0.0 MB), 0 stale (0.0 MB)", status_after)

    def test_lsp_warm_daemon_refreshes_pointer_and_indexes_cached_target(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")
            lsp = importlib.import_module("rocq_lsp")

        (self.root / "_CoqProject").write_text("-Q . Demo\n")
        (self.root / "Base.v").write_text("Definition base_val : nat := 42.\n")
        self.file.write_text("From Demo Require Import Base.\nLemma ok : base_val = 42. reflexivity. Qed.\n")

        xdg = self.tmpdir / "xdg_warm"
        cache_a = self.tmpdir / "cache_a"
        cache_b = self.tmpdir / "cache_b"
        cache_a.mkdir(mode=0o700)
        cache_b.mkdir(mode=0o700)
        self.env["XDG_CACHE_HOME"] = str(xdg)

        def invoke_with_cache(cache_dir: Path, *args: str) -> str:
            saved = self.env.get("ROCQ_PROOF_CACHE_DIR")
            self.env["ROCQ_PROOF_CACHE_DIR"] = str(cache_dir)
            try:
                return self.invoke(*args)
            finally:
                if saved is None:
                    self.env.pop("ROCQ_PROOF_CACHE_DIR", None)
                else:
                    self.env["ROCQ_PROOF_CACHE_DIR"] = saved

        try:
            # 1. Start warm daemon in cache_a, then populate Example.vo in cache_a via verify.
            self.assertIn("checked Example.v (rocq-lsp)", invoke_with_cache(cache_a, "check", "Example.v"))
            invoke_with_cache(cache_a, "verify", "Example.v")

            # 2. Switch pointer to cache_b via verify.
            invoke_with_cache(cache_b, "verify", "Example.v")
            with patch.dict(os.environ, {"XDG_CACHE_HOME": str(xdg)}, clear=False):
                self.assertEqual(proof.resolve_lsp_pointer(self.root), cache_b)

            # 3. Warm daemon hit in cache_a refreshes pointer back to cache_a and indexes cached Example.vo.
            self.assertIn("checked Example.v (rocq-lsp)", invoke_with_cache(cache_a, "check", "Example.v"))
            coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
            with patch.dict(
                os.environ,
                {"XDG_CACHE_HOME": str(xdg), "ROCQ_PROOF_FLAGS": ""},
                clear=False,
            ):
                os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
                self.assertEqual(proof.resolve_lsp_pointer(self.root), cache_a)
                lsp_cache = self.root / "lsp-warm-cache"
                cmd = lsp.lsp_command(self.root, lsp_cache, coqlib)
            shared_vo = (lsp_cache / "shared-vo").resolve()
            self.assertEqual(cmd, ["rocq-lsp", "--coqlib", coqlib, "-Q", f"{shared_vo},Demo"])
            self.assertEqual(Path(os.readlink(shared_vo / "Example.vo")).parent, cache_a)
        finally:
            invoke_with_cache(cache_a, "stop", "--all")

    def test_lsp_broken_pipe_preserves_failure_exit_code(self):
        # Multi-line failing LSP check (>4KB output) truncated after 1 line on stderr=STDOUT
        # must exit 1 (not 120, not 0).
        long_ty = " + ".join(str(k) for k in range(100))
        hyps = " ".join(f"(h{i} : {long_ty} = {long_ty})" for i in range(15))
        conj = " /\\ ".join([f"({long_ty} = {long_ty} + 1)"] * 10)
        self.file.write_text(
            f"Lemma bad : forall {hyps}, {conj}.\nProof.\n  intros. repeat split.\n  exact O.\nQed.\n"
            + "".join(f"Definition bad_extra_{i} : nat := true.\n" for i in range(6))
        )
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            proc = subprocess.Popen(
                [sys.executable, TOOL, "check", "Example.v"],
                cwd=self.root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            assert proc.stdout is not None
            try:
                if hasattr(fcntl, "F_SETPIPE_SZ"):
                    fcntl.fcntl(proc.stdout.fileno(), fcntl.F_SETPIPE_SZ, 4096)
            except OSError:
                pass
            first_line = proc.stdout.readline().decode()
            proc.stdout.close()
            rc = proc.wait()
            self.assertIn("Example.v:", first_line)
            self.assertEqual(rc, 1)
            self.assertEqual(list(Path(scratch).iterdir()), [])

        # Pending proof failure in LSP check with an already-broken pipe also exits 1 (not 120, not 0).
        self.file.write_text("Lemma open_pf : True.\nProof.\n")
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            r_fd, w_fd = os.pipe()
            os.close(r_fd)
            try:
                proc = subprocess.run(
                    [sys.executable, TOOL, "check", "Example.v"],
                    cwd=self.root, env=env, stdout=w_fd, stderr=w_fd,
                )
            finally:
                os.close(w_fd)
            self.assertEqual(proc.returncode, 1)
            self.assertEqual(list(Path(scratch).iterdir()), [])

    def test_lsp_multifile_signature_hints_respect_local_visibility_and_hypotheses(self):
        (self.root / "Other.v").write_text(
            "Local Definition z := 0.\n"
            "Definition u (n : nat) : nat := n.\n"
        )

        # (a) Local Definition z in Other.v must not attach as signature on pose/let errors in Example.v.
        self.file.write_text(
            "Goal True.\n"
            "Proof.\n"
            "  pose (z := 0).\n"
            "  exact (z 1).\n"
            "Qed.\n"
        )
        pose_err = self.invoke("check", "Example.v", ok=False)
        self.assertNotIn("signature:", pose_err)
        self.assertNotIn("Other.z", pose_err)

        self.file.write_text(
            "Definition bad_z := let z := fun n : nat => n in z true.\n"
        )
        let_err = self.invoke("check", "Example.v", ok=False)
        self.assertNotIn("signature:", let_err)
        self.assertNotIn("Other.z", let_err)

        # (b) Same-file Local Definition helper still attaches signature: Example.helper in a multi-file project.
        self.file.write_text(
            "Local Definition helper (n : nat) : nat := n.\n"
            "Definition bad_helper := helper true.\n"
        )
        local_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature: Example.helper", local_err)

        # (c) Local proof hypothesis u : nat suppresses unrelated public Other.u signature on Illegal application.
        self.file.write_text(
            "Goal forall u : nat, nat.\n"
            "Proof.\n"
            "  intro u.\n"
            "  exact (u 0).\n"
            "Qed.\n"
        )
        hyp_err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("Illegal application", hyp_err)
        self.assertNotIn("signature:", hyp_err)
        self.assertNotIn("Other.u", hyp_err)

    def test_lsp_signature_multiline_bullets_braces_and_point_zero_cli(self):
        # First-sentence (point == 0) external stdlib error.
        self.file.write_text("Definition bad0 := Nat.add true.\n")
        out0 = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature: Nat.add : nat -> nat -> nat", out0)
        # Immediate unchanged re-check keeps working on the live session.
        self.assertIn("signature: Nat.add : nat -> nat -> nat", self.invoke("check", "Example.v", ok=False))

        # Multiline Definition error.
        self.file.write_text(
            "Definition ok := 0.\n"
            "Definition bad_multi (x : nat) : nat :=\n"
            "  Nat.add\n"
            "    true\n"
            "    x.\n"
        )
        out_multi = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature: Nat.add : nat -> nat -> nat", out_multi)

        # Proof bullet (-) and { ... } subgoal block errors.
        self.file.write_text(
            "Goal True /\\ (nat -> 0 = 0).\n"
            "Proof.\n"
            "  split.\n"
            "  - exact I.\n"
            "  - { intro x.\n"
            "      exact (Nat.add true). }\n"
            "Qed.\n"
        )
        out_bullet = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature: Nat.add : nat -> nat -> nat", out_bullet)
        self.assertIn("x : nat", out_bullet)

        # Immediate edited fix succeeds on the same session.
        self.file.write_text("Definition good := Nat.add 1 2.\n")
        self.assertIn("checked Example.v (rocq-lsp)", self.invoke("check", "Example.v"))


@unittest.skipUnless(HAS_LSP, "requires Linux and rocq-lsp")
class LspSignatureSessionTest(unittest.TestCase):
    def setUp(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            self.session_mod = importlib.import_module("rocq_session")
            self.rpc_mod = importlib.import_module("rocq_rpc")
            self.diag_mod = importlib.import_module("rocq_diagnostics")
            self.recovery_mod = importlib.import_module("rocq_recovery")
            self.proof_mod = self.session_mod.proof
        temp = tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR"))
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.cache = self.root / "cache"
        self.cache.mkdir(mode=0o700)
        self.file = self.root / "Example.v"
        xdg_patch = patch.dict(os.environ, {"XDG_CACHE_HOME": str(self.root / "xdg-cache")}, clear=False)
        xdg_patch.start()
        self.addCleanup(xdg_patch.stop)
        cache_patch = patch.object(self.proof_mod, "cache_dir", return_value=self.cache)
        cache_patch.start()
        self.addCleanup(cache_patch.stop)
        self.session = self.session_mod.Session(self.root)
        self.addCleanup(self.session.close)

    def _request(self, target: str = "Example.v", *, timeout: float | None = 30.0) -> dict:
        return {
            "action": "check",
            "file": target,
            "maps": [("-Q", ".", "")],
            "external_maps": [],
            "coq_args": [],
            "timeout": timeout,
            "jobs": 1,
            "settings": self.session_mod.settings(),
            "at": None,
        }

    def test_incremental_signature_avoids_batch_compile_and_preserves_staged_file(self):
        # Two dependency modules define `dup` so source lookup stays ambiguous and uses LSP About.
        (self.root / "LibA.v").write_text("Definition dup (n : nat) : nat := n.\n")
        (self.root / "LibB.v").write_text("Definition dup (b : bool) : bool := b.\n")
        compiled_sources: list[Path] = []
        orig_compile = self.proof_mod.Project.compile

        def spy_compile(proj, src, *args, **kwargs):
            compiled_sources.append(Path(src))
            self.assertNotEqual(Path(src), Path("Example.v"), "Session.inspect must not call Project.compile(target)")
            return orig_compile(proj, src, *args, **kwargs)

        spy_compile_patch = patch.object(self.proof_mod.Project, "compile", autospec=True, side_effect=spy_compile)
        no_query = patch.object(
            self.proof_mod.Project,
            "query_each",
            side_effect=AssertionError("Session.inspect must not call Project.query_each"),
        )
        with spy_compile_patch, no_query:
            # 1. External stdlib symbol at first sentence (point == 0).
            src_stdlib = b"Definition bad0 := Nat.add true.\n"
            self.file.write_bytes(src_stdlib)
            r0 = self.session.inspect(self._request())
            issue0 = self.session_mod.first_error(r0)
            assert issue0 is not None
            self.assertIn("Nat.add : nat -> nat -> nat", issue0.get("signature", ""))
            self.assertNotIn("signature_error", r0)
            self.assertEqual(compiled_sources, [])
            assert self.session.document is not None
            self.assertEqual(self.session.document.path.read_bytes(), src_stdlib)
            self.assertNotIn(b"About ", self.session.document.path.read_bytes())
            self.assertNotEqual(self.session.document.source, src_stdlib)
            pid0 = r0["lsp_pid"]

            # 2. Immediate unchanged re-check reuses the active server and still resolves signature.
            r0_again = self.session.inspect(self._request())
            issue0_again = self.session_mod.first_error(r0_again)
            assert issue0_again is not None
            self.assertEqual(r0_again["lsp_pid"], pid0)
            self.assertIn("Nat.add : nat -> nat -> nat", issue0_again.get("signature", ""))
            self.assertEqual(self.session.document.path.read_bytes(), src_stdlib)

            # 3. Multiline Definition + proof bullet (-) / { ... } subgoal block errors.
            src_multi = (
                b"Definition ok := 0.\n"
                b"Definition bad_multi (x : nat) : nat :=\n"
                b"  Nat.add\n"
                b"    true\n"
                b"    x.\n"
            )
            self.file.write_bytes(src_multi)
            r_multi = self.session.inspect(self._request())
            issue_multi = self.session_mod.first_error(r_multi)
            assert issue_multi is not None
            self.assertEqual(r_multi["lsp_pid"], pid0)
            self.assertIn("Nat.add : nat -> nat -> nat", issue_multi.get("signature", ""))
            self.assertEqual(self.session.document.path.read_bytes(), src_multi)

            src_proof = (
                b"Goal True /\\ (nat -> 0 = 0).\n"
                b"Proof.\n"
                b"  split.\n"
                b"  - exact I.\n"
                b"  - { intro x.\n"
                b"      exact (Nat.add true). }\n"
                b"Qed.\n"
            )
            self.file.write_bytes(src_proof)
            r_proof = self.session.inspect(self._request())
            issue_proof = self.session_mod.first_error(r_proof)
            assert issue_proof is not None
            self.assertEqual(r_proof["lsp_pid"], pid0)
            self.assertIn("Nat.add : nat -> nat -> nat", issue_proof.get("signature", ""))
            self.assertEqual(self.session.document.path.read_bytes(), src_proof)

            # 4. Immediate edited fix leaves the session healthy with zero errors.
            src_fixed = b"Definition fixed := Nat.add 1 2.\n"
            self.file.write_bytes(src_fixed)
            r_fixed = self.session.inspect(self._request())
            self.assertEqual(r_fixed["lsp_pid"], pid0)
            self.assertIsNone(self.session_mod.first_error(r_fixed))
            self.assertEqual(self.session.document.path.read_bytes(), src_fixed)
            self.assertEqual(compiled_sources, [])

            # 5. Ambiguous multi-file symbol resolves in the active import context; only dependencies compile once.
            src_ambig = b"Require Import LibA LibB.\nImport LibA.\nDefinition bad := dup true.\n"
            self.file.write_bytes(src_ambig)
            r_ambig = self.session.inspect(self._request())
            issue_ambig = self.session_mod.first_error(r_ambig)
            assert issue_ambig is not None
            self.assertIn("dup : nat -> nat", issue_ambig.get("signature", ""))
            self.assertIn("LibA.dup", issue_ambig.get("signature", ""))
            self.assertNotIn("signature_error", r_ambig)
            self.assertEqual(set(compiled_sources), {Path("LibA.v"), Path("LibB.v")})
            assert self.session.document is not None
            self.assertEqual(self.session.document.path.read_bytes(), src_ambig)

            # Warm re-check of ambiguous multi-file symbol invokes zero Project.compile calls.
            compiled_sources.clear()
            r_ambig_warm = self.session.inspect(self._request())
            issue_ambig_warm = self.session_mod.first_error(r_ambig_warm)
            assert issue_ambig_warm is not None
            self.assertEqual(r_ambig_warm["lsp_pid"], r_ambig["lsp_pid"])
            self.assertEqual(compiled_sources, [])
            self.assertIn("LibA.dup", issue_ambig_warm.get("signature", ""))
            self.assertEqual(self.session.document.path.read_bytes(), src_ambig)

    def test_local_hypothesis_and_nonexistent_symbol_suppress_signature(self):
        # Local goal hypothesis suppresses signature even when Document.about is queried directly.
        src_hyp = b"Goal forall h : nat, nat.\nProof.\n  intro h.\n  exact (h 0).\nQed.\n"
        self.file.write_bytes(src_hyp)
        r_hyp = self.session.inspect(self._request())
        issue_hyp = self.session_mod.first_error(r_hyp)
        assert issue_hyp is not None
        self.assertNotIn("signature", issue_hyp)
        self.assertNotIn("signature_error", r_hyp)
        assert self.session.document is not None
        err_off = self.proof_mod.byte_offset(src_hyp, issue_hyp["start"])
        point = self.session_mod.sentence_prefix_offset(src_hyp, err_off)
        hyp_info = self.session.document.about(src_hyp, point, "h")
        self.assertIn("Hypothesis of the goal context.", hyp_info)
        self.assertFalse(self.recovery_mod.should_attach_signature("h", hyp_info, showing_goals=True))
        self.assertEqual(self.session.document.path.read_bytes(), src_hyp)

        # Nonexistent top-level symbol (shadowed by inner let) triggers Document.about and suppresses signature.
        src_missing = b"Definition bad_missing := let ghost_fn := fun n : nat => n in ghost_fn true.\n"
        self.file.write_bytes(src_missing)
        r_missing = self.session.inspect(self._request())
        issue_missing = self.session_mod.first_error(r_missing)
        assert issue_missing is not None
        self.assertNotIn("signature", issue_missing)
        self.assertNotIn("signature_error", r_missing)
        self.assertEqual(self.session.document.path.read_bytes(), src_missing)

    def test_about_timeout_and_disconnect_close_session_and_preserve_primary_diagnostic(self):
        src = b"Definition bad := Nat.add true.\n"
        self.file.write_bytes(src)

        # Real deadline expiration during Document.about caps at ABOUT_TIMEOUT, closes the session,
        # and still returns the primary diagnostic.
        def slow_about(doc, data, point, name):
            time.sleep(1.0)
            return ""

        with (
            patch.object(self.session_mod, "ABOUT_TIMEOUT", 0.1),
            patch.object(self.rpc_mod.Document, "about", autospec=True, side_effect=slow_about),
        ):
            r_timeout = self.session.inspect(self._request(timeout=30.0))
        issue = self.session_mod.first_error(r_timeout)
        assert issue is not None
        self.assertNotIn("signature", issue)
        self.assertIn("timeout", r_timeout.get("signature_error", ""))
        self.assertIsNone(self.session.document)
        self.assertIsNone(self.session.identity)
        old_pid = r_timeout["lsp_pid"]

        # Subsequent inspect transparently restarts a fresh server and attaches the signature.
        r_recovered = self.session.inspect(self._request())
        issue_recovered = self.session_mod.first_error(r_recovered)
        assert issue_recovered is not None
        self.assertNotEqual(r_recovered["lsp_pid"], old_pid)
        self.assertIn("Nat.add : nat -> nat -> nat", issue_recovered.get("signature", ""))
        self.assertNotIn("signature_error", r_recovered)
        mid_pid = r_recovered["lsp_pid"]

        # OSError / broken pipe during Document.about also closes the session and keeps the primary error.
        with patch.object(self.rpc_mod.Document, "about", side_effect=BrokenPipeError("broken pipe")):
            r_os = self.session.inspect(self._request())
        self.assertIsNotNone(self.session_mod.first_error(r_os))
        self.assertIn("broken pipe", r_os.get("signature_error", ""))
        self.assertIsNone(self.session.document)
        self.assertIsNone(self.session.identity)

        # Server death causing disconnect ProofError during Document.about also closes the session cleanly.
        r_after_os = self.session.inspect(self._request())
        self.assertNotEqual(r_after_os["lsp_pid"], mid_pid)
        issue_after_os = self.session_mod.first_error(r_after_os)
        assert issue_after_os is not None
        self.assertIn("Nat.add : nat -> nat -> nat", issue_after_os.get("signature", ""))
        third_pid = r_after_os["lsp_pid"]

        orig_about = self.rpc_mod.Document.about

        def dying_about(doc, data, point, name):
            doc.server.kill()
            doc.server.wait(timeout=2)
            return orig_about(doc, data, point, name)

        with patch.object(self.rpc_mod.Document, "about", autospec=True, side_effect=dying_about):
            r_dead = self.session.inspect(self._request())
        self.assertIsNotNone(self.session_mod.first_error(r_dead))
        self.assertIn("signature_error", r_dead)
        self.assertIsNone(self.session.document)
        self.assertIsNone(self.session.identity)

        r_final = self.session.inspect(self._request())
        self.assertNotEqual(r_final["lsp_pid"], third_pid)
        issue_final = self.session_mod.first_error(r_final)
        assert issue_final is not None
        self.assertIn("Nat.add : nat -> nat -> nat", issue_final.get("signature", ""))


class SentencePrefixUnitTest(unittest.TestCase):
    def test_sentence_prefix_offset_edge_cases(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            session = importlib.import_module("rocq_session")
            diag = importlib.import_module("rocq_diagnostics")

        # Line 1 error (no prior sentence) -> 0.
        src0 = b"Definition bad := Nat.add true.\n"
        self.assertEqual(session.sentence_prefix_offset(src0, diag.byte_offset(src0, "1:26")), 0)

        # Comment with dots on line 1 still returns 0.
        src_comment = b"(* a. b. *) Definition bad := Nat.add true.\n"
        self.assertEqual(session.sentence_prefix_offset(src_comment, diag.byte_offset(src_comment, "1:38")), 0)

        # Qualified name dot right before err_off must not be mistaken for a sentence terminator.
        src_qual = b"Definition ok := 0.\nDefinition bad := Nat.add true.\n"
        qual_off = src_qual.index(b"add")
        self.assertEqual(session.sentence_prefix_offset(src_qual, qual_off), len(b"Definition ok := 0."))

        # UTF-8 bytes before previous sentence end are converted back to exact byte offsets.
        src_utf8 = "(* 🐬日本語 *) Definition ok := 0.\nDefinition bad := Nat.add true.\n".encode("utf-8")
        utf8_off = diag.byte_offset(src_utf8, "2:26")
        self.assertEqual(
            session.sentence_prefix_offset(src_utf8, utf8_off),
            len("(* 🐬日本語 *) Definition ok := 0.".encode("utf-8")),
        )

        # Error directly on the terminating period lands at the previous sentence end.
        dot_off = len(src_qual) - 2
        self.assertEqual(session.sentence_prefix_offset(src_qual, dot_off), len(b"Definition ok := 0."))


class StopMessageUnitTest(unittest.TestCase):
    def test_stop_reports_running_vs_idle_session(self):
        import importlib
        import io
        import types
        from contextlib import redirect_stdout
        from pathlib import Path
        from unittest.mock import patch
        from proof_cli import TOOL

        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            session = importlib.import_module("rocq_session")

        args = types.SimpleNamespace(mode="stop", root=Path("nonexistent"))
        for response, expected in (({"stopped": True}, "session stopped"), ({"stopped": False}, "no running session")):
            buf = io.StringIO()
            with patch.object(session, "transact", return_value=response), redirect_stdout(buf):
                session.run(args)
            self.assertEqual(buf.getvalue().strip(), expected)


class TimeoutFormattingUnitTest(unittest.TestCase):
    def test_timeout_context_compacts_long_sentences_and_reports_command_location(self):
        import importlib
        from pathlib import Path
        from unittest.mock import patch
        from proof_cli import TOOL

        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            diag = importlib.import_module("rocq_diagnostics")
            recovery = importlib.import_module("rocq_recovery")
            session = importlib.import_module("rocq_session")

        # Long last completed (>180 chars) and long hung Definition (>240 chars) keep head + tail.
        long_prev = (
            "Lemma prev_lemma "
            + " ".join(f"(a{i} : nat)" for i in range(1, 20))
            + " : a1 + a2 = a1 + a2.\n"
        )
        long_hung = (
            "  (* 🐬 slow definition *)\n"
            "  Definition huge_hung_def "
            + " ".join(f"(x{i} : nat)" for i in range(1, 25))
            + " : nat :=\n"
            "    Eval vm_compute in (Nat.pow 2 30).\n"
        )
        src = (long_prev + "\n" + long_hung).encode()
        offset = len(long_prev.rstrip("\n").encode())

        last, cmd = recovery.timeout_context(src, offset)
        assert last is not None and cmd is not None
        loc_prefix, last_body = last.split("  ", 1)
        self.assertEqual(loc_prefix, "1:0")
        self.assertLessEqual(len(last_body), 180)
        self.assertTrue(last_body.startswith("Lemma prev_lemma (a1 : nat)"), last_body)
        self.assertIn(" … ", last_body)
        self.assertTrue(last_body.endswith(": a1 + a2 = a1 + a2."), last_body)

        self.assertLessEqual(len(cmd), 240)
        self.assertTrue(cmd.startswith("Definition huge_hung_def (x1 : nat)"), cmd)
        self.assertIn(" … ", cmd)
        self.assertTrue(cmd.endswith("Eval vm_compute in (Nat.pow 2 30)."), cmd)

        cmd_offset = recovery.timeout_command_offset(src, offset)
        self.assertEqual(cmd_offset, src.index(b"Definition huge_hung_def"))
        self.assertEqual(diag.location(src, cmd_offset), "4:2")

        self.assertEqual(recovery.format_timeout_command(src, offset), f"{cmd} (at 4:2)")

        formatted = session.format_lsp_timeout(Path("Example.v"), src, offset, "rocq-lsp timeout after 5s")
        self.assertIn(f"last completed: {last}", formatted)
        self.assertIn(f"command: {cmd} (at 4:2)", formatted)

        # Medium sentences (111..180 for last, 111..240 for command) stay intact without ellipsis.
        med_prev = "Lemma med_prev " + " ".join(f"(p{i} : nat)" for i in range(1, 10)) + " : True.\n"
        med_hung = (
            "Definition med_hung " + " ".join(f"(q{i} : nat)" for i in range(1, 14))
            + " : nat := Nat.pow 2 30.\n"
        )
        med_src = (med_prev + med_hung).encode()
        med_offset = len(med_prev.rstrip("\n").encode())
        med_last, med_cmd = recovery.timeout_context(med_src, med_offset)
        assert med_last is not None and med_cmd is not None
        self.assertGreater(len(med_last.split("  ", 1)[1]), 110)
        self.assertGreater(len(med_cmd), 110)
        self.assertNotIn(" … ", med_last)
        self.assertNotIn(" … ", med_cmd)
        self.assertTrue(med_cmd.endswith("Nat.pow 2 30."))

        # Same-line hung command omits redundant (at LINE:COL).
        same_line = b"Goal True. Proof. idtac. spin. Qed.\n"
        same_off = diag.byte_offset(same_line, "1:24")
        same_fmt = session.format_lsp_timeout(Path("Example.v"), same_line, same_off, "rocq-lsp timeout after 1s")
        self.assertIn("command: spin.", same_fmt)
        self.assertNotIn("(at ", same_fmt)

        # Before first completed sentence: line 1 omits (at ...), later line after comment includes (at LINE:COL).
        first_line = b"Eval vm_compute in (Nat.pow 2 30).\n"
        first_fmt = session.format_lsp_timeout(Path("Example.v"), first_line, 0, "rocq-lsp timeout after 1s")
        self.assertIn("(before the first completed sentence)", first_fmt)
        self.assertIn("command: Eval vm_compute in (Nat.pow 2 30).", first_fmt)
        self.assertNotIn("(at ", first_fmt)

        comment_lead = b"(* header\n   comment *)\n  Eval vm_compute in (Nat.pow 2 30).\n"
        lead_fmt = session.format_lsp_timeout(Path("Example.v"), comment_lead, 0, "rocq-lsp timeout after 1s")
        self.assertIn("command: Eval vm_compute in (Nat.pow 2 30). (at 3:2)", lead_fmt)

        self.assertEqual(recovery.format_timeout_command(same_line, same_off), "spin.")
        self.assertEqual(recovery.format_timeout_command(first_line, 0), "Eval vm_compute in (Nat.pow 2 30).")
        self.assertEqual(recovery.format_timeout_command(comment_lead, 0), "Eval vm_compute in (Nat.pow 2 30). (at 3:2)")

        # No following command returns None for timeout_command_offset and format_timeout_command.
        trailing_only = b"Goal True.\n(* trailing *)\n"
        trailing_off = diag.byte_offset(trailing_only, "1:10")
        self.assertIsNone(recovery.timeout_command_offset(trailing_only, trailing_off))
        self.assertIsNone(recovery.format_timeout_command(trailing_only, trailing_off))


class LspSafetyUnitTest(unittest.TestCase):
    def setUp(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            self.rpc = importlib.import_module("rocq_rpc")
            self.session = importlib.import_module("rocq_session")
            self.lsp = importlib.import_module("rocq_lsp")
            self.diag = importlib.import_module("rocq_diagnostics")

    def test_raise_oom_score_adj_helper(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as td:
            p = Path(td) / "oom_score_adj"
            p.write_text("0\n", encoding="ascii")
            self.assertTrue(self.rpc.raise_oom_score_adj(500, path=p))
            self.assertEqual(p.read_text(encoding="ascii").strip(), "500")

            # Negative value shorter/longer length overwrites cleanly without trailing bytes.
            p.write_text("-250\n", encoding="ascii")
            self.assertTrue(self.rpc.raise_oom_score_adj(500, path=p))
            self.assertEqual(p.read_text(encoding="ascii").strip(), "500")

            # Already >= target is never lowered or rewritten.
            self.assertFalse(self.rpc.raise_oom_score_adj(500, path=p))
            p.write_text("800\n", encoding="ascii")
            self.assertFalse(self.rpc.raise_oom_score_adj(500, path=p))
            self.assertEqual(p.read_text(encoding="ascii").strip(), "800")

            # Missing path / EACCES ignored without raising.
            self.assertFalse(self.rpc.raise_oom_score_adj(500, path=Path(td) / "missing"))
            with patch("builtins.open", side_effect=PermissionError("denied")):
                self.assertFalse(self.rpc.raise_oom_score_adj(500, path=p))

    def test_rocq_lsp_wrapper_raises_oom_score_adj_before_exec(self):
        events: list[str] = []
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as td:
            root = Path(td)
            with (
                patch.object(self.lsp.Path, "cwd", return_value=root),
                patch.dict(os.environ, {"XDG_CACHE_HOME": str(root / "cache")}),
                patch.object(self.lsp.subprocess, "check_output", return_value="/coqlib\n"),
                patch.object(self.lsp, "lsp_command", return_value=["rocq-lsp", "--coqlib", "/coqlib"]),
                patch.object(self.lsp.os, "chdir", side_effect=lambda _: events.append("chdir")),
                patch.object(self.lsp, "raise_oom_score_adj", side_effect=lambda: events.append("oom") or True),
                patch.object(self.lsp.os, "execvp", side_effect=lambda *_: events.append("execvp")),
            ):
                self.lsp.main()
        self.assertEqual(events, ["chdir", "oom", "execvp"])

    def test_memory_and_env_thresholds(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as td:
            memfile = Path(td) / "meminfo"
            memfile.write_text(
                "MemTotal:       16777216 kB\n"
                "MemFree:         4194304 kB\n"
                "MemAvailable:    8388608 kB\n",
                encoding="ascii",
            )
            self.assertEqual(self.rpc.meminfo_mb(memfile), (16384, 8192))
            self.assertIsNone(self.rpc.meminfo_mb(Path(td) / "missing"))

            proc_dir = Path(td) / "proc" / "4242"
            proc_dir.mkdir(parents=True)
            (proc_dir / "status").write_text("Name:\trocq-lsp\nVmRSS:\t  524288 kB\n", encoding="ascii")
            self.assertEqual(self.rpc.process_rss_kb(4242, proc_root=Path(td) / "proc"), 524288)
            self.assertIsNone(self.rpc.process_rss_kb(9999, proc_root=Path(td) / "proc"))

        # Defaults & clamping.
        self.assertEqual(self.session.DEFAULT_MAX_SESSIONS, 2)
        self.assertEqual(self.session.IDLE_TIMEOUT, 300)
        with patch.dict(os.environ, {}, clear=False):
            for key in (
                "ROCQ_PROOF_MAX_SESSIONS",
                "ROCQ_PROOF_IDLE_TIMEOUT",
                "ROCQ_PROOF_MIN_AVAIL_MB",
                "ROCQ_PROOF_LSP_MAX_MEM_MB",
            ):
                os.environ.pop(key, None)
            self.assertEqual(self.session.max_sessions(), 2)
            self.assertEqual(self.session.idle_timeout(), 300.0)
            self.assertEqual(self.session.min_avail_mb(8192), 819)
            self.assertEqual(self.session.min_avail_mb(65536), 2048)
            with patch.object(self.rpc, "meminfo_mb", return_value=(1024, 512)):
                self.assertEqual(self.rpc.lsp_max_mem_mb(), 512)
            with patch.object(self.rpc, "meminfo_mb", return_value=(8192, 4096)):
                self.assertEqual(self.rpc.lsp_max_mem_mb(), 2048)
            with patch.object(self.rpc, "meminfo_mb", return_value=(65536, 32768)):
                self.assertEqual(self.rpc.lsp_max_mem_mb(), 4096)

        with patch.dict(os.environ, {
            "ROCQ_PROOF_MAX_SESSIONS": "0",
            "ROCQ_PROOF_IDLE_TIMEOUT": "45.5",
            "ROCQ_PROOF_MIN_AVAIL_MB": "1024",
            "ROCQ_PROOF_LSP_MAX_MEM_MB": "1536",
        }):
            self.assertEqual(self.session.max_sessions(), 0)
            self.assertEqual(self.session.idle_timeout(), 45.5)
            self.assertEqual(self.session.min_avail_mb(65536), 1024)
            self.assertEqual(self.rpc.lsp_max_mem_mb(), 1536)

        for key, bad in (
            ("ROCQ_PROOF_MAX_SESSIONS", "-1"),
            ("ROCQ_PROOF_MAX_SESSIONS", "abc"),
            ("ROCQ_PROOF_IDLE_TIMEOUT", "0"),
            ("ROCQ_PROOF_IDLE_TIMEOUT", "nan"),
            ("ROCQ_PROOF_MIN_AVAIL_MB", "-5"),
            ("ROCQ_PROOF_LSP_MAX_MEM_MB", "0"),
        ):
            with patch.dict(os.environ, {key: bad}):
                fn = {
                    "ROCQ_PROOF_MAX_SESSIONS": self.session.max_sessions,
                    "ROCQ_PROOF_IDLE_TIMEOUT": self.session.idle_timeout,
                    "ROCQ_PROOF_MIN_AVAIL_MB": lambda: self.session.min_avail_mb(8192),
                    "ROCQ_PROOF_LSP_MAX_MEM_MB": self.rpc.lsp_max_mem_mb,
                }[key]
                with self.assertRaises(self.diag.ProofError):
                    fn()

    def test_max_sessions_zero_and_stop_all_messages(self):
        import io
        import types
        from contextlib import redirect_stdout

        args_check = types.SimpleNamespace(
            mode="check",
            root=Path("nonexistent"),
            file=Path("Example.v"),
            maps=[],
            external_maps=[],
            coq_args=[],
            timeout=10.0,
            jobs=1,
            at=None,
            goals=(),
        )
        with (
            patch.dict(os.environ, {"ROCQ_PROOF_MAX_SESSIONS": "0"}),
            patch.object(self.session, "settings", return_value="stub"),
        ):
            self.assertFalse(self.session.run(args_check))

        args_stop_all = types.SimpleNamespace(mode="stop", root=Path("nonexistent"), all=True)
        for count, expected in ((2, "stopped 2 session(s)"), (0, "no running session")):
            buf = io.StringIO()
            with patch.object(self.session, "stop_all_sessions", return_value=count), redirect_stdout(buf):
                self.assertTrue(self.session.run(args_stop_all))
            self.assertEqual(buf.getvalue().strip(), expected)


def _child_pids(parent_pid: int) -> list[int]:
    children = []
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            stat_text = (entry / "stat").read_text(encoding="ascii", errors="replace")
            fields = stat_text.rsplit(")", 1)[1].split()
            if int(fields[1]) == parent_pid:
                children.append(int(entry.name))
        except (OSError, IndexError, ValueError):
            continue
    return children


def _pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    try:
        status = (Path("/proc") / str(pid) / "status").read_text(encoding="ascii", errors="replace")
        for line in status.splitlines():
            if line.startswith("State:") and "\tZ" in line:
                return False
    except OSError:
        return False
    return True


@unittest.skipUnless(HAS_LSP, "requires Linux and rocq-lsp")
class LspSafetyIntegrationTest(unittest.TestCase):
    def setUp(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            self.session = importlib.import_module("rocq_session")
            self.rpc = importlib.import_module("rocq_rpc")
            self.diag = importlib.import_module("rocq_diagnostics")
            self.proof = self.session.proof
        temp = tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR"))
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.tmpdir = self.base / "volatile"
        self.tmpdir.mkdir()
        self.cache_dir = self.tmpdir / f"rocq-proof-{os.getuid()}"
        self.env = dict(os.environ, TMPDIR=str(self.tmpdir), XDG_CACHE_HOME=str(self.base / "xdg-cache"))
        self.env.pop("ROCQ_PROOF_NO_LSP", None)
        self.env.pop("ROCQ_PROOF_CACHE_DIR", None)
        self.env.pop("ROCQ_PROOF_WORK_DIR", None)
        self.env.pop("ROCQ_PROOF_MAX_SESSIONS", None)
        self.env.pop("ROCQ_PROOF_MIN_AVAIL_MB", None)
        self.env.pop("ROCQ_PROOF_LSP_MAX_MEM_MB", None)
        self.env.pop("ROCQ_PROOF_IDLE_TIMEOUT", None)
        self.addCleanup(self._cleanup_all_sessions)

    def _cleanup_all_sessions(self):
        with patch.dict(os.environ, {"TMPDIR": str(self.tmpdir)}):
            os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
            self.session.stop_all_sessions()

    def _make_project(self, name: str, source: str = "Lemma ok : True. exact I. Qed.\n") -> Path:
        root = self.base / name
        root.mkdir()
        (root / "Example.v").write_text(source, encoding="utf-8")
        return root

    def _run_args(
        self,
        root: Path,
        *,
        mode: str = "check",
        timeout: float = 30.0,
        at: str | None = None,
    ):
        import types

        return types.SimpleNamespace(
            mode=mode,
            root=root,
            file=Path("Example.v"),
            maps=[],
            external_maps=[],
            coq_args=[],
            timeout=timeout,
            jobs=1,
            at=at,
            goals=(),
        )

    def _live_records(self) -> dict[str, dict]:
        reg = self.cache_dir / self.session.SESSION_REGISTRY_DIR
        if not reg.is_dir():
            return {}
        with patch.dict(os.environ, {"TMPDIR": str(self.tmpdir)}):
            os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
            with self.session._registry_lock(self.cache_dir):
                records = self.session._scan_live_sessions(self.cache_dir)
        return {rec["root"]: rec for rec in records}

    def _invoke_in(self, root: Path, *args: str, env_extra: dict[str, str] | None = None, ok: bool = True) -> str:
        with tempfile.TemporaryDirectory(dir=self.base) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            if env_extra:
                env.update(env_extra)
            result = subprocess.run(
                [sys.executable, TOOL, *args],
                cwd=root,
                env=env,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
        self.assertEqual(result.returncode == 0, ok, result.stdout)
        self.assertNotIn("Traceback", result.stdout)
        return result.stdout

    def test_max_sessions_lru_eviction_and_stop_all(self):
        import io
        import types
        from contextlib import redirect_stdout

        p1 = self._make_project("p1")
        p2 = self._make_project("p2")
        p3 = self._make_project("p3")
        extra = {"ROCQ_PROOF_MAX_SESSIONS": "2", "ROCQ_PROOF_MIN_AVAIL_MB": "0"}

        self.assertIn("checked Example.v (rocq-lsp)", self._invoke_in(p1, "check", "Example.v", env_extra=extra))
        self.assertIn("checked Example.v (rocq-lsp)", self._invoke_in(p2, "check", "Example.v", env_extra=extra))
        self.assertEqual(set(self._live_records()), {str(p1), str(p2)})

        # Touch p1 so p2 becomes the oldest idle session, then open p3 -> p2 evicted.
        time.sleep(0.05)
        self.assertIn("checked Example.v (rocq-lsp)", self._invoke_in(p1, "check", "Example.v", env_extra=extra))
        self.assertIn("checked Example.v (rocq-lsp)", self._invoke_in(p3, "check", "Example.v", env_extra=extra))
        live = self._live_records()
        self.assertEqual(set(live), {str(p1), str(p3)})

        # stop --all stops both remaining sessions and reports count; second call reports none.
        with patch.dict(os.environ, {"TMPDIR": str(self.tmpdir)}):
            os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
            buf = io.StringIO()
            with redirect_stdout(buf):
                self.assertTrue(self.session.run(types.SimpleNamespace(mode="stop", root=p1, all=True)))
            self.assertEqual(buf.getvalue().strip(), "stopped 2 session(s)")
            self.assertEqual(self._live_records(), {})

            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                self.assertTrue(self.session.run(types.SimpleNamespace(mode="stop", root=p1, all=True)))
            self.assertEqual(buf2.getvalue().strip(), "no running session")

    def test_all_busy_fallback_returns_false(self):
        spin_src = "Ltac spin := match goal with _ => idtac; spin end.\nGoal True. Proof. spin. Qed.\n"
        p1 = self._make_project("busy1", spin_src)
        p2 = self._make_project("busy2")

        scratch = tempfile.TemporaryDirectory(dir=self.base)
        self.addCleanup(scratch.cleanup)
        env = dict(
            self.env,
            SCRATCH_DIR=scratch.name,
            ROCQ_PROOF_MAX_SESSIONS="1",
            ROCQ_PROOF_MIN_AVAIL_MB="0",
            ROCQ_PROOF_TIMEOUT="20",
        )
        with subprocess.Popen(
            [sys.executable, TOOL, "check", "Example.v"],
            cwd=p1,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        ) as proc:
            try:
                deadline_at = time.monotonic() + 10.0
                while time.monotonic() < deadline_at:
                    rec = self._live_records().get(str(p1))
                    if rec and rec.get("busy") and rec.get("pid"):
                        break
                    time.sleep(0.05)
                else:
                    self.fail("busy session did not register in time")

                # With limit=1 and p1 busy, p2 cannot acquire an LSP session and returns False.
                with patch.dict(os.environ, {
                    "TMPDIR": str(self.tmpdir),
                    "ROCQ_PROOF_MAX_SESSIONS": "1",
                    "ROCQ_PROOF_MIN_AVAIL_MB": "0",
                }):
                    os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
                    self.assertFalse(self.session.run(self._run_args(p2)))
                self.assertEqual(set(self._live_records()), {str(p1)})
            finally:
                self._cleanup_all_sessions()
                proc.terminate()
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()

    def test_low_memory_guard_evicts_idle_and_returns_false(self):
        import io
        from contextlib import redirect_stdout

        p1 = self._make_project("mem1")
        p2 = self._make_project("mem2")
        self.assertIn(
            "checked Example.v (rocq-lsp)",
            self._invoke_in(p1, "check", "Example.v", env_extra={"ROCQ_PROOF_MIN_AVAIL_MB": "0"}),
        )
        self.assertEqual(set(self._live_records()), {str(p1)})

        # Still below threshold after evicting idle sessions -> evicts p1, does not spawn p2, returns False.
        with patch.dict(os.environ, {
            "TMPDIR": str(self.tmpdir),
            "ROCQ_PROOF_MIN_AVAIL_MB": "999999999",
            "ROCQ_PROOF_MAX_SESSIONS": "2",
        }):
            os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
            self.assertFalse(self.session.run(self._run_args(p2)))
        self.assertEqual(self._live_records(), {})

        # When evicting idle p1 restores available memory above threshold, p2 spawns and returns True.
        self.assertIn(
            "checked Example.v (rocq-lsp)",
            self._invoke_in(p1, "check", "Example.v", env_extra={"ROCQ_PROOF_MIN_AVAIL_MB": "0"}),
        )
        readings = iter([(16384, 100), (16384, 8192)])
        buf = io.StringIO()
        spawned: list[subprocess.Popen] = []
        real_popen = self.session.subprocess.Popen

        def track_popen(*popen_args, **popen_kwargs):
            proc = real_popen(*popen_args, **popen_kwargs)
            spawned.append(proc)
            return proc

        def reap_spawned():
            self._cleanup_all_sessions()
            for proc in spawned:
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()

        self.addCleanup(reap_spawned)
        with (
            patch.dict(os.environ, {
                "TMPDIR": str(self.tmpdir),
                "ROCQ_PROOF_MIN_AVAIL_MB": "1024",
                "ROCQ_PROOF_MAX_SESSIONS": "2",
            }),
            patch.object(self.session, "meminfo_mb", side_effect=lambda: next(readings)),
            patch.object(self.session.subprocess, "Popen", side_effect=track_popen),
            redirect_stdout(buf),
        ):
            os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
            self.assertTrue(self.session.run(self._run_args(p2)))
        self.assertIn("checked Example.v (rocq-lsp)", buf.getvalue())
        self.assertEqual(set(self._live_records()), {str(p2)})

    def test_same_root_concurrent_startup_race(self):
        root = self._make_project("race")
        scratches = [tempfile.TemporaryDirectory(dir=self.base) for _ in range(4)]
        for sc in scratches:
            self.addCleanup(sc.cleanup)
        procs = []
        for sc in scratches:
            env = dict(self.env, SCRATCH_DIR=sc.name, ROCQ_PROOF_MIN_AVAIL_MB="0")
            procs.append(subprocess.Popen(
                [sys.executable, TOOL, "check", "Example.v"],
                cwd=root,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            ))
        outputs = []
        try:
            for proc in procs:
                out, _ = proc.communicate(timeout=60)
                outputs.append((proc.returncode, out))
        finally:
            for proc in procs:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        for code, out in outputs:
            self.assertEqual(code, 0, out)
            self.assertIn("checked Example.v (rocq-lsp)", out)
            self.assertNotIn("Address already in use", out)
        self.assertEqual(set(self._live_records()), {str(root)})

    def test_rss_limit_kill_and_post_request_recycle(self):
        root = self._make_project("rss")
        # Live RSS watchdog kills rocq-lsp immediately when VmRSS exceeds ROCQ_PROOF_LSP_MAX_MEM_MB.
        err = self._invoke_in(
            root, "check", "Example.v",
            env_extra={"ROCQ_PROOF_LSP_MAX_MEM_MB": "1", "ROCQ_PROOF_MIN_AVAIL_MB": "0"},
            ok=False,
        )
        self.assertIn("rocq-lsp memory limit exceeded (RSS", err)
        self.assertIn("> 1 MiB)", err)
        rec = self._live_records().get(str(root))
        if rec and rec.get("pid"):
            self.assertEqual(_child_pids(rec["pid"]), [])

        # Post-request high-RSS recycle closes session.document immediately when RSS > max_mem_mb // 2.
        with patch.dict(os.environ, {"TMPDIR": str(self.tmpdir)}):
            os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
            sess = self.session.Session(root)
            self.addCleanup(sess.close)
            req = {
                "action": "check",
                "file": "Example.v",
                "maps": [],
                "external_maps": [],
                "coq_args": [],
                "timeout": 30.0,
                "jobs": 1,
                "settings": self.session.settings(),
                "at": None,
                "max_mem_mb": 1024,
            }
            with patch.object(self.session, "process_rss_kb", return_value=600 * 1024):
                result = sess.inspect(req)
            self.assertIsNone(self.session.first_error(result))
            self.assertIsNone(sess.document)
            self.assertIsNone(sess.identity)

    def test_client_disconnect_aborts_and_kills_rocq_lsp(self):
        spin_src = "Ltac spin := match goal with _ => idtac; spin end.\nGoal True. Proof. spin. Qed.\n"
        root = self._make_project("cancel", spin_src)
        scratch = tempfile.TemporaryDirectory(dir=self.base)
        self.addCleanup(scratch.cleanup)
        env = dict(
            self.env,
            SCRATCH_DIR=scratch.name,
            ROCQ_PROOF_TIMEOUT="30",
            ROCQ_PROOF_MIN_AVAIL_MB="0",
        )
        with subprocess.Popen(
            [sys.executable, TOOL, "check", "Example.v"],
            cwd=root,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        ) as client_proc:
            lsp_pid: int | None = None
            daemon_pid: int | None = None
            try:
                deadline_at = time.monotonic() + 10.0
                while time.monotonic() < deadline_at:
                    rec = self._live_records().get(str(root))
                    pid = rec.get("pid") if rec else None
                    if isinstance(pid, int) and pid > 0:
                        daemon_pid = pid
                        children = _child_pids(pid)
                        if children:
                            lsp_pid = children[0]
                            break
                    time.sleep(0.05)
                self.assertIsNotNone(lsp_pid, "rocq-lsp child did not start in time")
                assert lsp_pid is not None and daemon_pid is not None

                # Kill client abruptly -> daemon detects socket disconnect and kills rocq-lsp immediately.
                client_proc.kill()
                client_proc.wait(timeout=5)
                kill_deadline = time.monotonic() + 4.0
                while time.monotonic() < kill_deadline and _pid_alive(lsp_pid):
                    time.sleep(0.05)
                self.assertFalse(_pid_alive(lsp_pid), "rocq-lsp stayed alive after client disconnect")

                # Daemon returns to idle and cleanly serves a valid subsequent check.
                idle_deadline = time.monotonic() + 4.0
                while time.monotonic() < idle_deadline:
                    rec = self._live_records().get(str(root))
                    if rec and not rec.get("busy"):
                        break
                    time.sleep(0.05)
                rec = self._live_records().get(str(root))
                self.assertIsNotNone(rec)
                assert rec is not None
                self.assertFalse(rec["busy"])

                (root / "Example.v").write_text("Lemma ok : True. exact I. Qed.\n", encoding="utf-8")
                self.assertIn(
                    "checked Example.v (rocq-lsp)",
                    self._invoke_in(root, "check", "Example.v", env_extra={"ROCQ_PROOF_MIN_AVAIL_MB": "0"}),
                )
            finally:
                if client_proc.poll() is None:
                    client_proc.kill()
                    client_proc.wait()

    def test_pdeathsig_kills_rocq_lsp_on_daemon_sigkill(self):
        root = self._make_project("pdeath")
        self.assertIn(
            "checked Example.v (rocq-lsp)",
            self._invoke_in(root, "check", "Example.v", env_extra={"ROCQ_PROOF_MIN_AVAIL_MB": "0"}),
        )
        rec = self._live_records().get(str(root))
        self.assertIsNotNone(rec)
        assert rec is not None
        daemon_pid = rec["pid"]
        children = _child_pids(daemon_pid)
        self.assertEqual(len(children), 1)
        lsp_pid = children[0]
        # Verify child runs in its own process group and raised its OOM score adjustment.
        self.assertEqual(os.getpgid(lsp_pid), lsp_pid)
        oom_adj = int((Path("/proc") / str(lsp_pid) / "oom_score_adj").read_text(encoding="ascii").strip())
        self.assertGreaterEqual(oom_adj, self.rpc.OOM_SCORE_ADJ_TARGET)

        os.kill(daemon_pid, signal.SIGKILL)
        deadline_at = time.monotonic() + 3.0
        while time.monotonic() < deadline_at and _pid_alive(lsp_pid):
            time.sleep(0.05)
        self.assertFalse(_pid_alive(lsp_pid), "rocq-lsp survived daemon SIGKILL despite PR_SET_PDEATHSIG")
        self.assertEqual(self._live_records(), {})

    def test_probe_prefix_only_skips_trailing_hang_and_reuses_warm_state(self):
        hanging_src = (
            "Ltac spin := match goal with _ => idtac; spin end.\n"
            "Goal True.\n"
            "Proof.\n"
            "  spin.\n"
            "Qed.\n"
        )
        fixed_src = (
            "Ltac spin := match goal with _ => idtac; spin end.\n"
            "Goal True.\n"
            "Proof.\n"
            "  exact I.\n"
            "Qed.\n"
        )
        root = self._make_project("probe_prefix", hanging_src)

        # Cold CLI probe before the hanging tactic completes quickly without executing spin.
        t0 = time.monotonic()
        out = self._invoke_in(
            root, "probe", "Example.v:4",
            env_extra={"ROCQ_PROOF_TIMEOUT": "3", "ROCQ_PROOF_MIN_AVAIL_MB": "0"},
        )
        elapsed = time.monotonic() - t0
        self.assertLess(elapsed, 3.0)
        self.assertIn("Example.v:4:0:", out)
        self.assertIn("⊢ True", out)

        # Direct Session checks: cold prefix probe -> check via didChange -> warm probe reuses goals().
        with patch.dict(os.environ, {"TMPDIR": str(self.tmpdir)}):
            os.environ.pop("ROCQ_PROOF_CACHE_DIR", None)
            sess = self.session.Session(root)
            self.addCleanup(sess.close)
            base_req = {
                "file": "Example.v",
                "maps": [],
                "external_maps": [],
                "coq_args": [],
                "timeout": 5.0,
                "jobs": 1,
                "settings": self.session.settings(),
            }
            r_probe = sess.inspect({**base_req, "action": "probe", "at": "4"})
            self.assertEqual(r_probe["at"], "4:0")
            self.assertEqual(r_probe["version"], 1)
            self.assertIsNotNone(r_probe["goals"])
            lsp_pid = r_probe["lsp_pid"]

            # Subsequent check on fixed full file updates cleanly via didChange on same rocq-lsp.
            (root / "Example.v").write_text(fixed_src, encoding="utf-8")
            r_check = sess.inspect({**base_req, "action": "check", "at": None})
            self.assertIsNone(self.session.first_error(r_check))
            self.assertEqual(r_check["lsp_pid"], lsp_pid)
            self.assertEqual(r_check["version"], 2)

            # Warm probe at an earlier offset reuses self.document.goals() directly without bumping version.
            r_warm = sess.inspect({**base_req, "action": "probe", "at": "4"})
            self.assertEqual(r_warm["at"], "4:0")
            self.assertEqual(r_warm["lsp_pid"], lsp_pid)
            self.assertEqual(r_warm["version"], 2)
            self.assertIsNotNone(r_warm["goals"])

