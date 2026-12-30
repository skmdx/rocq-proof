"""End-to-end tests. Require a working Rocq installation."""

import contextlib
import fcntl
import importlib
import json
import os
import io
import shutil
import subprocess
import sys
import tempfile
import time
import types
import unittest
from pathlib import Path
from unittest.mock import patch

from proof_cli import ProofCLI, TOOL

with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
    assumptions = importlib.import_module("rocq_assumptions")
    diagnostics = importlib.import_module("rocq_diagnostics")
    lsp = importlib.import_module("rocq_lsp")
    proof = importlib.import_module("rocq_proof")
    recovery = importlib.import_module("rocq_recovery")
    source = importlib.import_module("rocq_source")


class KernelContextTest(unittest.TestCase):
    def test_incomplete_or_unsafe_summaries_never_pass_strict(self):
        clean = (
            "* Theory: Set is predicative\n"
            "* Theory: Rewrite rules are not allowed\n"
            "* Axioms: <none>\n"
            "* Constants/Inductives relying on type-in-type: <none>\n"
            "* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n"
            "* Inductives whose positivity is assumed: <none>\n"
        )
        for broken in ("", clean.replace("* Axioms: <none>", ""), clean.replace("<none>", "", 1),
                       clean + "* Axioms: <none>\n", clean.replace("predicative", "impredicative"),
                       clean.replace("not allowed", "allowed"), clean.split("\n", 1)[1]):
            with self.subTest(log=broken), self.assertRaises(assumptions.ProofError):
                assumptions.require_safe_context(assumptions.parse_kernel_context(broken), [])

    def test_assumption_queries_collect_canonical_sorted_used_axioms(self):
        marker = "RocqProofTestMarker"
        q = assumptions.AssumptionQueries(
            marker,
            ["Demo.M.t1", "Demo.M.t2", "Demo.M.t3"],
            ["Demo.Base.used_b", "Demo.Base.used_a", "Demo.Base.unused"],
            ("Demo.M",),
        )
        log = (
            f"{diagnostics.marker_text(marker)}\n"
            "Constant Demo.Base.used_b\n"
            "  (shorter name to refer to it in current context is Base.used_b)\n"
            "Constant Demo.Base.used_a\n"
            "  (shorter name to refer to it in current context is used_a)\n"
            "Constant Demo.Base.unused\n"
            "  (shorter name to refer to it in current context is unused)\n"
            f"{diagnostics.marker_text(marker + 'Next')}\n"
            "Closed under the global context\n"
            f"{diagnostics.marker_text(marker + 'Next')}\n"
            "Axioms:\n"
            "Base.used_b : True\n"
            "used_a : forall x : nat,\n"
            "  x = x\n"
            f"{diagnostics.marker_text(marker + 'Next')}\n"
            "Axioms:\n"
            "Base.used_b : True\n"
        )
        _, failures = q.parse(log)
        self.assertEqual(failures, [])
        self.assertEqual(q.used_axioms, ["Demo.Base.used_a", "Demo.Base.used_b"])

        q_clean = assumptions.AssumptionQueries(marker, ["Demo.M.t1"], ["Demo.Base.unused"], ("Demo.M",))
        clean_log = (
            f"{diagnostics.marker_text(marker)}\n"
            f"{diagnostics.marker_text(marker + 'Next')}\n"
            "Closed under the global context\n"
        )
        _, failures = q_clean.parse(clean_log)
        self.assertEqual(failures, [])
        self.assertEqual(q_clean.used_axioms, [])

    def test_module_declaration_queries_normalization_and_source_filtering(self):
        self.assertEqual(
            assumptions.normalize_search_name("Mod.pub_def", "Demo.Sub.Mod"),
            "Demo.Sub.Mod.pub_def",
        )
        self.assertEqual(
            assumptions.normalize_search_name("Sub.Mod.same", "Demo.Sub.Mod"),
            "Demo.Sub.Mod.same",
        )
        self.assertEqual(
            assumptions.normalize_search_name("Demo.Sub.Mod.full", "Demo.Sub.Mod"),
            "Demo.Sub.Mod.full",
        )
        self.assertEqual(
            assumptions.normalize_search_name("bare", "Demo.Sub.Mod"),
            "Demo.Sub.Mod.bare",
        )
        self.assertEqual(
            assumptions.normalize_search_name("Mod.Mod.inner", "Demo.Sub.Mod"),
            "Demo.Sub.Mod.Mod.inner",
        )
        self.assertEqual(assumptions.normalize_search_name("Top.x", "Top"), "Top.x")
        self.assertEqual(assumptions.normalize_search_name("x", "Top"), "Top.x")

        marker = "RocqProofDeclsMarker"
        q = assumptions.ModuleDeclarationQueries(marker, ("Demo.A.Mod", "Demo.B.Mod"))
        log = (
            "Warning: noisy require warning\n"
            f"{diagnostics.marker_text(marker)}\n"
            f"{diagnostics.marker_text(marker + 'Next')}\n"
            "A.Mod.same: nat\n"
            "Mod.MyInd_rect:\n"
            "  forall P : Mod.MyInd -> Type, P Mod.C1\n"
            'File "./Q.v", line 3, characters 0-10:\n'
            "Warning: ignored warning\n"
            '(use "About" to see implicit arguments)\n'
            f"{diagnostics.marker_text(marker + 'Next')}\n"
        )
        parsed = q.parse(log)
        self.assertEqual(parsed, {
            "Demo.A.Mod": ["Demo.A.Mod.same", "Demo.A.Mod.MyInd_rect"],
            "Demo.B.Mod": [],
        })
        with self.assertRaises(assumptions.ProofError):
            q.parse(f"{diagnostics.marker_text(marker)}\n")

        src_text = (
            "Local Definition loc_def := 1.\n"
            "#[local] Lemma loc_lem : True. exact I. Qed.\n"
            "#[local] Instance loc_inst : C nat := {}.\n"
            "Notation \"x +++ y\" := (x + y) (at level 50).\n"
            "Notation abbr := loc_def.\n"
            "Infix \"@@\" := plus (at level 50).\n"
            "Ltac my_tac := idtac.\n"
            "Module Type Sig. Parameter p : nat. Definition d := 1. End Sig.\n"
            "Module Fun (X : Sig). Definition fd := X.p. End Fun.\n"
            "Module Sealed : Sig. Local Definition hidden := 1. Definition p := hidden. End Sealed.\n"
            "Module Inner. Local Definition in_loc := 2. End Inner.\n"
            "Section S. Variable n : nat. Local Lemma sec_loc : n = n. reflexivity. Qed. End S.\n"
        )
        self.assertEqual(
            source.kernel_declaration_names(src_text, "Demo.Mod"),
            [
                "Demo.Mod.loc_def",
                "Demo.Mod.loc_lem",
                "Demo.Mod.loc_inst",
                "Demo.Mod.Inner.in_loc",
                "Demo.Mod.sec_loc",
            ],
        )

        # check --closed-all and --allow-kernel-axiom both force batch mode in use_lsp().
        with (
            patch.object(sys, "platform", "linux"),
            patch.dict(os.environ, {}, clear=False),
            patch.object(proof.shutil, "which", return_value="/usr/bin/rocq-lsp"),
        ):
            os.environ.pop("ROCQ_PROOF_NO_LSP", None)
            base = types.SimpleNamespace(
                mode="check", closed=[], closed_all=False,
                allow_axiom=[], allow_kernel_axiom=[], slow=None, rebuild=False,
            )
            self.assertTrue(proof.use_lsp(base))
            self.assertFalse(proof.use_lsp(types.SimpleNamespace(**{**vars(base), "closed_all": True})))
            self.assertFalse(
                proof.use_lsp(types.SimpleNamespace(**{**vars(base), "allow_kernel_axiom": ["Dep.ax"]}))
            )

    def test_declaration_alias_queries_and_canonical_filtering(self):
        marker = "RocqProofAliasMarker"
        q = assumptions.DeclarationAliasQueries(
            marker,
            ("Demo.Main",),
            ("Demo.Main.Orig.x", "Demo.Main.LocalAlias.x", "Demo.Main.ExtAlias.p", "Demo.Main.FunApp.fx"),
        )
        cmd_text = q.commands()
        self.assertIn("Require Demo.Main.", cmd_text)
        self.assertIn("Locate Demo.Main.LocalAlias.x.", cmd_text)
        self.assertIn("Locate Demo.Main.ExtAlias.p.", cmd_text)

        log = (
            "Warning: prelude notice\n"
            f"{diagnostics.marker_text(marker)}\n"
            "Constant Demo.Main.Orig.x (shorter name to refer to it in current context is Main.Orig.x)\n"
            "Constant Demo.Main.LocalAlias.x (syntactically equal to Demo.Main.Orig.x) "
            "(shorter name to refer to it in current context is Main.LocalAlias.x) (alias of Main.Orig.x)\n"
            "Inductive Demo.Main.LocalAlias.T (syntactically equal to Demo.Main.Orig.T) (alias of Main.Orig.T)\n"
            "Constructor Demo.Main.LocalAlias.c1 (syntactically equal to Demo.Main.Orig.c1)\n"
            "Constant Demo.Main.ExtAlias.p (syntactically equal to Demo.Other.Impl.p) (alias of Other.Impl.p)\n"
            "Constant Demo.Main.PrefixAlias.y (syntactically equal to Demo.Main_extra.y)\n"
            "Constant Demo.Main.FunApp.fx (shorter name to refer to it in current context is Main.FunApp.fx)\n"
            "Module Demo.Main.ExtAlias (syntactically equal to Demo.Other.Impl)\n"
        )
        aliases = q.parse(log)
        self.assertEqual(aliases, {
            "Demo.Main.LocalAlias.x": "Demo.Main.Orig.x",
            "Demo.Main.LocalAlias.T": "Demo.Main.Orig.T",
            "Demo.Main.LocalAlias.c1": "Demo.Main.Orig.c1",
            "Demo.Main.ExtAlias.p": "Demo.Other.Impl.p",
            "Demo.Main.PrefixAlias.y": "Demo.Main_extra.y",
        })
        with self.assertRaises(assumptions.ProofError):
            q.parse("missing marker output")

        filtered = assumptions.filter_canonical_declarations(
            [
                "Demo.Main.LocalAlias.x",
                "Demo.Main.Orig.x",
                "Demo.Main.LocalAlias.T",
                "Demo.Main.LocalAlias.c1",
                "Demo.Main.ExtAlias.p",
                "Demo.Main.PrefixAlias.y",
                "Demo.Main.FunApp.fx",
            ],
            ["Demo.Main.Orig.x", "Demo.Main.loc_only"],
            "Demo.Main",
            aliases,
        )
        self.assertEqual(
            filtered,
            [
                "Demo.Main.Orig.x",
                "Demo.Main.Orig.T",
                "Demo.Main.Orig.c1",
                "Demo.Main.FunApp.fx",
                "Demo.Main.loc_only",
            ],
        )


class ProbeCommandsUnitTest(unittest.TestCase):
    def _make_job(self, root: Path, commands: list[str], tactics: list[str] | None = None):
        args = types.SimpleNamespace(
            mode="probe", root=root, maps=[], file=Path("Example.v"), at="end",
            goals=[], commands=commands,
            tactics=[source.parse_trial(t) for t in (tactics or [])],
            timeout=30.0, jobs=1, rebuild=False,
        )
        return proof.Project(root, root / "cache", args)

    def test_fast_path_single_invocation_and_output_separation(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, ["Set Printing Universes.", "Check nat.", "Check bool."])
            calls = []

            def fake_repl(target, script, marker):
                calls.append((target, list(script), marker))
                stdout = (
                    f"{diagnostics.marker_text(marker)}\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    "nat\n     : Set\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    "bool\n     : Set\n"
                )
                return subprocess.CompletedProcess(["rocq"], 0, stdout=stdout)

            job._run_repl = fake_repl
            report = diagnostics.Report("probe", "Example.v")
            job._probe_commands(Path("Example.v"), report)
            self.assertEqual(len(calls), 1)
            self.assertEqual(report.outputs, ["nat\n     : Set", "bool\n     : Set"])

    def test_mid_batch_failure_stateful_replay_and_clean_errors(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            cmds = ["Set Printing Universes.", "Check nat.", "Check nat. Check bad_id.", "Check @eq."]
            job = self._make_job(root, cmds)
            scripts = []

            def fake_repl(target, script, marker):
                scripts.append(list(script))
                if len(scripts) == 1:
                    stdout = (
                        f"{diagnostics.marker_text(marker)}\n"
                        f"{diagnostics.marker_text(marker + 'Next')}\n"
                        "nat\n     : Set\n"
                        f"{diagnostics.marker_text(marker + 'Next')}\n"
                        "nat\n     : Set\n"
                        f'File "./{marker}.v", line 6, characters 11-17:\n'
                        "Error: The reference bad_id was not found in the current environment.\n"
                    )
                    return subprocess.CompletedProcess(["rocq"], 1, stdout=stdout)
                # Replay runs succeeded commands before About <marker>., suppressing duplicate stdout.
                stdout = (
                    "nat\n     : Set\n"
                    f"{diagnostics.marker_text(marker)}\n"
                    "@eq\n     : forall A : Type@{eq.u0}, A -> A -> Prop\n"
                )
                return subprocess.CompletedProcess(["rocq"], 0, stdout=stdout)

            job._run_repl = fake_repl
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertEqual(len(scripts), 2)
            # Second script replays only succeeded commands 0..1 before the resume marker.
            self.assertEqual(scripts[1][:2], ["Set Printing Universes.", "Check nat."])
            self.assertTrue(scripts[1][2].startswith("About "))
            self.assertEqual(scripts[1][3], "Check @eq.")
            self.assertEqual(
                report.outputs,
                ["nat\n     : Set", "@eq\n     : forall A : Type@{eq.u0}, A -> A -> Prop"],
            )
            err = str(ctx.exception)
            self.assertEqual(
                err,
                "-e 3 (Check nat. Check bad_id.): Error: The reference bad_id was not found in the current environment.",
            )
            self.assertNotIn("RocqProof", err)

    def test_prefix_failure_reports_cleanly_without_retry(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, ["Check nat.", "Check bool."])
            calls = []

            def fake_repl(target, script, marker):
                calls.append(script)
                return subprocess.CompletedProcess(
                    ["rocq"], 1,
                    stdout='File "./Example.v", line 1, characters 0-9:\nError: prefix failure.\n',
                )

            job._run_repl = fake_repl
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertEqual(len(calls), 1)
            self.assertEqual(report.outputs, [])
            self.assertIn("prefix failure.", str(ctx.exception))
            self.assertNotIn("RocqProof", str(ctx.exception))

    def test_multiple_failures_and_try_compatibility(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            cmds = ["intros n.", "Check bad1.", "Check n.", "Check bad2."]
            job = self._make_job(root, cmds, tactics=["reflexivity"])
            scripts = []

            def fake_repl(target, script, marker):
                scripts.append(list(script))
                if len(scripts) == 1:
                    stdout = (
                        f"{diagnostics.marker_text(marker)}\n"
                        f"{diagnostics.marker_text(marker + 'Next')}\n"
                        f'File "./{marker}.v", line 4, characters 6-10:\n'
                        "Error: bad1 not found.\n"
                    )
                    return subprocess.CompletedProcess(["rocq"], 1, stdout=stdout)
                if len(scripts) == 2:
                    stdout = (
                        f"{diagnostics.marker_text(marker)}\n"
                        "n\n     : nat\n"
                        f"{diagnostics.marker_text(marker + 'Next')}\n"
                        f'File "./{marker}.v", line 5, characters 6-10:\n'
                        "Error: bad2 not found.\n"
                    )
                    return subprocess.CompletedProcess(["rocq"], 1, stdout=stdout)
                stdout = (
                    "n\n     : nat\n"
                    f"{diagnostics.marker_text(marker)}\n"
                    f"{diagnostics.marker_text(marker + 'Evars')}\n"
                    "No existential variables.\n"
                    f"{diagnostics.marker_text(marker + 'Step')}\n"
                    f"{marker}Progress 0\n"
                    f"{diagnostics.marker_text(marker + 'Goals')}\n"
                    "No more goals.\n"
                    f"{diagnostics.marker_text(marker + 'Evars')}\n"
                    "No existential variables.\n"
                    f"{diagnostics.marker_text(marker + 'End')}\n"
                )
                return subprocess.CompletedProcess(["rocq"], 0, stdout=stdout)

            job._run_repl = fake_repl
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertEqual(len(scripts), 3)
            self.assertEqual(scripts[2][:2], ["intros n.", "Check n."])
            self.assertEqual(report.outputs, ["n\n     : nat"])
            self.assertEqual(len(report.steps), 1)
            self.assertEqual(report.steps[0].status, "solved")
            self.assertEqual(
                str(ctx.exception),
                "-e 2 (Check bad1.): Error: bad1 not found.\n-e 4 (Check bad2.): Error: bad2 not found.",
            )

    def test_timeout_reporting_never_leaks_synthetic_query_filename(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, ["Check nat.", "do 10000000 idtac.", "Check bool."])

            def fake_prefix_timeout(target, script, marker, timeout=None):
                raise diagnostics.RocqTimeout(f"timeout after 30.0s: rocq repl prefix {target}", b"")

            job._run_repl = fake_prefix_timeout
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.RocqTimeout) as prefix_ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertEqual(str(prefix_ctx.exception), "timeout after 30.0s while loading prefix Example.v")
            self.assertNotIn("RocqProof", str(prefix_ctx.exception))

            with self.assertRaises(diagnostics.RocqTimeout) as query_ctx:
                job.query(Path("Example.v"), ["Show."], "RocqProofDeadBeef")
            self.assertEqual(str(query_ctx.exception), "timeout after 30.0s while loading prefix Example.v")
            self.assertNotIn("RocqProof", str(query_ctx.exception))

            # A -e command timeout after the start marker short-circuits without spawning
            # another rocq repl process, preserves prior succeeded outputs, and notes skipped -e.
            calls = 0

            def fake_cmd_timeout(target, script, marker):
                nonlocal calls
                calls += 1
                out = (
                    f"{diagnostics.marker_text(marker)}\n"
                    "nat\n     : Set\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                ).encode()
                raise diagnostics.RocqTimeout(f"timeout after 30.0s: rocq repl prefix {target}", out)

            job._run_repl = fake_cmd_timeout
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as cmd_ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertEqual(calls, 1)
            self.assertEqual(
                str(cmd_ctx.exception),
                "-e 2 (do 10000000 idtac.): timeout after 30.0s\n-e 3 (Check bool.): skipped after timeout",
            )
            self.assertEqual(report.outputs, ["nat\n     : Set"])
            self.assertNotIn("RocqProof", str(cmd_ctx.exception))

            # Project.run honors explicit label and defaults to args[-1].
            with patch.object(
                subprocess, "run",
                side_effect=subprocess.TimeoutExpired(["rocq", "repl"], 30.0, output=b""),
            ):
                with self.assertRaises(diagnostics.RocqTimeout) as labeled:
                    job.run("repl", "-l", "./RocqProof1234.v", label="prefix Example.v")
                self.assertEqual(str(labeled.exception), "timeout after 30.0s: rocq repl prefix Example.v")
                with self.assertRaises(diagnostics.RocqTimeout) as default_lbl:
                    job.run("compile", "Example.v")
                self.assertEqual(str(default_lbl.exception), "timeout after 30.0s: rocq compile Example.v")

    def test_probe_e_timeout_short_circuits_remaining_commands_while_errors_continue(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)

            # Multiple remaining -e commands after a timeout emit a range skipped note and stop in 1 call.
            job = self._make_job(root, ["Check nat.", "do 99 idtac.", "Check bool.", "Check Prop."])
            calls = 0

            def timeout_second(target, script, marker):
                nonlocal calls
                calls += 1
                out = (
                    f"{diagnostics.marker_text(marker)}\n"
                    "nat\n     : Set\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                ).encode()
                raise diagnostics.RocqTimeout(f"timeout after 30.0s: rocq repl prefix {target}", out)

            job._run_repl = timeout_second
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertEqual(calls, 1)
            self.assertEqual(report.outputs, ["nat\n     : Set"])
            self.assertEqual(
                str(ctx.exception),
                "-e 2 (do 99 idtac.): timeout after 30.0s\n-e 3..4: skipped after timeout",
            )

            # Timeout on the final -e command appends no skipped note.
            job_last = self._make_job(root, ["Check nat.", "do 99 idtac."])
            calls = 0
            job_last._run_repl = timeout_second
            report_last = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx_last:
                job_last._probe_commands(Path("Example.v"), report_last)
            self.assertEqual(calls, 1)
            self.assertEqual(report_last.outputs, ["nat\n     : Set"])
            self.assertEqual(str(ctx_last.exception), "-e 2 (do 99 idtac.): timeout after 30.0s")

            # Timeout with remaining --try tactics also skips tactics without spawning another repl.
            job_try = self._make_job(root, ["do 99 idtac.", "Check nat.", "Check bool."], tactics=["exact I."])
            try_calls = 0

            def timeout_first(target, script, marker):
                nonlocal try_calls
                try_calls += 1
                out = f"{diagnostics.marker_text(marker)}\n".encode()
                raise diagnostics.RocqTimeout(f"timeout after 30.0s: rocq repl prefix {target}", out)

            job_try._run_repl = timeout_first
            report_try = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx_try:
                job_try._probe_commands(Path("Example.v"), report_try)
            self.assertEqual(try_calls, 1)
            self.assertEqual(report_try.outputs, [])
            self.assertEqual(
                str(ctx_try.exception),
                "-e 1 (do 99 idtac.): timeout after 30.0s\n-e 2..3: skipped after timeout\n--try: skipped after timeout",
            )

            # Non-timeout error continues to subsequent -e commands, then timeout short-circuits the tail.
            job_mixed = self._make_job(root, ["Check bad.", "Check nat.", "do 99 idtac.", "Check bool."])
            mixed_calls = 0

            def error_then_timeout(target, script, marker):
                nonlocal mixed_calls
                mixed_calls += 1
                if mixed_calls == 1:
                    return subprocess.CompletedProcess(
                        ["rocq"], 1,
                        stdout=f"{diagnostics.marker_text(marker)}\nError: bad not found.\n",
                    )
                out = (
                    f"{diagnostics.marker_text(marker)}\n"
                    "nat\n     : Set\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                ).encode()
                raise diagnostics.RocqTimeout(f"timeout after 30.0s: rocq repl prefix {target}", out)

            job_mixed._run_repl = error_then_timeout
            report_mixed = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx_mixed:
                job_mixed._probe_commands(Path("Example.v"), report_mixed)
            self.assertEqual(mixed_calls, 2)
            self.assertEqual(report_mixed.outputs, ["nat\n     : Set"])
            self.assertEqual(
                str(ctx_mixed.exception),
                "-e 1 (Check bad.): Error: bad not found.\n"
                "-e 3 (do 99 idtac.): timeout after 30.0s\n"
                "-e 4 (Check bool.): skipped after timeout",
            )

    def test_probe_commands_rejects_print_assumptions_before_repl(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, ["Check nat.", "Time Print (* c *) Assumptions I."])
            called = []
            job._run_repl = lambda *a, **kw: called.append(a)
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertEqual(called, [])
            self.assertEqual(
                str(ctx.exception),
                "manual Print Assumptions in probe -e is forbidden (use `check --closed` or `verify --closed`)",
            )

    def test_verbose_command_output_is_bounded_independently_on_emit(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, ["Print Huge.", "Check nat.", "Check bool."])
            huge = "BIG_START " + ("z" * 1500) + " BIG_END"

            def fake_repl(target, script, marker):
                stdout = (
                    f"{diagnostics.marker_text(marker)}\n"
                    f"{huge}\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    "nat\n     : Set\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    "bool\n     : Set\n"
                )
                return subprocess.CompletedProcess(["rocq"], 0, stdout=stdout)

            job._run_repl = fake_repl
            report = diagnostics.Report("probe", "Example.v")
            job._probe_commands(Path("Example.v"), report)
            self.assertEqual(report.outputs, [huge, "nat\n     : Set", "bool\n     : Set"])
            out_buf = io.StringIO()
            with patch.object(sys, "stdout", out_buf):
                report.emit()
            rendered = out_buf.getvalue()
            self.assertIn("BIG_START", rendered)
            self.assertIn("…", rendered)
            self.assertIn("BIG_END", rendered)
            self.assertIn("nat\n     : Set", rendered)
            self.assertIn("bool\n     : Set", rendered)

    def test_probe_emit_bounds_universe_constraints_and_preserves_medium_types(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            univs = " ".join(f"Top.{i}" for i in range(12))
            constraints = "\n".join([
                f"(* {{{univs}}} |=",
                *(f"   Top.{i} <= Top.{i + 1}" for i in range(35)),
                "   Top.35 <= Top.36 *)",
            ])
            check_univ_out = (
                f"big@{{{univs}}}\n"
                "     : forall (A : Type@{Top.0}) (B : Type@{Top.1}),\n"
                "       SignaturePartOne A -> SignaturePartTwo B -> A * B\n"
                f"{constraints}"
            )
            medium_check = "Capacity.chain : " + " -> ".join(f"Step{i} s" for i in range(92))
            self.assertGreater(len(medium_check), 1050)
            self.assertLess(len(medium_check), 1200)
            oversized_print = ("PRINT_HEAD " + ("p" * 600) + " MID_KEPT " + ("q" * 950) + " PRINT_TAIL")
            self.assertGreater(len(oversized_print), 1500)

            job = self._make_job(
                root,
                ["Set Printing Universes.", "Check big.", "Check Capacity.chain.", "Print BigDef."],
            )

            def fake_repl(target, script, marker):
                stdout = (
                    f"{diagnostics.marker_text(marker)}\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    f"{check_univ_out}\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    f"{medium_check}\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    f"{oversized_print}\n"
                )
                return subprocess.CompletedProcess(["rocq"], 0, stdout=stdout)

            job._run_repl = fake_repl
            report = diagnostics.Report("probe", "Example.v")
            job._probe_commands(Path("Example.v"), report)
            # Raw Report.outputs preserves unabridged outputs before emit().
            self.assertEqual(report.outputs, [check_univ_out, medium_check, oversized_print])

            out_buf = io.StringIO()
            with patch.object(sys, "stdout", out_buf):
                report.emit()
            rendered = out_buf.getvalue()
            # Set Printing Universes Check keeps explicit universe vars + type signature, summarizes constraints.
            self.assertIn(f"big@{{{univs}}}", rendered)
            self.assertIn("SignaturePartOne A -> SignaturePartTwo B -> A * B", rendered)
            self.assertIn("… (32 more constraint lines) …", rendered)
            self.assertNotIn("Top.18 <= Top.19", rendered)
            # ~1100-char Check type is emitted verbatim while 1500+ char output bounds head-first.
            blocks = rendered.strip().split("\n\n")
            self.assertEqual(len(blocks), 3)
            self.assertEqual(blocks[1], medium_check)
            self.assertIn("PRINT_HEAD", blocks[2])
            self.assertIn("MID_KEPT", blocks[2])
            self.assertIn("\n…\n", blocks[2])
            self.assertTrue(blocks[2].endswith("PRINT_TAIL"))

    def test_probe_emit_summarizes_oversized_head_universes_keeping_signature_and_short_blocks(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            head_univs = " ".join(f"HoTT.{i}" for i in range(120))
            constraints = "\n".join([
                f"(* {head_univs} |=",
                *(f"   HoTT.{i} <= HoTT.{i + 1}" for i in range(138)),
                "   HoTT.138 <= HoTT.139 *)",
            ])
            huge_check = (
                f"@q@{{{head_univs}}}\n"
                "     : forall (A : Type@{Top.0}) (B : Type@{Top.1}),\n"
                "       PS@{u0 u1 u2 u3 u4 u5} A B -> SignatureTail A B\n"
                f"{constraints}"
            )
            under_limit_check = f"@small@{{{head_univs}}}\n     : PS@{{u0 u1 u2 u3 u4 u5}} nat"
            self.assertLessEqual(len(under_limit_check), 1200)

            job = self._make_job(
                root,
                ["Set Printing Universes.", "Check @q.", "Check @small."],
            )

            def fake_repl(target, script, marker):
                stdout = (
                    f"{diagnostics.marker_text(marker)}\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    f"{huge_check}\n"
                    f"{diagnostics.marker_text(marker + 'Next')}\n"
                    f"{under_limit_check}\n"
                )
                return subprocess.CompletedProcess(["rocq"], 0, stdout=stdout)

            job._run_repl = fake_repl
            report = diagnostics.Report("probe", "Example.v")
            job._probe_commands(Path("Example.v"), report)
            self.assertEqual(report.outputs, [huge_check, under_limit_check])

            out_buf = io.StringIO()
            with patch.object(sys, "stdout", out_buf):
                report.emit()
            blocks = out_buf.getvalue().strip().split("\n\n")
            self.assertEqual(len(blocks), 2)
            self.assertIn("@q@{HoTT.0 HoTT.1 … (116 more) … HoTT.118 HoTT.119}", blocks[0])
            self.assertIn("PS@{u0 u1 u2 u3 u4 u5} A B -> SignatureTail A B", blocks[0])
            self.assertIn("… (135 more constraint lines) …", blocks[0])
            self.assertNotIn("\n…\n", blocks[0])
            self.assertEqual(blocks[1], under_limit_check)

    def test_probe_prefix_error_compacts_verbose_universes(self):
        univs = " ".join(["u", *(f"u{i}" for i in range(229))])
        wrapped = "\n".join(univs[i:i + 72] for i in range(0, len(univs), 72))
        prefix_err = (
            'File "./Example.v", line 3, characters 0-12:\n'
            f'Error: In term big@{{{wrapped}}} applied to true,\n'
            'cannot unify nat with bool.\n'
        )
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, ["Check nat."])
            job._run_repl = lambda target, script, marker, timeout=None: subprocess.CompletedProcess(
                ["rocq"], 1, stdout=prefix_err,
            )
            with self.assertRaises(diagnostics.ProofError) as q_ctx:
                job.query(Path("Example.v"), ["Show."], "RocqProofMarker")
            q_msg = str(q_ctx.exception)
            self.assertIn("big@{...}", q_msg)
            self.assertIn("cannot unify nat with bool.", diagnostics.bounded(q_msg))
            self.assertNotIn("u200", q_msg)

            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as cmd_ctx:
                job._probe_commands(Path("Example.v"), report)
            cmd_msg = str(cmd_ctx.exception)
            self.assertIn("big@{...}", cmd_msg)
            self.assertIn("cannot unify nat with bool.", diagnostics.bounded(cmd_msg))
            self.assertNotIn("u200", cmd_msg)

            job._run_repl = lambda target, script, marker, timeout=None: subprocess.CompletedProcess(
                ["rocq"], 1, stdout="   ",
            )
            with self.assertRaises(diagnostics.ProofError) as empty_ctx:
                job.query(Path("Example.v"), ["Show."], "RocqProofMarker")
            self.assertEqual(str(empty_ctx.exception), "prefix failed")

    def test_probe_commands_compacts_universes_unless_printing_enabled(self):
        univs = " ".join(["u", *(f"u{i}" for i in range(60))])
        univs2 = " ".join(["v", *(f"v{i}" for i in range(60))])
        about_out = f"big@{{{univs}}} : forall A : Type, A -> A"
        bad_err = (
            f'Error: The term "x" has type "Foo@{{{univs}}} nat" '
            f'while it is expected to have type "Foo@{{{univs2}}} bool".'
        )
        inconsistency_err = (
            f'Error: Universe inconsistency: Cannot enforce u50 < v50 in Foo@{{{univs}}}.'
        )

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)

            # Default probe -e (and comment/string decoys) compacts outputs and non-universe errors.
            for cmds in (
                ["About big.", "Check bad."],
                ["(* Set Printing Universes. *) About big.", 'Check "Set Printing All.".'],
            ):
                with self.subTest(compact_cmds=cmds):
                    job = self._make_job(root, cmds)
                    def fake_repl_compact(target, script, marker):
                        stdout = (
                            f"{diagnostics.marker_text(marker)}\n"
                            f"{about_out}\n"
                            f"{diagnostics.marker_text(marker + 'Next')}\n"
                            f'File "./{marker}.v", line 2, characters 0-5:\n'
                            f"{bad_err}\n"
                        )
                        return subprocess.CompletedProcess(["rocq"], 1, stdout=stdout)
                    job._run_repl = fake_repl_compact
                    report = diagnostics.Report("probe", "Example.v")
                    with self.assertRaises(diagnostics.ProofError) as ctx:
                        job._probe_commands(Path("Example.v"), report)
                    self.assertEqual(report.outputs, ["big@{...} : forall A : Type, A -> A"])
                    self.assertIn("Foo@{...} nat", str(ctx.exception))
                    self.assertNotIn("u50", str(ctx.exception))

            # Explicit Set Printing Universes / All (with optional Local/Global) keeps outputs & errors verbatim.
            for enable_cmd in (
                "Set Printing Universes.",
                "Local Set Printing Universes.",
                "Global Set Printing All.",
            ):
                with self.subTest(enable_cmd=enable_cmd):
                    job = self._make_job(root, [enable_cmd, "About big.", "Check bad."])
                    def fake_repl_keep(target, script, marker):
                        stdout = (
                            f"{diagnostics.marker_text(marker)}\n"
                            f"{diagnostics.marker_text(marker + 'Next')}\n"
                            f"{about_out}\n"
                            f"{diagnostics.marker_text(marker + 'Next')}\n"
                            f'File "./{marker}.v", line 3, characters 0-5:\n'
                            f"{bad_err}\n"
                        )
                        return subprocess.CompletedProcess(["rocq"], 1, stdout=stdout)
                    job._run_repl = fake_repl_keep
                    report = diagnostics.Report("probe", "Example.v")
                    with self.assertRaises(diagnostics.ProofError) as ctx:
                        job._probe_commands(Path("Example.v"), report)
                    self.assertEqual(report.outputs, [about_out])
                    self.assertIn("u50", str(ctx.exception))
                    self.assertNotIn("@{...}", str(ctx.exception))

            # Universe inconsistency errors stay verbatim even without Set Printing Universes.
            job = self._make_job(root, ["Check bad."])
            job._run_repl = lambda target, script, marker: subprocess.CompletedProcess(
                ["rocq"], 1,
                stdout=(
                    f"{diagnostics.marker_text(marker)}\n"
                    f'File "./{marker}.v", line 2, characters 0-5:\n'
                    f"{inconsistency_err}\n"
                ),
            )
            report = diagnostics.Report("probe", "Example.v")
            with self.assertRaises(diagnostics.ProofError) as inc_ctx:
                job._probe_commands(Path("Example.v"), report)
            self.assertIn("u50", str(inc_ctx.exception))
            self.assertNotIn("@{...}", str(inc_ctx.exception))


class RocqProofTest(ProofCLI):
    def test_removed_commands_have_no_aliases(self):
        for command in ("diagnose", "goals", "inspect", "stdlib", "session", "audit"):
            with self.subTest(command=command):
                self.assertIn("invalid choice", self.invoke(command, ok=False))

    def test_removed_options_are_rejected(self):
        self.file.write_text("Goal True. exact I. Qed.\n")
        for mode, target, flags in [
            ("check", "Example.v", "--lsp --profile --format --reuse --explain --no-explain -v"),
            ("verify", ".", "--kernel --strict --keep-going --max-errors --no-timeout --zip -Q -R --no-coqproject"),
            ("probe", "Example.v", "--at --step --about"),
            ("search", "foo", "--name --type --stdlib --outside --open --import --include-all --api"),
        ]:
            for flag in flags.split():
                with self.subTest(flag=flag):
                    self.assertIn(flag, self.invoke(mode, target, flag, ok=False))
        self.assertIn("--static", self.invoke("verify", "--json", ok=False))

    def test_multiple_trials_do_not_consume_the_goal(self):
        text = ("Lemma duplicate : forall n : nat, n = n.\n"
                'Proof. (* 例. (* ... *) *) intros n. exact O. Qed.\n')
        self.file.write_text(text)
        before = self.file.stat()
        at = len(text.splitlines()[1].split("exact")[0].encode())
        failed = self.invoke("check", "Example.v", "--slow", ok=False)
        self.assertIn(f"Example.v:2:{at}", failed)
        self.assertIn("explain=", failed)
        self.assertIn("n = n", failed)
        out = self.invoke("probe", "Example.v", "--try", "exact O",
                          "--try", "reflexivity", "--try", "exact (eq_refl n)")
        self.assertIn(f"Example.v:2:{at}", out)
        self.assertIn("n = n", out)
        self.assertIn("try 1 failed", out)
        self.assertEqual(out.count(" solved:"), 2)
        self.assertEqual(self.file.read_text(), text)
        self.assertEqual(self.file.stat().st_mtime_ns, before.st_mtime_ns)
        self.assertEqual(list(self.root.glob("Example.*")), [self.file])

    def test_parser_failure_and_stdlib_name_collision(self):
        # A bare -l Syntax.v can locate Rocq's own Syntax.v.
        (self.root / "Syntax.v").write_text("Goal True.\nProof. apply .\n")
        out = self.invoke("probe", "Syntax.v", "--try", "exact I")
        self.assertIn("Syntax error", out)
        self.assertIn("try 1 solved", out)

    def test_explicit_prefix_and_custom_queries(self):
        self.file.write_text("Goal forall n : nat, n = n.\nProof. intros n.\n"
                             "exact O. Qed.\nRequire Import Missing.\n")
        out = self.invoke("probe", "Example.v:3", "-e", "Check n.",
                          "-e", "Show.", "--try", "reflexivity")
        self.assertIn("n = n", out)
        self.assertIn("try 1 solved", out)
        self.invoke("probe", "Example.v:3", "-e", "Check unknown_name.", ok=False)

    def test_probe_e_stateful_error_isolation_and_no_temp_leak(self):
        # Stateful commands survive a mid-batch failure, prior stdout stays on stdout
        # (not duplicated on replay or mixed into stderr), and internal query paths never leak.
        self.file.write_text("Definition x := 1.\n")
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            proc = subprocess.run(
                [sys.executable, TOOL, "probe", "Example.v:end",
                 "-e", "Check nat.",
                 "-e", "Set Printing Universes.",
                 "-e", "From Stdlib Require Import ZArith.",
                 "-e", "Check unknown_probe_id.",
                 "-e", "Check @eq.",
                 "-e", "Check Z.add_comm."],
                cwd=self.root, env=env, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            self.assertEqual(list(Path(scratch).iterdir()), [])
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertEqual(proc.stdout.count(": Set"), 1, proc.stdout)
        self.assertIn("Type@{eq.u0}", proc.stdout)
        self.assertIn("Z.add_comm", proc.stdout)
        self.assertIn("-e 4 (Check unknown_probe_id.): Error:", proc.stderr)
        self.assertIn("unknown_probe_id", proc.stderr)
        self.assertNotIn("nat", proc.stderr)
        self.assertNotIn("RocqProof", proc.stdout + proc.stderr)

        # Stateful tactic replay works across a failing -e and stays compatible with --try.
        self.file.write_text("Goal forall n : nat, n = n.\nProof.\n")
        out = self.invoke(
            "probe", "Example.v:end",
            "-e", "intros n.", "-e", "Check bad_probe_id.", "-e", "Check n.",
            "--try", "reflexivity", ok=False,
        )
        self.assertRegex(out, r"\bn\s*:\s*nat\b")
        self.assertIn("try 1 solved: reflexivity", out)
        self.assertIn("-e 2 (Check bad_probe_id.): Error:", out)
        self.assertNotIn("RocqProof", out)

        # Prefix failures report cleanly without executing or retrying -e commands.
        self.file.write_text("Definition broken := missing_prefix_ident.\n")
        prefix_err = self.invoke(
            "probe", "Example.v:end", "-e", "Check nat.", "-e", "Check bool.", ok=False,
        )
        self.assertIn("missing_prefix_ident", prefix_err)
        self.assertNotIn("-e 1", prefix_err)
        self.assertNotIn("bool", prefix_err)
        self.assertNotIn("RocqProof", prefix_err)

        # Fast path: all succeeding -e commands + --try finish in a single rocq repl call.
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            rel = Path("Fast.v")
            (tree / rel).write_text("Goal forall n : nat, n = n.\nProof.\n")
            args = types.SimpleNamespace(
                mode="probe", root=tree, maps=[], file=rel, at="end", goals=[],
                commands=["intros n.", "Check n.", "Show."],
                tactics=[source.parse_trial("reflexivity")],
                timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, proof.cache_dir(), args)
            calls = []
            orig_repl = job._run_repl

            def spy_repl(target, script, marker):
                calls.append(list(script))
                return orig_repl(target, script, marker)

            job._run_repl = spy_repl
            report = diagnostics.Report("probe", str(rel))
            job.probe(rel, (tree / rel).read_bytes(), report)
            self.assertEqual(len(calls), 1)
            self.assertEqual(len(report.outputs), 2)
            self.assertIn("n = n", report.outputs[1])
            self.assertEqual(len(report.steps), 1)
            self.assertEqual(report.steps[0].status, "solved")

    def test_probe_after_bullet(self):
        self.file.write_text("Goal True /\\ False.\nProof. split.\n  - exact I.\n  - exact I.\n")
        self.assertIn("Example.v:4:4", self.invoke("check", "Example.v", ok=False))
        out = self.invoke("probe", "Example.v:4:4")
        self.assertIn("False", out)
        self.assertNotIn("True", out)

    def test_open_proof_and_utf8_offsets(self):
        self.file.write_text("Goal True.\nProof. (* 説明 *)\n")
        self.assertIn("1 focused goal", self.invoke("probe", "Example.v"))
        self.assertIn("UTF-8", self.invoke("probe", "Example.v:2:11", ok=False))
        self.assertIn("Example.v:3:0", self.invoke("probe", "Example.v:12"))

    def test_query_at_end_uses_current_source(self):
        self.file.write_text("Definition answer := 6 * 7.\n")
        out = self.invoke("probe", "Example.v:end", "-e", "Eval compute in answer.")
        self.assertIn("= 42", out)
        self.file.write_text("Definition answer := 6 * 8.\n")
        out = self.invoke("probe", "Example.v:end", "-e", "Eval compute in answer.")
        self.assertIn("= 48", out)

    def test_closure_includes_kernel_safety(self):
        self.file.write_text("Lemma good : True. exact I. Qed.\nLemma bad : False. Admitted.\n")
        self.assertIn("note: 1 Admitted proof remaining", self.invoke("check", "Example.v"))
        out = self.invoke("check", "Example.v", "--closed", "good", ok=False)
        self.assertNotIn("note:", out)
        self.assertIn("Axioms: Example.bad", out)
        self.assertIn("Axioms:", self.invoke("check", "Example.v", "--closed", "good", "bad", ok=False))
        self.invoke("check", "Example.v", "--closed", "no_such_lemma", ok=False)

    def test_dependency_change_propagates_even_with_same_mtime(self):
        base = self.root / "Origin.v"
        base.write_text("Definition k := 1.\n")
        (self.root / "Middle.v").write_text("Require Import Origin. Definition j := k.\n")
        (self.root / "Unrelated.v").write_text("Require Import Missing.\n")
        self.file.write_text("Require Import Middle. Goal j = 1. reflexivity. Qed.\n")
        self.invoke("check", "Example.v")
        self.assertIn("reused target", self.invoke("check", "Example.v"))
        before = base.stat()
        base.write_text("Definition k := 2.\n")
        os.utime(base, ns=(before.st_atime_ns, before.st_mtime_ns))
        out = self.invoke("check", "Example.v", ok=False)
        self.assertIn("Unable to unify", out)
        base.unlink()
        self.invoke("check", "Example.v", ok=False)

    def test_project_load_path_and_rebuild(self):
        lib = self.root / "src"
        lib.mkdir()
        (lib / "Constant.v").write_text("Definition answer := 42.\n")
        (lib / "Test.v").write_text("From Demo Require Import Constant.\n"
                                    "Lemma ok : answer = 42. reflexivity. Qed.\n")
        (self.root / "_CoqProject").write_text("-Q src Demo\n")
        args = ("verify", "src/Test.v", "--closed", "Demo.Test.ok")
        self.assertIn("2 built", self.invoke(*args))
        self.assertIn("2 cached", self.invoke(*args))
        self.assertIn("2 built", self.invoke(*args, "--rebuild"))

    def test_environment_and_ci_overrides(self):
        self.file.write_text("Goal True. exact I. Qed.\n")
        self.env.update(ROCQ_PROOF_TIMEOUT="0", ROCQ_PROOF_JOBS="1")
        self.invoke("check", "Example.v")
        for limit in ("-1", "inf", "nan", "invalid"):
            self.env["ROCQ_PROOF_TIMEOUT"] = limit
            self.assertIn("timeout", self.invoke("check", "Example.v", ok=False).lower())
        # --timeout overrides ROCQ_PROOF_TIMEOUT across all Rocq subcommands.
        self.env["ROCQ_PROOF_TIMEOUT"] = "invalid"
        self.invoke("check", "Example.v", "--timeout", "0")
        self.invoke("probe", "Example.v:end", "--timeout", "0")
        self.invoke("about", "nat", "--timeout", "0")
        self.invoke("search", "add_succ", "--limit", "1", "--timeout", "0")
        self.assertIn("timeout", self.invoke("check", "Example.v", "--timeout", "-1", ok=False).lower())
        self.assertIn("--timeout", self.invoke("outline", "Example.v", "--timeout", "1", ok=False))
        self.env["ROCQ_PROOF_JOBS"] = "0"
        self.assertIn("jobs", self.invoke("verify", "--timeout", "0", ok=False))
        self.invoke("verify", "--timeout", "0", "-j", "1")

    def test_cli_timeout_on_check_and_probe_without_temp_leak(self):
        self.env["ROCQ_PROOF_TIMEOUT"] = "120"
        self.file.write_text("Goal True.\nProof.\ndo 10000000 idtac.\n")
        chk = self.invoke("check", "Example.v", "--timeout", "1", ok=False)
        self.assertIn("timeout during compile", chk)
        self.assertNotIn("RocqProof", chk)

        # Prefix timeout in probe (with and without -e) reports clean prefix message.
        for extra in ((), ("-e", "Check nat.")):
            with self.subTest(extra=extra):
                out = self.invoke("probe", "Example.v:end", "--timeout", "1", *extra, ok=False)
                self.assertIn("timeout after 1.0s while loading prefix Example.v", out)
                self.assertNotIn("RocqProof", out)

        # Command timeout in probe -e still attributes to -e k without leaking temp paths.
        self.file.write_text("Goal True.\nProof.\n")
        cmd_out = self.invoke(
            "probe", "Example.v:end", "--timeout", "1",
            "-e", "Check nat.", "-e", "do 10000000 idtac.", "-e", "Check bool.",
            ok=False,
        )
        self.assertIn("nat", cmd_out)
        self.assertIn("bool", cmd_out)
        self.assertIn("-e 2 (do 10000000 idtac.): timeout after 1.0s", cmd_out)
        self.assertNotIn("RocqProof", cmd_out)

    def test_cli_check_timeout_explain_budget_skip_and_fast_prefix_recovery(self):
        # Fast prefix before a hung tactic still recovers goals within capped explain budget.
        self.file.write_text(
            "Ltac loop := do 100000000 idtac.\n"
            "Goal True /\\ nat = nat.\n"
            "Proof.\n"
            "  split.\n"
            "  - exact I.\n"
            "  - loop.\n"
        )
        fast_out = self.invoke("check", "Example.v", "--slow", "--timeout", "8", ok=False)
        self.assertIn("timeout during compile", fast_out)
        self.assertIn("nat = nat", fast_out)
        self.assertIn("command: loop.", fast_out)
        self.assertNotIn("explanation unavailable: skipped:", fast_out)

        # Short timeout leaves explain budget < 1.5s (25% of 2s = 0.5s), skipping repl while keeping command/slow.
        skip_out = self.invoke("check", "Example.v", "--slow", "--timeout", "2", ok=False)
        self.assertIn("timeout during compile", skip_out)
        self.assertIn("command: loop.", skip_out)
        self.assertIn("explanation unavailable: skipped: prefix took ", skip_out)
        self.assertIn("(budget 0.5s)", skip_out)

    def test_batch_check_and_verify_timeout_context_compaction_and_command(self):
        long_prev = (
            "Definition prev_def "
            + " ".join(f"(a{i} : nat)" for i in range(1, 20))
            + " : nat := a1 + a2.\n"
        )
        hang_expr = "Eval vm_compute in ((fix f (n : nat) : nat := match n with O => 1 | S k => f k + f k end) 30)."
        long_hung = (
            "  (* slow definition *)\n"
            "  Definition huge_hung_def "
            + " ".join(f"(x{i} : nat)" for i in range(1, 25))
            + f" : nat :=\n    {hang_expr}\n"
        )
        self.file.write_text(long_prev + long_hung)

        # Batch check (--slow) uses 180-char head+tail last completed and single 240-char command + (at LINE:COL).
        chk = self.invoke("check", "Example.v", "--slow", "--timeout", "1", ok=False)
        self.assertIn("timeout during compile", chk)
        last_line = next(line for line in chk.splitlines() if line.startswith("last completed: "))
        cmd_lines = [line for line in chk.splitlines() if line.startswith("command: ")]
        self.assertEqual(len(cmd_lines), 1, chk)
        last_body = last_line.removeprefix("last completed: 1:0  ")
        self.assertLessEqual(len(last_body), 180)
        self.assertTrue(last_body.startswith("Definition prev_def (a1 : nat)"), last_body)
        self.assertIn(" … ", last_body)
        self.assertTrue(last_body.endswith(": nat := a1 + a2."), last_body)
        cmd_line = cmd_lines[0]
        self.assertTrue(cmd_line.endswith(" (at 3:2)"), cmd_line)
        cmd_body = cmd_line.removeprefix("command: ").removesuffix(" (at 3:2)")
        self.assertLessEqual(len(cmd_body), 240)
        self.assertTrue(cmd_body.startswith("Definition huge_hung_def (x1 : nat)"), cmd_body)
        self.assertIn(" … ", cmd_body)
        self.assertTrue(cmd_body.endswith(hang_expr[-40:]), cmd_body)

        # verify timeout emits the same compacted last completed and command lines without duplication.
        ver = self.invoke("verify", "Example.v", "--timeout", "1", ok=False)
        self.assertIn("module Example.v failed", ver)
        self.assertIn(last_line, ver)
        self.assertIn(cmd_line, ver)
        self.assertEqual(sum(1 for line in ver.splitlines() if line.startswith("command: ")), 1, ver)

        # Timeout before the first completed sentence still reports command: + (at LINE:COL) in check and verify.
        self.file.write_text(
            "(* header comment *)\n"
            "  Definition first_hang : nat :=\n"
            f"    {hang_expr}\n"
        )
        expected_first_cmd = f"command: Definition first_hang : nat := {hang_expr} (at 2:2)"
        first_chk = self.invoke("check", "Example.v", "--slow", "--timeout", "1", ok=False)
        self.assertIn("timeout before the first completed sentence", first_chk)
        self.assertIn(expected_first_cmd, first_chk)
        self.assertEqual(sum(1 for line in first_chk.splitlines() if line.startswith("command: ")), 1, first_chk)
        first_ver = self.invoke("verify", "Example.v", "--timeout", "1", ok=False)
        self.assertIn("module Example.v failed", first_ver)
        self.assertIn(expected_first_cmd, first_ver)
        self.assertEqual(sum(1 for line in first_ver.splitlines() if line.startswith("command: ")), 1, first_ver)

    def test_probe_e_requires_sibling_project_module_and_isolates_missing_require(self):
        src = self.root / "src"
        src.mkdir()
        (self.root / "_CoqProject").write_text("-Q src Demo\n")
        (src / "FileB.v").write_text("Definition val := 42.\n")
        file_a = src / "FileA.v"
        file_a.write_text("Definition a := 0.\n")

        # (a) Unbuilt FileB.v is built on demand, then reused from cache on the second run.
        for run in ("unbuilt", "cached"):
            with self.subTest(run=run):
                out = self.invoke(
                    "probe", "src/FileA.v:end",
                    "-e", "From Demo Require Import FileB.",
                    "-e", "Check FileB.val.",
                )
                self.assertRegex(out, r"val\s*:\s*nat")
                self.assertEqual(file_a.read_text(), "Definition a := 0.\n")

        # (b) Unknown or malformed Require in -e never crashes dependencies() and isolates -e 1.
        for bad_cmd in ("Require NoSuchMod.", "From Demo Require Import."):
            with self.subTest(bad_cmd=bad_cmd):
                err_out = self.invoke(
                    "probe", "src/FileA.v:end",
                    "-e", bad_cmd,
                    "-e", "Check nat.",
                    ok=False,
                )
                self.assertIn(f"-e 1 ({bad_cmd}): Error:", err_out)
                self.assertRegex(err_out, r"nat\s*:\s*Set")
                self.assertNotIn("RocqProof", err_out)

    def test_about_universes_stays_uncompacted_while_check_signature_compacts(self):
        params = " ".join(f"(A{i} : Type)" for i in range(6))
        (self.root / "Other.v").write_text("Definition poly6 := 0.\n")
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            f"Definition poly6 {params} (x : A0) : A0 := x.\n"
            "Definition bad := poly6 0.\n"
        )
        out = self.invoke("about", "poly6", "--in", "Example.v:3", "--universes")
        self.assertIn("poly6@{", out)
        self.assertIn("u4", out)
        self.assertNotIn("@{...}", out)

        # Ambiguous name across Example.v and Other.v forces explain() to run About poly6.
        chk = self.invoke("check", "Example.v", ok=False)
        self.assertIn("signature: poly6@{...} :", chk)
        self.assertNotIn("u4", chk)

        # probe -e compacts verbose @{...} outputs/errors unless Set Printing Universes/All is enabled.
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            f"Definition poly6 {params} (x : A0) : A0 := x.\n"
            "Parameter Poly : forall (A0 A1 A2 A3 A4 : Type), nat -> Type.\n"
        )
        probe_compact = self.invoke("probe", "Example.v:end", "-e", "About poly6.")
        self.assertIn("poly6@{...}", probe_compact)
        self.assertNotIn("u4", probe_compact)

        probe_comment = self.invoke(
            "probe", "Example.v:end", "-e", "(* Set Printing Universes. *) About poly6.",
        )
        self.assertIn("poly6@{...}", probe_comment)
        self.assertNotIn("u4", probe_comment)

        for flag_cmd in ("Set Printing Universes.", "Local Set Printing All."):
            with self.subTest(flag_cmd=flag_cmd):
                probe_full = self.invoke(
                    "probe", "Example.v:end", "-e", flag_cmd, "-e", "About poly6.",
                )
                self.assertIn("poly6@{", probe_full)
                self.assertIn("u4", probe_full)
                self.assertNotIn("@{...}", probe_full)

        # Command error universes compact by default when file sets printing, and stay verbatim with -e flag.
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            "Set Printing Universes.\n"
            "Parameter Poly : forall (A0 A1 A2 A3 A4 : Type), nat -> Type.\n"
        )
        bad_check = "Check (fun (H : Poly nat nat nat nat nat 0) => (H : Poly nat nat nat nat nat 1))."
        err_compact = self.invoke("probe", "Example.v:end", "-e", bad_check, ok=False)
        self.assertIn("Poly@{...}", err_compact)
        err_full = self.invoke(
            "probe", "Example.v:end", "-e", "Set Printing Universes.", "-e", bad_check, ok=False,
        )
        self.assertIn("Poly@{", err_full)
        self.assertNotIn("@{...}", err_full)

    def test_manual_print_assumptions_forbidden_everywhere(self):
        # Comments and string literals containing Print Assumptions are ignored everywhere.
        self.file.write_text(
            '(* Print Assumptions I. (* Print Assumptions eq_refl. *) *)\n'
            'From Stdlib Require Import String.\n'
            'Local Open Scope string_scope.\n'
            'Definition note := "Print Assumptions I.".\n'
            'Theorem clean : True. exact I. Qed.\n'
        )
        self.assertIn("verified 1 module", self.invoke("verify"))
        self.assertIn("verified 1 module", self.invoke("verify", "Example.v"))
        ok_probe = self.invoke(
            "probe", "Example.v:end",
            "-e", "(* Print Assumptions I. *) Check nat.",
            "-e", 'Check "Print Assumptions I.".',
        )
        self.assertIn("nat", ok_probe)

        # Full verify (including --static/--json) flags PRINT_ASSUMPTIONS violations.
        self.file.write_text(
            "  Print Assumptions eq_refl. Time Print Assumptions I.\n"
            "Print (* comment *) Assumptions Nat.add.\n"
        )
        static_out = self.invoke("verify", "--static", ok=False)
        self.assertIn("PRINT_ASSUMPTIONS Example.v:1:", static_out)
        self.assertIn("PRINT_ASSUMPTIONS Example.v:2:", static_out)
        json_raw = self.invoke("verify", "--static", "--json", ok=False)
        payload = json.JSONDecoder().raw_decode(json_raw[json_raw.index("{"):])[0]
        self.assertEqual(len(payload["violations"]), 3)
        self.assertTrue(all(v.startswith("PRINT_ASSUMPTIONS ") for v in payload["violations"]))
        self.assertIn("PRINT_ASSUMPTIONS Example.v:1:", self.invoke("verify", ok=False))

        # Scoped verify rejects inline Print Assumptions in target and in dependencies.
        scoped_err = self.invoke("verify", "Example.v", ok=False)
        self.assertIn("Example.v: manual Print Assumptions in source is forbidden (use --closed)", scoped_err)
        (self.root / "Dep.v").write_text("Definition v := 1. Print Assumptions v.\n")
        self.file.write_text("Require Import Dep. Theorem ok : v = 1. reflexivity. Qed.\n")
        dep_err = self.invoke("verify", "Example.v", ok=False)
        self.assertIn("Dep.v: manual Print Assumptions in source is forbidden (use --closed)", dep_err)
        self.assertIn("BLOCKED Example.v by Dep.v", dep_err)
        (self.root / "Dep.v").unlink()

        # probe -e rejects Print Assumptions before invoking Rocq (even without rocq on PATH).
        self.file.write_text("Definition ok := 1.\n")
        saved_path = self.env["PATH"]
        self.env["PATH"] = str(self.root)
        try:
            for cmd in (
                "Print Assumptions I.",
                "Time Print Assumptions I.",
                "Check nat. Print (* comment *) Assumptions I.",
            ):
                with self.subTest(cmd=cmd):
                    err = self.invoke("probe", "Example.v:end", "-e", cmd, ok=False)
                    self.assertIn(
                        "manual Print Assumptions in probe -e is forbidden (use `check --closed` or `verify --closed`)",
                        err,
                    )
                    self.assertNotIn("rocq is not on PATH", err)
        finally:
            self.env["PATH"] = saved_path

    def test_default_timeout_forbidden_in_static_audit(self):
        self.file.write_text(
            "Set Default Timeout 8.\n"
            "Unset Default Timeout.\n"
            "Local Set Default Timeout 5.\n"
            "Local Export Set Default Timeout 5.\n"
            "Global Set Default Timeout 5.\n"
            "Export Set Default Timeout 5.\n"
            "#[local] Set Default Timeout 5.\n"
            "#[global] Unset Default Timeout.\n"
            "Local Unset Default Timeout.\n"
            "Global Unset Default Timeout.\n"
            "Export Unset Default Timeout.\n"
            "Time Set (* comment *) Default\n  Timeout 8.\n"
            "Timeout 10 Unset Default Timeout.\n"
        )
        saved_path = self.env["PATH"]
        self.env["PATH"] = str(self.root)
        try:
            static_out = self.invoke("verify", "--static", ok=False)
            self.assertIn("DEFAULT_TIMEOUT Example.v:1:", static_out)
            self.assertIn("DEFAULT_TIMEOUT Example.v:2:", static_out)
            self.assertIn("DEFAULT_TIMEOUT Example.v:3:", static_out)
            self.assertNotIn("rocq is not on PATH", static_out)

            json_raw = self.invoke("verify", "--static", "--json", ok=False)
            payload = json.JSONDecoder().raw_decode(json_raw[json_raw.index("{"):])[0]
            self.assertEqual(len(payload["violations"]), 13)
            self.assertTrue(all(v.startswith("DEFAULT_TIMEOUT ") for v in payload["violations"]))
            self.assertEqual(payload["smells"], [])

            full_err = self.invoke("verify", ok=False)
            self.assertIn("DEFAULT_TIMEOUT Example.v:1:", full_err)
            self.assertIn("static audit failed", full_err)
            self.assertNotIn("rocq is not on PATH", full_err)

            # Unset ... Checking stays BYPASS rather than DEFAULT_TIMEOUT.
            self.file.write_text(
                "Unset Guard Checking.\n"
                "Export Unset Positivity Checking.\n"
                "Set Default Timeout 4.\n"
            )
            mix_raw = self.invoke("verify", "--static", "--json", ok=False)
            mix = json.JSONDecoder().raw_decode(mix_raw[mix_raw.index("{"):])[0]
            self.assertEqual(len(mix["violations"]), 3)
            self.assertEqual(sum(v.startswith("BYPASS ") for v in mix["violations"]), 2)
            self.assertEqual(sum(v.startswith("DEFAULT_TIMEOUT ") for v in mix["violations"]), 1)

            # Comments, strings, Test Default Timeout, other Set options, and Timeout N prefixes pass.
            self.file.write_text(
                "(* Set Default Timeout 8. Unset Default Timeout. *)\n"
                "Require Import Corelib.Strings.PrimString.\n"
                "Set Printing Universes.\n"
                "Test Default Timeout.\n"
                'Definition msg := "Set Default Timeout 8. Unset Default Timeout.".\n'
                "Timeout 5 Lemma ok : True. exact I. Qed.\n"
            )
            clean_payload = json.loads(self.invoke("verify", "--static", "--json"))
            self.assertEqual(clean_payload["violations"], [])
        finally:
            self.env["PATH"] = saved_path

    def test_kernel_and_named_checks_without_inline_commands(self):
        text = ("Definition answer := 42.\n"
                "Theorem good : answer = 42. reflexivity. Qed.\n"
                "Corollary also_good : True. exact I. Qed.\n")
        self.file.write_text(text)
        before = self.file.stat().st_mtime_ns
        first = self.invoke("verify")
        self.assertIn("rocq check succeeded (axioms: <none>)", first)
        self.assertIn("1 built, 0 cached", first)
        obj, = self.tmpdir.glob("*/*.vo")
        stamp = obj.stat().st_mtime_ns
        out = self.invoke("verify", "--closed", "good", "--closed", "Example.answer")
        self.assertIn("closed assumptions verified: 2", out)
        self.assertIn("0 built, 1 cached", out)
        out = self.invoke("verify", "--closed", "Example.v")
        self.assertIn("closed assumptions verified: 2", out)
        self.assertIn("0 built, 1 cached", out)
        self.assertEqual(list(self.tmpdir.glob("*/*.vo")), [obj])
        self.assertEqual(obj.stat().st_mtime_ns, stamp)
        self.assertEqual(self.file.read_text(), text)
        self.assertEqual(self.file.stat().st_mtime_ns, before)
        self.assertEqual(list(self.root.glob("*.v")), [self.file])
        self.assertNotIn("Print Assumptions", self.file.read_text())

    def test_kernel_rechecks_transitive_axioms_on_cache_hits(self):
        (self.root / "Base.v").write_text("Time Axioms ax other : True.\n")
        self.file.write_text("Require Base. Theorem independent : True. exact I. Qed.\n")
        args = ("verify", "Example.v", "--closed", "independent")
        self.invoke("verify", "Example.v")
        failure = self.invoke(*args, ok=False)
        self.assertIn("rocq check", failure)
        self.assertIn("Base.ax", failure)
        self.assertIn("Base.other", failure)
        allow = ("--allow-axiom", "Base.ax", "Base.other")
        self.assertIn("Axioms: Base.other", self.invoke(*args, *allow[:2], ok=False))
        self.assertIn("0 built, 2 cached", self.invoke(*args, *allow))
        self.assertIn("POSTULATE", self.invoke("verify", *allow[:2], ok=False))
        self.invoke("verify", *allow)
        self.invoke("check", "Example.v", "--closed", "independent", *allow)

    def test_kernel_never_allows_unsafe_context(self):
        (self.root / "Unsafe.v").write_text(
            "Time Unset Guard Checking.\n"
            "Fixpoint loop (n : nat) : False := loop n.\n"
            "Time Unset Positivity Checking.\n"
            "Inductive Bad := embed : (Bad -> False) -> Bad.\n"
            "Time Unset Universe Checking.\n"
            "Definition small : Set := Set.\n"
        )
        self.file.write_text("Require Unsafe. Theorem ok : True. exact I. Qed.\n")
        args = ("Example.v", "--closed", "ok", "--allow-axiom", "Unsafe.loop")
        out = self.invoke("verify", *args, ok=False)
        for name in ("Unsafe.loop", "Unsafe.Bad", "Unsafe.small"):
            self.assertIn(name, out)
        failure = self.invoke("check", *args, ok=False)
        for name in ("Unsafe.loop", "Unsafe.Bad", "Unsafe.small"):
            self.assertIn(name, failure)

    def test_named_checks_report_each_theorem_and_resolve_imported_axioms(self):
        self.file.write_text(
            "Axiom ax : True.\n"
            "Axiom ext : forall (A B : Type) (f g : A -> B), (forall x, f x = g x) -> f = g.\n"
            "Theorem clean : True. exact I. Qed.\n"
            "Theorem bad : True. exact ax. Qed.\n"
            "Corollary both : True /\\ (forall (f g : nat -> nat), (forall x, f x = g x) -> f = g).\n"
            "split. exact ax. exact (ext nat nat). Qed.\n"
        )
        allow = ("--allow-axiom", "Example.ax", "Example.ext")
        self.assertIn("POSTULATE", self.invoke("verify", "--closed", "Example.v", *allow[:2], ok=False))
        passed = self.invoke("verify", "--closed", "Example.v", *allow)
        self.assertIn("closed assumptions verified: 3 theorems (axioms: Example.ax, Example.ext)", passed)
        self.assertIn("closed: both", self.invoke("check", "Example.v", "--closed", "both", *allow))

    def test_verify_closed_reports_only_actual_used_canonical_axioms(self):
        (self.root / "_CoqProject").write_text("-Q src Demo\n")
        src = self.root / "src"
        src.mkdir()
        (src / "Base.v").write_text(
            "Axiom used_ax : True.\n"
            "Axiom unused_ax : True.\n"
        )
        (src / "Main.v").write_text(
            "From Demo Require Import Base.\n"
            "Theorem pure : True. exact I. Qed.\n"
            "Theorem uses_one : True. exact used_ax. Qed.\n"
            "Corollary uses_same : True. exact used_ax. Qed.\n"
        )
        allow = ("--allow-axiom", "Demo.Base.used_ax", "Demo.Base.unused_ax")
        pure_out = self.invoke("verify", "src/Main.v", "--closed", "Demo.Main.pure", *allow)
        self.assertIn("rocq check succeeded (axioms: Demo.Base.unused_ax, Demo.Base.used_ax)", pure_out)
        self.assertIn("closed assumptions verified: 1 theorem (axioms: <none>)", pure_out)

        all_out = self.invoke("verify", "src/Main.v", "--closed", "src/Main.v", *allow)
        self.assertIn("closed assumptions verified: 3 theorems (axioms: Demo.Base.used_ax)", all_out)
        self.assertNotIn("closed assumptions verified: 3 theorems (axioms: Demo.Base.unused_ax", all_out)

    def test_closed_in_qualifies_nested_modules_and_skips_local_scopes(self):
        (self.root / "_CoqProject").write_text("-Q theories Slice\n")
        lib = self.root / "theories"
        lib.mkdir()
        (lib / "Base.v").write_text(
            "Module Type Sig. Theorem spec : True. exact I. Qed. End Sig.\n"
            "Module Fun (X : Sig). Theorem fun_ok : True. exact I. Qed. End Fun.\n"
            "Module Inner. Section S. Local Theorem local_ok : True. exact I. Qed. End S.\n"
            "Module N. (* Theorem fake : False. *) #[local] Theorem ok : True. exact I. Qed. End N.\n"
            "End Inner. Module Alias := Inner.\n"
            "Lemma ignored : True. exact I. Qed.\n"
            "Timeout 5 Corollary top : True. exact I. Qed.\n"
        )
        (lib / "Main.v").write_text(
            "From Slice Require Base.\nTime Theorem ok : True. exact Base.Inner.N.ok. Qed.\n"
        )
        out = self.invoke("verify", "theories/Main.v", "--closed", "theories/Base.v",
                          "--closed", "theories/Main.v", "--closed", "Slice.Base.Inner.N.ok")
        self.assertIn("closed assumptions verified: 4", out)

    def test_import_order_cannot_hide_a_dependency(self):
        self.file.write_text("Axiom ax : True. Theorem same : True. exact ax. Qed.\n")
        (self.root / "Other.v").write_text("Axiom ax : True. Theorem same : True. exact I. Qed.\n")
        args = ("verify", "Example.v", "Other.v", "--allow-axiom", "Example.ax", "Other.ax", "--closed")
        out = self.invoke(*args, "same", ok=False)
        self.assertIn("ambiguous same", out)
        self.assertIn("Example.same", out)
        self.assertIn("Other.same", out)
        self.invoke(*args, "Other.same")
        self.invoke("verify", "Example.v", "--closed", "Example.same", "--allow-axiom", "Other.ax", ok=False)
        self.invoke(*args, "Example.same", "--allow-axiom", "Example.ax")

    def test_closed_invalid_or_empty_requests(self):
        self.file.write_text("Lemma only : True. exact I. Qed.\n")
        (self.root / "Other.v").write_text("Theorem other : True. exact I. Qed.\n")
        args = ("verify", "Example.v")
        out = self.invoke(*args, "--closed", "Example.missing", ok=False)
        self.assertIn("Example.missing", out)
        self.assertIn("not found", out)
        out = self.invoke(*args, "--closed", "missing1", "--closed", "Example.missing2", ok=False)
        self.assertIn("missing1", out)
        self.assertIn("Example.missing2", out)
        self.assertNotIn("RocqProof", out)
        self.assertIn("no top-level", self.invoke(*args, "--closed", "Example.v", ok=False))
        self.assertIn("verified graph", self.invoke(*args, "--closed", "Other.v", ok=False))
        self.assertIn("no top-level", self.invoke(*args, "--closed", str(self.file), ok=False))
        self.assertIn("qualified", self.invoke(*args, "--closed", "only. Check I", ok=False))
        self.assertIn("qualified", self.invoke(*args, "--allow-axiom", "x. Check I", ok=False))
        self.assertIn("qualified", self.invoke(*args, "--allow-kernel-axiom", "x. Check I", ok=False))

    def test_check_closed_all_and_allow_kernel_axiom_separation(self):
        (self.root / "Dep.v").write_text(
            "Axiom ax_used : True.\n"
            "Axiom ax_unused : True.\n"
        )
        self.file.write_text(
            "Require Dep.\n"
            "Definition d_ok : True := Dep.ax_used.\n"
            "Local Definition loc_d : nat := 1.\n"
            "Lemma lem_ok : loc_d = 1. reflexivity. Qed.\n"
            "Local Lemma loc_lem : True. exact Dep.ax_used. Qed.\n"
            "Inductive Tag := T1 | T2 : nat -> Tag.\n"
            "Record Box := { bval : nat }.\n"
            "Notation box_abbr := Box.\n"
            "Module Sub. Local Definition sub_d := 2. End Sub.\n"
        )
        allow = ("--allow-axiom", "Dep.ax_used", "--allow-kernel-axiom", "Dep.ax_unused")

        # check --allow-kernel-axiom alone runs kernel check in batch mode and accepts kernel-only axioms.
        kernel_only = self.invoke("check", "Example.v", *allow)
        self.assertIn("rocq check succeeded", kernel_only)
        self.assertIn("checked Example.v", kernel_only)

        # check --closed-all verifies all declarations (including Local Lemma and Definition)
        # while allowing Dep.ax_unused only in rocq check.
        ok_out = self.invoke("check", "Example.v", "--closed-all", *allow)
        kernel_line = next(line for line in ok_out.splitlines() if line.startswith("rocq check succeeded"))
        self.assertIn("Dep.ax_used", kernel_line)
        self.assertIn("Dep.ax_unused", kernel_line)
        closed_line = next(line for line in ok_out.splitlines() if line.startswith("closed assumptions verified:"))
        self.assertIn("declarations (axioms: Dep.ax_used)", closed_line)
        self.assertNotIn("Dep.ax_unused", closed_line)
        self.assertIn("checked Example.v", ok_out)

        # Using a kernel-only axiom in a Local Lemma fails check --closed-all.
        self.file.write_text(
            "Require Dep.\n"
            "Definition d_ok : True := Dep.ax_used.\n"
            "Local Lemma loc_bad : True. exact Dep.ax_unused. Qed.\n"
        )
        bad_local = self.invoke("check", "Example.v", "--closed-all", *allow, ok=False)
        self.assertIn("Example.loc_bad", bad_local)
        self.assertIn("ax_unused", bad_local)
        self.assertIn("assumption check failed", bad_local)

        # Using a kernel-only axiom in a Definition also fails check --closed-all.
        self.file.write_text(
            "Require Dep.\n"
            "Definition def_bad : True := Dep.ax_unused.\n"
        )
        bad_def = self.invoke("check", "Example.v", "--closed-all", *allow, ok=False)
        self.assertIn("Example.def_bad", bad_def)
        self.assertIn("ax_unused", bad_def)
        self.assertIn("assumption check failed", bad_def)

        # Notation-only / empty file fails check --closed-all clearly.
        (self.root / "Empty.v").write_text('Notation "x +++ y" := (x + y) (at level 50).\n')
        empty_err = self.invoke("check", "Empty.v", "--closed-all", ok=False)
        self.assertIn("--closed-all Empty.v: no declarations found", empty_err)

    def test_verify_allow_kernel_axiom_separation_and_audit_enforcement(self):
        (self.root / "Dep.v").write_text(
            "Axiom ax_used : True.\n"
            "Axiom ax_unused : True.\n"
        )
        target = self.root / "Target.v"
        target.write_text(
            "Require Dep.\n"
            "Definition d_used : True := Dep.ax_used.\n"
            "Local Lemma loc_ok : True. exact Dep.ax_used. Qed.\n"
            "Theorem main_thm : True. exact d_used. Qed.\n"
        )
        allow = ("--allow-axiom", "Dep.ax_used", "--allow-kernel-axiom", "Dep.ax_unused")

        # Scoped verify --closed-all passes when Target uses only ax_used (explicit or omitted path).
        for argv in (
            ("verify", "Target.v", "--closed-all", "Target.v", *allow),
            ("verify", "Target.v", "--closed-all", *allow),
        ):
            with self.subTest(argv=argv):
                out = self.invoke(*argv)
                kernel_line = next(line for line in out.splitlines() if line.startswith("rocq check succeeded"))
                self.assertIn("Dep.ax_used", kernel_line)
                self.assertIn("Dep.ax_unused", kernel_line)
                self.assertIn("closed assumptions verified: 3 declarations (axioms: Dep.ax_used)", out)

        # Full-project verify STILL rejects local axioms in Dep.v during static audit()
        # even when listed in --allow-kernel-axiom (both with explicit Target.v and bare --closed-all).
        for argv in (
            ("verify", "--closed-all", "Target.v", *allow),
            ("verify", "--closed-all", *allow),
        ):
            with self.subTest(full_audit=argv):
                audit_err = self.invoke(*argv, ok=False)
                self.assertIn("POSTULATE", audit_err)
                self.assertIn("static audit failed", audit_err)

        # verify --help documents both omitting paths and passing paths without positional targets.
        help_out = " ".join(self.invoke("verify", "--help").split())
        self.assertIn("--closed-all [FILE.v|DIR ...]", help_out)
        self.assertIn("omit paths", help_out)
        self.assertIn("full-project verification", help_out)

        # As soon as any declaration in Target.v uses ax_unused, verify --closed-all fails.
        target.write_text(
            "Require Dep.\n"
            "Definition d_used : True := Dep.ax_used.\n"
            "Local Lemma leaks_kernel_ax : True. exact Dep.ax_unused. Qed.\n"
            "Theorem main_thm : True. exact d_used. Qed.\n"
        )
        for argv in (
            ("verify", "Target.v", "--closed-all", "Target.v", *allow),
            ("verify", "Target.v", "--closed-all", *allow),
        ):
            with self.subTest(leak=argv):
                fail_all = self.invoke(*argv, ok=False)
                self.assertIn("Target.leaks_kernel_ax", fail_all)
                self.assertIn("ax_unused", fail_all)
                self.assertIn("assumption check failed", fail_all)

        # Explicit --closed on a theorem using ax_unused also fails (never exempted by --allow-kernel-axiom).
        target.write_text(
            "Require Dep.\n"
            "Theorem bad_thm : True. exact Dep.ax_unused. Qed.\n"
        )
        fail_closed = self.invoke("verify", "Target.v", "--closed", "Target.v", *allow, ok=False)
        self.assertIn("Target.bad_thm", fail_closed)
        self.assertIn("ax_unused", fail_closed)
        self.assertIn("assumption check failed", fail_closed)

    def test_closed_file_lemma_only_hint(self):
        (self.root / "_CoqProject").write_text("-Q src Demo\n")
        lib = self.root / "src"
        lib.mkdir()

        # Top-level Lemma/Proposition/Fact/Remark (including Section and nested Module) produce a concise hint.
        hints_file = lib / "Hints.v"
        hints_file.write_text(
            "Module Type Sig. Lemma hidden_in_sig : True. exact I. Qed. End Sig.\n"
            "Module Fun (X : Sig). Lemma hidden_in_fun : True. exact I. Qed. End Fun.\n"
            "Section S. Lemma in_section : True. exact I. Qed. End S.\n"
            "Lemma l1 : True. exact I. Qed.\n"
            "Proposition p1 : True. exact I. Qed.\n"
            "Fact f1 : True. exact I. Qed.\n"
            "Module Sub. Remark r1 : True. exact I. Qed. End Sub.\n"
        )
        out = self.invoke("verify", "src/Hints.v", "--closed", "src/Hints.v", ok=False)
        self.assertIn("--closed src/Hints.v: no top-level Theorem or Corollary declarations", out)
        for part in ("hint:", "Demo.Hints.in_section", "Demo.Hints.l1", "Demo.Hints.p1",
                     "Demo.Hints.f1", "Demo.Hints.Sub.r1", "Theorem/Corollary", "--closed"):
            self.assertIn(part, out)
        self.assertNotIn("hidden_in_sig", out)
        self.assertNotIn("hidden_in_fun", out)
        # Explicit name still succeeds.
        self.assertIn(
            "closed assumptions verified: 1 theorem",
            self.invoke("verify", "src/Hints.v", "--closed", "Demo.Hints.l1"),
        )

        # More than 5 lemmas truncate to 5 plus an omission count.
        many_file = lib / "Many.v"
        many_file.write_text("".join(f"Lemma m{i} : True. exact I. Qed.\n" for i in range(1, 8)))
        many_out = self.invoke("verify", "src/Many.v", "--closed", "src/Many.v", ok=False)
        self.assertIn("--closed src/Many.v: no top-level Theorem or Corollary declarations", many_out)
        for i in range(1, 6):
            self.assertIn(f"Demo.Many.m{i}", many_out)
        self.assertNotIn("Demo.Many.m6", many_out)
        self.assertNotIn("Demo.Many.m7", many_out)
        self.assertIn("… 2 more", many_out)

        # Files with no top-level Lemma/Proposition/Fact/Remark omit the hint.
        defs_file = lib / "DefsOnly.v"
        defs_file.write_text(
            "Definition answer := 42.\n"
            "Module Type Sig. Lemma in_sig : True. exact I. Qed. End Sig.\n"
            "Module Fun (X : Sig). Lemma in_fun : True. exact I. Qed. End Fun.\n"
        )
        defs_out = self.invoke("verify", "src/DefsOnly.v", "--closed", "src/DefsOnly.v", ok=False)
        self.assertIn("--closed src/DefsOnly.v: no top-level Theorem or Corollary declarations", defs_out)
        self.assertNotIn("hint:", defs_out)

    def test_parallel_verify_and_assumption_audit(self):
        (self.root / "Base.v").write_text("Definition base := 1.\n")
        (self.root / "Left.v").write_text(
            "Require Export Base. Theorem l : base = 1. reflexivity. Qed.\n"
        )
        (self.root / "Right.v").write_text(
            "Require Import Base. Theorem r : base + 1 = 2. reflexivity. Qed.\n"
        )
        (self.root / "Top.v").write_text(
            "Require Import Left Right. Theorem top : base + base = 2. reflexivity. Qed.\n"
        )
        closed_flags = ("--closed", "Left.v", "--closed", "Right.v", "--closed", "Top.v")
        out1 = self.invoke("verify", "--root", ".", "-j", "2", "--slow", "2", *closed_flags)
        self.assertIn("4 built, 0 cached", out1)
        self.assertIn("rocq check succeeded (axioms: <none>)", out1)
        self.assertIn("closed assumptions verified: 3 theorems (axioms: <none>)", out1)
        self.assertIn("verified 4 modules", out1)
        out2 = self.invoke("verify", "--root", ".", "-j", "2", *closed_flags)
        self.assertIn("0 built, 4 cached", out2)
        self.assertIn("rocq check succeeded (axioms: <none>)", out2)
        self.assertIn("closed assumptions verified: 3 theorems (axioms: <none>)", out2)
        # Rebuilding with an unclosed axiom must fail verify even after check cached .vo
        (self.root / "Bad.v").write_text(
            "Axiom ax : False. Theorem bad : False. exact ax. Qed.\n"
        )
        self.invoke("check", "Bad.v")
        out_bad = self.invoke("verify", "--root", ".", "-j", "2", ok=False)
        self.assertIn("POSTULATE Bad.v", out_bad)
        scoped_bad = self.invoke("verify", "Bad.v", "--closed", "Bad.v", ok=False)
        self.assertIn("Bad.ax", scoped_bad)

    def test_static_without_rocq_and_entry_discovery(self):
        sub = self.root / "nested"
        lib = sub / "theories"
        lib.mkdir(parents=True)
        (sub / "_CoqProject").write_text("-Q theories Demo\n")
        base = lib / "Base.v"
        main = lib / "Main.v"
        base.write_text('(* (* Axiom fake : False. *) *) Definition x := 1.\n')
        main.write_text("From Demo Require Export\n  Base.\nTheorem ok : x = 1. reflexivity. Qed.\n")
        self.invoke("verify", "nested", "--entry", "theories/Main.v", "--slow")
        self.invoke("verify", "--closed", str(main), "Demo.Main.ok")
        self.env["PATH"] = str(self.root)
        args = ("verify", "--entry", str(main), "--no-section-vars")
        report = json.loads(self.invoke(*args, "--static", "--json"))
        self.assertEqual(report["files"], 2)
        self.assertEqual(report["total_loc"], 4)
        self.assertEqual(report["critical_path_depth"], 2)
        self.assertEqual(report["largest_files"][0], {"file": "theories/Main.v", "loc": 3})
        (lib / "Orphan.v").write_text("Definition unused := 0.\n")
        base.write_text("Section S. Variable x : Type. End S.\nUnset Guard Checking.\n"
                        "Lemma foo : False. Admitted.\n")
        for options in ((), ("--static",)):
            out = self.invoke(*args, *options, ok=False)
            for part in ("unreachable", "FORBIDDEN SECTION VAR", "BYPASS", "POSTULATE"):
                self.assertIn(part, out)
            self.assertNotIn("rocq is not on PATH", out)
        out = self.invoke(*args, "--static", "--json", ok=False)
        self.assertEqual(len(json.JSONDecoder().raw_decode(out[out.index("{"):])[0]["violations"]), 4)

    def test_allowlist_matches_each_qualified_name_and_never_admitted(self):
        self.file.write_text("Module Inner. Axioms one two : True. End Inner.\n")
        args = ("verify", "--static", "--allow-axiom", "Example.Inner.one")
        self.invoke(*args, "Example.two", ok=False)
        self.invoke(*args, "Example.Inner.two")
        self.file.write_text("Axioms (one : True) (two three : True).\n")
        self.invoke(*args, "Example.one", "Example.two", ok=False)
        self.invoke(*args, "Example.one", "Example.two", "Example.three")
        self.file.write_text("Theorem one : True. Admitted.\n")
        self.invoke(*args, "Example.one", ok=False)

    def test_section_prefix_and_smells(self):
        self.file.write_text("Section S. Variable x : nat. End S.\n"
                             "Goal True. assert (H : forall a : nat, a=a) by reflexivity. exact I. Qed.\n")
        args = ("verify", "--static", "--no-section-vars")
        self.invoke(*args, "Example.v", ok=False)
        self.assertIn("forall-assert", self.invoke(*args, "Elsewhere"))

    def test_audit_fragmentation_warnings(self):
        # 10 chained files right at 105 LOC each trigger both near-floor clustering
        # and deep serial chain warnings without failing verification.
        for idx in range(10):
            header = "" if idx == 0 else f"Require Import M{idx - 1}.\n"
            body = "".join(f"Definition d{idx}_{k} := {k}.\n" for k in range(104))
            (self.root / f"M{idx}.v").write_text(header + body)
        out_json = self.invoke("verify", "--static", "--root", ".", "--entry", "M9.v", "--json")
        payload = json.loads(out_json)
        self.assertEqual(payload["critical_path_depth"], 10)
        self.assertEqual(len(payload["fragmentation_warnings"]), 2)
        out_text = self.invoke("verify", "--static", "--root", ".", "--entry", "M9.v")
        self.assertIn("10/10 files at 100-130 LOC", out_text)
        self.assertIn("FRAGMENTATION WARNING: near-floor clustering", out_text)
        self.assertIn("FRAGMENTATION WARNING: deep serial chain", out_text)

    def test_batch_unclosed_scope_check_slow_and_probe(self):
        self.file.write_text("Module Foo.\nDefinition x := 1.\n")
        check_out = self.invoke("check", "Example.v", "--slow", ok=False)
        self.assertIn("Error: The module Foo needs to be closed.", check_out)
        self.assertIn("Example.v:3:0: check failed", check_out)
        self.assertIn("profile:", check_out)
        self.assertNotIn("no source position in diagnostic", check_out)

        probe_out = self.invoke("probe", "Example.v", "-e", "Check x.")
        self.assertIn("Error: The module Foo needs to be closed.", probe_out)
        self.assertIn("Example.v:3:0", probe_out)
        self.assertIn("x\n     : nat", probe_out)
        self.assertNotIn("no source position in diagnostic", probe_out)

        self.file.write_text("Section S.\nDefinition x := 1.\n")
        sec_closed = self.invoke("check", "Example.v", "--closed", "x", ok=False)
        self.assertIn("Error: The section S needs to be closed.", sec_closed)
        self.assertIn("Example.v:3:0: check failed", sec_closed)
        self.assertNotIn("assumption query failed", sec_closed)

        self.file.write_text("Module M.\nSection S.\nDefinition z := 3.\n")
        nested_out = self.invoke("check", "Example.v", "--slow", ok=False)
        self.assertIn("Error: The section S and module M need to be closed.", nested_out)
        self.assertIn("Example.v:4:0: check failed", nested_out)
        self.assertNotIn("no source position in diagnostic", nested_out)

    def test_broken_pipe_exits_cleanly_and_cleans_workspace(self):
        # Large output (> 64KB pipe buffer) forces BrokenPipeError mid-stream inside main().
        big = self.root / "Big.v"
        big.write_text("".join(f"Definition d{i} : nat := {i}.\n" for i in range(2500)))
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            proc = subprocess.Popen(
                [sys.executable, TOOL, "outline", "Big.v"],
                cwd=self.root, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            assert proc.stdout is not None and proc.stderr is not None
            first_line = proc.stdout.readline().decode()
            proc.stdout.close()
            stderr = proc.stderr.read().decode()
            proc.stderr.close()
            rc = proc.wait()
            self.assertIn("Big.v:1", first_line)
            self.assertEqual(rc, 0, stderr)
            self.assertEqual(stderr, "")
            self.assertEqual(list(Path(scratch).iterdir()), [])

        # Workspace-creating command (search) with > 64KB output forces BrokenPipeError
        # inside TemporaryDirectory and must still clean SCRATCH_DIR with zero stderr.
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            proc = subprocess.Popen(
                [sys.executable, TOOL, "search", "d", "--in", "Big.v", "--limit", "5000"],
                cwd=self.root, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            assert proc.stdout is not None and proc.stderr is not None
            first_line = proc.stdout.readline().decode()
            proc.stdout.close()
            stderr = proc.stderr.read().decode()
            proc.stderr.close()
            rc = proc.wait()
            self.assertIn("Big.v:", first_line)
            self.assertEqual(rc, 0, stderr)
            self.assertEqual(stderr, "")
            self.assertEqual(list(Path(scratch).iterdir()), [])

        # Small buffered output from check also cleans SCRATCH_DIR without stderr noise.
        self.file.write_text("Lemma ok : True. exact I. Qed.\n")
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            proc = subprocess.Popen(
                [sys.executable, TOOL, "check", "Example.v"],
                cwd=self.root, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            assert proc.stdout is not None and proc.stderr is not None
            proc.stdout.close()
            stderr = proc.stderr.read().decode()
            proc.stderr.close()
            rc = proc.wait()
            self.assertEqual(rc, 0, stderr)
            self.assertEqual(stderr, "")
            self.assertEqual(list(Path(scratch).iterdir()), [])

        # run_file lets BrokenPipeError propagate rather than turning it into output.error.
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            (tree / "Example.v").write_text("Lemma ok : True. exact I. Qed.\n")
            args = types.SimpleNamespace(
                mode="check", root=tree, maps=[], file=Path("Example.v"),
                closed=[], closed_all=False, allow_axiom=[], allow_kernel_axiom=[],
                slow=None, rebuild=False, timeout=30.0, jobs=1,
            )
            job = proof.Project(tree, tree / "cache", args)
            job.prepare = lambda _target: None
            job.check = lambda *_a: (_ for _ in ()).throw(BrokenPipeError(32, "Broken pipe"))
            with self.assertRaises(BrokenPipeError):
                proof.run_file(job, [Path("Example.v")])

    def test_broken_pipe_preserves_failure_exit_code(self):
        def run_closed_pipe(cli_args: list[str]) -> int:
            with tempfile.TemporaryDirectory(dir=self.root) as scratch:
                env = dict(self.env, SCRATCH_DIR=scratch)
                r_fd, w_fd = os.pipe()
                os.close(r_fd)
                try:
                    proc = subprocess.run(
                        [sys.executable, TOOL, *cli_args],
                        cwd=self.root, env=env, stdout=w_fd, stderr=w_fd,
                    )
                finally:
                    os.close(w_fd)
                self.assertEqual(list(Path(scratch).iterdir()), [])
                return proc.returncode

        # Failing batch check with --slow and >4KB error/goal output truncated after 1 line
        # on merged stderr+stdout (2>&1 | head -1) must exit 1 (not 120, not 0).
        long_ty = " + ".join(str(k) for k in range(100))
        hyps = " ".join(f"(h{i} : {long_ty} = {long_ty})" for i in range(15))
        conj = " /\\ ".join([f"({long_ty} = {long_ty} + 1)"] * 10)
        self.file.write_text(
            f"Lemma bad : forall {hyps}, {conj}.\nProof.\n  intros. repeat split.\n  exact O.\nQed.\n"
        )
        with tempfile.TemporaryDirectory(dir=self.root) as scratch:
            env = dict(self.env, SCRATCH_DIR=scratch)
            proc = subprocess.Popen(
                [sys.executable, TOOL, "check", "--slow", "Example.v"],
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
            self.assertIn("Example.v", first_line)
            self.assertEqual(rc, 1)
            self.assertEqual(list(Path(scratch).iterdir()), [])

        # ProofError (missing file) with stderr already broken exits 1 (not 120).
        self.assertEqual(run_closed_pipe(["check", "Missing.v"]), 1)

        # verify hitting Project.build_graph() failure with broken stderr exits 1 (not 120).
        self.file.write_text("Lemma bad : False. exact O. Qed.\n")
        self.assertEqual(run_closed_pipe(["verify"]), 1)

        # Failing about (not found) and batched search (query error) with broken pipe exit 1.
        self.file.write_text("Lemma ok : True. exact I. Qed.\n")
        self.assertEqual(run_closed_pipe(["about", "DefinitelyMissingSymbol99999"]), 1)
        self.assertEqual(run_closed_pipe(["search", "-q", "True", "-q", "((("]), 1)

        # run_file converts BrokenPipeError during output.emit() to SystemExit(1) when output.error is set.
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            (tree / "Example.v").write_text("Lemma ok : True. exact I. Qed.\n")
            args = types.SimpleNamespace(
                mode="check", root=tree, maps=[], file=Path("Example.v"),
                closed=[], closed_all=False, allow_axiom=[], allow_kernel_axiom=[],
                slow=None, rebuild=False, timeout=30.0, jobs=1,
            )
            job = proof.Project(tree, tree / "cache", args)
            job.prepare = lambda _target: (_ for _ in ()).throw(proof.ProofError("boom"))
            with patch.object(proof.Report, "emit", side_effect=BrokenPipeError(32, "Broken pipe")):
                with self.assertRaises(SystemExit) as ctx:
                    proof.run_file(job, [Path("Example.v")])
            self.assertEqual(ctx.exception.code, 1)

    def test_probe_eof_compiled_fast_path_extra_requires_and_fallback(self):
        proj = self.root / "eof_probe"
        proj.mkdir()
        (proj / "_CoqProject").write_text("-Q . Demo\n")
        (proj / "Base.v").write_text("Definition base_val : nat := 10.\n")
        (proj / "Other.v").write_text("Definition x : nat := 77.\n")
        (proj / "Other2.v").write_text("Definition y : nat := 88.\n")
        heavy = proj / "Heavy.v"
        heavy.write_text(
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "From Demo Require Import Base.\n"
            "Local Open Scope nat_scope.\n"
            "Module Wrapped.\n"
            "  Local Definition priv : nat := 3.\n"
            "  Definition Name : nat := base_val + priv.\n"
            "End Wrapped.\n"
        )
        local_file = proj / "LocalTop.v"
        local_file.write_text(
            "Local Definition top_secret : nat := 9.\n"
            "Definition pub_val : nat := top_secret + 1.\n"
        )
        open_sec = proj / "OpenSec.v"
        open_sec.write_text("Section S.\nVariable v : nat.\n")

        # Compile Heavy.v and LocalTop.v into the per-test cache (leave Other.v and Other2.v uncompiled!).
        self.invoke("check", str(heavy))
        self.invoke("check", str(local_file))

        # Verify via run_file spy that Heavy.v hits the fast .vo context and still builds Other.v for -e Require.
        maps = [("-Q", ".", "Demo")]
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="probe", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("Heavy.v"), at="end",
                commands=["From Demo Require Import Other.", "Check (Wrapped.Name + Other.x).", "Check Nat.add_comm."],
                tactics=[], goals=[], timeout=30.0, jobs=1, rebuild=False, slow=None,
            )
            job = proof.Project(tree, cache, args)
            repl_targets: list[tuple[Path, str]] = []
            orig_repl = job._run_repl

            def spy_repl(target, script, marker, timeout=proof._UNSET):
                repl_targets.append((target, (tree / target).read_text()))
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_repl
            out_buf = io.StringIO()
            with contextlib.redirect_stdout(out_buf):
                proof.run_file(job, staged)
            self.assertEqual(len(repl_targets), 1)
            load_path, load_text = repl_targets[0]
            self.assertNotEqual(load_path, Path("Heavy.v"))
            self.assertIn("From Demo Require Import Heavy.", load_text)
            self.assertIn("Local Open Scope nat_scope.", load_text)
            out = out_buf.getvalue()
            self.assertIn("Heavy.v:8:0", out)
            self.assertRegex(out, r"Wrapped\.Name \+ (?:Other\.)?x\s*:\s*nat")
            self.assertIn("Nat.add_comm", out)

        # Verify prefix timeout error still names Heavy.v rather than the synthetic Inspect*.v context.
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="probe", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("Heavy.v"), at="end",
                commands=["Check Wrapped.Name."],
                tactics=[], goals=[], timeout=5.0, jobs=1, rebuild=False, slow=None,
            )
            job = proof.Project(tree, cache, args)

            def fail_timeout(_target, _script, _marker, timeout=proof._UNSET):
                raise diagnostics.RocqTimeout("timeout after 5.0s: prefix", b"")

            job._run_repl = fail_timeout
            out_buf = io.StringIO()
            err_buf = io.StringIO()
            with contextlib.redirect_stdout(out_buf), patch.object(sys, "stderr", err_buf):
                with self.assertRaises(SystemExit) as ctx:
                    proof.run_file(job, staged)
            self.assertEqual(ctx.exception.code, 1)
            self.assertIn("timeout after 5.0s while loading prefix Heavy.v", err_buf.getvalue())
            self.assertNotIn("Inspect", err_buf.getvalue())

        # Verify fallback on top-level Local Definition replays LocalTop.v directly and sees top_secret.
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="probe", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("LocalTop.v"), at="end",
                commands=["Check top_secret."],
                tactics=[], goals=[], timeout=30.0, jobs=1, rebuild=False, slow=None,
            )
            job = proof.Project(tree, cache, args)
            seen_targets: list[Path] = []
            orig_repl = job._run_repl

            def spy_local_repl(target, script, marker, timeout=proof._UNSET):
                seen_targets.append(target)
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_local_repl
            out_buf = io.StringIO()
            with contextlib.redirect_stdout(out_buf):
                proof.run_file(job, staged)
            self.assertEqual(seen_targets, [Path("LocalTop.v")])
            self.assertRegex(out_buf.getvalue(), r"top_secret\s*:\s*nat")

        # Real CLI end-to-end checks for fast path + uncompiled extra Require, top-level Local fallback, and open Section fallback.
        cli_fast = self.invoke(
            "probe", f"{heavy}:end",
            "-e", "From Demo Require Import Other2.",
            "-e", "Check (Wrapped.Name + Other2.y).",
        )
        self.assertRegex(cli_fast, r"Wrapped\.Name \+ (?:Other2\.)?y\s*:\s*nat")
        cli_local = self.invoke("probe", f"{local_file}:end", "-e", "Check top_secret.")
        self.assertRegex(cli_local, r"top_secret\s*:\s*nat")
        cli_sec = self.invoke("probe", f"{open_sec}:end", "-e", "Check v.")
        self.assertRegex(cli_sec, r"\bv\s*:\s*nat\b")


def _build_noinit_extlib(ext: Path, logical: str = "ExtLib",
                         extra_mod: str = "") -> None:
    ext.mkdir(parents=True, exist_ok=True)
    (ext / "ExtBase.v").write_text(
        'Declare ML Module "rocq-runtime.plugins.ltac".\n'
        'Global Set Default Proof Mode "Classic".\n'
        "Inductive Unit : Type := tt : Unit.\n"
        "Inductive paths {A : Type} (a : A) : forall _ : A, Type := idpath : paths a a.\n"
    )
    (ext / "ExtMod.v").write_text(
        f"From {logical} Require Export ExtBase.\n"
        "Definition id_unit (x : Unit) : Unit := x.\n"
        + extra_mod
    )
    for name in ("ExtBase.v", "ExtMod.v"):
        subprocess.run(
            ["rocq", "compile", "-q", "-Q", str(ext), logical,
             "-noinit", "-indices-matter", str(ext / name)],
            check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )


class CoqProjectConfigUnitTest(unittest.TestCase):
    def test_load_coqproject_parses_local_external_maps_and_coq_args(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            proj = base / "proj"
            src = proj / "src"
            ext1 = base / "ext1"
            ext2 = base / "ext2"
            for folder in (src, ext1, ext2):
                folder.mkdir(parents=True)
            (proj / "_CoqProject").write_text(
                "# comment with apostrophe: don't fail\n"
                "-Q src Demo\n"
                "-Q ../ext1 ExtOne\n"
                "-arg -noinit\n"
                '-arg "-indices-matter -w -notation-overridden"\n'
                "src/Main.v\n"
            )
            cfg = proof.load_coqproject(
                proj,
                cli_maps=[("-Q", "proj/src", "Demo"), ("-R", str(ext2), "ExtTwo"), ("-Q", str(ext1), "ExtOne")],
                cli_args=["-deprecated", "-w -all"],
                cli_base=base,
            )
            self.assertEqual(cfg.maps, [("-Q", "src", "Demo")])
            self.assertEqual(cfg.external_maps, [("-Q", str(ext1), "ExtOne"), ("-R", str(ext2), "ExtTwo")])
            self.assertEqual(
                cfg.coq_args,
                ["-noinit", "-indices-matter", "-w", "-notation-overridden", "-deprecated", "-w", "-all"],
            )
            # Iterating CoqProject yields local maps for callers like rocq_lsp.py.
            self.assertEqual(list(cfg), [("-Q", "src", "Demo")])

            with self.assertRaises(diagnostics.ProofError) as missing:
                proof.load_coqproject(proj, cli_maps=[("-Q", "does_not_exist", "Bad")], cli_base=base)
            self.assertIn("missing library directory: does_not_exist", str(missing.exception))

            (proj / "_CoqProject").write_text("-arg\n")
            with self.assertRaises(diagnostics.ProofError):
                proof.load_coqproject(proj)

    def test_arguments_accept_dash_prefixed_arg_and_loadpaths(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            proj = base / "proj"
            ext = base / "ext"
            proj.mkdir()
            ext.mkdir()
            target = proj / "Main.v"
            target.write_text("Inductive Unit : Type := tt : Unit.\n")
            old_cwd = Path.cwd()
            try:
                os.chdir(base)
                args = proof.arguments([
                    "check", str(target),
                    "-Q", str(ext), "ExtLib",
                    "--arg", "-noinit",
                    "--arg=-indices-matter",
                    "--arg", "-w",
                    "--arg", "-notation-overridden",
                ])
            finally:
                os.chdir(old_cwd)
            self.assertEqual(args.maps, [])
            self.assertEqual(args.external_maps, [("-Q", str(ext), "ExtLib")])
            self.assertEqual(args.coq_args, ["-noinit", "-indices-matter", "-w", "-notation-overridden"])

            # ROCQ_PROOF_FLAGS prepends before CLI -Q/-R/--arg across all 6 modes.
            ext2 = base / "ext2"
            ext2.mkdir()
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_FLAGS": f"-Q {ext} ExtEnv --arg -noinit"},
            ):
                old_cwd = Path.cwd()
                try:
                    os.chdir(base)
                    for argv in (
                        ["outline", str(target), "-R", str(ext2), "ExtCli", "--arg", "-indices-matter"],
                        ["about", "nat", "--root", str(proj), "-R", str(ext2), "ExtCli", "--arg", "-indices-matter"],
                        ["search", "nat", "--root", str(proj), "-R", str(ext2), "ExtCli", "--arg", "-indices-matter"],
                        ["check", str(target), "-R", str(ext2), "ExtCli", "--arg", "-indices-matter"],
                        ["probe", f"{target}:end", "-R", str(ext2), "ExtCli", "--arg", "-indices-matter"],
                        ["verify", str(target), "-R", str(ext2), "ExtCli", "--arg", "-indices-matter"],
                    ):
                        with self.subTest(mode=argv[0]):
                            parsed = proof.arguments(argv)
                            self.assertEqual(
                                parsed.cli_maps,
                                [("-Q", str(ext), "ExtEnv"), ("-R", str(ext2), "ExtCli")],
                            )
                            self.assertEqual(parsed.cli_args, ["-noinit", "-indices-matter"])
                finally:
                    os.chdir(old_cwd)

    def test_stop_arguments_accept_all_and_coq_options(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            proj = base / "proj"
            sub = proj / "sub"
            sub.mkdir(parents=True)

            # stop --all sets root=None without calling project_root (even with missing --root or -Q).
            with patch.object(proof, "project_root", side_effect=AssertionError("project_root must not run")):
                args_all = proof.arguments(["stop", "--all"])
                self.assertEqual(args_all.mode, "stop")
                self.assertTrue(args_all.all)
                self.assertIsNone(args_all.root)

                args_all_flags = proof.arguments([
                    "stop", "--all", "--root", str(base / "nonexistent"),
                    "-Q", "theories", "Demo", "--arg", "-noinit",
                ])
                self.assertTrue(args_all_flags.all)
                self.assertIsNone(args_all_flags.root)
                self.assertEqual(args_all_flags.cli_maps, [("-Q", "theories", "Demo")])
                self.assertEqual(args_all_flags.cli_args, ["-noinit"])

            # stop accepts -Q/-R/--arg harmlessly and uses cli_maps to discover root when _CoqProject is absent.
            old_cwd = Path.cwd()
            try:
                os.chdir(sub)
                args_q = proof.arguments([
                    "stop", "-Q", str(proj), "Demo", "-R", str(base / "ext"), "Ext", "--arg", "-impredicative-set",
                ])
            finally:
                os.chdir(old_cwd)
            self.assertEqual(args_q.mode, "stop")
            self.assertFalse(args_q.all)
            self.assertEqual(args_q.root, proj)
            self.assertEqual(args_q.cli_maps, [("-Q", str(proj), "Demo"), ("-R", str(base / "ext"), "Ext")])
            self.assertEqual(args_q.cli_args, ["-impredicative-set"])

    def test_main_lsp_fallback_and_stop_dispatch(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            (base / "Example.v").write_text("Theorem ok : True. exact I. Qed.\n")
            cache = base / "cache"
            fake_session = types.ModuleType("rocq_session")

            # When use_lsp(args) is True and rocq_session.run returns False, main() falls back to batch run_file().
            session_calls = []

            def fallback_run(args):
                session_calls.append(args.mode)
                return False

            setattr(fake_session, "run", fallback_run)
            out_buf = io.StringIO()
            with (
                patch.dict(sys.modules, {"rocq_session": fake_session}),
                patch.dict(
                    os.environ,
                    {"ROCQ_PROOF_CACHE_DIR": str(cache), "XDG_CACHE_HOME": str(base / "xdg_cache")},
                    clear=False,
                ),
                patch.object(proof, "use_lsp", return_value=True),
                patch.object(sys, "argv", ["rocq-proof", "check", "--root", str(base), "Example.v"]),
                patch.object(sys, "stdout", out_buf),
            ):
                proof.main()
            self.assertEqual(session_calls, ["check"])
            self.assertIn("checked Example.v", out_buf.getvalue())
            self.assertNotIn("(rocq-lsp)", out_buf.getvalue())

            # When rocq_session.run returns None, main() returns without invoking batch run_file().
            setattr(fake_session, "run", lambda args: session_calls.append(f"handled:{args.mode}") or None)
            with (
                patch.dict(sys.modules, {"rocq_session": fake_session}),
                patch.object(proof, "use_lsp", return_value=True),
                patch.object(proof, "run_file", side_effect=AssertionError("run_file must not run")),
                patch.object(sys, "argv", ["rocq-proof", "check", "--root", str(base), "Example.v"]),
            ):
                proof.main()
            self.assertEqual(session_calls[-1], "handled:check")

            # stop returns directly after rocq_session.run(args) even if it returns False.
            stop_seen = []

            def stop_run(args):
                stop_seen.append((args.mode, args.all, args.root))
                return False

            setattr(fake_session, "run", stop_run)
            with (
                patch.dict(sys.modules, {"rocq_session": fake_session}),
                patch.object(proof, "stage", side_effect=AssertionError("stage must not run for stop")),
                patch.object(sys, "argv", ["rocq-proof", "stop", "--all"]),
            ):
                proof.main()
            self.assertEqual(stop_seen, [("stop", True, None)])

    def test_kernel_flags_filter_unsafe_and_non_kernel_options(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            ext = base / "ext"
            ext.mkdir()
            args = types.SimpleNamespace(
                maps=[("-Q", "src", "Demo")],
                external_maps=[("-Q", str(ext), "ExtLib")],
                coq_args=[
                    "-noinit", "-indices-matter", "-w", "-notation-overridden",
                    "-admit", "BadMod", "-norec", "OtherMod", "-impredicative-set", "-boot",
                ],
                timeout=30.0, jobs=1, allow_axiom=[],
            )
            job = proof.Project(base, base / "cache", args)
            self.assertEqual(job.local_flags, ["-Q", "src", "Demo"])
            self.assertEqual(job.loadpath_flags, ["-Q", "src", "Demo", "-Q", str(ext), "ExtLib"])
            self.assertEqual(job.compile_flags, [*job.loadpath_flags, *args.coq_args])
            self.assertEqual(
                job.kernel_flags,
                ["-Q", "src", "Demo", "-Q", str(ext), "ExtLib", "-indices-matter", "-impredicative-set", "-boot"],
            )
            for forbidden in ("-noinit", "-w", "-admit", "-norec", "BadMod", "OtherMod"):
                self.assertNotIn(forbidden, job.kernel_flags)

            # dependencies() filters external .v paths even if dep -sort emits them.
            calls = []

            def fake_run(*cmd, allow_failure=False):
                calls.append(cmd)
                if cmd[:2] == ("dep", "-sort"):
                    return subprocess.CompletedProcess(["rocq"], 0, stdout=f"{ext}/ExtBase.v src/Main.v\n")
                return subprocess.CompletedProcess(
                    ["rocq"], 0,
                    stdout=f"src/Main.vo: src/Main.v {ext}/ExtBase.vo\n",
                )

            job.run = fake_run
            graph = job.dependencies([Path("src/Main.v")])
            self.assertEqual(graph, {Path("src/Main.v"): []})
            self.assertEqual(job.external_deps[Path("src/Main.v")], [(ext / "ExtBase.vo").resolve()])
            # rocq dep never receives coq_args like -indices-matter.
            for cmd in calls:
                self.assertNotIn("-indices-matter", cmd)
                self.assertNotIn("-noinit", cmd)

    def test_parse_env_flags_valid_and_rejected_cases(self):
        self.assertEqual(proof.parse_env_flags(""), ([], []))
        self.assertEqual(proof.parse_env_flags("   "), ([], []))
        maps, args = proof.parse_env_flags(
            '-Q "my dir" Demo -R ../ext ExtLib --arg -noinit --arg=-indices-matter --arg "-w -all"'
        )
        self.assertEqual(maps, [("-Q", "my dir", "Demo"), ("-R", "../ext", "ExtLib")])
        self.assertEqual(args, ["-noinit", "-indices-matter", "-w -all"])

        for bad in (
            "--allow-axiom Foo.ax",
            "--timeout 5",
            "--rebuild",
            "-j 2",
            "-h",
            "--help",
            "--",
            "-- --arg -noinit",
            "Example.v",
            "-Q src Demo extra.v",
            "-Q only_dir",
            "--arg",
            "--unknown-flag",
            '-Q "unclosed Demo',
        ):
            with self.subTest(bad=bad), self.assertRaises(diagnostics.ProofError) as ctx:
                proof.parse_env_flags(bad)
            self.assertTrue(str(ctx.exception).startswith("invalid ROCQ_PROOF_FLAGS:"), str(ctx.exception))

    def test_rocq_lsp_forwards_external_maps_and_env_flags(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            proj = base / "proj"
            src = proj / "src"
            ext1 = base / "ext1"
            ext2 = base / "ext2"
            for folder in (src, ext1, ext2):
                folder.mkdir(parents=True)
            (proj / "_CoqProject").write_text("-Q src Demo\n-Q ../ext1 ExtOne\n-arg -noinit\n")
            cache = base / "cache"

            with patch.dict(os.environ, {"ROCQ_PROOF_FLAGS": f"-R {ext2} ExtTwo --arg -indices-matter"}):
                # Even before cache/vo exists, external maps from _CoqProject and ROCQ_PROOF_FLAGS are forwarded.
                cmd_no_vo = lsp.lsp_command(proj, cache, "/coqlib")
                self.assertEqual(
                    cmd_no_vo,
                    [
                        "rocq-lsp", "--coqlib", "/coqlib",
                        "-Q", f"{ext1},ExtOne",
                        "-R", f"{ext2},ExtTwo",
                    ],
                )

                # Once cache/vo/src exists, exported local vo mappings are forwarded alongside external maps.
                vo_src = cache / "vo" / "src"
                vo_src.mkdir(parents=True)
                cmd_with_vo = lsp.lsp_command(proj, cache, "/coqlib")
                self.assertEqual(
                    cmd_with_vo,
                    [
                        "rocq-lsp", "--coqlib", "/coqlib",
                        "-Q", f"{vo_src},Demo",
                        "-Q", f"{ext1},ExtOne",
                        "-R", f"{ext2},ExtTwo",
                    ],
                )

                # _RocqProject defers entirely to rocq-lsp.
                (proj / "_RocqProject").write_text("-Q src Demo\n")
                self.assertEqual(lsp.lsp_command(proj, cache, "/coqlib"), ["rocq-lsp", "--coqlib", "/coqlib"])
                (proj / "_RocqProject").unlink()

            with patch.dict(os.environ, {"ROCQ_PROOF_FLAGS": "--allow-axiom Demo.ax"}):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    lsp.lsp_command(proj, cache, "/coqlib")
                self.assertIn("invalid ROCQ_PROOF_FLAGS", str(ctx.exception))

            # main() invokes execvp with forwarded external maps even when vo/ does not exist.
            xdg_cache = base / "xdg_cache"
            exec_calls = []
            chdir_calls = []
            with (
                patch.dict(os.environ, {"XDG_CACHE_HOME": str(xdg_cache), "ROCQ_PROOF_FLAGS": f"-R {ext2} ExtTwo"}),
                patch.object(Path, "cwd", return_value=proj),
                patch.object(subprocess, "check_output", return_value="/coqlib\n"),
                patch.object(os, "chdir", side_effect=chdir_calls.append),
                patch.object(os, "execvp", side_effect=lambda exe, argv: exec_calls.append((exe, argv))),
            ):
                lsp.main()
            self.assertEqual(len(exec_calls), 1)
            self.assertEqual(
                exec_calls[0],
                (
                    "rocq-lsp",
                    ["rocq-lsp", "--coqlib", "/coqlib", "-Q", f"{ext1},ExtOne", "-R", f"{ext2},ExtTwo"],
                ),
            )
            self.assertEqual(len(chdir_calls), 1)

    def test_rocq_lsp_resolves_shared_cache_and_cross_worktree_objects(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            ext = base / "ext"
            _build_noinit_extlib(ext)
            shared_cache = base / "shared_cache"

            checkout_a = base / "checkout_a"
            (checkout_a / "src").mkdir(parents=True)
            (checkout_a / "_CoqProject").write_text("-arg -noinit -arg -indices-matter\n-Q src Demo\n")
            (checkout_a / "src" / "Base.v").write_text(
                "From ExtLib Require Export ExtMod.\n"
                "Definition base_val : Unit := id_unit tt.\n"
            )
            (checkout_a / "src" / "Main.v").write_text(
                "From Demo Require Import Base.\n"
                "Definition main_val : Unit := base_val.\n"
            )

            # Warm shared cache via rocq_proof check with CLI -Q (no --export-vo, no ROCQ_PROOF_FLAGS).
            xdg_cache = base / "xdg_cache"
            env = dict(
                os.environ,
                ROCQ_PROOF_CACHE_DIR=str(shared_cache),
                XDG_CACHE_HOME=str(xdg_cache),
                ROCQ_PROOF_NO_LSP="1",
            )
            env.pop("ROCQ_PROOF_FLAGS", None)
            env.pop("ROCQ_PROOF_WORK_DIR", None)
            res = subprocess.run(
                [sys.executable, str(TOOL), "check", "src/Main.v", "-Q", str(ext), "ExtLib"],
                cwd=checkout_a, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            self.assertEqual(res.returncode, 0, res.stdout)

            coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
            lsp_cache_a = base / "lsp_cache_a"
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(shared_cache), "ROCQ_PROOF_FLAGS": ""}):
                cmd_a = lsp.lsp_command(checkout_a, lsp_cache_a, coqlib)
            shared_vo_a = (lsp_cache_a / "shared-vo" / "src").resolve()
            self.assertEqual(
                cmd_a,
                [
                    "rocq-lsp", "--coqlib", coqlib,
                    "-Q", f"{shared_vo_a},Demo",
                    "-Q", f"{ext},ExtLib",
                ],
            )
            self.assertTrue((shared_vo_a / "Base.vo").is_symlink())
            self.assertTrue((shared_vo_a / "Main.vo").is_symlink())

            # Fresh second worktree (never ran rocq-proof) resolves both .vo and external -Q automatically.
            checkout_b = base / "checkout_b"
            shutil.copytree(checkout_a, checkout_b)
            lsp_cache_b = base / "lsp_cache_b"
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(shared_cache), "ROCQ_PROOF_FLAGS": ""}):
                cmd_b = lsp.lsp_command(checkout_b, lsp_cache_b, coqlib)
            shared_vo_b = (lsp_cache_b / "shared-vo" / "src").resolve()
            self.assertEqual(
                cmd_b,
                [
                    "rocq-lsp", "--coqlib", coqlib,
                    "-Q", f"{shared_vo_b},Demo",
                    "-Q", f"{ext},ExtLib",
                ],
            )
            self.assertTrue((shared_vo_b / "Base.vo").is_symlink())
            self.assertTrue((shared_vo_b / "Main.vo").is_symlink())

            # Unrelated project with the same logical name (-Q src Demo) but different sources gets zero false match.
            unrelated = base / "unrelated"
            (unrelated / "src").mkdir(parents=True)
            (unrelated / "_CoqProject").write_text("-arg -noinit -arg -indices-matter\n-Q src Demo\n")
            (unrelated / "src" / "Other.v").write_text("Inductive Other := mk.\n")
            lsp_cache_u = base / "lsp_cache_u"
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(shared_cache), "ROCQ_PROOF_FLAGS": ""}):
                cmd_u = lsp.lsp_command(unrelated, lsp_cache_u, coqlib)
            self.assertEqual(cmd_u, ["rocq-lsp", "--coqlib", coqlib])
            self.assertFalse((lsp_cache_u / "shared-vo").exists())

            # Explicit --export-vo dir (cache/vo) takes precedence over shared-vo while still forwarding external maps.
            exported_src = (lsp_cache_a / "vo" / "src").resolve()
            exported_src.mkdir(parents=True)
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(shared_cache), "ROCQ_PROOF_FLAGS": ""}):
                cmd_exported = lsp.lsp_command(checkout_a, lsp_cache_a, coqlib)
            self.assertEqual(
                cmd_exported,
                [
                    "rocq-lsp", "--coqlib", coqlib,
                    "-Q", f"{exported_src},Demo",
                    "-Q", f"{ext},ExtLib",
                ],
            )
            shutil.rmtree(lsp_cache_a / "vo")

            # Missing dependency .vo in shared cache causes dependent Main.vo to be excluded (consistency).
            base_vo_target = Path(os.readlink(shared_vo_a / "Base.vo"))
            base_vo_target.unlink()
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(shared_cache), "ROCQ_PROOF_FLAGS": ""}):
                cmd_missing_dep = lsp.lsp_command(checkout_a, lsp_cache_a, coqlib)
            self.assertEqual(
                cmd_missing_dep,
                ["rocq-lsp", "--coqlib", coqlib, "-Q", f"{ext},ExtLib"],
            )
            self.assertFalse((lsp_cache_a / "shared-vo").exists())

            # Full cache clean clears .lsp-index so subsequent lsp_command returns no stale external maps.
            proof.prune_cache(shared_cache, max_age_seconds=0, force=True)
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(shared_cache), "ROCQ_PROOF_FLAGS": ""}):
                self.assertEqual(
                    lsp.lsp_command(checkout_a, lsp_cache_a, coqlib),
                    ["rocq-lsp", "--coqlib", coqlib],
                )

    def test_cache_dir_env_override_and_scratch_tmpdir_protection(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()

            # Explicit ROCQ_PROOF_CACHE_DIR wins even when TMPDIR == SCRATCH_DIR.
            explicit = base / "explicit_cache"
            scratch = base / "tmp" / ".scratch" / "tmpfs" / "lease-1"
            volatile = base / "tmp" / "volatile"
            scratch.mkdir(parents=True)
            volatile.mkdir(parents=True)
            with patch.dict(
                os.environ,
                {
                    "ROCQ_PROOF_CACHE_DIR": str(explicit),
                    "SCRATCH_DIR": str(scratch),
                    "TMPDIR": str(scratch),
                },
                clear=False,
            ):
                self.assertEqual(proof.cache_path(), explicit)
                resolved = proof.cache_dir()
                self.assertEqual(resolved, explicit)
                self.assertEqual(resolved.lstat().st_mode & 0o777, 0o700)

            # Reject symlink, non-directory, owner mismatch, and group/other-accessible cache dirs with clear diagnostics.
            sym_cache = base / "sym_cache"
            sym_cache.symlink_to(explicit)
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(sym_cache)}, clear=False):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.cache_dir()
                self.assertIn("is a symlink", str(ctx.exception))

            file_cache = base / "file_cache"
            file_cache.write_text("not a dir")
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(file_cache)}, clear=False):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.cache_dir()
                self.assertIn("is not a directory", str(ctx.exception))

            with (
                patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(explicit)}, clear=False),
                patch.object(os, "getuid", return_value=os.getuid() + 1),
            ):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.cache_dir()
                self.assertIn("owned by uid", str(ctx.exception))
                self.assertIn("expected uid", str(ctx.exception))

            open_cache = base / "open_cache"
            open_cache.mkdir(mode=0o755)
            os.chmod(open_cache, 0o755)
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(open_cache)}, clear=False):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.cache_dir()
                msg = str(ctx.exception)
                self.assertIn("mode 0755", msg)
                self.assertIn("chmod 700", msg)
            os.chmod(open_cache, 0o750)
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(open_cache)}, clear=False):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.cache_dir()
                self.assertIn("mode 0750", str(ctx.exception))
                self.assertIn("chmod 700", str(ctx.exception))
            os.chmod(open_cache, 0o700)
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(open_cache)}, clear=False):
                self.assertEqual(proof.cache_dir(), open_cache)

            # Unset ROCQ_PROOF_CACHE_DIR: TMPDIR inside SCRATCH_DIR redirects to sibling volatile dir.
            uid_dir = f"rocq-proof-{os.getuid()}"
            sub_scratch = scratch / "sub"
            sub_scratch.mkdir()
            for tmp_val in (str(scratch), str(sub_scratch)):
                with patch.dict(
                    os.environ,
                    {"ROCQ_PROOF_CACHE_DIR": "", "SCRATCH_DIR": str(scratch), "TMPDIR": tmp_val},
                    clear=False,
                ):
                    self.assertEqual(proof.cache_path(), volatile / uid_dir)

            # Unset SCRATCH_DIR with TMPDIR inside .scratch also redirects to sibling volatile dir.
            env_no_scratch = {k: v for k, v in os.environ.items() if k not in ("SCRATCH_DIR", "ROCQ_PROOF_CACHE_DIR")}
            env_no_scratch["TMPDIR"] = str(scratch)
            with patch.dict(os.environ, env_no_scratch, clear=True):
                self.assertEqual(proof.cache_path(), volatile / uid_dir)

            # Disjoint TMPDIR and SCRATCH_DIR (ProofCLI test isolation pattern, even under .scratch) keeps TMPDIR.
            nested_volatile = scratch / "run" / "volatile"
            nested_scratch = scratch / "run" / "job"
            nested_volatile.mkdir(parents=True)
            nested_scratch.mkdir(parents=True)
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_CACHE_DIR": "", "SCRATCH_DIR": str(nested_scratch), "TMPDIR": str(nested_volatile)},
                clear=False,
            ):
                self.assertEqual(proof.cache_path(), nested_volatile / uid_dir)

            # Generic SCRATCH_DIR without .scratch/../volatile falls back outside SCRATCH_DIR.
            plain_scratch = base / "plain_scratch"
            plain_scratch.mkdir()
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_CACHE_DIR": "", "SCRATCH_DIR": str(plain_scratch), "TMPDIR": str(plain_scratch)},
                clear=False,
            ):
                fallback = proof.cache_path()
                self.assertFalse(fallback.resolve().is_relative_to(plain_scratch))
                self.assertEqual(fallback.name, uid_dir)

    def test_work_dir_resolution_priority_validation_and_cli_staging(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            cli_dir = base / "cli_work"
            env_dir = base / "env_work"
            scratch_dir = base / "scratch_work"
            for folder in (cli_dir, env_dir, scratch_dir):
                folder.mkdir()

            # Priority: --work-dir > ROCQ_PROOF_WORK_DIR > SCRATCH_DIR > default temp (None).
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_WORK_DIR": str(env_dir), "SCRATCH_DIR": str(scratch_dir)},
                clear=False,
            ):
                self.assertEqual(proof.work_dir(cli_dir), cli_dir)
                self.assertEqual(proof.work_dir(None), env_dir)
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_WORK_DIR": "", "SCRATCH_DIR": str(scratch_dir)},
                clear=False,
            ):
                self.assertEqual(proof.work_dir(None), scratch_dir)
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_WORK_DIR": "", "SCRATCH_DIR": ""},
                clear=False,
            ):
                self.assertIsNone(proof.work_dir(None))

            # Missing path or non-directory fails clearly without silently falling back.
            missing = base / "missing_dir"
            not_a_dir = base / "plain_file"
            not_a_dir.write_text("x")
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_WORK_DIR": str(env_dir), "SCRATCH_DIR": str(scratch_dir)},
                clear=False,
            ):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.work_dir(missing)
                self.assertIn("--work-dir", str(ctx.exception))
                self.assertIn("does not exist", str(ctx.exception))
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.work_dir(not_a_dir)
                self.assertIn("--work-dir", str(ctx.exception))
                self.assertIn("not a directory", str(ctx.exception))
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_WORK_DIR": str(missing), "SCRATCH_DIR": str(scratch_dir)},
                clear=False,
            ):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.work_dir(None)
                self.assertIn("ROCQ_PROOF_WORK_DIR", str(ctx.exception))
                self.assertIn("does not exist", str(ctx.exception))
            with patch.dict(
                os.environ,
                {"ROCQ_PROOF_WORK_DIR": "", "SCRATCH_DIR": str(not_a_dir)},
                clear=False,
            ):
                with self.assertRaises(diagnostics.ProofError) as ctx:
                    proof.work_dir(None)
                self.assertIn("SCRATCH_DIR", str(ctx.exception))
                self.assertIn("not a directory", str(ctx.exception))

            # CLI staging actually places TemporaryDirectory under --work-dir / ROCQ_PROOF_WORK_DIR.
            proj = base / "proj"
            proj.mkdir()
            (proj / "Example.v").write_text("Theorem ok : True. exact I. Qed.\n")
            cache = base / "cache"
            xdg = base / "xdg"
            observed_parents: list[Path | None] = []
            real_td = tempfile.TemporaryDirectory

            def recording_td(*args, dir=None, **kwargs):
                if dir != cache:
                    observed_parents.append(None if dir is None else Path(dir))
                return real_td(*args, dir=dir, **kwargs)

            for label, argv, env_override, expected_parent in (
                (
                    "cli-flag",
                    ["rocq-proof", "verify", "--root", str(proj), "--work-dir", str(cli_dir), "Example.v"],
                    {"ROCQ_PROOF_WORK_DIR": str(env_dir), "SCRATCH_DIR": str(scratch_dir)},
                    cli_dir,
                ),
                (
                    "env-var",
                    ["rocq-proof", "verify", "--root", str(proj), "Example.v"],
                    {"ROCQ_PROOF_WORK_DIR": str(env_dir), "SCRATCH_DIR": str(scratch_dir)},
                    env_dir,
                ),
                (
                    "scratch-fallback",
                    ["rocq-proof", "check", "--root", str(proj), "Example.v"],
                    {"ROCQ_PROOF_WORK_DIR": "", "SCRATCH_DIR": str(scratch_dir)},
                    scratch_dir,
                ),
            ):
                with self.subTest(case=label):
                    observed_parents.clear()
                    env_map = {
                        "ROCQ_PROOF_CACHE_DIR": str(cache),
                        "XDG_CACHE_HOME": str(xdg),
                        "ROCQ_PROOF_NO_LSP": "1",
                        **env_override,
                    }
                    with (
                        patch.dict(os.environ, env_map, clear=False),
                        patch.object(sys, "path", [str(TOOL.parent), *sys.path]),
                        patch.object(sys, "argv", argv),
                        patch.object(proof.tempfile, "TemporaryDirectory", side_effect=recording_td),
                        patch.object(sys, "stdout", io.StringIO()),
                    ):
                        proof.main()
                    self.assertEqual(observed_parents, [expected_parent])
                    self.assertEqual(list(expected_parent.iterdir()), [])

            # Also verify CLI subprocess error on missing --work-dir (never silently falls back).
            bad_res = subprocess.run(
                [sys.executable, str(TOOL), "verify", "--root", str(proj), "--work-dir", str(missing), "Example.v"],
                env=dict(
                    os.environ,
                    ROCQ_PROOF_CACHE_DIR=str(cache),
                    ROCQ_PROOF_WORK_DIR=str(env_dir),
                    SCRATCH_DIR=str(scratch_dir),
                    XDG_CACHE_HOME=str(xdg),
                    ROCQ_PROOF_NO_LSP="1",
                ),
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            self.assertNotEqual(bad_res.returncode, 0)
            self.assertIn("invalid --work-dir: directory does not exist", bad_res.stdout)

    def test_rocq_lsp_resolves_custom_cache_dir_via_pointer_and_safe_fallbacks(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            ext = base / "ext"
            _build_noinit_extlib(ext)
            xdg = base / "xdg"
            default_tmp = base / "default_tmp"
            default_tmp.mkdir()
            custom_cache_1 = base / "custom_cache_1"
            custom_cache_2 = base / "custom_cache_2"

            proj = base / "proj"
            (proj / "src").mkdir(parents=True)
            (proj / "_CoqProject").write_text("-arg -noinit -arg -indices-matter\n-Q src Demo\n")
            (proj / "src" / "Base.v").write_text(
                "From ExtLib Require Export ExtMod.\n"
                "Definition base_val : Unit := id_unit tt.\n"
            )
            (proj / "src" / "Main.v").write_text(
                "From Demo Require Import Base.\n"
                "Definition main_val : Unit := base_val.\n"
            )

            def run_check(cache_override: Path | None, *, extra_flags: list[str] | None = None) -> None:
                env = dict(
                    os.environ,
                    TMPDIR=str(default_tmp),
                    XDG_CACHE_HOME=str(xdg),
                    ROCQ_PROOF_NO_LSP="1",
                )
                env.pop("ROCQ_PROOF_FLAGS", None)
                env.pop("ROCQ_PROOF_WORK_DIR", None)
                if cache_override is not None:
                    env["ROCQ_PROOF_CACHE_DIR"] = str(cache_override)
                else:
                    env.pop("ROCQ_PROOF_CACHE_DIR", None)
                cmd = [sys.executable, str(TOOL), "check", "src/Main.v", *(extra_flags or [])]
                res = subprocess.run(cmd, cwd=proj, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertEqual(res.returncode, 0, res.stdout)

            # 1. Warm default cache first (without ROCQ_PROOF_CACHE_DIR).
            run_check(None, extra_flags=["-Q", str(ext), "ExtLib"])
            default_cache = default_tmp / f"rocq-proof-{os.getuid()}"
            self.assertTrue(default_cache.is_dir())

            coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
            # 2. Warm isolated custom_cache_1 -> writes owner-only pointer under XDG_CACHE_HOME/rocq-lsp/.cache-pointers.
            run_check(custom_cache_1, extra_flags=["-Q", str(ext), "ExtLib"])
            lsp_cache = base / "lsp_cache"
            env_no_cache_dir = {
                "TMPDIR": str(default_tmp),
                "XDG_CACHE_HOME": str(xdg),
                "ROCQ_PROOF_CACHE_DIR": "",
                "ROCQ_PROOF_FLAGS": "",
            }
            with patch.dict(os.environ, env_no_cache_dir, clear=False):
                ptr_dir = proof.lsp_pointer_dir()
                self.assertEqual(ptr_dir.lstat().st_mode & 0o777, 0o700)
                self.assertEqual(proof.resolve_lsp_pointer(proj), custom_cache_1)
                cmd_1 = lsp.lsp_command(proj, lsp_cache, coqlib)
            shared_vo = (lsp_cache / "shared-vo" / "src").resolve()
            self.assertEqual(
                cmd_1,
                ["rocq-lsp", "--coqlib", coqlib, "-Q", f"{shared_vo},Demo", "-Q", f"{ext},ExtLib"],
            )
            self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, custom_cache_1)
            self.assertEqual(Path(os.readlink(shared_vo / "Main.vo")).parent, custom_cache_1)

            # 3. Building into custom_cache_2 updates the pointer to the latest cache.
            run_check(custom_cache_2, extra_flags=["-Q", str(ext), "ExtLib"])
            with patch.dict(os.environ, env_no_cache_dir, clear=False):
                self.assertEqual(proof.resolve_lsp_pointer(proj), custom_cache_2)
                cmd_2 = lsp.lsp_command(proj, lsp_cache, coqlib)
            self.assertEqual(cmd_2, cmd_1)
            self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, custom_cache_2)

            # 4. Explicit ROCQ_PROOF_CACHE_DIR overrides the pointer.
            with patch.dict(
                os.environ,
                {**env_no_cache_dir, "ROCQ_PROOF_CACHE_DIR": str(custom_cache_1)},
                clear=False,
            ):
                lsp.lsp_command(proj, lsp_cache, coqlib)
            self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, custom_cache_1)

            # 5. Corrupted .vo in pointed cache fails object_digest check and falls back to default_cache.
            base_vo_c2 = Path(os.readlink(shared_vo / "Base.vo")).name
            corrupt_target = custom_cache_2 / base_vo_c2
            saved_bytes = corrupt_target.read_bytes()
            corrupt_target.write_bytes(b"tampered-vo")
            try:
                with patch.dict(os.environ, env_no_cache_dir, clear=False):
                    lsp.lsp_command(proj, lsp_cache, coqlib)
                self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, default_cache)
            finally:
                corrupt_target.write_bytes(saved_bytes)

            # 6. Unsafe permissions (0755) on pointed cache -> rejected, falls back to default_cache.
            os.chmod(custom_cache_2, 0o755)
            try:
                with patch.dict(os.environ, env_no_cache_dir, clear=False):
                    self.assertIsNone(proof.resolve_lsp_pointer(proj))
                    lsp.lsp_command(proj, lsp_cache, coqlib)
                self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, default_cache)
            finally:
                os.chmod(custom_cache_2, 0o700)

            # 7. Unsafe pointer directory (0755) -> rejected, falls back to default_cache.
            os.chmod(ptr_dir, 0o755)
            try:
                with patch.dict(os.environ, env_no_cache_dir, clear=False):
                    self.assertIsNone(proof.resolve_lsp_pointer(proj))
                    lsp.lsp_command(proj, lsp_cache, coqlib)
                self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, default_cache)
            finally:
                os.chmod(ptr_dir, 0o700)

            # 8. Symlink replacing pointed cache -> rejected, falls back to default_cache.
            shutil.rmtree(custom_cache_2)
            custom_cache_2.symlink_to(custom_cache_1)
            with patch.dict(os.environ, env_no_cache_dir, clear=False):
                self.assertIsNone(proof.resolve_lsp_pointer(proj))
                lsp.lsp_command(proj, lsp_cache, coqlib)
            self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, default_cache)

            # 9. Deleted pointed cache -> safely falls back to default_cache.
            custom_cache_2.unlink()
            with patch.dict(os.environ, env_no_cache_dir, clear=False):
                self.assertIsNone(proof.resolve_lsp_pointer(proj))
                lsp.lsp_command(proj, lsp_cache, coqlib)
            self.assertEqual(Path(os.readlink(shared_vo / "Base.vo")).parent, default_cache)

    def test_rocq_lsp_peer_worktree_custom_cache_nonsemantic_args_and_slow_check(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")
            lsp = importlib.import_module("rocq_lsp")

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            ext = base / "hott"
            _build_noinit_extlib(ext, logical="HoTT")
            xdg = base / "xdg_cache"
            empty_tmp = base / "empty_tmp"
            empty_tmp.mkdir()
            custom_cache = base / "custom_cache"
            custom_cache.mkdir(mode=0o700)
            empty_cache = base / "empty_cache"
            empty_cache.mkdir(mode=0o700)

            wt_build = base / "wt_build"
            (wt_build / "src").mkdir(parents=True)
            (wt_build / "_CoqProject").write_text("-arg -noinit -arg -indices-matter\n-Q src Presheaf\n")
            (wt_build / "src" / "ClosedCat.v").write_text(
                "From HoTT Require Import ExtBase.\n"
                "Theorem u_eq : paths tt tt.\nProof. exact (idpath tt). Qed.\n"
            )
            (wt_build / "src" / "Main.v").write_text(
                "From HoTT Require Import ExtBase.\n"
                "From Presheaf Require Import ClosedCat.\n"
                "Definition main_eq : paths tt tt := u_eq.\n"
            )
            wt_inspect = base / "wt_inspect"
            shutil.copytree(wt_build, wt_inspect)

            def run_tool(cache_dir: Path, *cli_args: str) -> str:
                env = {
                    **os.environ,
                    "XDG_CACHE_HOME": str(xdg),
                    "ROCQ_PROOF_CACHE_DIR": str(cache_dir),
                    "ROCQ_PROOF_FLAGS": "",
                    "ROCQ_PROOF_NO_LSP": "1",
                }
                proc = subprocess.run(
                    [sys.executable, str(TOOL), *cli_args],
                    env=env,
                    text=True,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout)
                return proc.stdout

            # 1. check --slow publishes and indexes the freshly compiled target .vo without reusing.
            slow_out = run_tool(
                custom_cache, "check", str(wt_build / "src" / "ClosedCat.v"), "--slow", "-Q", str(ext), "HoTT"
            )
            self.assertNotIn("reused target", slow_out)

            # 2. Full verify indexes both ClosedCat.vo and Main.vo into custom_cache.
            run_tool(custom_cache, "verify", "--root", str(wt_build), "-Q", str(ext), "HoTT")

            # 3. Non-semantic --arg on probe does NOT wipe existing objects from .lsp-index,
            #    and an empty-cache leaf probe does NOT clobber the existing pointer.
            run_tool(
                custom_cache, "probe", f"{wt_build / 'src' / 'ClosedCat.v'}:end",
                "-e", "Check u_eq.", "-Q", str(ext), "HoTT", "--arg", "-w", "--arg", "-all",
            )
            run_tool(
                empty_cache, "probe", f"{wt_build / 'src' / 'ClosedCat.v'}:end",
                "-e", "Check u_eq.", "-Q", str(ext), "HoTT",
            )

            # Simulate symbols.service: no ROCQ_PROOF_CACHE_DIR, no ROCQ_PROOF_FLAGS, empty default TMPDIR.
            sym_env = {
                **{k: v for k, v in os.environ.items() if k not in ("ROCQ_PROOF_CACHE_DIR", "ROCQ_PROOF_FLAGS")},
                "XDG_CACHE_HOME": str(xdg),
                "TMPDIR": str(empty_tmp),
            }
            with patch.dict(os.environ, sym_env, clear=True):
                self.assertEqual(proof.resolve_lsp_pointer(wt_build), custom_cache)
                # Peer worktree (never ran rocq-proof itself) discovers custom_cache via peer pointers.
                self.assertEqual(lsp.discover_lsp_root(wt_inspect / "src"), wt_inspect)
                lsp_cache = xdg / "rocq-lsp" / wt_inspect.relative_to(wt_inspect.anchor)
                lsp_cache.mkdir(parents=True, exist_ok=True)
                coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
                rocq_version = subprocess.check_output(["rocq", "--print-version"], text=True).strip()
                cmd = lsp.lsp_command(wt_inspect, lsp_cache, coqlib, rocq_version=rocq_version)

            shared_vo_src = (lsp_cache / "shared-vo" / "src").resolve()
            self.assertEqual(
                cmd,
                [
                    "rocq-lsp", "--coqlib", coqlib,
                    "-Q", f"{shared_vo_src},Presheaf",
                    "-Q", f"{ext},HoTT",
                ],
            )
            self.assertEqual(Path(os.readlink(shared_vo_src / "ClosedCat.vo")).parent, custom_cache)
            self.assertEqual(Path(os.readlink(shared_vo_src / "Main.vo")).parent, custom_cache)

            # 4. Real rocq-lsp end-to-end check on wt_inspect/src/Main.v without ROCQ_PROOF_CACHE_DIR/HoTT env.
            if shutil.which("rocq-lsp") is not None:
                with subprocess.Popen(
                    cmd, cwd=lsp_cache, env=sym_env,
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                ) as proc:
                    try:
                        def send(msg: dict) -> None:
                            raw = json.dumps(msg).encode()
                            assert proc.stdin is not None
                            proc.stdin.write(f"Content-Length: {len(raw)}\r\n\r\n".encode() + raw)
                            proc.stdin.flush()

                        def recv() -> dict:
                            assert proc.stdout is not None
                            headers: dict[str, str] = {}
                            while True:
                                line = proc.stdout.readline()
                                if not line or line in (b"\r\n", b"\n"):
                                    break
                                k, v = line.decode().split(":", 1)
                                headers[k.lower()] = v.strip()
                            return json.loads(proc.stdout.read(int(headers["content-length"])).decode())

                        send({
                            "jsonrpc": "2.0", "id": 1, "method": "initialize",
                            "params": {"processId": os.getpid(), "rootUri": wt_inspect.as_uri(), "capabilities": {}},
                        })
                        while recv().get("id") != 1:
                            pass
                        send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
                        main_v = wt_inspect / "src" / "Main.v"
                        send({
                            "jsonrpc": "2.0", "method": "textDocument/didOpen",
                            "params": {
                                "textDocument": {
                                    "uri": main_v.as_uri(), "languageId": "coq",
                                    "version": 1, "text": main_v.read_text(),
                                }
                            },
                        })
                        send({
                            "jsonrpc": "2.0", "id": 2, "method": "proof/goals",
                            "params": {
                                "textDocument": {"uri": main_v.as_uri(), "version": 1},
                                "position": {"line": 2, "character": 40},
                            },
                        })
                        diags: list[dict] = []
                        while True:
                            msg = recv()
                            if msg.get("method") == "textDocument/publishDiagnostics":
                                diags = msg["params"]["diagnostics"]
                            elif msg.get("id") == 2:
                                break
                        self.assertEqual(diags, [])
                    finally:
                        proc.terminate()
                        proc.wait(timeout=5)

            # 5. Stale exact record in same cache upgrades from source_sha256-matched peer record.
            run_tool(custom_cache, "verify", "--root", str(wt_inspect), "-Q", str(ext), "HoTT")
            old_cc_target = os.readlink(shared_vo_src / "ClosedCat.vo")
            updated_cc = (
                "From HoTT Require Import ExtBase.\n"
                "Theorem u_eq : paths tt tt.\nProof. exact (idpath tt). Qed.\n"
                "Definition u_eq2 : paths tt tt := u_eq.\n"
            )
            (wt_build / "src" / "ClosedCat.v").write_text(updated_cc)
            (wt_inspect / "src" / "ClosedCat.v").write_text(updated_cc)
            run_tool(custom_cache, "verify", "--root", str(wt_build), "-Q", str(ext), "HoTT")
            with patch.dict(os.environ, sym_env, clear=True):
                lsp.lsp_command(wt_inspect, lsp_cache, coqlib, rocq_version=rocq_version)
            self.assertNotEqual(os.readlink(shared_vo_src / "ClosedCat.vo"), old_cc_target)
            self.assertTrue((shared_vo_src / "Main.vo").is_symlink())

    def test_rocq_lsp_peer_filtering_coqlib_version_and_external_vo_digests(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            lsp = importlib.import_module("rocq_lsp")

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            ext = base / "hott"
            _build_noinit_extlib(ext, logical="HoTT")
            xdg = base / "xdg_cache"
            empty_tmp = base / "empty_tmp"
            empty_tmp.mkdir()
            cache = base / "cache"
            cache.mkdir(mode=0o700)

            wt_build = base / "wt_build"
            (wt_build / "src").mkdir(parents=True)
            (wt_build / "_CoqProject").write_text("-arg -noinit -arg -indices-matter\n-Q src Presheaf\n")
            (wt_build / "src" / "ClosedCat.v").write_text(
                "From HoTT Require Import ExtBase.\nDefinition u_val : Unit := tt.\n"
            )
            (wt_build / "src" / "Main.v").write_text(
                "From HoTT Require Import ExtBase.\nFrom Presheaf Require Import ClosedCat.\n"
                "Definition main_val : Unit := u_val.\n"
            )
            (wt_build / "src" / "Extra.v").write_text(
                "From HoTT Require Import ExtBase.\nDefinition extra_val : Unit := tt.\n"
            )
            (wt_build / "src" / "UseExtra.v").write_text(
                "From HoTT Require Import ExtBase.\nFrom Presheaf Require Import Extra.\n"
                "Definition use_extra : Unit := extra_val.\n"
            )

            wt_peer = base / "wt_peer"
            shutil.copytree(wt_build, wt_peer)
            # Diverge Extra.v in peer worktree (ClosedCat.v and Main.v remain identical).
            (wt_peer / "src" / "Extra.v").write_text(
                "From HoTT Require Import ExtBase.\nDefinition extra_val : Unit := tt.\n"
                "Definition extra_other : Unit := tt.\n"
            )

            def run_tool(*cli_args: str) -> None:
                env = {
                    **os.environ,
                    "XDG_CACHE_HOME": str(xdg),
                    "ROCQ_PROOF_CACHE_DIR": str(cache),
                    "ROCQ_PROOF_FLAGS": "",
                    "ROCQ_PROOF_NO_LSP": "1",
                }
                proc = subprocess.run(
                    [sys.executable, str(TOOL), *cli_args],
                    env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout)

            run_tool("verify", "--root", str(wt_build), "-Q", str(ext), "HoTT")

            coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
            rocq_version = subprocess.check_output(["rocq", "--print-version"], text=True).strip()
            sym_env = {
                **{k: v for k, v in os.environ.items() if k not in ("ROCQ_PROOF_CACHE_DIR", "ROCQ_PROOF_FLAGS")},
                "XDG_CACHE_HOME": str(xdg),
                "TMPDIR": str(empty_tmp),
            }
            lsp_cache = base / "lsp_peer"

            # 1. exact_rec is None: peer worktree receives ONLY source_sha256-matched objects
            #    (ClosedCat.vo, Main.vo) and NEVER mismatched Extra.vo or its consumer UseExtra.vo.
            with patch.dict(os.environ, sym_env, clear=True):
                cmd = lsp.lsp_command(wt_peer, lsp_cache, coqlib, rocq_version=rocq_version)
            shared_vo_src = (lsp_cache / "shared-vo" / "src").resolve()
            self.assertIn(f"{shared_vo_src},Presheaf", cmd)
            self.assertTrue((shared_vo_src / "ClosedCat.vo").is_symlink())
            self.assertTrue((shared_vo_src / "Main.vo").is_symlink())
            self.assertFalse((shared_vo_src / "Extra.vo").exists())
            self.assertFalse((shared_vo_src / "UseExtra.vo").exists())

            # 2. Different coqlib or rocq_version rejects cached objects and external maps.
            with patch.dict(os.environ, sym_env, clear=True):
                cmd_bad_coqlib = lsp.lsp_command(wt_build, lsp_cache, "/other/coqlib", rocq_version=rocq_version)
                cmd_bad_ver = lsp.lsp_command(wt_build, lsp_cache, coqlib, rocq_version="9.9.9 4.14.2")
            self.assertEqual(cmd_bad_coqlib, ["rocq-lsp", "--coqlib", "/other/coqlib"])
            self.assertEqual(cmd_bad_ver, ["rocq-lsp", "--coqlib", coqlib])
            self.assertFalse((lsp_cache / "shared-vo").exists())

            # 3. In-place external .vo rebuild invalidates old cached .vo objects and prevents mixing.
            (ext / "ExtBase.v").write_text(
                (ext / "ExtBase.v").read_text() + "Definition ext_added : Unit := tt.\n"
            )
            subprocess.run(
                ["rocq", "compile", "-q", "-Q", str(ext), "HoTT", "-noinit", "-indices-matter", str(ext / "ExtBase.v")],
                check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            with patch.dict(os.environ, sym_env, clear=True):
                cmd_stale_ext = lsp.lsp_command(wt_build, lsp_cache, coqlib, rocq_version=rocq_version)
            self.assertEqual(cmd_stale_ext, ["rocq-lsp", "--coqlib", coqlib, "-Q", f"{ext},HoTT"])
            self.assertFalse((lsp_cache / "shared-vo").exists())

            # Rebuild ONLY ClosedCat.v against the updated external HoTT; Main.vo (old HoTT) must NOT mix in.
            run_tool("verify", str(wt_build / "src" / "ClosedCat.v"), "-Q", str(ext), "HoTT")
            with patch.dict(os.environ, sym_env, clear=True):
                cmd_partial_new = lsp.lsp_command(wt_build, lsp_cache, coqlib, rocq_version=rocq_version)
            self.assertIn(f"{shared_vo_src},Presheaf", cmd_partial_new)
            self.assertTrue((shared_vo_src / "ClosedCat.vo").is_symlink())
            self.assertFalse((shared_vo_src / "Main.vo").exists())

    def test_rocq_lsp_exact_peer_eviction_and_multileaf_nonsemantic_args(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            lsp = importlib.import_module("rocq_lsp")

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            xdg = base / "xdg_cache"
            cache = base / "cache"
            cache.mkdir(mode=0o700)

            wt_inspect = base / "wt_inspect"
            (wt_inspect / "src").mkdir(parents=True)
            (wt_inspect / "_CoqProject").write_text("-Q src Demo\n")
            (wt_inspect / "src" / "LeafA.v").write_text("Definition a_val : nat := 1.\n")
            (wt_inspect / "src" / "LeafB.v").write_text("Definition b_val : nat := 2.\n")
            (wt_inspect / "src" / "Main.v").write_text(
                "From Demo Require Import LeafA LeafB.\nDefinition total : nat := a_val + b_val.\n"
            )
            wt_build = base / "wt_build"
            shutil.copytree(wt_inspect, wt_build)

            def run_tool(*cli_args: str) -> None:
                env = {
                    **os.environ,
                    "XDG_CACHE_HOME": str(xdg),
                    "ROCQ_PROOF_CACHE_DIR": str(cache),
                    "ROCQ_PROOF_FLAGS": "",
                    "ROCQ_PROOF_NO_LSP": "1",
                }
                proc = subprocess.run(
                    [sys.executable, str(TOOL), *cli_args],
                    env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout)

            coqlib = subprocess.check_output(["rocq", "c", "-where"], text=True).strip()
            rocq_version = subprocess.check_output(["rocq", "--print-version"], text=True).strip()
            lsp_cache = base / "lsp_cache"
            shared_vo_src = (lsp_cache / "shared-vo" / "src").resolve()

            # (a) Evicted exact_rec .vo objects recover from valid peer objects in the same cache.
            run_tool("verify", "--root", str(wt_inspect))
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(cache), "ROCQ_PROOF_FLAGS": ""}):
                lsp.lsp_command(wt_inspect, lsp_cache, coqlib, rocq_version=rocq_version)
            evict_targets = [
                Path(os.readlink(shared_vo_src / name)) for name in ("LeafA.vo", "LeafB.vo", "Main.vo")
            ]
            # Build peer with a non-semantic --arg so peer produces distinct cache keys.
            run_tool("verify", "--root", str(wt_build), "--arg", "-w", "--arg", "-all")
            for vo in evict_targets:
                vo.unlink(missing_ok=True)
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(cache), "ROCQ_PROOF_FLAGS": ""}):
                cmd_evicted = lsp.lsp_command(wt_inspect, lsp_cache, coqlib, rocq_version=rocq_version)
            self.assertIn(f"{shared_vo_src},Demo", cmd_evicted)
            for name in ("LeafA.vo", "LeafB.vo", "Main.vo"):
                self.assertTrue((shared_vo_src / name).is_symlink())
                self.assertTrue((shared_vo_src / name).exists())

            # (b) Multi-leaf dependency with non-semantic --arg difference: wt_inspect has normal build,
            #     LeafA.v changes in both checkouts, wt_build rebuilds all 3 with --arg -w --arg -all.
            run_tool("verify", "--root", str(wt_inspect))
            updated_a = "Definition a_val : nat := 10.\n"
            (wt_inspect / "src" / "LeafA.v").write_text(updated_a)
            (wt_build / "src" / "LeafA.v").write_text(updated_a)
            run_tool("verify", "--root", str(wt_build), "--arg", "-w", "--arg", "-all")
            with patch.dict(os.environ, {"ROCQ_PROOF_CACHE_DIR": str(cache), "ROCQ_PROOF_FLAGS": ""}):
                cmd_multi = lsp.lsp_command(wt_inspect, lsp_cache, coqlib, rocq_version=rocq_version)
            self.assertIn(f"{shared_vo_src},Demo", cmd_multi)
            for name in ("LeafA.vo", "LeafB.vo", "Main.vo"):
                self.assertTrue((shared_vo_src / name).is_symlink(), f"missing {name}")

    def test_rocq_lsp_discover_root_stops_at_rocqproject_and_peer_pointer_security(self):
        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")
            lsp = importlib.import_module("rocq_lsp")

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            base = Path(ws).resolve()
            # 1. Nested _RocqProject under a parent _CoqProject must stop at _RocqProject.
            parent = base / "parent"
            (parent / "src").mkdir(parents=True)
            (parent / "_CoqProject").write_text("-Q src ParentDemo\n")
            sub = parent / "sub"
            nested = sub / "theories"
            nested.mkdir(parents=True)
            (sub / "_RocqProject").write_text("-Q theories SubDemo\n")

            self.assertEqual(lsp.discover_lsp_root(nested), sub)
            self.assertEqual(lsp.discover_lsp_root(sub), sub)
            self.assertEqual(lsp.discover_lsp_root(parent / "src"), parent)

            xdg = base / "xdg_cache"
            exec_calls = []
            with (
                patch.dict(os.environ, {"XDG_CACHE_HOME": str(xdg), "ROCQ_PROOF_FLAGS": ""}),
                patch.object(Path, "cwd", return_value=nested),
                patch.object(subprocess, "check_output", side_effect=["/coqlib\n", "9.1.0 4.14.2\n"]),
                patch.object(os, "chdir"),
                patch.object(os, "execvp", side_effect=lambda exe, argv: exec_calls.append((exe, argv))),
            ):
                lsp.main()
            self.assertEqual(exec_calls, [("rocq-lsp", ["rocq-lsp", "--coqlib", "/coqlib"])])

            # 2. Peer pointer security boundaries: symlink, mode 0644, unsafe 0755 cache, deleted cache, malformed JSON.
            ptr_dir = xdg / "rocq-lsp" / ".cache-pointers"
            ptr_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
            valid_cache = base / "valid_cache"
            valid_cache.mkdir(mode=0o700)
            unsafe_cache = base / "unsafe_cache"
            unsafe_cache.mkdir(mode=0o755)
            deleted_cache = base / "deleted_cache"
            real_target = base / "real_ptr.json"

            def write_ptr(path: Path, root_path: Path, cache_path: Path, ts: float, mode: int = 0o600) -> None:
                path.write_text(json.dumps({
                    "version": proof.LSP_POINTER_VERSION,
                    "root": str(root_path),
                    "cache_dir": str(cache_path),
                    "updated_at": ts,
                }))
                os.chmod(path, mode)

            write_ptr(ptr_dir / "valid.json", parent, valid_cache, 100.0)
            write_ptr(ptr_dir / "unsafe_mode.json", base / "r1", valid_cache, 200.0, mode=0o644)
            write_ptr(ptr_dir / "unsafe_dir.json", base / "r2", unsafe_cache, 300.0)
            write_ptr(ptr_dir / "deleted.json", base / "r3", deleted_cache, 400.0)
            (ptr_dir / "malformed.json").write_text("{not-json")
            os.chmod(ptr_dir / "malformed.json", 0o600)
            write_ptr(real_target, base / "r4", valid_cache, 500.0)
            (ptr_dir / "symlink.json").symlink_to(real_target)

            with patch.dict(os.environ, {"XDG_CACHE_HOME": str(xdg), "ROCQ_PROOF_CACHE_DIR": ""}, clear=False):
                peers = proof._peer_lsp_pointers(ptr_dir / "exclude.json")
            self.assertEqual(peers, [valid_cache])

            # 3. _pointer_has_objects requires at least one real non-empty .vo file on disk.
            fake_key = "a" * 64
            proof.record_lsp_index(
                valid_cache,
                parent,
                [("-Q", "src", "ParentDemo")],
                [("-Q", str(base), "Ext")],
                [],
                {},
                coqlib="/coqlib",
                rocq_version="9.1.0 4.14.2",
            )
            idx_file = proof._lsp_index_file(valid_cache, parent)
            data = json.loads(idx_file.read_text())
            data["objects"] = {"src/A.v": {"key": fake_key, "source_sha256": "0" * 64, "deps": {}, "external_digests": {}}}
            idx_file.write_text(json.dumps(data))
            self.assertFalse(proof._pointer_has_objects(valid_cache, parent.resolve()))
            (valid_cache / f"{fake_key}.vo").write_bytes(b"vo-bytes")
            self.assertTrue(proof._pointer_has_objects(valid_cache, parent.resolve()))


class CoqProjectExternalLibCLITest(ProofCLI):
    def test_coqproject_noinit_indices_matter_and_external_lib_workflow(self):
        ext = self.root / "ext"
        _build_noinit_extlib(ext)
        proj = self.root / "proj"
        src = proj / "src"
        src.mkdir(parents=True)
        (proj / "_CoqProject").write_text(
            "-Q src Demo\n"
            "-Q ../ext ExtLib\n"
            "-arg -noinit\n"
            "-arg -indices-matter\n"
            '-arg "-w -notation-overridden"\n'
        )
        (src / "Dep.v").write_text(
            "From ExtLib Require Import ExtMod.\n"
            "Definition dep_tt : Unit := id_unit tt.\n"
        )
        main = src / "Main.v"
        main.write_text(
            "From ExtLib Require Import ExtMod.\n"
            "From Demo Require Import Dep.\n"
            "Theorem main_ok : paths dep_tt tt.\n"
            "Proof.\n"
            "  exact (idpath tt).\n"
            "Qed.\n"
        )
        # Batch check succeeds and never writes .vo files into proj or ext.
        out = self.invoke("check", str(main))
        self.assertIn("checked src/Main.v", out)
        self.assertEqual(list(src.glob("*.vo")), [])
        self.assertEqual(sorted(p.name for p in ext.glob("*.v")), ["ExtBase.v", "ExtMod.v"])

        # probe with --try and -e works under -noinit -indices-matter + external lib.
        probe_out = self.invoke(
            "probe", f"{main}:5",
            "-e", "Check dep_tt.",
            "--try", "exact (idpath tt)",
        )
        self.assertIn("dep_tt", probe_out)
        self.assertIn("Unit", probe_out)
        self.assertIn("try 1 solved: exact (idpath tt)", probe_out)

        # verify --closed runs rocq check with -indices-matter (not -noinit/-w) and verifies closure.
        verify_out = self.invoke("verify", str(main), "--closed", str(main))
        self.assertIn("rocq check succeeded (axioms: <none>)", verify_out)
        self.assertIn("closed assumptions verified: 1 theorem", verify_out)
        self.assertEqual(list(src.glob("*.vo")), [])

        # Full verify (with static audit) also works with external library imports.
        full_out = self.invoke("verify", "--root", str(proj))
        self.assertIn("rocq check succeeded (axioms: <none>)", full_out)
        self.assertIn("verified 2 modules", full_out)

        # -noinit rejects Prelude nat; -indices-matter rejects Type-indexed Set inductive.
        bad_nat = src / "BadNat.v"
        bad_nat.write_text("From ExtLib Require Import ExtMod.\nDefinition bad := nat.\n")
        self.assertIn("nat was not found", self.invoke("check", str(bad_nat), ok=False))
        bad_nat.unlink()

        bad_idx = src / "BadIdx.v"
        bad_idx.write_text("Inductive idx (A : Type) : forall _ : A, Set := .\n")
        self.assertIn("Universe inconsistency", self.invoke("check", str(bad_idx), ok=False))
        bad_idx.unlink()

        # External library with .vo only (no .v sources) also works cleanly.
        ext_vo_only = self.root / "ext_vo_only"
        ext_vo_only.mkdir()
        for vo in ext.glob("*.vo"):
            (ext_vo_only / vo.name).write_bytes(vo.read_bytes())
        (proj / "_CoqProject").write_text(
            "-Q src Demo\n"
            "-Q ../ext_vo_only ExtLib\n"
            "-arg -noinit\n"
            "-arg -indices-matter\n"
        )
        self.assertIn("rocq check succeeded", self.invoke("verify", str(main), "--closed", str(main)))

        # Missing external .vo raises a clear error.
        ext_unbuilt = self.root / "ext_unbuilt"
        ext_unbuilt.mkdir()
        (ext_unbuilt / "ExtMod.v").write_text("Inductive Unit : Type := tt : Unit.\n")
        (proj / "_CoqProject").write_text(
            "-Q src Demo\n"
            "-Q ../ext_unbuilt ExtLib\n"
            "-arg -noinit\n"
        )
        err = self.invoke("check", str(main), ok=False)
        self.assertIn("missing external compiled object", err)

    def test_cli_flags_without_coqproject_and_outline_local_q(self):
        ext = self.root / "ext"
        _build_noinit_extlib(ext)
        proj = self.root / "proj"
        sub = proj / "src" / "Sub"
        sub.mkdir(parents=True)
        target = sub / "Mod.v"
        target.write_text(
            "From ExtLib Require Import ExtMod.\n"
            "Theorem cli_ok : paths (id_unit tt) tt.\n"
            "Proof.\n"
            "  exact (idpath tt).\n"
            "Qed.\n"
        )
        flags = (
            "-Q", str(proj / "src"), "Demo",
            "-Q", str(ext), "ExtLib",
            "--arg", "-noinit",
            "--arg", "-indices-matter",
            "--arg=-w",
            "--arg", "-notation-overridden",
        )
        self.assertIn("checked Sub/Mod.v", self.invoke("check", str(target), *flags))
        probe_out = self.invoke("probe", f"{target}:4", "--try", "exact (idpath tt)", "-e", "Check id_unit.", *flags)
        self.assertIn("try 1 solved", probe_out)
        verify_out = self.invoke("verify", str(target), "--closed", "Demo.Sub.Mod.cli_ok", *flags)
        self.assertIn("rocq check succeeded (axioms: <none>)", verify_out)
        self.assertIn("closed assumptions verified: 1 theorem", verify_out)
        # outline honors local -Q on CLI without _CoqProject.
        outline_out = self.invoke("outline", str(target), "-Q", str(proj / "src"), "Demo")
        self.assertIn("Demo.Sub.Mod.cli_ok", outline_out)

        # ROCQ_PROOF_FLAGS feeds outline, about, search, check, probe, and verify, prepended before CLI flags.
        self.env["ROCQ_PROOF_FLAGS"] = (
            f"-Q {proj / 'src'} Demo -Q {ext} ExtLib --arg -noinit --arg -indices-matter"
        )
        self.assertIn("Demo.Sub.Mod.cli_ok", self.invoke("outline", str(target)))
        self.assertIn("checked Sub/Mod.v", self.invoke("check", str(target), "--arg", "-w", "--arg", "-notation-overridden"))
        self.assertIn("try 1 solved", self.invoke("probe", f"{target}:4", "--try", "exact (idpath tt)"))
        self.assertIn("ExtLib.ExtMod.id_unit", self.invoke("about", "id_unit", "--in", f"{target}:end"))
        self.assertIn("ExtLib.ExtMod  id_unit", self.invoke("search", "id_unit", "--in", f"{target}:end"))
        env_verify = self.invoke("verify", str(target), "--closed", "Demo.Sub.Mod.cli_ok")
        self.assertIn("closed assumptions verified: 1 theorem (axioms: <none>)", env_verify)

        # Unauthorized options in ROCQ_PROOF_FLAGS are rejected before Rocq runs.
        self.env["ROCQ_PROOF_FLAGS"] = "--allow-axiom Demo.Sub.Mod.fake"
        for cmd in (
            ("outline", str(target)),
            ("check", str(target)),
            ("verify", str(target)),
        ):
            with self.subTest(cmd=cmd):
                err = self.invoke(*cmd, ok=False)
                self.assertIn("invalid ROCQ_PROOF_FLAGS", err)

    def test_kernel_verification_rejects_impredicative_set_and_never_forwards_admit(self):
        proj = self.root / "imp"
        proj.mkdir()
        (proj / "_CoqProject").write_text("-arg -impredicative-set\n")
        f = proj / "Imp.v"
        f.write_text("Theorem imp_ok : Set.\nProof. exact (forall X : Set, X -> X). Qed.\n")
        for cmd in (("verify", "--root", str(proj)), ("check", str(f), "--allow-axiom", "Imp.dummy")):
            out = self.invoke(*cmd, ok=False)
            self.assertIn("rocq check rejected unsafe context", out)
            self.assertIn("Set is impredicative", out)
        closed_out = self.invoke("check", str(f), "--closed", "imp_ok", ok=False)
        self.assertIn("Set is impredicative", closed_out)

        # Smuggling -admit/-norec via _CoqProject cannot weaken rocq check even on a compiled .vo.
        admit_proj = self.root / "admit_proj"
        admit_proj.mkdir()
        bad_v = admit_proj / "Bad.v"
        bad_v.write_text("Axiom bad : False. Theorem ok : False. exact bad. Qed.\n")
        subprocess.run(["rocq", "compile", "-q", str(bad_v)], cwd=admit_proj, check=True)
        args = types.SimpleNamespace(
            maps=[], external_maps=[], coq_args=["-admit", "Bad", "-norec", "Bad"],
            timeout=30.0, jobs=1, allow_axiom=[],
        )
        job = proof.Project(admit_proj, self.tmpdir, args)
        with self.assertRaises(diagnostics.ProofError) as ctx:
            job.check_kernel([Path("Bad.v")])
        self.assertIn("rocq check rejected unsafe context", str(ctx.exception))
        self.assertIn("Bad.bad", str(ctx.exception))

    def test_closed_all_and_allow_kernel_axiom_under_noinit_indices_matter_external_lib(self):
        ext = self.root / "ext"
        _build_noinit_extlib(
            ext,
            extra_mod="Axiom ext_used : Unit.\nAxiom ext_unused : Unit.\n",
        )
        proj = self.root / "proj"
        src = proj / "src"
        src.mkdir(parents=True)
        (proj / "_CoqProject").write_text(
            "-Q src Demo\n"
            "-Q ../ext ExtLib\n"
            "-arg -noinit\n"
            "-arg -indices-matter\n"
        )
        target = src / "Target.v"
        target.write_text(
            "From ExtLib Require Import ExtMod.\n"
            "Definition d_used : Unit := ext_used.\n"
            "Local Lemma loc_ok : paths d_used ext_used. exact (idpath ext_used). Qed.\n"
            "Inductive Box : Type := mkBox : forall _ : Unit, Box.\n"
            "Record Pair : Type := mkPair { fst_u : Unit; snd_u : Unit }.\n"
            "Notation my_u := d_used.\n"
        )
        allow = (
            "--allow-axiom", "ExtLib.ExtMod.ext_used",
            "--allow-kernel-axiom", "ExtLib.ExtMod.ext_unused",
        )

        # Full-project verify passes audit() (no local axioms), kernel check, and --closed-all under -noinit.
        first = self.invoke("verify", "--root", str(proj), "--closed-all", "src/Target.v", *allow)
        kernel_line = next(line for line in first.splitlines() if line.startswith("rocq check succeeded"))
        self.assertIn("ExtLib.ExtMod.ext_used", kernel_line)
        self.assertIn("ExtLib.ExtMod.ext_unused", kernel_line)
        self.assertIn("closed assumptions verified:", first)
        self.assertIn("declarations (axioms: ExtLib.ExtMod.ext_used)", first)
        self.assertIn("1 built, 0 cached", first)

        # Cache hit run with directory target under -noinit also succeeds.
        cached = self.invoke("verify", "--root", str(proj), "--closed-all", "src", *allow)
        self.assertIn("0 built, 1 cached", cached)
        self.assertIn("declarations (axioms: ExtLib.ExtMod.ext_used)", cached)

        # check --closed-all also works under -noinit -indices-matter with external axioms split.
        chk = self.invoke("check", str(target), "--closed-all", *allow)
        self.assertIn("declarations (axioms: ExtLib.ExtMod.ext_used)", chk)
        chk_kernel = next(line for line in chk.splitlines() if line.startswith("rocq check succeeded"))
        self.assertIn("ExtLib.ExtMod.ext_used", chk_kernel)
        self.assertIn("ExtLib.ExtMod.ext_unused", chk_kernel)
        self.assertIn("checked src/Target.v", chk)

        # Referencing ext_unused fails both verify --closed-all and check --closed-all.
        target.write_text(
            "From ExtLib Require Import ExtMod.\n"
            "Definition d_used : Unit := ext_used.\n"
            "Local Definition leak : Unit := ext_unused.\n"
        )
        v_fail = self.invoke("verify", "--root", str(proj), "--closed-all", "src", *allow, ok=False)
        self.assertIn("Demo.Target.leak", v_fail)
        self.assertIn("ext_unused", v_fail)
        c_fail = self.invoke("check", str(target), "--closed-all", *allow, ok=False)
        self.assertIn("Demo.Target.leak", c_fail)
        self.assertIn("ext_unused", c_fail)

    def test_probe_e_per_command_bounding_and_clean_try_failures(self):
        self.file.write_text("Goal True.\nProof.\n")
        # Verbose first -e command is bounded individually without erasing subsequent -e outputs.
        out = self.invoke(
            "probe", "Example.v:end",
            "-e", "Print nat. " * 100,
            "-e", "Check bool.",
            "-e", "Print bool. " * 100,
            "-e", "Check unit.",
        )
        self.assertGreaterEqual(out.count("…"), 2)
        self.assertIn("bool\n     : Set", out)
        self.assertIn("unit\n     : Set", out)

        # Fatal tactic errors in --try strip synthetic RocqProof<hex>.v paths while preserving the error.
        try_out = self.invoke("probe", "Example.v:end", "--try", "exact", "--try", "exact I")
        self.assertIn("try 1 failed: exact", try_out)
        self.assertIn("Syntax error", try_out)
        self.assertIn("try 2 solved: exact I", try_out)
        self.assertNotIn("RocqProof", try_out)
        self.assertNotIn('File "./', try_out)

    def test_root_override_accepts_root_relative_and_cwd_relative_paths(self):
        cubical = self.root / "cubical"
        sub = cubical / "sub"
        other = self.root / "other"
        sub.mkdir(parents=True)
        other.mkdir()
        (cubical / "_CoqProject").write_text("-Q . Cubical\n")
        (cubical / "Base.v").write_text("Definition base_val := 1.\n")
        (sub / "Extra.v").write_text("From Cubical Require Import Base. Definition extra_val := base_val.\n")
        (cubical / "Geometry.v").write_text(
            "From Cubical Require Import Base.\n"
            "From Cubical.sub Require Import Extra.\n"
            "Theorem ok : extra_val = 1.\n"
            "Proof. reflexivity. Qed.\n"
        )
        (other / "Outside.v").write_text("Theorem outside : True. exact I. Qed.\n")

        # verify: positional, --closed, --closed-all (file and dir), --entry, --dependents.
        for target in ("Geometry.v", "cubical/Geometry.v"):
            with self.subTest(verify_target=target):
                self.assertIn("verified 3 modules", self.invoke("verify", "--root", "cubical", target))
                closed = self.invoke("verify", "--root", "cubical", "--closed", target)
                self.assertIn("closed assumptions verified: 1 theorem (axioms: <none>)", closed)
                closed_all = self.invoke("verify", "--root", "cubical", "--closed-all", target)
                self.assertIn("closed assumptions verified: 1 declaration (axioms: <none>)", closed_all)
                static_entry = self.invoke("verify", "--root", "cubical", "--static", "--entry", target)
                self.assertIn("3 files", static_entry)

        for subdir in ("sub", "cubical/sub"):
            with self.subTest(closed_all_dir=subdir):
                out = self.invoke("verify", "--root", "cubical", "--closed-all", subdir)
                self.assertIn("closed assumptions verified: 1 declaration (axioms: <none>)", out)

        for dep in ("Base.v", "cubical/Base.v"):
            with self.subTest(dependents=dep):
                out = self.invoke("verify", "--root", "cubical", "--dependents", dep)
                self.assertIn("verified 3 modules", out)

        # check, probe, about --in, and search --in all accept both root-relative and CWD-relative paths.
        for target in ("Geometry.v", "cubical/Geometry.v"):
            with self.subTest(single_target=target):
                self.assertIn("checked Geometry.v", self.invoke("check", "--root", "cubical", target))
                probe_out = self.invoke("probe", "--root", "cubical", f"{target}:end", "-e", "Check ok.")
                self.assertIn("extra_val = 1", probe_out)
                about_out = self.invoke("about", "ok", "--root", "cubical", "--in", f"{target}:end")
                self.assertIn("extra_val = 1", about_out)
                search_out = self.invoke("search", "extra_val", "--root", "cubical", "--in", f"{target}:end")
                self.assertIn("Cubical.sub.Extra  extra_val", search_out)

        # Missing files and existing files outside --root still fail cleanly.
        for cmd in (
            ("verify", "--root", "cubical", "other/Outside.v"),
            ("verify", "--root", "cubical", "--closed", "other/Outside.v"),
            ("verify", "--root", "cubical", "--closed-all", "other"),
            ("check", "--root", "cubical", "other/Outside.v"),
            ("check", "--root", "cubical", "Missing.v"),
            ("probe", "--root", "cubical", "other/Outside.v:end"),
        ):
            with self.subTest(rejected=cmd):
                err = self.invoke(*cmd, ok=False)
                self.assertIn("under", err)

    def test_check_closed_output_consistency_and_no_premature_closed_on_kernel_reject(self):
        # Unrelated Admitted / unsafe axiom causes rocq check failure; stdout must never print 'closed:'.
        self.file.write_text("Lemma good : True. exact I. Qed.\nLemma bad : False. Admitted.\n")
        rejected = self.invoke("check", "Example.v", "--closed", "good", ok=False)
        self.assertIn("rocq check rejected unsafe context", rejected)
        self.assertNotIn("closed:", rejected)
        self.assertNotIn("rocq check succeeded", rejected)

        # Impredicative Set kernel rejection also never prints a misleading 'closed:' line.
        imp_dir = self.root / "imp_closed"
        imp_dir.mkdir()
        (imp_dir / "_CoqProject").write_text("-arg -impredicative-set\n")
        imp_f = imp_dir / "Imp.v"
        imp_f.write_text("Theorem imp_ok : Set. exact (forall X : Set, X -> X). Qed.\n")
        imp_err = self.invoke("check", str(imp_f), "--closed", "imp_ok", ok=False)
        self.assertIn("Set is impredicative", imp_err)
        self.assertNotIn("closed:", imp_err)
        self.assertNotIn("rocq check succeeded", imp_err)

        # On success, check --closed formats both kernel and actual used axioms consistently with verify.
        proj = self.root / "axproj"
        src = proj / "src"
        src.mkdir(parents=True)
        (proj / "_CoqProject").write_text("-Q src Demo\n")
        (src / "Base.v").write_text("Axiom used_ax : True.\nAxiom unused_ax : True.\n")
        main = src / "Main.v"
        main.write_text(
            "From Demo Require Import Base.\n"
            "Theorem pure : True. exact I. Qed.\n"
            "Theorem uses_one : True. exact used_ax. Qed.\n"
        )
        allow = ("--allow-axiom", "Demo.Base.used_ax", "Demo.Base.unused_ax")
        pure_out = self.invoke("check", str(main), "--closed", "pure", *allow)
        self.assertIn("rocq check succeeded (axioms: Demo.Base.unused_ax, Demo.Base.used_ax)", pure_out)
        self.assertIn("closed: pure (axioms: <none>)", pure_out)
        self.assertIn("checked src/Main.v", pure_out)

        used_out = self.invoke("check", str(main), "--closed", "pure", "uses_one", *allow)
        self.assertIn("rocq check succeeded (axioms: Demo.Base.unused_ax, Demo.Base.used_ax)", used_out)
        self.assertIn("closed: pure, uses_one (axioms: Demo.Base.used_ax)", used_out)

        # Combining --closed-all with --closed omits per-subset axioms on 'closed:' rather than attributing all-decl axioms.
        combo_out = self.invoke("check", str(main), "--closed-all", "--closed", "Demo.Main.pure", *allow)
        self.assertIn("rocq check succeeded (axioms: Demo.Base.unused_ax, Demo.Base.used_ax)", combo_out)
        self.assertIn("closed: Demo.Main.pure\n", combo_out)
        self.assertNotIn("closed: Demo.Main.pure (axioms:", combo_out)
        self.assertIn("closed assumptions verified: 2 declarations (axioms: Demo.Base.used_ax)", combo_out)

        # Clean file prints <none> for both rocq check and closed / --closed-all.
        self.file.write_text("Theorem clean : True. exact I. Qed.\n")
        clean_out = self.invoke("check", "Example.v", "--closed", "clean")
        self.assertIn("rocq check succeeded (axioms: <none>)", clean_out)
        self.assertIn("closed: clean (axioms: <none>)", clean_out)
        clean_all = self.invoke("check", "Example.v", "--closed-all")
        self.assertIn("rocq check succeeded (axioms: <none>)", clean_all)
        self.assertIn("closed assumptions verified: 1 declaration (axioms: <none>)", clean_all)

    def test_clean_subcommand_prunes_cache_and_preserves_sessions(self):
        # Empty cache reports cleanly.
        self.assertEqual(self.invoke("clean").strip(), "cache already empty")
        self.assertIn("--max-age-days", self.invoke("clean", "--max-age-days", "-1", ok=False))

        # Populate cache via verify, plus create a flock-locked live session, dead sessions, and non-cache file.
        self.file.write_text("Theorem ok : True. exact I. Qed.\n")
        self.invoke("verify")
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        self.assertTrue(list(cache.glob("*.vo")))
        session_dir = cache / ".session-live"
        session_dir.mkdir()
        session_file = session_dir / "Example.v"
        session_file.write_text("Goal True.\n")
        dead_fresh = cache / ".session-dead-fresh"
        dead_fresh.mkdir()
        (dead_fresh / "Example.v").write_text("Goal True.\n")
        keep_file = cache / "custom.note"
        keep_file.write_text("keep")

        session_fd = os.open(session_dir, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(session_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)

            # --max-age-days skips fresh cache files, fresh dead sessions, and live locked sessions.
            self.assertEqual(self.invoke("clean", "--max-age-days", "7").strip(), "no matching cache files")
            self.assertTrue(list(cache.glob("*.vo")))
            self.assertTrue(dead_fresh.is_dir())
            old_time = time.time() - 10 * 86400
            for entry in cache.glob("*.*"):
                if proof.CACHE_ENTRY_RE.match(entry.name):
                    os.utime(entry, (old_time, old_time))
            dead_old = cache / ".session-dead-old"
            dead_old.mkdir()
            (dead_old / "Old.v").write_text("Goal True.\n")
            os.utime(dead_old, (old_time, old_time))
            aged_out = self.invoke("clean", "--max-age-days", "7")
            self.assertRegex(aged_out, r"removed [1-9]\d* cache files? \(\d+\.\d+ MB\)")
            self.assertEqual(list(cache.glob("*.vo")), [])
            self.assertFalse(dead_old.exists())
            self.assertTrue(dead_fresh.is_dir())
            self.assertTrue(session_file.is_file())
            self.assertTrue(keep_file.is_file())

            # Repopulate and run default full purge: removes cache files and fresh dead sessions, preserves live lock.
            self.invoke("verify")
            self.assertTrue(list(cache.glob("*.vo")))
            purge_out = self.invoke("clean")
            self.assertRegex(purge_out, r"removed [1-9]\d* cache files? \(\d+\.\d+ MB\)")
            self.assertEqual(list(cache.glob("*.vo")), [])
            self.assertEqual(list(cache.glob("*.verified-v3")), [])
            self.assertFalse(dead_fresh.exists())
            self.assertTrue(cache.is_dir())
            self.assertTrue(session_file.is_file())
            self.assertTrue(keep_file.is_file())
            self.assertEqual(self.invoke("clean").strip(), "cache already empty")
        finally:
            os.close(session_fd)

    def test_outline_root_override_and_clean_status_stale_sessions(self):
        cubical = self.root / "cubical"
        sub = cubical / "sub"
        other = self.root / "other"
        sub.mkdir(parents=True)
        other.mkdir()
        (cubical / "_CoqProject").write_text("-Q . Cubical\n")
        (cubical / "Base.v").write_text("Definition base_val := 1.\n")
        (sub / "Extra.v").write_text("From Cubical Require Import Base.\nTheorem extra_ok : base_val = 1. reflexivity. Qed.\n")
        (other / "Outside.v").write_text("Theorem outside : True. exact I. Qed.\n")

        # outline --root accepts root-relative, CWD-relative, and omitted positional target.
        all_out = self.invoke("outline", "--root", "cubical")
        self.assertIn("Base.v:1  Cubical.Base.base_val", all_out)
        self.assertIn("sub/Extra.v:2  Cubical.sub.Extra.extra_ok", all_out)

        for target in ("sub/Extra.v", "cubical/sub/Extra.v", "sub", "cubical/sub"):
            with self.subTest(outline_target=target):
                out = self.invoke("outline", "--root", "cubical", target, "--kind", "Theorem")
                self.assertIn("sub/Extra.v:2  Cubical.sub.Extra.extra_ok", out)
                self.assertNotIn("Cubical.Base.base_val", out)

        for bad in (
            ("outline",),
            ("outline", "--root", "cubical", "other/Outside.v"),
            ("outline", "--root", "cubical", "other"),
            ("outline", "--root", "cubical", "Missing.v"),
        ):
            with self.subTest(outline_rejected=bad):
                self.invoke(*bad, ok=False)

        # clean --status is strictly read-only even before cache dir exists.
        custom_cache = self.root / "explicit_cache"
        self.env["ROCQ_PROOF_CACHE_DIR"] = str(custom_cache)
        try:
            empty_status = self.invoke("clean", "--status")
            self.assertFalse(custom_cache.exists())
            self.assertIn(f"cache: {custom_cache} (not created)", empty_status)
            self.assertIn("size: 0.0 MB (0 bytes)", empty_status)
            self.assertIn("objects: 0 .vo (0.0 MB)", empty_status)
            self.assertIn("sessions: 0 active (0.0 MB), 0 stale (0.0 MB)", empty_status)
            self.assertEqual(self.invoke("clean", "--stale-sessions").strip(), "no stale sessions")
            self.assertFalse(custom_cache.exists())

            # Mutual exclusion checks on clean --status.
            self.assertIn("--status", self.invoke("clean", "--status", "--stale-sessions", ok=False))
            self.assertIn("--status", self.invoke("clean", "--status", "--max-age-days", "1", ok=False))

            # Populate .vo cache via verify, plus 1 active locked session and 1 stale orphan session.
            self.invoke("verify", "--root", "cubical")
            self.assertTrue(custom_cache.is_dir())
            vo_before = sorted(p.name for p in custom_cache.glob("*.vo"))
            self.assertEqual(len(vo_before), 2)

            live_dir = custom_cache / ".session-live"
            live_dir.mkdir()
            (live_dir / "Live.v").write_bytes(b"a" * 2048)
            stale_dir = custom_cache / ".session-stale"
            stale_dir.mkdir()
            (stale_dir / "Stale.v").write_bytes(b"b" * 4096)

            live_fd = os.open(live_dir, os.O_RDONLY | os.O_DIRECTORY)
            try:
                fcntl.flock(live_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                status = self.invoke("clean", "--status")
                self.assertIn(f"cache: {custom_cache}\n", status)
                self.assertIn("objects: 2 .vo (", status)
                self.assertIn("sessions: 1 active (", status)
                self.assertIn("1 stale (", status)
                self.assertTrue(stale_dir.is_dir())

                # clean --stale-sessions deletes only stale sessions; preserves .vo cache and live session.
                stale_out = self.invoke("clean", "--stale-sessions")
                self.assertRegex(stale_out, r"removed 1 stale session \(\d+\.\d+ MB\)")
                self.assertFalse(stale_dir.exists())
                self.assertTrue(live_dir.is_dir())
                self.assertEqual(sorted(p.name for p in custom_cache.glob("*.vo")), vo_before)
                self.assertEqual(self.invoke("clean", "--stale-sessions").strip(), "no stale sessions")

                after_status = self.invoke("clean", "--status")
                self.assertIn("objects: 2 .vo (", after_status)
                self.assertIn("sessions: 1 active (", after_status)
                self.assertIn("0 stale (0.0 MB)", after_status)
            finally:
                os.close(live_fd)
        finally:
            self.env.pop("ROCQ_PROOF_CACHE_DIR", None)


class CachePruneUnitTest(unittest.TestCase):
    def _write_group(self, cache: Path, stem: str, size: int, age_seconds: float, *, stamp_age: float | None = None):
        now = time.time()
        vo = cache / f"{stem}.vo"
        marker = cache / f"{stem}.verified-v3"
        vo.write_bytes(b"x" * size)
        marker.write_bytes(b"0" * 32)
        vo_time = now - age_seconds
        marker_time = now - (age_seconds if stamp_age is None else stamp_age)
        os.utime(vo, (vo_time, vo_time))
        os.utime(marker, (marker_time, marker_time))
        return vo, marker

    def test_prune_cache_groups_by_stem_respects_age_size_throttle_and_non_cache(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            cache = Path(ws) / "cache"
            cache.mkdir(mode=0o700)
            s_old = "a" * 64
            s_mixed = "b" * 64
            s_mid = "c" * 64
            s_new = "d" * 64

            vo_old, mk_old = self._write_group(cache, s_old, 200, age_seconds=10 * 86400)
            # Old .vo with fresh .verified-v3 stamp stays alive (newest member mtime governs group).
            vo_mix, mk_mix = self._write_group(cache, s_mixed, 200, age_seconds=10 * 86400, stamp_age=10)
            vo_mid, mk_mid = self._write_group(cache, s_mid, 300, age_seconds=100)
            vo_new, mk_new = self._write_group(cache, s_new, 300, age_seconds=5)
            session = cache / ".session-abc"
            session.mkdir()
            (session / "x.v").write_text("Goal True.\n")
            dead_auto = cache / ".session-dead-auto"
            dead_auto.mkdir()
            (dead_auto / "dead.v").write_bytes(b"d" * 17)
            ext_dir = Path(ws) / "external-target"
            ext_dir.mkdir()
            (ext_dir / "keep.txt").write_text("outside")
            session_link = cache / ".session-link"
            session_link.symlink_to(ext_dir)
            non_cache = cache / "not-a-hash.vo"
            non_cache.write_bytes(b"keep")

            session_fd = os.open(session, os.O_RDONLY | os.O_DIRECTORY)
            try:
                fcntl.flock(session_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)

                # Opportunistic prune removes expired stem group AND fresh unlocked dead session,
                # while keeping live locked session, symlinks, mixed/mid/new, and non-cache files.
                removed, nbytes = proof.prune_cache(cache, max_age_seconds=7 * 86400, max_bytes=10_000, target_bytes=5_000)
                self.assertEqual((removed, nbytes), (3, 249))
                self.assertFalse(vo_old.exists() or mk_old.exists())
                self.assertFalse(dead_auto.exists())
                self.assertTrue(session.is_dir() and (session / "x.v").is_file())
                self.assertTrue(session_link.is_symlink() and (ext_dir / "keep.txt").is_file())
                self.assertTrue(vo_mix.exists() and mk_mix.exists())
                self.assertTrue(vo_mid.exists() and mk_mid.exists())
                self.assertTrue(vo_new.exists() and mk_new.exists())
                self.assertTrue((cache / proof.PRUNE_STAMP_NAME).is_file())

                # Second opportunistic run within 1 hour is throttled even if a new expired group appears.
                s_old2 = "e" * 64
                vo_old2, mk_old2 = self._write_group(cache, s_old2, 100, age_seconds=10 * 86400)
                self.assertEqual(proof.prune_cache(cache, max_age_seconds=7 * 86400, max_bytes=10_000), (0, 0))
                self.assertTrue(vo_old2.exists())

                # Backdating .prune-stamp > 1 hour allows opportunistic prune to run again.
                stale = time.time() - 3700
                os.utime(cache / proof.PRUNE_STAMP_NAME, (stale, stale))
                removed2, _ = proof.prune_cache(cache, max_age_seconds=7 * 86400, max_bytes=10_000)
                self.assertEqual(removed2, 2)
                self.assertFalse(vo_old2.exists() or mk_old2.exists())

                # Forced age-bounded prune honors max_age_seconds for dead sessions too.
                dead_fresh = cache / ".session-dead-fresh"
                dead_fresh.mkdir()
                (dead_fresh / "f.v").write_bytes(b"f" * 11)
                dead_old = cache / ".session-dead-old"
                dead_old.mkdir()
                (dead_old / "o.v").write_bytes(b"o" * 13)
                old_ts = time.time() - 10 * 86400
                os.utime(dead_old, (old_ts, old_ts))

                # Size cap hysteresis: total is 232 + 332 + 332 = 896 <= max_bytes=900 -> no stem eviction,
                # only expired dead_old is swept (dead_fresh is skipped by max_age_seconds=7d).
                self.assertEqual(
                    proof.prune_cache(cache, max_age_seconds=7 * 86400, max_bytes=900, target_bytes=400, force=True),
                    (1, 13),
                )
                self.assertFalse(dead_old.exists())
                self.assertTrue(dead_fresh.is_dir())
                # Exceeding max_bytes=800 evicts oldest groups first (mid @100s, then mix @10s) until <= target_bytes=400.
                removed3, _ = proof.prune_cache(
                    cache, max_age_seconds=7 * 86400, max_bytes=800, target_bytes=400, force=True,
                )
                self.assertEqual(removed3, 4)
                self.assertFalse(vo_mid.exists() or mk_mid.exists())
                self.assertFalse(vo_mix.exists() or mk_mix.exists())
                self.assertTrue(vo_new.exists() and mk_new.exists())
                self.assertTrue(dead_fresh.is_dir())
                self.assertTrue(session.is_dir() and (session / "x.v").is_file())
                self.assertTrue(non_cache.is_file())

                # Empty dead session dir counts as 1 removed file on full clean, while concurrent unlink ENOENT is tolerated.
                dead_empty = cache / ".session-dead-empty"
                dead_empty.mkdir()
                orig_unlink = Path.unlink

                def flaky_unlink(self_path, *a, **kw):
                    if self_path.suffix == ".vo":
                        raise FileNotFoundError(self_path)
                    return orig_unlink(self_path, *a, **kw)

                with patch.object(Path, "unlink", flaky_unlink):
                    removed4, nbytes4 = proof.prune_cache(cache, max_age_seconds=0, force=True)
                self.assertEqual((removed4, nbytes4), (3, 43))
                self.assertFalse(mk_new.exists())
                self.assertFalse(dead_fresh.exists())
                self.assertFalse(dead_empty.exists())
                self.assertTrue(session.is_dir() and (session / "x.v").is_file())
                self.assertTrue(session_link.is_symlink() and (ext_dir / "keep.txt").is_file())
                self.assertTrue(non_cache.is_file())
                self.assertTrue(cache.is_dir())
            finally:
                os.close(session_fd)

    def test_cache_build_lock_wait_timeout_rebuild_bypass_and_prune_lock_dir(self):
        import threading

        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            cache = root / "cache"
            cache.mkdir(mode=0o700)
            src = Path("Example.v")
            (root / src).write_text("Theorem ok : True. exact I. Qed.\n")
            key = "f" * 64
            lock_dir = cache / proof.LOCK_DIR
            lock_dir.mkdir(mode=0o700)
            lock_file = lock_dir / f"{key}.lock"
            lock_file.touch()

            # cache_status never counts .locks/ entries as .vo objects.
            status = proof.cache_status(cache)
            self.assertEqual(status.vo_count, 0)
            self.assertEqual(status.vo_bytes, 0)

            def make_job(*, timeout: float | None = 0.2, rebuild: bool = False):
                args = types.SimpleNamespace(
                    mode="verify", root=root, maps=[], timeout=timeout, jobs=1, rebuild=rebuild,
                )
                return proof.Project(root, cache, args)

            # Holding flock on key.lock forces a waiting _build_one to time out cleanly.
            fd = os.open(lock_file, os.O_CREAT | os.O_RDWR, 0o600)
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                job_timeout = make_job(timeout=0.2)
                with self.assertRaises(diagnostics.RocqTimeout) as ctx:
                    job_timeout._build_one(src, key, audit_assumptions=False)
                self.assertEqual(str(ctx.exception), f"timeout after 0.2s waiting for cached build of {src}")

                # --rebuild bypasses the cache build lock and compiles directly.
                job_rebuild = make_job(timeout=0.2, rebuild=True)
                compiled = []

                def fake_compile(path, *, include_command=False):
                    compiled.append(path)
                    (root / path.with_suffix(".vo")).write_bytes(b"vo-data")
                    return diagnostics.Compilation(0, "", [])

                job_rebuild.compile = fake_compile
                elapsed = job_rebuild._build_one(src, key, audit_assumptions=False)
                self.assertIsNotNone(elapsed)
                self.assertEqual(compiled, [src])

                # Clear published files so a waiter blocks, then publish before releasing the lock:
                # waiter must re-check restore() and reuse without compiling.
                for p in cache.glob(f"{key}.*"):
                    p.unlink()
                (root / src.with_suffix(".vo")).unlink(missing_ok=True)

                job_wait = make_job(timeout=5.0)
                job_wait.compile = lambda *a, **kw: (_ for _ in ()).throw(AssertionError("must reuse cache"))
                result_box: list[object] = []

                def waiter():
                    try:
                        result_box.append(job_wait._build_one(src, key, audit_assumptions=True))
                    except BaseException as exc:
                        result_box.append(exc)

                t = threading.Thread(target=waiter)
                t.start()
                time.sleep(0.15)
                self.assertTrue(t.is_alive())
                vo_bytes = b"published-by-holder"
                (cache / f"{key}.vo").write_bytes(vo_bytes)
                (cache / f"{key}{proof.VERIFIED_SUFFIX}").write_bytes(proof.object_digest(cache / f"{key}.vo"))
                fcntl.flock(fd, fcntl.LOCK_UN)
                t.join(timeout=5.0)
                self.assertFalse(t.is_alive())
                self.assertEqual(result_box, [None])
                self.assertEqual((root / src.with_suffix(".vo")).read_bytes(), vo_bytes)
                self.assertTrue(lock_file.is_file())

                # Concurrent check publishing .compiled while verify waits on the lock -> verify promotes to .verified-v3.
                for p in cache.glob(f"{key}.*"):
                    p.unlink()
                (root / src.with_suffix(".vo")).unlink(missing_ok=True)
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                promote_box: list[object] = []

                def promote_waiter():
                    try:
                        promote_box.append(job_wait._build_one(src, key, audit_assumptions=True))
                    except BaseException as exc:
                        promote_box.append(exc)

                t2 = threading.Thread(target=promote_waiter)
                t2.start()
                time.sleep(0.15)
                self.assertTrue(t2.is_alive())
                compiled_bytes = b"published-by-check"
                (cache / f"{key}.vo").write_bytes(compiled_bytes)
                compiled_digest = proof.object_digest(cache / f"{key}.vo")
                (cache / f"{key}{proof.COMPILED_SUFFIX}").write_bytes(compiled_digest)
                fcntl.flock(fd, fcntl.LOCK_UN)
                t2.join(timeout=5.0)
                self.assertFalse(t2.is_alive())
                self.assertEqual(promote_box, [None])
                self.assertEqual((root / src.with_suffix(".vo")).read_bytes(), compiled_bytes)
                self.assertEqual((cache / f"{key}{proof.VERIFIED_SUFFIX}").read_bytes(), compiled_digest)

                # prune_cache removes old unlocked lock files while sparing locked ones.
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                old_lock = lock_dir / f"{'e' * 64}.lock"
                old_lock.touch()
                old_ts = time.time() - 10 * 86400
                os.utime(old_lock, (old_ts, old_ts))
                os.utime(lock_file, (old_ts, old_ts))
                proof.prune_cache(cache, max_age_seconds=7 * 86400, force=True)
                self.assertFalse(old_lock.exists())
                self.assertTrue(lock_file.is_file())
            finally:
                os.close(fd)

            proof.prune_cache(cache, max_age_seconds=0, force=True)
            self.assertFalse(lock_file.exists())


class ExplainBudgetAndSignatureUnitTest(unittest.TestCase):
    def _make_check_job(self, root: Path, *, timeout: float | None = 30.0, slow: int | None = 5):
        args = types.SimpleNamespace(
            mode="check", root=root, maps=[], file=Path("Example.v"),
            closed=[], closed_all=False, allow_axiom=[], allow_kernel_axiom=[],
            slow=slow, rebuild=False, timeout=timeout, jobs=1,
        )
        return proof.Project(root, root / "cache", args)

    def test_timeout_override_flows_through_run_query_and_query_each(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_check_job(root, timeout=30.0)
            seen: list[float | None] = []

            def fake_subproc(cmd, **kw):
                seen.append(kw["timeout"])
                marker = Path(cmd[-1]).stem
                out = (
                    f"{diagnostics.marker_text(marker)}\n"
                    "ok\n"
                )
                return subprocess.CompletedProcess(cmd, 0, stdout=out)

            with patch.object(subprocess, "run", side_effect=fake_subproc):
                job.query_each(Path("Example.v"), ["Show."])
                job.query_each(Path("Example.v"), ["Show."], timeout=7.5)
                job.query_each(Path("Example.v"), ["Show."], timeout=None)
            self.assertEqual(seen, [30.0, 7.5, None])

            with patch.object(
                subprocess, "run",
                side_effect=subprocess.TimeoutExpired(["rocq", "repl"], 7.5, output=b""),
            ):
                with self.assertRaises(diagnostics.RocqTimeout) as ctx:
                    job.query_each(Path("Example.v"), ["Show."], timeout=7.5)
            self.assertEqual(str(ctx.exception), "timeout after 7.5s while loading prefix Example.v")

    def test_check_kernel_timeout_label_single_vs_multi_module(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_check_job(root, timeout=12.0)
            with patch.object(
                subprocess, "run",
                side_effect=subprocess.TimeoutExpired(["rocq", "check"], 12.0, output=b""),
            ):
                with self.assertRaises(diagnostics.RocqTimeout) as single_ctx:
                    job.check_kernel([Path("A.v")])
                self.assertEqual(str(single_ctx.exception), "timeout after 12.0s: rocq check A.vo")

                with self.assertRaises(diagnostics.RocqTimeout) as multi_ctx:
                    job.check_kernel([Path("A.v"), Path("B.v"), Path("C.v")])
                self.assertEqual(str(multi_ctx.exception), "timeout after 12.0s: rocq check 3 modules")

    def test_check_explain_budget_skip_and_cap_paths(self):
        src_text = (
            "Definition helper (x : nat) : nat := x.\n"
            "Goal True.\n"
            "Proof.\n"
            "  exact (helper true).\n"
            "Qed.\n"
        )
        data = src_text.encode()
        def_end = src_text.index("Goal")
        goal_end = src_text.index("Proof.")
        proof_end = src_text.index("  exact")
        err_log = (
            'File "./Example.v", line 4, characters 16-20:\n'
            'Error:\n'
            'The term "true" has type "bool" while it is expected to have type "nat".\n'
        )
        timeout_log = (
            "last completed: Proof.\n"
            "timeout after 30.0s: rocq compile Example.v\n"
        )

        # (a) Slow non-timeout compile error near timeout or above 15s cap skips explain cleanly
        # while keeping source_hints, output.slow, and output.command intact.
        for label, limit, elapsed, prefix_secs, expected_err in (
            ("budget_below_1_5s", 12.0, 11.0, 0.2, "skipped: prefix took 0.2s (budget 1.0s)"),
            ("prefix_plus_startup_exceeds_75pct", 45.0, 42.0, 1.5, "skipped: prefix took 1.5s (budget 3.0s)"),
            ("non_timeout_15s_cap_skips_heavy_prefix", 120.0, 12.0, 11.0, "skipped: prefix took 11.0s (budget 15.0s)"),
        ):
            with self.subTest(case=label), tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
                root = Path(ws)
                target = Path("Example.v")
                (root / target).write_bytes(data)
                job = self._make_check_job(root, timeout=limit, slow=5)
                now = [100.0]
                spans = [
                    diagnostics.Sentence(0, def_end, 0.05),
                    diagnostics.Sentence(def_end, goal_end, 0.05),
                    diagnostics.Sentence(goal_end, proof_end, prefix_secs - 0.1),
                ]

                def fake_compile(_target):
                    now[0] += elapsed
                    return diagnostics.Compilation(1, err_log, spans, timeout=False)

                called = []
                job.compile_check = fake_compile
                job.query_each = lambda *a, **kw: called.append((a, kw))
                report = diagnostics.Report("check", str(target), profile={})
                with patch.object(proof.time, "monotonic", side_effect=lambda: now[0]):
                    with self.assertRaises(diagnostics.ProofError):
                        job.check(target, data, [target], report)
                self.assertEqual(called, [])
                self.assertEqual(report.explanation_error, expected_err)
                self.assertTrue(report.slow)
                self.assertEqual(report.command, "exact (helper true).")
                self.assertIn("Example.helper", report.diagnostics[-1].get("signature", ""))

        # (a2) Non-timeout error with abundant remaining time caps explain_timeout at 15.0s.
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            target = Path("Example.v")
            (root / target).write_bytes(data)
            job = self._make_check_job(root, timeout=120.0, slow=5)
            now = [100.0]
            spans = [
                diagnostics.Sentence(0, def_end, 0.2),
                diagnostics.Sentence(def_end, goal_end, 0.2),
                diagnostics.Sentence(goal_end, proof_end, 0.6),
            ]
            seen_timeouts: list[float | None] = []

            def fake_compile_ok(_target):
                now[0] += 5.0
                return diagnostics.Compilation(1, err_log, spans, timeout=False)

            def fake_query_err(_target, commands, timeout=None):
                seen_timeouts.append(timeout)
                return ["Unnamed_thm", "1 goal\n\n============================\nTrue"]

            job.compile_check = fake_compile_ok
            job.query_each = fake_query_err
            report = diagnostics.Report("check", str(target), profile={})
            with patch.object(proof.time, "monotonic", side_effect=lambda: now[0]):
                with self.assertRaises(diagnostics.ProofError):
                    job.check(target, data, [target], report)
            self.assertEqual(seen_timeouts, [15.0])
            self.assertIsNone(report.explanation_error)
            self.assertIn("True", report.goals or "")

        # (b) Compile timeout skips explain when budget < 1.5s or (prefix_time + 1.0) >= budget * 0.75.
        for label, limit, prefix_secs, expected_err in (
            ("timeout_startup_margin_skip", 30.0, 3.0, "skipped: prefix took 3.0s (budget 5.0s)"),
            ("timeout_budget_below_1_5s", 4.0, 0.2, "skipped: prefix took 0.2s (budget 1.0s)"),
        ):
            with self.subTest(case=label), tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
                root = Path(ws)
                target = Path("Example.v")
                (root / target).write_bytes(data)
                job = self._make_check_job(root, timeout=limit, slow=5)
                spans = [
                    diagnostics.Sentence(0, def_end, 0.05),
                    diagnostics.Sentence(def_end, goal_end, 0.05),
                    diagnostics.Sentence(goal_end, proof_end, prefix_secs - 0.1),
                ]
                called = []
                job.compile_check = lambda _t: diagnostics.Compilation(124, timeout_log, spans, timeout=True)
                job.query_each = lambda *a, **kw: called.append((a, kw))
                report = diagnostics.Report("check", str(target), profile={})
                with self.assertRaises(diagnostics.ProofError):
                    job.check(target, data, [target], report)
                self.assertEqual(called, [])
                self.assertEqual(report.explanation_error, expected_err)
                self.assertTrue(report.slow)
                self.assertEqual(report.command, "exact (helper true).")

        # (c) Compile timeout with fast prefix runs explain with timeout capped at min(timeout * 0.25, 5.0s)
        # and recovers goals; unlimited timeout (None) stays unlimited even with a slow prefix.
        for label, limit, prefix_secs, expected_timeout in (
            ("capped_at_5s_with_margin", 30.0, 1.5, 5.0),
            ("respects_quarter_timeout", 12.0, 0.5, 3.0),
            ("unlimited_never_skips", None, 50.0, None),
        ):
            with self.subTest(case=label), tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
                root = Path(ws)
                target = Path("Example.v")
                (root / target).write_bytes(data)
                job = self._make_check_job(root, timeout=limit, slow=5)
                spans = [
                    diagnostics.Sentence(0, def_end, 0.05),
                    diagnostics.Sentence(def_end, goal_end, 0.05),
                    diagnostics.Sentence(goal_end, proof_end, prefix_secs - 0.1),
                ]
                seen_timeouts = []

                def fake_query_each(_target, commands, timeout=None):
                    seen_timeouts.append(timeout)
                    self.assertEqual(commands, ["Show Conjectures.", "Show."])
                    return ["Unnamed_thm", "1 goal\n\n============================\nTrue"]

                job.compile_check = lambda _t: diagnostics.Compilation(124, timeout_log, spans, timeout=True)
                job.query_each = fake_query_each
                report = diagnostics.Report("check", str(target), profile={})
                with self.assertRaises(diagnostics.ProofError):
                    job.check(target, data, [target], report)
                self.assertEqual(seen_timeouts, [expected_timeout])
                self.assertIsNone(report.explanation_error)
                self.assertIn("True", report.goals or "")

    def test_extract_requires_handles_comments_strings_and_malformed_inputs(self):
        commands = [
            "(* From Fake Require Import Commented. *) From Demo Require Import FileB. Check FileB.val.",
            'Check "Require Import InString.". Time From Demo.Sub Require Export FileC(x) FileD.',
            "Require Import -(coercions) Demo.FileE.",
            "Require NoSuchMod.",
            "From Demo Require Import.",
            "Require Export.",
            'Require "bad".',
            "Import LocalMod.",
        ]
        self.assertEqual(
            proof._extract_requires(commands),
            [
                "From Demo Require Import FileB.",
                "From Demo.Sub Require Export FileC(x) FileD.",
                "Require Import -(coercions) Demo.FileE.",
                "Require NoSuchMod.",
            ],
        )

    def test_compact_signature_and_explain_keep_type_under_bounded(self):
        # Short universe lists stay verbatim; >4 names or >40 chars collapse to @{...}.
        short = "small@{u u0} : forall A : Type, A -> A"
        four = "four@{u u0 u1 u2} : nat"
        five = "five@{u u0 u1 u2 u3} : nat"
        wide = "wide@{VeryLongModuleName.universe_alpha VeryLongModuleName.universe_beta} : nat"
        self.assertIs(diagnostics.compact_signature, recovery.compact_signature)
        self.assertEqual(recovery.compact_signature(short), short)
        self.assertEqual(recovery.compact_signature(four), four)
        self.assertEqual(recovery.compact_signature(five), "five@{...} : nat")
        self.assertEqual(recovery.compact_signature(wide), "wide@{...} : nat")

        # 230 wrapped universe variables (1400+ chars) would otherwise completely erase the type in bounded().
        univs = " ".join(["u", *(f"u{i}" for i in range(229))])
        wrapped = "\n".join(univs[i:i + 72] for i in range(0, len(univs), 72))
        huge_about = (
            f"big@{{{wrapped}}} :\n"
            "forall (A : Type) (x : A), A = x\n\n"
            "big is universe polymorphic\n"
            "Arguments big A%_type_scope x\n"
            "Expands to: Constant HoTT.big\n"
        )
        compacted = recovery.compact_signature(huge_about)
        self.assertIn("big@{...} :\nforall (A : Type) (x : A), A = x", compacted)
        self.assertNotIn("u200", compacted)
        bounded_sig = diagnostics.bounded("signature: " + compacted)
        self.assertIn("big@{...} :\nforall (A : Type) (x : A), A = x", bounded_sig)

        # End-to-end through explain() + Report.emit() verifies the emitted signature keeps the type.
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            target = Path("Example.v")
            data = b"Definition bad := big true.\n"
            (root / target).write_bytes(data)
            job = self._make_check_job(root, timeout=30.0, slow=None)
            job.query_each = lambda _target, commands, timeout=None: [huge_about]
            report = diagnostics.Report("check", str(target), error=f"{target}:1:18: check failed")
            report.diagnostics.append({
                "severity": "error",
                "start": "1:18",
                "message": 'Error: Illegal application: The term "big" of type ... cannot be applied.',
            })
            result = diagnostics.Compilation(1, report.diagnostics[0]["message"], [], timeout=False)
            recovery.explain(job, target, [target], data, 0, result, report)
            err_buf = io.StringIO()
            with patch.object(sys, "stderr", err_buf):
                report.emit()
            rendered = err_buf.getvalue()
            self.assertIn("signature: big@{...} :", rendered)
            self.assertIn("forall (A : Type) (x : A), A = x", rendered)
            self.assertNotIn("u200", rendered)


if __name__ == "__main__":
    unittest.main()
