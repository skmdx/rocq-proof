"""Project-wide dependency scheduling, cache provenance and source search."""

import importlib
import sys
import unittest
from unittest.mock import patch

from proof_cli import ProofCLI, TOOL

with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
    recovery = importlib.import_module("rocq_recovery")
    source = importlib.import_module("rocq_source")


class GraphTest(ProofCLI):
    def test_dependents_verify_downstream_closure_and_skip_unrelated_failures(self):
        (self.root / "Base.v").write_text("Definition value := 1.\n")
        (self.root / "Middle.v").write_text("Require Export Base.\n")
        (self.root / "Side.v").write_text("Require Import Base. Definition copy := value.\n")
        (self.root / "Excluded.v").write_text("Require Import Missing. Axiom unrelated : False.\n")
        self.file.write_text("Require Import Middle. Theorem one : value = 1. reflexivity. Qed.\n")
        args = ("verify", "--dependents", "Base.v", "-j", "2")
        out = self.invoke(*args, "--closed", "Example.v", "--export-vo", "objects")
        self.assertIn("verified 4 modules", out)
        self.assertIn("closed assumptions verified: 1", out)
        self.assertEqual({p.stem for p in (self.root / "objects").glob("*.vo")},
                         {"Base", "Middle", "Side", "Example"})
        (self.root / "Base.v").write_text("Definition value := 2.\n")
        failed = self.invoke(*args, ok=False)
        self.assertIn("module Example.v failed", failed)
        self.assertIn("1 failed, 0 blocked, 3 built", failed)
        self.assertNotIn("Excluded", failed)

    def test_dependent_seeds_discover_the_nested_project_and_repeat(self):
        sub = self.root / "project"
        sub.mkdir()
        (sub / "_CoqProject").write_text("-Q . Inner\n")
        for name in ("First", "Second", "Third", "Extra"):
            (sub / f"{name}.v").write_text("Goal True. exact I. Qed.\n")
        out = self.invoke("verify", "--dependents", str(sub / "First.v"), "project/Second.v",
                          "--dependents", "project/Third.v", "project/First.v")
        self.assertIn("verified 3 modules", out)
        self.assertNotIn("rocq check", out)
        out = self.invoke("verify", "--root", "project", "--dependents", "First.v")
        self.assertIn("1 cached", out)
        for src in ("Unknown.v", "../First.v"):
            self.invoke("verify", "--root", "project", "--dependents", src, ok=False)

    def test_full_verification_rejects_cached_postulates_and_bypasses(self):
        (self.root / "Base.v").write_text("(* header *)\n  Axiom missing : False.\n")
        self.file.write_text("Require Import Base. Definition bad := missing.\n")
        self.assertIn("2 built", self.invoke("verify", "Example.v"))
        self.assertIn("2 cached", self.invoke("verify", "Example.v"))
        out = self.invoke("verify", ok=False)
        self.assertIn("POSTULATE Base.v:2", out)
        self.assertNotIn("verified", out)
        self.file.write_text("Time Unset Guard Checking.\n")
        self.assertIn("BYPASS Example.v", self.invoke("verify", ok=False))
        self.file.write_text("(* Axiom ignored : False. Print Assumptions I. *) Definition ok := I.\n")
        self.invoke("verify", "Example.v")

    def test_legacy_stamp_cannot_satisfy_verify_and_print_assumptions_always_rejected(self):
        self.file.write_text("Axiom missing : False. Theorem bad : False. exact missing. Qed.\n")
        self.invoke("check", "Example.v")
        obj, = self.tmpdir.glob("*/*.vo")
        obj.with_suffix(".compiled").unlink()
        obj.with_suffix(".verified-v2").write_text("ok\n")
        out = self.invoke("verify", "Example.v")
        self.assertIn("1 built, 0 cached", out)
        self.assertIn("0 built, 1 cached", self.invoke("verify", "Example.v"))
        closed = self.invoke("verify", "Example.v", "--closed", "bad", ok=False)
        self.assertIn("Example.missing", closed)
        # Even a cached .verified-v3 stamp cannot bypass manual Print Assumptions rejection.
        self.file.write_text("Print Assumptions I.\n")
        self.invoke("check", "Example.v")
        pa_obj = max(self.tmpdir.glob("*/*.vo"), key=lambda p: p.stat().st_mtime_ns)
        pa_obj.with_suffix(".verified-v3").write_bytes(pa_obj.with_suffix(".compiled").read_bytes())
        rejected = self.invoke("verify", "Example.v", ok=False)
        self.assertIn("manual Print Assumptions in source is forbidden (use --closed)", rejected)

    def test_verify_promotes_compiled_cache_from_check(self):
        import os

        (self.root / "Base.v").write_text("Definition base_n := 1.\n")
        (self.root / "Mid.v").write_text("Require Import Base.\nDefinition mid_n := base_n + 1.\n")
        (self.root / "Top.v").write_text(
            "Require Import Mid.\nTheorem top_ok : mid_n = 2. reflexivity. Qed.\n"
        )
        self.invoke("check", "Top.v")
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        compiled_stamps = sorted(cache.glob("*.compiled"))
        self.assertEqual(len(compiled_stamps), 3)
        self.assertEqual(list(cache.glob("*.verified-v3")), [])

        # Immediate verify promotes all .compiled entries to .verified-v3 without recompiling
        # while still executing rocq check and --closed-all.
        verified = self.invoke("verify", "Top.v", "--closed-all")
        self.assertIn("verified 3 modules: 0 built, 3 cached", verified)
        self.assertIn("rocq check succeeded (axioms: <none>)", verified)
        self.assertIn("closed assumptions verified:", verified)
        verified_stamps = sorted(cache.glob("*.verified-v3"))
        self.assertEqual(len(verified_stamps), 3)
        for stamp in verified_stamps:
            self.assertEqual(stamp.read_bytes(), stamp.with_suffix(".compiled").read_bytes())

        # Modifying only Top.v rebuilds only Top.v and reuses Base.v + Mid.v.
        (self.root / "Top.v").write_text(
            "Require Import Mid.\nTheorem top_ok : mid_n = 2. reflexivity. Qed.\n"
            "Theorem top_ok2 : True. exact I. Qed.\n"
        )
        partial = self.invoke("verify", "Top.v", "--closed-all")
        self.assertIn("verified 3 modules: 1 built, 2 cached", partial)

        # Corrupting a .compiled object prevents promotion and forces a clean rebuild.
        (self.root / "Top.v").write_text(
            "Require Import Mid.\nTheorem top_ok : mid_n = 2. reflexivity. Qed.\n"
            "Theorem top_ok3 : True. exact I. Qed.\n"
        )
        self.invoke("check", "Top.v")
        newest_vo = max(cache.glob("*.vo"), key=lambda p: p.stat().st_mtime_ns)
        self.assertFalse(newest_vo.with_suffix(".verified-v3").exists())
        newest_vo.write_bytes(b"corrupted-vo-bytes")
        rebuilt_corrupt = self.invoke("verify", "Top.v")
        self.assertIn("verified 3 modules: 1 built, 2 cached", rebuilt_corrupt)

        # --rebuild always recompiles even when .compiled and .verified-v3 stamps exist.
        rebuilt_all = self.invoke("verify", "Top.v", "--rebuild", "--closed-all")
        self.assertIn("verified 3 modules: 3 built, 0 cached", rebuilt_all)

        # Source containing Print Assumptions is never promoted from .compiled to .verified-v3.
        (self.root / "BadPA.v").write_text("Print Assumptions I.\n")
        self.invoke("check", "BadPA.v")
        pa_vo = max(cache.glob("*.vo"), key=lambda p: p.stat().st_mtime_ns)
        self.assertTrue(pa_vo.with_suffix(".compiled").is_file())
        self.assertFalse(pa_vo.with_suffix(".verified-v3").exists())
        rejected = self.invoke("verify", "BadPA.v", ok=False)
        self.assertIn("manual Print Assumptions in source is forbidden (use --closed)", rejected)
        self.assertFalse(pa_vo.with_suffix(".verified-v3").exists())

        # Kernel and --closed checks still reject axioms after .compiled -> .verified-v3 promotion.
        (self.root / "Ax.v").write_text("Axiom leak : False.\nTheorem bad : False. exact leak. Qed.\n")
        self.invoke("check", "Ax.v")
        ax_kernel = self.invoke("verify", "Ax.v", "--closed", "bad", ok=False)
        self.assertIn("Ax.leak", ax_kernel)
        ax_closed = self.invoke("verify", "Ax.v", "--allow-kernel-axiom", "Ax.leak", "--closed", "bad", ok=False)
        self.assertIn("Ax.leak", ax_closed)

    def test_verification_matches_the_exact_cached_object(self):
        self.file.write_text("Theorem ok : True. exact I. Qed.\n")
        self.invoke("verify", "--closed", "Example.v")
        obj, = self.tmpdir.glob("*/*.vo")
        obj.write_bytes(b"replaced object")
        self.assertIn("1 built", self.invoke("verify", "--closed", "Example.v"))
        self.assertIn("1 cached", self.invoke("verify", "--closed", "Example.v"))

    def test_reuse_recompiles_corrupt_or_unattested_objects(self):
        self.file.write_text("Definition x := 1.\n")
        args = ("check", "Example.v")
        self.assertNotIn("reused target", self.invoke(*args))
        obj, = self.tmpdir.glob("*/*.vo")
        obj.write_bytes(b"broken")
        self.assertNotIn("reused target", self.invoke(*args))
        self.assertIn("reused target", self.invoke(*args))
        obj.with_suffix(".compiled").unlink()
        self.assertNotIn("reused target", self.invoke(*args))
        self.assertIn("reused target", self.invoke(*args))

    def test_reuse_requires_unchanged_target_and_dependencies(self):
        base = self.root / "Base.v"
        base.write_text("Definition x := 1.\n")
        self.file.write_text("Require Import Base. Lemma one : x = 1. reflexivity. Qed.\n")
        args = ("check", "Example.v")
        self.assertNotIn("reused target", self.invoke(*args))
        self.assertIn("reused target", self.invoke(*args))
        for options in (("--slow",), ("--closed", "one"), ("--rebuild",)):
            with self.subTest(options=options):
                self.assertNotIn("reused target", self.invoke(*args, *options))
        self.invoke(*args, "--closed", "unknown", ok=False)
        base.write_text("Definition x := 2.\n")
        self.invoke(*args, ok=False)
        self.file.write_text("Require Import Base. Definition two := x.\n")
        self.invoke("verify")
        self.assertIn("reused target", self.invoke(*args))
        self.file.write_text("Require Import Base. Definition invalid : False := x.\n")
        self.invoke(*args, ok=False)

    def test_keep_going_blocks_only_descendants_and_bounds_output(self):
        (self.root / "Bad.v").write_text("Definition nope : False := I.\n")
        (self.root / "Other.v").write_text("Require Import Missing.\n")
        (self.root / "Child.v").write_text("Require Import Bad.\n")
        (self.root / "Grandchild.v").write_text("Require Import Child.\n")
        (self.root / "Good.v").write_text("Definition x := 1.\n")
        self.file.write_text("Require Import Good. Definition y := x.\n")
        args = ("verify", "-j", "2", "--export-vo", "out")
        out = self.invoke(*args, ok=False)
        self.assertIn("module Bad.v failed", out)
        self.assertIn("module Other.v failed", out)
        self.assertIn("BLOCKED Child.v by Bad.v", out)
        self.assertIn("BLOCKED Grandchild.v by Child.v", out)
        self.assertIn("2 failed, 2 blocked, 2 built", out)
        self.assertNotIn("rocq check succeeded", out)
        self.assertFalse((self.root / "out").exists())
        for i in range(10):
            (self.root / f"Fail{i}.v").write_text("Definition bad : True := O.\n")
        limited = self.invoke(*args, ok=False)
        self.assertEqual(limited.count(".v failed"), 10)
        self.assertIn("12 failed, 2 blocked, 0 built, 2 cached", limited)
        serial = self.invoke("verify", "-j", "1", "Bad.v", "Other.v", "Child.v", ok=False)
        self.assertIn("2 failed, 1 blocked", serial)

    def test_external_vo_rebuild_invalidates_cache(self):
        import subprocess

        ext = self.root / "ext"
        ext.mkdir()
        ext_src = ext / "ExtBase.v"

        def build_ext(chosen: str) -> None:
            ext_src.write_text(
                'Declare ML Module "rocq-runtime.plugins.ltac".\n'
                'Global Set Default Proof Mode "Classic".\n'
                "Inductive Tag : Type := c1 : Tag | c2 : Tag.\n"
                "Inductive paths {A : Type} (a : A) : forall _ : A, Type := idpath : paths a a.\n"
                f"Definition chosen : Tag := {chosen}.\n"
            )
            subprocess.run(
                ["rocq", "compile", "-q", "-Q", str(ext), "ExtLib",
                 "-noinit", "-indices-matter", str(ext_src)],
                check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )

        build_ext("c1")
        proj = self.root / "proj"
        proj.mkdir()
        (proj / "_CoqProject").write_text(
            "-Q . Demo\n"
            "-Q ../ext ExtLib\n"
            "-arg -noinit\n"
            "-arg -indices-matter\n"
        )
        (proj / "Dep.v").write_text("From ExtLib Require Export ExtBase.\nDefinition alias := chosen.\n")
        main = proj / "Main.v"
        main.write_text(
            "From Demo Require Import Dep.\n"
            "Theorem ok : paths alias c1. Proof. exact (idpath c1). Qed.\n"
        )
        first = self.invoke("verify", "--root", str(proj))
        self.assertIn("2 built, 0 cached", first)
        second = self.invoke("verify", "--root", str(proj))
        self.assertIn("0 built, 2 cached", second)

        # Rebuild external .vo with changed definition; local cache must invalidate.
        build_ext("c2")
        failed = self.invoke("verify", "--root", str(proj), ok=False)
        self.assertIn("module Main.v failed", failed)
        self.assertIn("1 built, 0 cached", failed)

        main.write_text(
            "From Demo Require Import Dep.\n"
            "Theorem ok : paths alias c2. Proof. exact (idpath c2). Qed.\n"
        )
        rebuilt = self.invoke("verify", "--root", str(proj))
        self.assertIn("1 built, 1 cached", rebuilt)
        self.assertIn("rocq check succeeded (axioms: <none>)", rebuilt)
        self.assertEqual(list(proj.glob("*.vo")), [])

        # Changing compiler flags also invalidates cache keys.
        changed_flags = self.invoke("verify", "--root", str(proj), "--arg", "-w", "--arg", "-all")
        self.assertIn("2 built, 0 cached", changed_flags)

    def test_verify_closed_all_file_dir_constructs_and_cache_hits(self):
        import importlib
        import os
        import sys
        import tempfile
        from pathlib import Path
        from unittest.mock import patch
        from proof_cli import TOOL

        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")

        (self.root / "_CoqProject").write_text("-Q theories Demo\n")
        core = self.root / "theories" / "Core"
        extra = self.root / "theories" / "Extra"
        empty = self.root / "theories" / "Empty"
        for folder in (core, extra, empty):
            folder.mkdir(parents=True)
        (core / "Rich.v").write_text(
            "Definition pub_def := 1.\n"
            "Local Definition loc_def := 2.\n"
            "Lemma pub_lem : pub_def = 1. reflexivity. Qed.\n"
            "Local Lemma loc_lem : loc_def = 2. reflexivity. Qed.\n"
            "Theorem pub_thm : True. exact I. Qed.\n"
            "Inductive MyInd : Set := C1 : MyInd | C2 : nat -> MyInd.\n"
            "Record MyRec := { f1 : nat; f2 : bool }.\n"
            "Class MyClass (A : Type) := { op : A -> A }.\n"
            "#[local] Instance loc_inst : MyClass nat := { op := fun x => x }.\n"
            "Notation \"x +++ y\" := (x + y) (at level 50).\n"
            "Notation my_abbr := pub_def.\n"
            "Ltac my_tac := reflexivity.\n"
            "Definition Private_helper := 3.\n"
            "Section Sec.\n"
            "  Variable x : nat.\n"
            "  Let y := x + 1.\n"
            "  Local Lemma sec_loc_lem : y = x + 1. reflexivity. Qed.\n"
            "End Sec.\n"
            "Module Inner.\n"
            "  Definition in_def := 4.\n"
            "  Local Lemma in_loc_lem : in_def = 4. reflexivity. Qed.\n"
            "End Inner.\n"
            "Module Type Sig.\n"
            "  Definition spec : nat := 0.\n"
            "End Sig.\n"
        )
        (core / "Helper.v").write_text(
            "From Demo.Core Require Import Rich.\n"
            "Definition helper_val := pub_def + Inner.in_def.\n"
            "Local Lemma helper_lem : helper_val = 5. reflexivity. Qed.\n"
        )
        # Same-basename module in another subdir also checks Search prefix disambiguation.
        (extra / "Helper.v").write_text(
            "Definition helper_val := 99.\n"
            "Theorem other_thm : helper_val = 99. reflexivity. Qed.\n"
        )

        # Verify --closed-all FILE.v builds and checks all declarations on first run.
        first = self.invoke("verify", "--closed-all", "theories/Core/Rich.v")
        self.assertIn("rocq check succeeded (axioms: <none>)", first)
        self.assertIn("3 built, 0 cached", first)
        self.assertIn("closed assumptions verified:", first)
        self.assertIn("declarations (axioms: <none>)", first)
        first_line = next(line for line in first.splitlines() if "closed assumptions verified:" in line)

        # Cache hit run (0 built, 3 cached, no .glob files) verifies the exact same declaration count.
        cached_file = self.invoke("verify", "--closed-all", "theories/Core/Rich.v")
        self.assertIn("0 built, 3 cached", cached_file)
        self.assertIn(first_line, cached_file)

        # Directly confirm all expected declaration kinds were collected on a cache-hit workspace.
        args = proof.arguments(["verify", "--root", str(self.root), "--closed-all", "theories/Core/Rich.v"])
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        with tempfile.TemporaryDirectory(dir=self.tmpdir) as ws:
            tree = Path(ws)
            staged = proof.stage(args.root, tree, args.maps)
            job = proof.Project(tree, cache, args)
            graph = job.dependencies(staged)
            job.build_graph(graph, audit_assumptions=True)
            self.assertEqual((job.built, job.reused), (0, 3))
            self.assertEqual(list(tree.rglob("*.glob")), [])
            collected = job.all_declarations([Path("theories/Core/Rich.v")])[Path("theories/Core/Rich.v")]
            for expected in (
                "Demo.Core.Rich.pub_def",
                "Demo.Core.Rich.loc_def",
                "Demo.Core.Rich.pub_lem",
                "Demo.Core.Rich.loc_lem",
                "Demo.Core.Rich.pub_thm",
                "Demo.Core.Rich.MyInd",
                "Demo.Core.Rich.C1",
                "Demo.Core.Rich.C2",
                "Demo.Core.Rich.MyInd_rect",
                "Demo.Core.Rich.MyRec",
                "Demo.Core.Rich.Build_MyRec",
                "Demo.Core.Rich.f1",
                "Demo.Core.Rich.f2",
                "Demo.Core.Rich.loc_inst",
                "Demo.Core.Rich.Private_helper",
                "Demo.Core.Rich.sec_loc_lem",
                "Demo.Core.Rich.Inner.in_def",
                "Demo.Core.Rich.Inner.in_loc_lem",
            ):
                self.assertIn(expected, collected)
            for excluded in ("my_abbr", "my_tac", "Sig.spec"):
                self.assertFalse(any(excluded in name for name in collected), collected)

        # Verify --closed-all DIR resolves to all verified files under that directory on cache hit.
        dir_out = self.invoke("verify", "--closed-all", "theories/Core")
        self.assertIn("0 built, 3 cached", dir_out)
        self.assertIn("declarations (axioms: <none>)", dir_out)
        rich_count = int(first_line.split(":")[1].split()[0])
        dir_line = next(line for line in dir_out.splitlines() if "closed assumptions verified:" in line)
        dir_count = int(dir_line.split(":")[1].split()[0])
        self.assertEqual(dir_count, rich_count + 2)

        # Whole-directory --closed-all theories handles same-basename modules (Core/Helper.v and Extra/Helper.v).
        all_dir = self.invoke("verify", "--closed-all", "theories")
        self.assertIn("0 built, 3 cached", all_dir)
        self.assertIn(f"closed assumptions verified: {dir_count + 2} declarations (axioms: <none>)", all_dir)

        # Bare verify --closed-all audits the whole project without needing `.`.
        whole = self.invoke("verify", "--closed-all")
        self.assertIn("0 built, 3 cached", whole)
        self.assertIn(f"closed assumptions verified: {dir_count + 2} declarations (axioms: <none>)", whole)

        # Scoped verify FILE.v --closed-all audits only the selected target.
        scoped_rich = self.invoke("verify", "theories/Core/Rich.v", "--closed-all")
        self.assertIn("verified 1 modules: 0 built, 1 cached", scoped_rich)
        self.assertIn(first_line, scoped_rich)

        # Scoped verify --dependents FILE.v --closed-all audits target + dependents in either flag order.
        for argv in (
            ("verify", "--dependents", "theories/Core/Rich.v", "--closed-all"),
            ("verify", "--closed-all", "--dependents", "theories/Core/Rich.v"),
        ):
            with self.subTest(argv=argv):
                dep_out = self.invoke(*argv)
                self.assertIn("verified 2 modules: 0 built, 2 cached", dep_out)
                self.assertIn(f"closed assumptions verified: {dir_count} declarations (axioms: <none>)", dep_out)

        # Combining --closed-all DIR with --closed FILE.v verifies both together.
        combined = self.invoke(
            "verify", "--closed-all", "theories/Core", "--closed", "theories/Extra/Helper.v",
        )
        self.assertIn(f"closed assumptions verified: {dir_count + 1} declarations (axioms: <none>)", combined)

        # Empty directory and out-of-graph targets fail cleanly.
        self.assertIn(
            "--closed-all theories/Empty: no .v files in the verified graph",
            self.invoke("verify", "--closed-all", "theories/Empty", ok=False),
        )
        self.assertIn(
            "--closed-all theories/Extra: no .v files in the verified graph",
            self.invoke("verify", "theories/Core/Helper.v", "--closed-all", "theories/Extra", ok=False),
        )
        self.assertIn(
            "--closed-all theories/Extra/Helper.v: expected a .v file in the verified graph",
            self.invoke("verify", "theories/Core/Helper.v", "--closed-all", "theories/Extra/Helper.v", ok=False),
        )

        # Notation-only file with 0 kernel declarations fails with the expected error.
        (extra / "NotationsOnly.v").write_text('Notation "x ### y" := (x + y) (at level 50).\n')
        self.assertIn(
            "--closed-all theories/Extra/NotationsOnly.v: no declarations found",
            self.invoke("verify", "theories/Extra/NotationsOnly.v", "--closed-all", "theories/Extra/NotationsOnly.v", ok=False),
        )

    def test_concurrent_shared_cache_single_flight_build_lock(self):
        import os
        import subprocess
        import tempfile
        from pathlib import Path

        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")

        slow = self.root / "Slow.v"
        slow.write_text("Theorem slow_ok : True. Proof. do 3000000 idtac. exact I. Qed.\n")
        with (
            tempfile.TemporaryDirectory(dir=self.root) as scratch1,
            tempfile.TemporaryDirectory(dir=self.root) as scratch2,
        ):
            p1 = subprocess.Popen(
                [sys.executable, TOOL, "verify", "Slow.v"],
                cwd=self.root,
                env=dict(self.env, SCRATCH_DIR=scratch1),
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            p2 = subprocess.Popen(
                [sys.executable, TOOL, "verify", "Slow.v"],
                cwd=self.root,
                env=dict(self.env, SCRATCH_DIR=scratch2),
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            out1, _ = p1.communicate(timeout=60)
            out2, _ = p2.communicate(timeout=60)
            self.assertEqual(p1.returncode, 0, out1)
            self.assertEqual(p2.returncode, 0, out2)
            self.assertEqual(list(Path(scratch1).iterdir()), [])
            self.assertEqual(list(Path(scratch2).iterdir()), [])

        outputs = [out1, out2]
        built_counts = sum("1 built, 0 cached" in out for out in outputs)
        cached_counts = sum("0 built, 1 cached" in out for out in outputs)
        self.assertEqual((built_counts, cached_counts), (1, 1), outputs)

        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        lock_files = list((cache / proof.LOCK_DIR).glob("*.lock"))
        self.assertEqual(len(lock_files), 1)
        status = proof.cache_status(cache)
        self.assertEqual(status.vo_count, 1)

    def test_closed_all_excludes_external_module_aliases_and_retains_functors_and_sealed(self):
        import os
        import tempfile
        from pathlib import Path

        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            proof = importlib.import_module("rocq_proof")

        (self.root / "_CoqProject").write_text("-Q theories Demo\n")
        theories = self.root / "theories"
        theories.mkdir()
        (theories / "Other.v").write_text(
            "Axiom ext_ax : nat.\n"
            "Module Type Sig.\n"
            "  Parameter p : nat.\n"
            "End Sig.\n"
            "Module Impl.\n"
            "  Definition p := 1.\n"
            "  Definition uses_ax := ext_ax.\n"
            "  Inductive OInd := oc1 | oc2.\n"
            "  Record ORec := { of1 : nat }.\n"
            "  #[projections(primitive)] Record OPRec := { opf1 : nat }.\n"
            "End Impl.\n"
            "Module Fun (X : Sig).\n"
            "  Definition fx := X.p.\n"
            "  Inductive FInd := fc1.\n"
            "End Fun.\n"
            "Module BadFun (X : Sig).\n"
            "  Definition bad_fx := ext_ax + X.p.\n"
            "End BadFun.\n"
            "Module BadImpl.\n"
            "  Definition p := ext_ax.\n"
            "End BadImpl.\n"
        )
        (theories / "Main.v").write_text(
            "From Demo Require Other.\n"
            "Module Orig.\n"
            "  Definition x := 1.\n"
            "  Inductive LInd := lc1.\n"
            "  Record LRec := { lf1 : nat }.\n"
            "End Orig.\n"
            "Module LocalAlias := Orig.\n"
            "Include Orig.\n"
            "Module ExtAlias := Other.Impl.\n"
            "Include Other.Impl.\n"
            "Module Arg.\n"
            "  Definition p := 2.\n"
            "End Arg.\n"
            "Module FunApp := Other.Fun Arg.\n"
            "Module Sealed : Other.Sig with Definition p := 1 := Other.Impl.\n"
            "Definition use_alias := ExtAlias.p + Orig.x.\n"
        )

        allow_kernel = ("--allow-kernel-axiom", "Demo.Other.ext_ax")
        # External pure aliases (Module ExtAlias := Other.Impl. and Include Other.Impl.) must be excluded,
        # so Main.v passes --closed-all with zero axioms even though Other.Impl.uses_ax depends on ext_ax.
        scoped = self.invoke("verify", "theories/Main.v", "--closed-all", *allow_kernel)
        self.assertIn("closed assumptions verified:", scoped)
        self.assertIn("declarations (axioms: <none>)", scoped)

        chk = self.invoke("check", "theories/Main.v", "--closed-all", *allow_kernel)
        self.assertIn("closed assumptions verified:", chk)
        self.assertIn("declarations (axioms: <none>)", chk)

        args = proof.arguments(["verify", "--root", str(self.root), "theories/Main.v", "--closed-all"])
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        with tempfile.TemporaryDirectory(dir=self.tmpdir) as ws:
            tree = Path(ws)
            proof.stage(args.root, tree, args.maps)
            job = proof.Project(tree, cache, args)
            graph = job.dependencies([Path("theories/Main.v")])
            job.build_graph(graph, audit_assumptions=True)
            per_file = job.all_declarations([Path("theories/Other.v"), Path("theories/Main.v")])

        main_decls = per_file[Path("theories/Main.v")]
        other_decls = per_file[Path("theories/Other.v")]
        self.assertEqual(len(main_decls), len(set(main_decls)))
        for expected in (
            "Demo.Main.Orig.x",
            "Demo.Main.Orig.LInd",
            "Demo.Main.Orig.lc1",
            "Demo.Main.Orig.LRec",
            "Demo.Main.Orig.lf1",
            "Demo.Main.Arg.p",
            "Demo.Main.FunApp.fx",
            "Demo.Main.FunApp.FInd",
            "Demo.Main.FunApp.fc1",
            "Demo.Main.Sealed.p",
            "Demo.Main.use_alias",
        ):
            self.assertIn(expected, main_decls)
        for excluded in (
            "Demo.Main.LocalAlias.x",
            "Demo.Main.x",
            "Demo.Main.LocalAlias.LInd",
            "Demo.Main.ExtAlias.p",
            "Demo.Main.ExtAlias.uses_ax",
            "Demo.Main.ExtAlias.OInd",
            "Demo.Main.ExtAlias.opf1",
            "Demo.Main.p",
            "Demo.Main.uses_ax",
        ):
            self.assertNotIn(excluded, main_decls)

        # Across-file verify --closed-all counts canonical declarations once without duplicating aliased Other.Impl.
        both = self.invoke(
            "verify", "theories/Other.v", "theories/Main.v", "--closed-all",
            "--allow-axiom", "Demo.Other.ext_ax",
        )
        expected_total = len(dict.fromkeys([*other_decls, *main_decls]))
        self.assertIn(
            f"closed assumptions verified: {expected_total} declarations (axioms: Demo.Other.ext_ax)",
            both,
        )

        # Functor applications and sealed modules originating in the target file are STILL audited for axioms.
        (theories / "BadFunUse.v").write_text(
            "From Demo Require Other.\n"
            "Module Arg. Definition p := 1. End Arg.\n"
            "Module BadApp := Other.BadFun Arg.\n"
        )
        bad_fun = self.invoke("check", "theories/BadFunUse.v", "--closed-all", *allow_kernel, ok=False)
        self.assertIn("Demo.BadFunUse.BadApp.bad_fx", bad_fun)
        self.assertIn("Demo.Other.ext_ax", bad_fun)

        (theories / "BadSealedUse.v").write_text(
            "From Demo Require Other.\n"
            "Module BadSealed : Other.Sig with Definition p := Other.ext_ax := Other.BadImpl.\n"
        )
        bad_sealed = self.invoke("check", "theories/BadSealedUse.v", "--closed-all", *allow_kernel, ok=False)
        self.assertIn("Demo.BadSealedUse.BadSealed.p", bad_sealed)
        self.assertIn("Demo.Other.ext_ax", bad_sealed)

    def test_verify_closed_and_outline_include_section_declarations(self):
        # All theorems/corollaries inside a Section.
        sec_only = self.root / "SecOnly.v"
        sec_only.write_text(
            "Section S.\n"
            "  Variable n : nat.\n"
            "  Let sec_let := n.\n"
            "  Local Definition sec_local := n.\n"
            "  #[local] Lemma sec_hidden : n = n. reflexivity. Qed.\n"
            "  Theorem sec_thm : n = n. reflexivity. Qed.\n"
            "  Corollary sec_cor : n + 0 = n. induction n; simpl; auto. Qed.\n"
            "End S.\n"
        )
        sec_out = self.invoke("verify", "SecOnly.v", "--closed", "SecOnly.v")
        self.assertIn("closed assumptions verified: 2 theorems (axioms: <none>)", sec_out)
        sec_outline = self.invoke("outline", "SecOnly.v")
        for part in ("SecOnly.sec_thm", "SecOnly.sec_cor"):
            self.assertIn(part, sec_outline)
        for hidden in ("sec_let", "sec_local", "sec_hidden"):
            self.assertNotIn(hidden, sec_outline)

        # Mixed file with top-level, Section-scoped, and nested Module+Section declarations.
        mixed = self.root / "Mixed.v"
        mixed.write_text(
            "Theorem top_thm : True. exact I. Qed.\n"
            "Section S.\n"
            "  Variable n : nat.\n"
            "  Theorem in_sec : n = n. reflexivity. Qed.\n"
            "End S.\n"
            "Module M.\n"
            "  Section Inner.\n"
            "    Variable b : bool.\n"
            "    Corollary nested_cor : b = b. reflexivity. Qed.\n"
            "  End Inner.\n"
            "End M.\n"
        )
        mixed_out = self.invoke("verify", "Mixed.v", "--closed", "Mixed.v")
        self.assertIn("closed assumptions verified: 3 theorems (axioms: <none>)", mixed_out)
        mixed_outline = self.invoke("outline", "Mixed.v")
        for part in ("Mixed.top_thm", "Mixed.in_sec", "Mixed.M.nested_cor"):
            self.assertIn(part, mixed_outline)

        # Ensure a Section-scoped Theorem depending on an unallowed axiom is actually checked.
        mixed.write_text(
            "Axiom ax : True.\n"
            "Theorem top_thm : True. exact I. Qed.\n"
            "Section S.\n"
            "  Theorem in_sec : True. exact ax. Qed.\n"
            "End S.\n"
        )
        leaky = self.invoke(
            "verify", "Mixed.v", "--closed", "Mixed.v", "--allow-kernel-axiom", "Mixed.ax", ok=False,
        )
        self.assertIn("Mixed.in_sec", leaky)
        self.assertIn("assumption check failed", leaky)

        # File with only a Section-scoped Lemma reports the lemma hint.
        sec_lem = self.root / "SecLem.v"
        sec_lem.write_text(
            "Section S. Variable n : nat. Lemma only_lem : n = n. reflexivity. Qed. End S.\n"
        )
        lem_err = self.invoke("verify", "SecLem.v", "--closed", "SecLem.v", ok=False)
        self.assertIn("--closed SecLem.v: no top-level Theorem or Corollary declarations", lem_err)
        self.assertIn("SecLem.only_lem", lem_err)

    def test_kernel_axiom_rejection_hint(self):
        import importlib
        import sys
        from unittest.mock import patch
        from proof_cli import TOOL

        with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
            assumptions = importlib.import_module("rocq_assumptions")
            diagnostics = importlib.import_module("rocq_diagnostics")

        clean = {
            "theory": ["Set is predicative", "Rewrite rules are not allowed"],
            "axioms": ["Demo.ax1", "Demo.ax2"],
            "type_in_type": [],
            "unsafe_fixpoints": [],
            "assumed_positivity": [],
        }
        with self.assertRaises(diagnostics.ProofError) as ctx:
            assumptions.require_safe_context(clean, [])
        msg = str(ctx.exception)
        self.assertIn("rocq check rejected unsafe context", msg)
        self.assertIn("Axioms: Demo.ax1, Demo.ax2", msg)
        self.assertIn(
            "hint: pass --allow-kernel-axiom NAME ... for unused dependency axioms, "
            "or --allow-axiom NAME ... if verified declarations depend on them",
            msg,
        )

        # Non-axiom kernel rejections omit the axiom allowlist hint.
        bad_theory = {**clean, "theory": ["Set is impredicative"], "axioms": []}
        with self.assertRaises(diagnostics.ProofError) as theory_ctx:
            assumptions.require_safe_context(bad_theory, [])
        self.assertIn("rocq check rejected unsafe context", str(theory_ctx.exception))
        self.assertNotIn("--allow-kernel-axiom", str(theory_ctx.exception))

        # End-to-end CLI verification prints the hint when an unused dependency axiom fails rocq check.
        (self.root / "Dep.v").write_text("Axiom unused_ax : True.\n")
        self.file.write_text("Require Dep.\nTheorem ok : True. exact I. Qed.\n")
        cli_err = self.invoke("verify", "Example.v", "--closed", "Example.v", ok=False)
        self.assertIn("rocq check rejected unsafe context", cli_err)
        self.assertIn("Axioms: Dep.unused_ax", cli_err)
        self.assertIn("hint: pass --allow-kernel-axiom", cli_err)


class SearchTest(ProofCLI):
    def test_public_api_and_normalized_type_filters(self):
        self.file.write_text(
            'Local Definition private := 0.\n#[local] Lemma hidden : True. exact I. Qed.\n'
            'Section S. Variable a : nat. Let sec_let := a. Local Definition sec_local := a.\n'
            '#[local] Lemma sec_hidden : True. exact I. Qed.\n'
            'Definition inner := a. Theorem sec_thm : a = a. reflexivity. Qed. End S.\n'
            'Module Type Sig. Parameter required : nat. End Sig.\n'
            'Module Fun (X : Sig). Definition fun_def := X.required. End Fun.\n'
            'Local Module HiddenMod. Definition hidden_mod_def := 0. End HiddenMod.\n'
            'Module Export M. Definition double (n : nat) : nat := n + n.\n'
            'Inductive color := Red | Blue. Record box := { contents : color }.\n'
            'Notation "x ++ y" := (x + y) (at level 50).\n'
            'Infix "@@" := plus (at level 50).\n'
            'Notation MyDouble := double.\n'
            'Lemma red : forall c : color,\n  c = c. Proof. reflexivity. Qed.\n'
            'End M. Theorem top : True. Proof. exact I. Qed.\n')
        (self.root / "Other.v").write_text("Corollary outside : True. exact I. Qed.\n")
        out = self.invoke("outline", str(self.file))
        for part in ("Example.inner", "Example.sec_thm", "Example.M.double", "Example.M.color",
                     "Example.M.box", "Example.M.MyDouble", "Example.M.red", "Example.top",
                     '  -  Notation "x ++ y" := (x + y) (at level 50)',
                     '  -  Infix "@@" := plus (at level 50)',
                     "contents : color", "Lemma red : forall c : color, c = c"):
            self.assertIn(part, out)
        for part in ("private", "hidden", "sec_let", "sec_local", "sec_hidden", "required",
                     "fun_def", "hidden_mod_def", "outside", "n + n", "reflexivity",
                     "Example.M.x ++ y", "Example.M.@@"):
            self.assertNotIn(part, out)
        for line in out.splitlines():
            cols = line.split("  ", 2)
            self.assertEqual(len(cols), 3, line)
            self.assertFalse(any(ch.isspace() for ch in cols[1]), line)
        self.assertIn("Other.outside", self.invoke("outline", "Example.v", "Other.v"))
        (self.root / "Bad.txt").write_text("Not a proof")
        for path in ("Bad.txt", "Missing.v"):
            self.assertIn(path, self.invoke("outline", path, ok=False))

        # Quoted notations are excluded from missing-identifier recovery suggestions.
        (self.root / "Notations.v").write_text(
            'Notation "x missing_ref y" := (x + y) (at level 50).\n'
            'Infix "missing_ref" := plus (at level 50).\n'
            'Definition missing_ref_ok := 1.\n'
        )
        self.file.write_text("Goal True. Proof. exact missing_ref.\n")
        err = self.invoke("check", "Example.v", ok=False)
        self.assertIn("Notations.missing_ref_ok", err)
        self.assertNotIn("Notations.v:1", err)
        self.assertNotIn("Notations.v:2", err)

    def test_outline_directory_exclusions_and_kind_filter(self):
        proj = self.root / "proj"
        core = proj / "theories" / "Core"
        extra = proj / "theories" / "Extra"
        build_dir = proj / "theories" / "_build"
        hidden_dir = proj / "theories" / ".hidden"
        ext_dir = self.root / "ext"
        empty_dir = self.root / "empty"
        for d in (core, extra, build_dir, hidden_dir, ext_dir, empty_dir):
            d.mkdir(parents=True)
        (proj / "_CoqProject").write_text("-Q theories Demo\n-Q ../ext ExtLib\n")
        (core / "A.v").write_text(
            "Definition def_a := 1.\n"
            "Theorem thm_a : def_a = 1. reflexivity. Qed.\n"
        )
        (core / "B.v").write_text(
            "Corollary cor_b : True. exact I. Qed.\n"
            "Lemma lem_b : True. exact I. Qed.\n"
        )
        (extra / "C.v").write_text("Theorem thm_c : True. exact I. Qed.\n")
        (build_dir / "Gen.v").write_text("Theorem built_only : True. exact I. Qed.\n")
        (hidden_dir / "Secret.v").write_text("Theorem hidden_only : True. exact I. Qed.\n")
        (ext_dir / "External.v").write_text("Theorem ext_only : True. exact I. Qed.\n")

        full = self.invoke("outline", str(proj))
        lines = full.splitlines()
        self.assertEqual(
            lines,
            [
                "theories/Core/A.v:1  Demo.Core.A.def_a  Definition def_a",
                "theories/Core/A.v:2  Demo.Core.A.thm_a  Theorem thm_a : def_a = 1",
                "theories/Core/B.v:1  Demo.Core.B.cor_b  Corollary cor_b : True",
                "theories/Core/B.v:2  Demo.Core.B.lem_b  Lemma lem_b : True",
                "theories/Extra/C.v:1  Demo.Extra.C.thm_c  Theorem thm_c : True",
            ],
        )
        for excluded in ("built_only", "hidden_only", "ext_only"):
            self.assertNotIn(excluded, full)

        # Subdirectory scopes to files inside it while preserving ancestor _CoqProject logical names.
        sub = self.invoke("outline", str(core))
        self.assertIn("Demo.Core.A.thm_a", sub)
        self.assertIn("Demo.Core.B.cor_b", sub)
        self.assertNotIn("Demo.Extra.C.thm_c", sub)

        # Repeatable case-insensitive --kind filter.
        filtered = self.invoke("outline", str(proj), "--kind", "theorem", "--kind", "COROLLARY")
        self.assertEqual(
            filtered.splitlines(),
            [
                "theories/Core/A.v:2  Demo.Core.A.thm_a  Theorem thm_a : def_a = 1",
                "theories/Core/B.v:1  Demo.Core.B.cor_b  Corollary cor_b : True",
                "theories/Extra/C.v:1  Demo.Extra.C.thm_c  Theorem thm_c : True",
            ],
        )

        # Empty directory raises ProofError.
        empty_err = self.invoke("outline", str(empty_dir), ok=False)
        self.assertIn("no .v sources found", empty_err)

    def test_api_preserves_quoted_types_and_skips_proof_declarations(self):
        self.file.write_text(
            'Lemma text : "a := b. c" = "a := b. c". Proof using.\n'
            'Notation temp := True. reflexivity. Qed.\n'
            'Definition public : nat := 0.\n')
        out = self.invoke("outline", "Example.v")
        self.assertIn('Lemma text : "a := b. c" = "a := b. c"', out)
        self.assertIn("Example.public", out)
        self.assertNotIn("temp", out)

    def test_search_qualified_module_context_and_statements(self):
        (self.root / "_CoqProject").write_text("-Q theories Demo\n")
        sub = self.root / "theories" / "Core"
        sub.mkdir(parents=True)
        (sub / "Syntax.v").write_text(
            "(* (* nested *) Lemma tsub_fake_tren : False. *)\n"
            'Definition text := "fake. Lemma tsub_string_tren : False.".\n'
            "Module Inner. Section Params.\n"
            "Local Lemma tsub_tren' (n : nat)\n"
            "  (* note *) : let x := n in x = n.\n"
            "Proof. reflexivity. Qed. End Params.\n"
            "Definition tsub_nat_tren (n : nat) : nat := Nat.add n n.\n"
            "End Inner. Lemma tsub_tren : True. Proof. exact I. Qed.\n"
            "Definition incomplete\n"
        )
        args = ("search", "tsub", "tren")
        out = self.invoke(*args)
        self.assertIn("theories/Core/Syntax.v:4  Demo.Core.Syntax.Inner.tsub_tren'", out)
        self.assertIn("let x := n in x = n", out)
        self.assertIn("Definition tsub_nat_tren (n : nat) : nat", out)
        self.assertNotIn("fake", out)
        self.assertNotIn("string", out)
        self.assertIn("more matches", self.invoke(*args, "--limit", "1"))

    def test_search_ranks_names_and_scopes_by_module_or_file(self):
        (self.root / "A.v").write_text("Lemma first : keyword. Admitted.\n")
        self.file.write_text("Definition keyword := True.\nLemma other : keyword. exact I. Qed.\n")
        out = self.invoke("search", "keyword")
        self.assertLess(out.index("Example.keyword"), out.index("A.first"))
        for scope in ("Example", str(self.file)):
            out = self.invoke("search", "keyword", "--in", scope)
            self.assertNotIn("A.first", out)
            self.assertIn("Example.keyword", out)
        self.invoke("search", "keyword", "--in", "Missing.v", ok=False)

    def test_semantic_file_search_and_source_fallback(self):
        self.file.write_text("Definition custom (x:nat) := x.\nTheorem abc : custom 1=1. reflexivity. Qed.\n")
        args = ("search", "(custom _ = _)")
        self.assertIn("Example.abc", self.invoke(*args))
        self.assertIn("Example.abc", self.invoke(*args, "--in", "Example.v"))
        self.invoke("check", "Example.v")
        self.assertIn("abc : custom 1 = 1", self.invoke(*args, "--in", "Example.v"))

    def test_batch_search_mixed_project_stdlib_and_file_scope(self):
        self.file.write_text(
            "Definition keyword := True.\n"
            "Definition add_succ_local (n : nat) := S n.\n"
            "Definition custom (x : nat) := x.\n"
            "Theorem abc : custom 1 = 1. reflexivity. Qed.\n"
        )
        out = self.invoke("search", "-q", "keyword", "-q", "add_succ", "-q", "divide_dec", "--limit", "3")
        sections = out.strip().split("\n\n")
        self.assertEqual(len(sections), 3, out)
        self.assertIn("Example.keyword", sections[0])
        # Project name matches appear ahead of stdlib hits.
        self.assertIn("Example.add_succ_local", sections[1])
        self.assertIn("Stdlib.", sections[1])
        self.assertLess(sections[1].index("Example.add_succ_local"), sections[1].index("Stdlib."))
        self.assertIn("Stdlib.ZArith.Znumtheory  Znumtheory.Zdivide_dec", sections[2])

        fallback = self.invoke("search", "-q", "(custom _ = _)", "-q", "divide_dec")
        self.assertIn("== (custom _ = _) ==\n", fallback)
        self.assertIn("Example.abc", fallback)
        self.assertNotIn("Error:", fallback)
        self.assertIn("== divide_dec ==\nStdlib.ZArith.Znumtheory  Znumtheory.Zdivide_dec", fallback)

        self.invoke("check", "Example.v")
        file_out = self.invoke("search", "-q", "keyword", "-q", "(custom _ = _)", "-q", "(1 + true)",
                               "--in", "Example.v", ok=False)
        self.assertIn("== keyword ==\n", file_out)
        self.assertIn("Example.keyword", file_out)
        self.assertIn("== (custom _ = _) ==\nExample.v  abc : custom 1 = 1", file_out)
        self.assertIn("== (1 + true) ==\nError:", file_out)

    def test_prefix_search_live_imports_dependencies_end_and_validation(self):
        (self.root / "_CoqProject").write_text("-Q . Demo\n")
        (self.root / "Dep.v").write_text(
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "Definition dep_val := 42.\n"
            "Lemma dep_lem (n : nat) : dep_val + n = 42 + n. Proof. reflexivity. Qed.\n"
        )
        self.file.write_text(
            "From Stdlib Require Import Arith.PeanoNat Arith.Factorial.\n"
            "From Demo Require Import Dep.\n"
            "Lemma fact_div_self (n : nat) : Nat.divide (fact n) (fact n).\n"
            "Proof. apply Nat.divide_refl. Qed.\n"
            '#[deprecated(note="old")] Lemma old_fact : 0 < fact 1. Proof. apply lt_O_fact. Qed.\n'
            "\n"
            "(* line 7: prefix boundary *)\n"
            "Definition after_cut := 1.\n"
            "Lemma broken (n : nat) : False.\n"
            "Proof. exact nonexistent. Qed.\n"
        )
        # Single positional pattern query and plain name query in live prefix (uncompiled file!).
        single = self.invoke("search", "(_ <= fact _)", "--in", "Example.v:7")
        self.assertIn("Stdlib.Arith.Factorial  fact_le : forall n m : nat, n <= m -> fact n <= fact m", single)
        dep_only = self.invoke("search", "dep_lem", "--in", "Example.v:7")
        self.assertIn("Demo.Dep  dep_lem : forall n : nat, dep_val + n = 42 + n", dep_only)
        name_hits = self.invoke("search", "fact", "--in", "Example.v:7")
        self.assertIn("Example.v  fact_div_self : ", name_hits)
        self.assertIn("Example.v  old_fact : ", name_hits)
        self.assertIn("Stdlib.Arith.Factorial  fact_le : ", name_hits)
        self.assertNotIn("after_cut", self.invoke("search", "after_cut", "--in", "Example.v:7"))

        # Imported PeanoNat.Nat names must attribute to Stdlib.Arith.PeanoNat, not Corelib.Init.Nat.
        nat_div = self.invoke("search", "(Nat.divide _ _)", "--in", "Example.v:7", "--limit", "3")
        self.assertIn("Stdlib.Arith.PeanoNat  Nat.divide", nat_div)
        self.assertNotIn("Corelib.Init.Nat  Nat.divide", nat_div)

        # Batched -q search in prefix context with clean Stdlib + local + dependency attribution.
        batch = self.invoke(
            "search", "-q", "(Nat.divide _ (fact _))", "-q", "(_ <= fact _)", "-q", "dep_lem",
            "--in", "Example.v:7",
        )
        sections = batch.strip().split("\n\n")
        self.assertEqual(len(sections), 3, batch)
        self.assertIn("== (Nat.divide _ (fact _)) ==\nExample.v  fact_div_self : ", sections[0])
        self.assertIn("== (_ <= fact _) ==\nStdlib.Arith.Factorial  fact_le : ", sections[1])
        self.assertIn("== dep_lem ==\nDemo.Dep  dep_lem : ", sections[2])

        # Error isolation for a bad -q query in the same prefix batch.
        isolated = self.invoke(
            "search", "-q", "(Nat.divide _ (fact _))", "-q", "(1 + true)", "-q", "(_ <= fact _)",
            "--in", "Example.v:7", ok=False,
        )
        self.assertIn("== (Nat.divide _ (fact _)) ==\nExample.v  fact_div_self : ", isolated)
        self.assertIn("== (1 + true) ==\nError:", isolated)
        self.assertIn('expected to have type "nat"', isolated)
        self.assertIn("== (_ <= fact _) ==\nStdlib.Arith.Factorial  fact_le : ", isolated)

        # Uncompiled --in Example.v (without :LINE) still uses source fallback cleanly.
        self.assertIn("Example.v:3  Demo.Example.fact_div_self",
                      self.invoke("search", "(Nat.divide _ (fact _))", "--in", "Example.v"))

        # :end works even on an uncompiled file ending inside an open proof with a bullet and hypothesis.
        self.file.write_text(
            "From Stdlib Require Import Arith.Factorial.\n"
            "Lemma wip (n : nat) (H : n <= fact n) : n <= fact n /\\ True.\n"
            "Proof.\n"
            "  split.\n"
            "  -\n"
        )
        end_out = self.invoke("search", "(_ <= fact _)", "--in", "Example.v:end")
        self.assertIn("Example.v  H : n <= fact n", end_out)
        self.assertIn("Stdlib.Arith.Factorial  fact_le : ", end_out)

        # Malformed --in :LINE suffixes are rejected before Rocq runs.
        for bad in ("Example.v:", "Example.v:0", "Example.v:05", "Example.v:-1", "Example.v:abc",
                    "Example.v:5:0", "Example.v:5. Print All", "Example.v:end.", "Foo:5", "Missing.v:5"):
            with self.subTest(bad=bad):
                out = self.invoke("search", "fact", "--in", bad, ok=False)
                self.assertTrue(out.startswith("rocq-proof: "), out)
                self.assertNotIn("Error:", out)

    def test_missing_reference_suggestions_include_local_and_rank_qualifiers(self):
        (self.root / "_CoqProject").write_text("-Q theories Presheaf\n")
        theories = self.root / "theories"
        theories.mkdir()
        (theories / "EffRetract.v").write_text(
            "Module GraphRetract.\n"
            "  Local Definition identity_small (n : nat) : nat := n.\n"
            "  Definition identity_small_aux (n : nat) : nat := S n.\n"
            "  Local Notation \"x ~~~ y\" := (x + y) (at level 50).\n"
            "  Local Notation local_abbr := identity_small.\n"
            "  Local Infix \"@@@\" := plus (at level 50).\n"
            "  Local Ltac local_tac := idtac.\n"
            "End GraphRetract.\n"
            "Module RepeatAtZero.\n"
            "  #[local] Lemma branches (n : nat) : n = n.\n"
            "  Proof.\n"
            "    Local Definition proof_local_item := 0.\n"
            "    reflexivity.\n"
            "  Qed.\n"
            "End RepeatAtZero.\n"
            "Module Type Sig.\n"
            "  Parameter sig_only : nat.\n"
            "End Sig.\n"
            "Module Type ExtraSig.\n"
            "  Local Definition sig_local := 0.\n"
            "End ExtraSig.\n"
            "Module Sealed : Sig.\n"
            "  Local Definition sealed_hidden := 1.\n"
            "  Definition sig_only := sealed_hidden.\n"
            "End Sealed.\n"
            "Module Fun (X : Sig).\n"
            "  Local Definition fun_local := X.sig_only.\n"
            "End Fun.\n"
        )
        (theories / "Noise.v").write_text(
            "".join(
                f"Module N{i}. Definition small := {i}. End N{i}.\n"
                for i in range(6)
            )
            + "Module Other.\n"
            "  Definition identity_small := 0.\n"
            "  Definition identity_small_aux := 1.\n"
            "  Definition branches := 2.\n"
            "End Other.\n"
        )

        # Outline must still exclude all Local declarations.
        outline = self.invoke("outline", str(theories / "EffRetract.v"))
        self.assertIn("Presheaf.EffRetract.GraphRetract.identity_small_aux", outline)
        self.assertIn("Presheaf.EffRetract.Sealed.sig_only", outline)
        for hidden in ("identity_small ", "branches", "local_abbr", "local_tac",
                       "proof_local_item", "sig_local", "sealed_hidden", "fun_local"):
            self.assertNotIn(hidden, outline)

        # Missing qualified references rank exact Local module declarations first and annotate 'Local '.
        target = theories / "Use.v"
        target.write_text(
            "From Presheaf Require Import EffRetract Noise.\n"
            "Definition use_id := GraphRetract.identity_small.\n"
        )
        id_err = self.invoke("check", str(target), ok=False)
        id_lines = [line.strip() for line in id_err.split("suggestions:\n", 1)[1].splitlines() if line.startswith("  ")]
        self.assertEqual(
            id_lines[0],
            "Presheaf.EffRetract.GraphRetract.identity_small (theories/EffRetract.v:2): "
            "Local Definition identity_small (n : nat) : nat",
        )
        self.assertEqual(
            id_lines[1],
            "Presheaf.Noise.Other.identity_small (theories/Noise.v:8): Definition identity_small",
        )
        self.assertIn("Presheaf.EffRetract.GraphRetract.identity_small_aux", id_lines[2])
        self.assertFalse(any(".small (" in line for line in id_lines[:3]), id_lines)

        target.write_text(
            "From Presheaf Require Import EffRetract Noise.\n"
            "Definition use_br := RepeatAtZero.branches.\n"
        )
        br_err = self.invoke("check", str(target), ok=False)
        br_lines = [line.strip() for line in br_err.split("suggestions:\n", 1)[1].splitlines() if line.startswith("  ")]
        self.assertEqual(
            br_lines[0],
            "Presheaf.EffRetract.RepeatAtZero.branches (theories/EffRetract.v:10): "
            "Local Lemma branches (n : nat) : n = n",
        )
        self.assertTrue(br_lines[1].startswith("Presheaf.Noise.Other.branches "), br_lines)

        # Excluded Local/non-kernel/sealed/module-type/functor/proof-local items stay absent.
        for excluded in ("local_abbr", "local_tac", "proof_local_item",
                         "sealed_hidden", "sig_local", "fun_local"):
            with self.subTest(excluded=excluded):
                target.write_text(f"Definition probe := {excluded}.\n")
                err = self.invoke("check", str(target), ok=False)
                self.assertNotIn(f".{excluded} (", err)

        # Static scanner also excludes Local Module items when include_local=True.
        local_mod = self.root / "StaticLocalMod.v"
        local_mod.write_text(
            "Local Module HiddenMod.\n"
            "  Definition hidden_mod_def := 0.\n"
            "  Local Definition hidden_mod_local := 1.\n"
            "End HiddenMod.\n"
            "Module Visible.\n"
            "  Local Definition visible_local := 2.\n"
            "End Visible.\n"
        )
        static_items = list(source.candidates(
            self.root, [local_mod.relative_to(self.root)], [("-Q", ".", "")], public=True, include_local=True,
        ))
        self.assertEqual([item["name"] for item in static_items], ["StaticLocalMod.Visible.visible_local"])
        self.assertTrue(static_items[0]["local"])
        self.assertEqual(
            list(source.candidates(
                self.root, [local_mod.relative_to(self.root)], [("-Q", ".", "")], public=True,
            )),
            [],
        )

        # Direct unit checks for qualifier, typo, and tie-break ranking.
        items = [
            {"name": "Presheaf.EffRetract.GraphRetract.identity_small", "file": "EffRetract.v", "line": 2,
             "statement": "Definition identity_small (n : nat) : nat", "local": True},
            {"name": "Presheaf.EffRetract.GraphRetract.Sub.identity_small", "file": "EffRetract.v", "line": 5,
             "statement": "Definition identity_small : nat", "local": False},
            {"name": "Presheaf.EffRetract.GraphRetract.identity_small_aux", "file": "EffRetract.v", "line": 8,
             "statement": "Definition identity_small_aux : nat", "local": False},
            {"name": "Presheaf.OtherRetract.identity_small", "file": "Other.v", "line": 1,
             "statement": "Definition identity_small : nat", "local": False},
            {"name": "Presheaf.Other.identity_small_aux", "file": "Other.v", "line": 2,
             "statement": "Definition identity_small_aux : nat", "local": False},
            *[
                {"name": f"Presheaf.N{i}.small", "file": "Noise.v", "line": i + 1,
                 "statement": "Definition small", "local": False}
                for i in range(6)
            ],
        ]
        # Exact qualified suffix beats ancestor submodule beats unrelated exact basename; segment boundary respected.
        ranked_exact = recovery.suggestions("GraphRetract.identity_small", items)
        self.assertEqual(
            [line.split(" (", 1)[0] for line in ranked_exact[:5]],
            [
                "Presheaf.EffRetract.GraphRetract.identity_small",
                "Presheaf.EffRetract.GraphRetract.Sub.identity_small",
                "Presheaf.OtherRetract.identity_small",
                "Presheaf.EffRetract.GraphRetract.identity_small_aux",
                "Presheaf.Other.identity_small_aux",
            ],
        )
        # Segment-boundary check: "Retract.identity_small" must not treat "GraphRetract" or "OtherRetract" as rank 0.
        ranked_boundary = recovery.suggestions("Retract.identity_small", items)
        self.assertTrue(ranked_boundary[0].startswith("Presheaf.OtherRetract.identity_small "))
        # Qualified typo prioritizes same-module closer match ahead of unrelated *.small substrings.
        ranked_typo = recovery.suggestions("GraphRetract.identty_small", items)
        self.assertTrue(ranked_typo[0].startswith("Presheaf.EffRetract.GraphRetract.identity_small "))
        self.assertFalse(any(".small (" in line for line in ranked_typo[:3]), ranked_typo)
        # Unqualified typo ranks closer fuzzy match ahead of unrelated *.small substrings.
        ranked_unqual_typo = recovery.suggestions("identity_smoll", items)
        self.assertIn("identity_small", ranked_unqual_typo[0])
        self.assertFalse(any(".small (" in line for line in ranked_unqual_typo[:4]), ranked_unqual_typo)
        # Unqualified exact match puts public ahead of Local.
        ranked_unqual = recovery.suggestions("identity_small", items)
        self.assertEqual(
            [line.split(" (", 1)[0] for line in ranked_unqual[:3]],
            [
                "Presheaf.OtherRetract.identity_small",
                "Presheaf.EffRetract.GraphRetract.Sub.identity_small",
                "Presheaf.EffRetract.GraphRetract.identity_small",
            ],
        )


class UnclosedScopesTest(unittest.TestCase):
    def test_unclosed_scopes_handles_sections_modules_aliases_functors_and_masking(self):
        cases = [
            ("closed_all",
             "Module Type T. Parameter x : nat. End T.\n"
             "Module M : T. Section S. Definition x := 0. End S. End M.\n",
             []),
            ("unclosed_section",
             "Section S.\nDefinition x := 1.\n",
             [("section", "S")]),
            ("unclosed_module",
             "Module M.\nDefinition x := 1.\n",
             [("module", "M")]),
            ("unclosed_module_type_multiline",
             "Module\n  Type T.\nParameter x : nat.\n",
             [("module type", "T")]),
            ("nested_module_and_section",
             "Module Outer.\n  Module Inner.\n  End Inner.\n  Section S.\n  Definition x := 1.\n",
             [("module", "Outer"), ("section", "S")]),
            ("module_modifiers_without_body",
             "Local Module L.\nModule Import I.\nModule Export E.\n",
             [("module", "L"), ("module", "I"), ("module", "E")]),
            ("aliases_and_sealed_definitions_are_closed",
             "Module Alias := Target.\n"
             "Module Import ImpAlias := Target.\n"
             "Module Export ExpAlias := Target.\n"
             "Module Type TA := BaseT.\n"
             "Module SealedDef : Sig := Impl.\n"
             "Module SubDef <: Sig := Impl.\n"
             "Module FunAlias (X : Sig) := X.\n"
             "Module Type FunTypeAlias (X : Sig) := BaseT.\n",
             []),
            ("sealed_and_subtyped_without_body",
             "Module Sealed : Sig.\nModule Sub <: Sig.\n",
             [("module", "Sealed"), ("module", "Sub")]),
            ("with_clauses_open_vs_alias",
             "Module OpenWith : T with Definition x := 0.\n"
             "Module OpenWithLet : T with Definition x := let y := 0 in y.\n"
             "Module OpenWithMod : T with Module N := Impl.\n"
             "Module ClosedWith : T with Definition x := 0 := Impl.\n"
             "Module ClosedWithLet : T with Definition x := let y := 0 in y := Impl.\n",
             [("module", "OpenWith"), ("module", "OpenWithLet"), ("module", "OpenWithMod")]),
            ("functors_open_vs_alias",
             "Module F (X : T).\n"
             "Module G (X : T with Definition x := 0).\n"
             "Module Type FT (X : T).\n"
             "Module H (X : T with Definition x := 0) := X.\n",
             [("module", "F"), ("module", "G"), ("module type", "FT")]),
            ("comments_strings_and_match_end_ignored",
             '(* Section Fake. Module FakeMod. End Real. *)\n'
             'Definition s := "Section InString. Module InStringMod. End Real.".\n'
             'Section Real.\n'
             'Definition f (n : nat) := match n with 0 => 0 | S k => k end.\n'
             'Module (* := NotAlias *) Inner.\n',
             [("section", "Real"), ("module", "Inner")]),
        ]
        for label, text, expected in cases:
            with self.subTest(label=label):
                self.assertEqual(source.unclosed_scopes(text), expected)

        # Shared scope tracking keeps declarations inside `with Definition :=` modules qualified.
        with_mod = (
            "Module Type T. Parameter x : nat. End T.\n"
            "Module M : T with Definition x := 0.\n"
            "  Definition x := 0.\n"
            "End M.\n"
        )
        self.assertEqual(source.unclosed_scopes(with_mod), [])
        self.assertEqual(
            [qualified for _, qualified, top_level, _, _ in source.declarations(with_mod, "Demo") if top_level],
            ["Demo.M.x"],
        )
