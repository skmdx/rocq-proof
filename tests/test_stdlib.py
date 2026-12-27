"""Rocq Search without a project, against the installed Corelib and Stdlib."""

import contextlib
import importlib
import io
import os
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest.mock import patch

from proof_cli import ProofCLI, TOOL

with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
    diagnostics = importlib.import_module("rocq_diagnostics")
    proof = importlib.import_module("rocq_proof")
    stdlib = importlib.import_module("rocq_stdlib")


class SearchParsingTest(unittest.TestCase):
    def test_wrapped_results_and_implicit_argument_notice(self):
        results = stdlib.parse_hits(
            "List.length_app:\n  forall [A : Type] (l l' : list A),\n"
            "  length (l ++ l') = length l + length l'\n"
            "nil: forall  A : Type, list A\n"
            '(use "About" for full details on the implicit arguments of nil)\n')
        self.assertEqual(list(results), [
            {"name": "List.length_app", "statement":
             "forall [A : Type] (l l' : list A), length (l ++ l') = length l + length l'"},
            {"name": "nil", "statement": "forall A : Type, list A"},
        ])

    def test_periods_in_strings_comments_and_qualified_names(self):
        items = ['"a"". b"', '(* ")" (* . *) *) (Nat.add ?x ?x)']
        _, checks, command = stdlib.search_command(items, None)
        self.assertEqual(checks, [])
        self.assertEqual(command, f"Search {items[0]} {items[1]}.")


class BatchSearchUnitTest(unittest.TestCase):
    def _make_job(self, root: Path, queries: list[list[str]], *, limit: int = 15,
                  file: Path | None = None, module: str | None = None,
                  at: str | None = None, maps: list[tuple[str, str, str]] | None = None):
        args = types.SimpleNamespace(
            root=root, maps=maps or [], file=file, module=module, at=at, limit=limit,
            query=[], queries=queries, timeout=30.0, jobs=1, rebuild=False,
        )
        return types.SimpleNamespace(tree=root, coqlib=root / "no-coqlib", args=args)

    def test_single_invocation_batch_and_per_query_limits(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, [["add_succ"], ["(_ && _ = _)"], ["RocqProofNoSuch"]], limit=2)
            calls = []

            def fake_query_each(target, commands):
                calls.append((target, list(commands)))
                return [
                    "Loaded library files:\nStdlib.Arith.PeanoNat Stdlib.Bool.Bool",
                    ("PeanoNat.Nat.add_succ_r: forall n m, n + S m = S (n + m)\n"
                     "PeanoNat.Nat.add_succ_l: forall n m, S n + m = S (n + m)\n"
                     "PeanoNat.Nat.add_succ_comm: forall n m, S n + m = n + S m"),
                    "(_ && _ = _) : Prop",
                    "Bool.andb_diag: forall b : bool, b && b = b",
                    "",
                ]

            job.query_each = fake_query_each
            buf = io.StringIO()
            with patch.object(stdlib, "prelude", return_value=Path("Prelude.v")) as mock_prelude:
                with contextlib.redirect_stdout(buf):
                    stdlib.search(job, [])
            self.assertEqual(mock_prelude.call_count, 1)
            self.assertEqual(len(calls), 1)
            self.assertEqual(calls[0][1], [
                "Print Libraries.",
                'Search "add_succ".',
                "Check (_ && _ = _).",
                "Search (_ && _ = _).",
                'Search "RocqProofNoSuch".',
            ])
            out = buf.getvalue()
            self.assertIn("== add_succ ==\n", out)
            self.assertIn("Stdlib.Arith.PeanoNat  PeanoNat.Nat.add_succ_r : ", out)
            self.assertIn("… more matches (limit 2, raise --limit)", out)
            self.assertIn("\n\n== (_ && _ = _) ==\nStdlib.Bool.Bool  Bool.andb_diag : ", out)
            self.assertIn("\n\n== RocqProofNoSuch ==\nNo matching declarations\n", out)

    def test_error_isolation_and_library_reuse(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, [["add_succ"], ["(1 + true)"], ["divide_dec"]], limit=2)
            calls = []

            def fake_query_each(target, commands):
                calls.append(list(commands))
                if "Check (1 + true)." in commands:
                    raise diagnostics.ProofError('Error: The term "true" has type "bool" while it is expected to have type "nat".')
                out = []
                for cmd in commands:
                    if cmd == "Print Libraries.":
                        out.append("Loaded library files:\nStdlib.Arith.PeanoNat Stdlib.ZArith.Znumtheory")
                    elif cmd == 'Search "add_succ".':
                        out.append("PeanoNat.Nat.add_succ_r: forall n m, n + S m = S (n + m)")
                    elif cmd == 'Search "divide_dec".':
                        out.append("Znumtheory.Zdivide_dec: forall a b, {(a | b)} + {~ (a | b)}")
                return out

            job.query_each = fake_query_each
            buf = io.StringIO()
            with patch.object(stdlib, "prelude", return_value=Path("Prelude.v")) as mock_prelude:
                with contextlib.redirect_stdout(buf):
                    with self.assertRaises(SystemExit) as ctx:
                        stdlib.search(job, [])
            self.assertEqual(ctx.exception.code, 1)
            self.assertEqual(mock_prelude.call_count, 1)
            self.assertEqual(len(calls), 4)
            # Print Libraries is not re-requested after the first isolated query succeeds.
            self.assertNotIn("Print Libraries.", calls[-1])
            out = buf.getvalue()
            self.assertIn("== add_succ ==\nStdlib.Arith.PeanoNat  PeanoNat.Nat.add_succ_r", out)
            self.assertIn('== (1 + true) ==\nError: The term "true" has type "bool"', out)
            self.assertIn("== divide_dec ==\nStdlib.ZArith.Znumtheory  Znumtheory.Zdivide_dec", out)

    def test_timeout_propagates_without_isolation(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, [["add_succ"], ["divide_dec"]])
            calls = []

            def fake_query_each(target, commands):
                calls.append(list(commands))
                raise diagnostics.RocqTimeout("timed out after 1s")

            job.query_each = fake_query_each
            with patch.object(stdlib, "prelude", return_value=Path("Prelude.v")):
                with self.assertRaises(diagnostics.RocqTimeout):
                    stdlib.search(job, [])
            self.assertEqual(len(calls), 1)

    def test_injection_rejected_before_rocq(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, [["add_succ"], ["nat. Print All"]])
            calls = []
            job.query_each = lambda target, commands: calls.append(commands)
            with patch.object(stdlib, "prelude", return_value=Path("Prelude.v")) as mock_prelude:
                with self.assertRaises(diagnostics.ProofError):
                    stdlib.search(job, [])
            self.assertEqual(mock_prelude.call_count, 0)
            self.assertEqual(calls, [])

    def test_resolve_libraries_deduplicates_ambiguous_about_queries(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root, [["(_ && _ = _)"], ["(_ || _ = _)"]])
            calls = []

            def fake_query_each(target, commands):
                calls.append(list(commands))
                if commands == ["About ssrbool.orbK."]:
                    return ["Expands to: Constant Corelib.ssr.ssrbool.orbK"]
                return [
                    "Loaded library files:\nCorelib.ssr.ssrbool Stdlib.ssr.ssrbool",
                    "(_ && _ = _) : Prop",
                    "ssrbool.orbK: forall a b, (a || b) && a = a",
                    "(_ || _ = _) : Prop",
                    "ssrbool.orbK: forall a b, (a || b) && a = a",
                ]

            job.query_each = fake_query_each
            buf = io.StringIO()
            with patch.object(stdlib, "prelude", return_value=Path("Prelude.v")):
                with contextlib.redirect_stdout(buf):
                    stdlib.search(job, [])
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[1], ["About ssrbool.orbK."])
            self.assertEqual(buf.getvalue().count("Corelib.ssr.ssrbool  ssrbool.orbK"), 2)

    def test_prefix_batch_preparation_single_invocation_and_library_attribution(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            sub = root / "theories" / "Core"
            sub.mkdir(parents=True)
            rel = Path("theories/Core/Sub.v")
            (root / rel).write_text("(* line 1 *)\n(* line 2 *)\nBroken.\n")
            job = self._make_job(
                root,
                [["fact"], ["(Nat.divide _ (fact _))"], ["(_ <= fact _)"]],
                file=rel, at="3", maps=[("-Q", "theories", "Demo")],
            )
            events = []
            calls = []

            def fake_prefix(target, at):
                events.append(("prefix", target, at))
                (root / target).write_bytes(b"(* sliced *)\nShow.\n")
                return b"(* sliced *)\n"

            def fake_prepare(target):
                events.append(("prepare", target, (root / target).read_bytes()))

            def fake_query_each(target, commands):
                events.append(("query", target, (root / target).read_bytes()))
                calls.append(list(commands))
                if commands[0] == 'Set Warnings "-all".':
                    return [
                        "",
                        "Expands to: Constant Demo.Core.Sub.local_fact",
                        "Expands to: Constant Stdlib.Arith.PeanoNat.Nat.divide_refl",
                        "Expands to: Variable sv",
                        "H:(n <= fact n)\n\nHypothesis of the goal context.",
                        "Expands to: Constant Stdlib.Arith.Factorial.fact_le",
                    ]
                return [
                    "",
                    "Loaded library files:\nCorelib.Init.Nat Stdlib.Arith.PeanoNat Stdlib.Arith.Factorial Demo.Core",
                    "local_fact: nat -> nat",
                    "(Nat.divide _ (fact _)) : Prop",
                    "Nat.divide_refl: forall n, Nat.divide n n\nsv: nat",
                    "(_ <= fact _) : Prop",
                    "H: n <= fact n\nfact_le: forall n m, n <= m -> fact n <= fact m",
                ]

            job.prefix = fake_prefix
            job.prepare = fake_prepare
            job.query_each = fake_query_each
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.search(job, [rel])

            # Prefix slices before prepare (with Show.) and restores exact prefix bytes before querying.
            self.assertEqual(events[0], ("prefix", rel, "3"))
            self.assertEqual(events[1], ("prepare", rel, b"(* sliced *)\nShow.\n"))
            self.assertEqual(events[2], ("query", rel, b"(* sliced *)\n"))
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[0], [
                'Set Warnings "-all". Set Printing Width 100000.',
                "Print Libraries.",
                'Search "fact".',
                "Check (Nat.divide _ (fact _)).",
                "Search (Nat.divide _ (fact _)).",
                "Check (_ <= fact _).",
                "Search (_ <= fact _).",
            ])
            self.assertEqual(calls[1], [
                'Set Warnings "-all".',
                "About local_fact.",
                "About Nat.divide_refl.",
                "About sv.",
                "About H.",
                "About fact_le.",
            ])
            out = buf.getvalue()
            # Demo.Core.Sub.local_fact attributes to local file even when Demo.Core is loaded.
            self.assertIn("theories/Core/Sub.v  local_fact : nat -> nat", out)
            self.assertIn("Stdlib.Arith.PeanoNat  Nat.divide_refl : ", out)
            self.assertIn("theories/Core/Sub.v  sv : nat", out)
            self.assertIn("theories/Core/Sub.v  H : n <= fact n", out)
            self.assertIn("Stdlib.Arith.Factorial  fact_le : ", out)

    def test_prefix_injection_rejected_before_prepare(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            rel = Path("Main.v")
            (root / rel).write_text("Definition x := 1.\n")
            job = self._make_job(root, [["fact"], ["nat. Print All"]], file=rel, at="2")
            called = []
            job.prefix = lambda *a: called.append("prefix")
            job.prepare = lambda *a: called.append("prepare")
            job.query_each = lambda *a: called.append("query")
            with self.assertRaises(diagnostics.ProofError):
                stdlib.search(job, [rel])
            self.assertEqual(called, [])

    def test_prefix_error_isolation_reuses_libraries_and_setup(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            rel = Path("File.v")
            (root / rel).write_text("From Stdlib Require Import Arith.Factorial.\n")
            job = self._make_job(root, [["(_ <= fact _)"], ["(1 + true)"], ["fact"]], file=rel, at="2")
            calls = []
            job.prefix = lambda target, at: b"From Stdlib Require Import Arith.Factorial.\n"
            job.prepare = lambda target: None

            def fake_query_each(target, commands):
                calls.append(list(commands))
                if "Check (1 + true)." in commands:
                    raise diagnostics.ProofError('Error: The term "true" has type "bool" while it is expected to have type "nat".')
                if commands[0] == 'Set Warnings "-all".':
                    return ["", "Expands to: Constant Stdlib.Arith.Factorial.fact_le"]
                out = []
                for cmd in commands:
                    if cmd.startswith("Set Warnings"):
                        out.append("")
                    elif cmd == "Print Libraries.":
                        out.append("Loaded library files:\nStdlib.Arith.Factorial")
                    elif cmd.startswith("Check "):
                        out.append("Prop")
                    else:
                        out.append("fact_le: forall n m : nat, n <= m -> fact n <= fact m")
                return out

            job.query_each = fake_query_each
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                with self.assertRaises(SystemExit) as ctx:
                    stdlib.search(job, [rel])
            self.assertEqual(ctx.exception.code, 1)
            # 1 failed batch + 3 isolated retries + 1 deduplicated About call.
            self.assertEqual(len(calls), 5)
            # Second succeeding isolated query reuses libraries but still sends setup.
            self.assertEqual(calls[3], [
                'Set Warnings "-all". Set Printing Width 100000.',
                'Search "fact".',
            ])
            self.assertEqual(calls[4], ['Set Warnings "-all".', "About fact_le."])
            out = buf.getvalue()
            self.assertIn("== (_ <= fact _) ==\nStdlib.Arith.Factorial  fact_le : ", out)
            self.assertIn('== (1 + true) ==\nError: The term "true" has type "bool"', out)
            self.assertIn("== fact ==\nStdlib.Arith.Factorial  fact_le : ", out)


class StdlibTest(ProofCLI):
    def test_default_search_and_bool_scope(self):
        out = self.invoke("search", "(_ + S _)")
        self.assertIn("Corelib.Init.Peano  plus_n_Sm", out)
        self.assertIn("Stdlib.Arith.PeanoNat  PeanoNat.Nat.add_succ_r", out)
        self.assertNotIn("_as_OT", out)
        self.assertEqual(len(out.splitlines()), 16)
        self.assertIn("limit 15", out)
        out = self.invoke("search", "(_ && _ = _)")
        self.assertIn("Stdlib.Bool.Bool", out)
        self.assertIn("&&", out)

    def test_list_notation_and_nat_comparison(self):
        self.assertIn("Stdlib.Lists.List  List.length_app", self.invoke("search", "(length (_ ++ _))"))
        self.assertIn("PeanoNat.Nat.ltb_lt", self.invoke("search", "(_ <? _ = true)"))
        self.assertIn("Stdlib.ZArith.BinInt  Z.add_comm", self.invoke("search", "((_ + _ = _ + _)%Z)"))

    def test_multiple_items_and_module_filters(self):
        out = self.invoke("search", "add_succ", "(_ + S _)", "--in", "PeanoNat")
        self.assertIn("PeanoNat.Nat.add_succ_r : ", out)
        self.assertNotIn("plus_n_Sm", out)

    def test_name_and_limits(self):
        for query in ("orb_true_iff", "add_succ", "comm"):
            out = self.invoke("search", query)
            self.assertIn(query, out)
            self.assertIn("Stdlib.", out)
        out = self.invoke("search", "length_app", "--limit", "1")
        self.assertEqual(len(out.splitlines()), 2)
        self.assertIn("more matches", out)
        self.assertEqual(self.invoke("search", "RocqProofNoSuchLemma"), "No matching declarations\n")

    def test_malformed_items_and_injection(self):
        for items in [("",), ('"missing',), ("(* unfinished",), ("(_ + _",), (")(",),
                      ("(", ")"), ('"open', 'close"'), ("nat. Print All",),
                      ("nat.(* nested (* ok *) *) Print All",), ('"name".\nPrint All.',)]:
            with self.subTest(items=items):
                out = self.invoke("search", *items, ok=False)
                self.assertTrue(out.startswith("rocq-proof: "), out)
                self.assertNotIn("Error:", out)
        self.assertIn("expected a qualified", self.invoke("search", "nat", "--in", "Foo. Print All", ok=False))
        self.assertIn("--limit", self.invoke("search", "nat", "--limit", "0", ok=False))

    def test_rocq_errors(self):
        for item, reason in [("(1 + true)", 'expected to have type "nat"'), ("(_ + )", "Syntax error")]:
            with self.subTest(item=item):
                out = self.invoke("search", item, ok=False)
                self.assertTrue(out.startswith("rocq-proof: Error:"), out)
                self.assertIn(reason, out)
        out = self.invoke("search", "nat", "--in", "RocqProofNoSuchModule", ok=False)
        self.assertIn("Error: Module/Section RocqProofNoSuchModule not found", out)

    def test_batch_cli_validation_and_injection(self):
        for args in [
            ("search",),
            ("search", "add_succ", "-q", "divide_dec"),
            ("search", "-q", "add_succ", "--limit", "5", "extra"),
            ("search", "-q"),
            ("search", "-q", "add_succ", "--limit", "0"),
        ]:
            with self.subTest(args=args):
                out = self.invoke(*args, ok=False)
                self.assertIn("usage: rocq-proof", out)
        for bad in [
            ("-q", "add_succ", "-q", ""),
            ("-q", "add_succ", "-q", "nat. Print All"),
            ("-q", "add_succ", "-q", "(_ + _"),
            ("-q", '"open', 'close"'),
        ]:
            with self.subTest(bad=bad):
                out = self.invoke("search", *bad, ok=False)
                self.assertTrue(out.startswith("rocq-proof: "), out)
                self.assertNotIn("Error:", out)
                self.assertNotIn("== add_succ ==", out)

    def test_batch_search_single_rocq_invocation(self):
        for limit, expect_single_total in [(3, True), (15, False)]:
            with self.subTest(limit=limit):
                with tempfile.TemporaryDirectory(dir=self.root) as ws:
                    tree = Path(ws)
                    args = types.SimpleNamespace(
                        root=tree, maps=[], file=None, module=None, limit=limit,
                        query=[], queries=[["add_succ"], ["(_ && _ = _)"], ["divide_dec"]],
                        timeout=30.0, jobs=1, rebuild=False,
                    )
                    job = proof.Project(tree, proof.cache_dir(), args)
                    calls = []
                    orig_query = job.query_each

                    def spy_query(target, commands):
                        calls.append(list(commands))
                        return orig_query(target, commands)

                    job.query_each = spy_query
                    buf = io.StringIO()
                    with patch.object(stdlib, "prelude", wraps=stdlib.prelude) as spy_prelude:
                        with contextlib.redirect_stdout(buf):
                            stdlib.search(job, [])
                    self.assertEqual(spy_prelude.call_count, 1)
                    self.assertGreaterEqual(len(calls), 1)
                    self.assertEqual(calls[0], [
                        "Print Libraries.",
                        'Search "add_succ".',
                        "Check (_ && _ = _).",
                        "Search (_ && _ = _).",
                        'Search "divide_dec".',
                    ])
                    if expect_single_total:
                        self.assertEqual(len(calls), 1)
                    else:
                        # Any follow-up invocation is solely batched About library disambiguation.
                        self.assertLessEqual(len(calls), 2)
                        if len(calls) == 2:
                            self.assertTrue(all(c.startswith("About ") for c in calls[1]))
                    out = buf.getvalue()
                    self.assertIn("== add_succ ==\n", out)
                    self.assertIn("== (_ && _ = _) ==\n", out)
                    self.assertIn("== divide_dec ==\n", out)
                    self.assertIn("Stdlib.Bool.Bool  Bool.andb_diag", out)
                    self.assertIn("Stdlib.ZArith.Znumtheory  Znumtheory.Zdivide_dec", out)

    def test_batch_search_cli_multi_query_empty_and_error_isolation(self):
        out = self.invoke("search", "-q", "add_succ", "-q", "(_ && _ = _)", "-q", "divide_dec", "--limit", "3")
        sections = out.strip().split("\n\n")
        self.assertEqual(len(sections), 3, out)
        self.assertTrue(sections[0].startswith("== add_succ ==\n"))
        self.assertIn("limit 3", sections[0])
        self.assertTrue(sections[1].startswith("== (_ && _ = _) ==\n"))
        self.assertIn("Stdlib.Bool.Bool", sections[1])
        self.assertIn("limit 3", sections[1])
        self.assertTrue(sections[2].startswith("== divide_dec ==\n"))
        self.assertIn("Stdlib.ZArith.Znumtheory  Znumtheory.Zdivide_dec", sections[2])
        self.assertNotIn("more matches", sections[2])

        scoped = self.invoke("search", "--query", "add_succ", "(_ + S _)", "--query", "add_comm",
                             "--in", "PeanoNat", "--limit", "3")
        self.assertIn("== add_succ (_ + S _) ==\n", scoped)
        self.assertIn("PeanoNat.Nat.add_succ_r : ", scoped)
        self.assertNotIn("plus_n_Sm", scoped)
        self.assertIn("== add_comm ==\n", scoped)
        self.assertIn("PeanoNat.Nat.add_comm : ", scoped)

        with_empty = self.invoke("search", "-q", "RocqProofNoSuchLemma", "-q", "divide_dec")
        self.assertIn("== RocqProofNoSuchLemma ==\nNo matching declarations", with_empty)
        self.assertIn("== divide_dec ==\nStdlib.ZArith.Znumtheory  Znumtheory.Zdivide_dec", with_empty)

        single_flag = self.invoke("search", "-q", "divide_dec")
        single_pos = self.invoke("search", "divide_dec")
        self.assertTrue(single_flag.startswith("== divide_dec ==\n"))
        self.assertNotIn("==", single_pos)
        self.assertEqual(single_flag, "== divide_dec ==\n" + single_pos)

        isolated = self.invoke("search", "-q", "add_succ", "-q", "(1 + true)", "-q", "divide_dec",
                               "--limit", "2", ok=False)
        self.assertIn("== add_succ ==\n", isolated)
        self.assertIn("add_succ", isolated)
        self.assertIn("== (1 + true) ==\nError:", isolated)
        self.assertIn('expected to have type "nat"', isolated)
        self.assertIn("== divide_dec ==\nStdlib.ZArith.Znumtheory  Znumtheory.Zdivide_dec", isolated)

    def test_prefix_batch_search_single_rocq_invocation(self):
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            rel = Path("File.v")
            (tree / rel).write_text(
                "From Stdlib Require Import Arith.PeanoNat Arith.Factorial.\n"
                "Lemma fact_div_self (n : nat) : Nat.divide (fact n) (fact n).\n"
                "Proof. apply Nat.divide_refl. Qed.\n"
                "\n"
                "(* line 5 *)\n"
                "Lemma broken : False.\n"
                "Proof.\n"
                "  exact missing.\n"
                "Qed.\n"
            )
            args = types.SimpleNamespace(
                mode="search", root=tree, maps=[], file=rel, module=None, at="5", limit=5,
                query=[], queries=[["(Nat.divide _ (fact _))"], ["(_ <= fact _)"]],
                timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, proof.cache_dir(), args)
            calls = []
            orig_query = job.query_each

            def spy_query(target, commands):
                calls.append(list(commands))
                return orig_query(target, commands)

            job.query_each = spy_query
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.search(job, [rel])
            self.assertEqual(calls[0], [
                'Set Warnings "-all". Set Printing Width 100000.',
                "Print Libraries.",
                "Check (Nat.divide _ (fact _)).",
                "Search (Nat.divide _ (fact _)).",
                "Check (_ <= fact _).",
                "Search (_ <= fact _).",
            ])
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[1][0], 'Set Warnings "-all".')
            self.assertTrue(all(c.startswith("About ") for c in calls[1][1:]))
            out = buf.getvalue()
            self.assertIn("== (Nat.divide _ (fact _)) ==\nFile.v  fact_div_self : ", out)
            self.assertIn("== (_ <= fact _) ==\nStdlib.Arith.Factorial  fact_le : ", out)


class AboutTest(ProofCLI):
    def test_project_source_then_cached_and_prefix(self):
        sub = self.root / "sub"
        sub.mkdir()
        (sub / "_CoqProject").write_text("-Q . Demo\n")
        source = sub / "Base.v"
        source.write_text("Lemma sample {A : Type} (x : A) : x=x.\nProof. reflexivity. Qed.\n")
        args = ("about", "sample", "--root", "sub")
        out = self.invoke(*args)
        self.assertIn("Base.v:1", out)
        self.assertIn("Lemma sample {A : Type} (x : A) : x=x (source)", out)
        self.invoke("check", str(source))
        out = self.invoke(*args)
        self.assertIn("Arguments Base.sample", out)
        self.assertIn("Demo.Base.sample", out)
        self.assertNotIn("(source)", out)
        self.assertIn("Arguments sample", self.invoke("about", "sample", "--in", str(source)))
        source.write_text("Goal forall n:nat, n=n.\nProof. intro n.\nexact missing.\n")
        out = self.invoke("about", "n", "eq_refl", "--in", f"{source}:3")
        self.assertRegex(out, r"\bn\s*:\s*nat\b")
        self.assertIn("Arguments eq_refl", out)

    def test_stdlib_identifiers_and_partial_failure(self):
        out = self.invoke("about", "Nat.add_comm", "orb_true_iff", "RocqProofUnknown", ok=False)
        for part in ("Require Import Stdlib.Arith.PeanoNat.", "Arguments Nat.add_comm",
                     "Declared in library", "Stdlib.Bool.Bool.orb_true_iff", "RocqProofUnknown"):
            self.assertIn(part, out)

    def test_notations_scopes_and_alphanumeric_fallback(self):
        self.file.write_text('Infix "+" := Nat.add.\nNotation "x + y" := (Nat.add x y).\n')
        out = self.invoke("about", "+", "mod", "&&", "++", '"::"', "_ + _")
        for part in ("Example.v:1", "Example.v:2", "nat_scope", "type_scope", "positive_scope",
                     "Z_scope", "bool_scope", "list_scope", "Nat.modulo", "(from Stdlib.ZArith.BinInt)"):
            self.assertIn(part, out)
        self.file.write_text('From Stdlib Require Import Arith.PeanoNat.\n')
        self.assertIn("Nat.modulo", self.invoke("about", "mod", "--in", "Example.v"))
