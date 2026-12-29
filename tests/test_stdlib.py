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
    source = importlib.import_module("rocq_source")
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

    def test_space_containing_query_wrapping_and_quoted_preservation(self):
        self.assertEqual(
            stdlib.search_command(["IsHSet nat"], None),
            (True, ["Check (IsHSet nat)."], "Search (IsHSet nat)."),
        )
        self.assertEqual(
            stdlib.search_command(["list nat"], None),
            (True, ["Check (list nat)."], "Search (list nat)."),
        )
        self.assertEqual(
            stdlib.search_command(["(list nat)"], None),
            (True, ["Check (list nat)."], "Search (list nat)."),
        )
        self.assertEqual(
            stdlib.search_command(["MyPred ?x"], None),
            (True, [], "Search (MyPred ?x)."),
        )
        self.assertEqual(
            stdlib.search_command(["MyPred", "nat"], None),
            (False, [], 'Search "MyPred" "nat".'),
        )
        self.assertEqual(
            stdlib.search_command(['"foo bar"'], None),
            (False, [], 'Search "foo bar".'),
        )
        self.assertEqual(
            stdlib.search_command(['"a" ++ "b"'], None),
            (True, ['Check ("a" ++ "b").'], 'Search ("a" ++ "b").'),
        )
        self.assertEqual(
            stdlib.search_command(["MyWrap _"], "ExtLib.ExtMod"),
            (True, ["Check (MyWrap _)."], "Search (MyWrap _) inside ExtLib.ExtMod."),
        )

    def test_noinit_prelude_uses_require_import(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            args = types.SimpleNamespace(coq_args=("-noinit",))
            job = types.SimpleNamespace(tree=root, coqlib=root / "no-coqlib", args=args)
            env = stdlib.prelude(job, module="ExtLib.ExtMod")
            self.assertIn("Require Import ExtLib.ExtMod.\n", (root / env).read_text())

    def test_parse_libraries_handles_noinit_empty_list(self):
        self.assertEqual(stdlib.parse_libraries("Loaded library files: none"), set())
        self.assertEqual(stdlib.parse_libraries("Loaded library files:\n"), set())
        self.assertEqual(stdlib.parse_libraries("Loaded library files:"), set())
        self.assertEqual(
            stdlib.parse_libraries("Loaded library files: \n  ExtLib.ExtBase\n  ExtLib.ExtMod\n"),
            {"ExtLib.ExtBase", "ExtLib.ExtMod"},
        )
        with self.assertRaises(diagnostics.ProofError):
            stdlib.parse_libraries("unexpected")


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

    def test_space_containing_queries_standard_prefix_and_multi_arg(self):
        std_out = self.invoke("search", "list nat", "--limit", "5")
        self.assertIn("list nat", std_out)
        self.assertIn("Stdlib.", std_out)

        std_batch = self.invoke("search", "-q", "list nat", "-q", "add_succ", "--limit", "3")
        self.assertIn("== list nat ==\n", std_batch)
        self.assertIn("list nat", std_batch)
        self.assertIn("== add_succ ==\n", std_batch)
        self.assertIn("add_succ", std_batch)

        self.file.write_text(
            "Notation MyPred A := (A -> Prop).\n"
            "Lemma my_pred_nat_ok : MyPred nat -> Prop.\n"
            "Proof. exact (fun _ => True). Qed.\n"
            "Definition MyPred_nat_name : nat := 0.\n"
            "Definition sample_list : list nat := nil.\n"
        )
        pred_out = self.invoke("search", "MyPred nat", "--in", "Example.v:end")
        self.assertIn("Example.v  my_pred_nat_ok :", pred_out)
        self.assertNotIn("MyPred_nat_name", pred_out)

        multi_out = self.invoke("search", "MyPred", "nat", "--in", "Example.v:end")
        self.assertIn("Example.v  MyPred_nat_name :", multi_out)
        self.assertNotIn("my_pred_nat_ok", multi_out)

        batch_out = self.invoke(
            "search", "-q", "MyPred nat", "-q", "list nat", "-q", "MyPred", "nat",
            "--in", "Example.v:end",
        )
        sections = batch_out.strip().split("\n\n")
        self.assertEqual(len(sections), 3, batch_out)
        self.assertTrue(sections[0].startswith("== MyPred nat ==\n"))
        self.assertIn("Example.v  my_pred_nat_ok :", sections[0])
        self.assertNotIn("MyPred_nat_name", sections[0])
        self.assertTrue(sections[1].startswith("== list nat ==\n"))
        self.assertIn("Example.v  sample_list : list nat", sections[1])
        self.assertTrue(sections[2].startswith("== MyPred nat ==\n"))
        self.assertIn("Example.v  MyPred_nat_name :", sections[2])
        self.assertNotIn("my_pred_nat_ok", sections[2])


class AboutUnitTest(unittest.TestCase):
    def _make_job(self, root: Path):
        args = types.SimpleNamespace(root=root, maps=[], timeout=30.0, jobs=1, rebuild=False)
        return types.SimpleNamespace(tree=root, coqlib=root / "no-coqlib", args=args)

    def test_describe_single_batch_mixed_targets_and_universes(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root)
            calls = []

            def fake_query_each(target, commands):
                calls.append(list(commands))
                out = []
                for cmd in commands:
                    if cmd == "Set Printing Universes.":
                        out.append("")
                    elif cmd == "Print Libraries.":
                        out.append("Loaded library files:\nCorelib.Init.Logic Stdlib.Demo")
                    elif cmd == "About eq.":
                        out.append(
                            "eq : forall {A : Type@{eq.u0}}, A -> A -> Prop\n"
                            "Expands to: Inductive Corelib.Init.Logic.eq"
                        )
                    elif cmd == "About MyPred.":
                        out.append(
                            "Notation MyPred A := (A -> Prop)\n"
                            "Expands to: Notation Stdlib.Demo.MyPred"
                        )
                    elif cmd == "About missing.":
                        out.append("missing not a defined object.")
                    elif cmd == "About mod.":
                        out.append("mod not a defined object.")
                    elif cmd == 'Locate "mod".':
                        out.append('Notation "x mod y" := (Nat.modulo x y) : nat_scope')
                    elif cmd == 'Locate "+".':
                        out.append('Notation "x + y" := (Nat.add x y) : nat_scope')
                    elif cmd.startswith('Locate "'):
                        out.append("Unknown notation")
                    elif cmd.startswith("Locate "):
                        out.append("No object of basename")
                    else:
                        raise AssertionError(f"unexpected command: {cmd}")
                return out

            job.query_each = fake_query_each
            results = list(stdlib.describe(
                job, Path("Ctx.v"), ["eq", "missing", "MyPred", "mod", "+"],
                standard=True, universes=True,
            ))
            self.assertEqual(len(calls), 1)
            self.assertEqual(calls[0], [
                "Set Printing Universes.",
                "About eq.", 'Locate "eq".', "Locate eq.",
                "About missing.", 'Locate "missing".', "Locate missing.",
                "About MyPred.", 'Locate "MyPred".', "Locate MyPred.",
                "About mod.", 'Locate "mod".', "Locate mod.",
                'Locate "+".',
                "Print Libraries.",
            ])
            self.assertEqual([name for name, _ in results], ["eq", "missing", "MyPred", "mod", "+"])
            self.assertIn("Type@{eq.u0}", results[0][1])
            self.assertIn("Require Import Corelib.Init.Logic.", results[0][1])
            self.assertIsNone(results[1][1])
            self.assertIn("Notation MyPred A := (A -> Prop)", results[2][1])
            self.assertIn("Require Import Stdlib.Demo.", results[2][1])
            self.assertEqual(results[3], ("mod", 'Notation "x mod y" := (Nat.modulo x y) : nat_scope'))
            self.assertEqual(results[4], ("+", 'Notation "x + y" := (Nat.add x y) : nat_scope'))

            calls.clear()
            local_res = list(stdlib.describe(
                job, Path("Ctx.v"), ["MyPred", "missing", "mod"],
                standard=False, universes=False,
            ))
            self.assertEqual(len(calls), 1)
            self.assertEqual(calls[0], [
                "About MyPred.", 'Locate "MyPred".',
                "About missing.", 'Locate "missing".',
                "About mod.", 'Locate "mod".',
            ])
            self.assertEqual(local_res, [
                ("MyPred", "Notation MyPred A := (A -> Prop)\nExpands to: Notation Stdlib.Demo.MyPred"),
                ("missing", None),
                ("mod", 'Notation "x mod y" := (Nat.modulo x y) : nat_scope'),
            ])

    def test_describe_short_name_redirects_batched_preserving_order(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root)
            calls = []

            def fake_query_each(target, commands):
                calls.append(list(commands))
                out = []
                for cmd in commands:
                    if cmd == "Set Printing Universes.":
                        out.append("")
                    elif cmd == "Print Libraries.":
                        out.append("Loaded library files:\nCorelib.Init.Logic Stdlib.A Stdlib.B")
                    elif cmd == "About eq.":
                        out.append("eq : Type@{eq.u0}\nExpands to: Inductive Corelib.Init.Logic.eq")
                    elif cmd == "About Stdlib.A.short_a.":
                        out.append("Stdlib.A.short_a : Type@{uA}\nExpands to: Constant Stdlib.A.short_a")
                    elif cmd == "About Stdlib.B.short_b.":
                        out.append("Stdlib.B.short_b : Type@{uB}\nExpands to: Inductive Stdlib.B.short_b")
                    elif cmd.startswith("About "):
                        name = cmd[len("About "):-1]
                        out.append(f"{name} not a defined object.")
                    elif cmd.startswith('Locate "'):
                        out.append("Unknown notation")
                    elif cmd == "Locate short_a.":
                        out.append("Constant Stdlib.A.short_a")
                    elif cmd == "Locate short_b.":
                        out.append("Inductive Stdlib.B.short_b")
                    elif cmd.startswith("Locate "):
                        out.append("No object of basename")
                    else:
                        raise AssertionError(f"unexpected command: {cmd}")
                return out

            job.query_each = fake_query_each
            results = list(stdlib.describe(
                job, Path("Ctx.v"), ["eq", "short_a", "missing", "short_b", "short_a"],
                standard=True, universes=True,
            ))
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[1], [
                "Set Printing Universes.",
                "About Stdlib.A.short_a.",
                "About Stdlib.B.short_b.",
            ])
            self.assertEqual(
                [name for name, _ in results],
                ["eq", "Stdlib.A.short_a", "missing", "Stdlib.B.short_b", "Stdlib.A.short_a"],
            )
            self.assertIn("Require Import Corelib.Init.Logic.", results[0][1])
            self.assertIn("Type@{uA}", results[1][1])
            self.assertIn("Require Import Stdlib.A.", results[1][1])
            self.assertIsNone(results[2][1])
            self.assertIn("Type@{uB}", results[3][1])
            self.assertIn("Require Import Stdlib.B.", results[3][1])
            self.assertEqual(results[4], results[1])

    def test_describe_keyword_syntax_error_bisection_and_fail_fast(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root)
            calls = []

            def fake_query_each(target, commands):
                calls.append(list(commands))
                if any(c in ("About let.", "About mod.") for c in commands):
                    raise diagnostics.ProofError("Error: Syntax error: [smart_global] expected after 'About'.")
                out = []
                for cmd in commands:
                    if cmd == "Print Libraries.":
                        out.append("Loaded library files:\nCorelib.Init.Logic Corelib.Init.Datatypes Stdlib.A")
                    elif cmd == "About eq.":
                        out.append("eq : Prop\nExpands to: Inductive Corelib.Init.Logic.eq")
                    elif cmd == "About nat.":
                        out.append("nat : Set\nExpands to: Inductive Corelib.Init.Datatypes.nat")
                    elif cmd == "About short_a.":
                        out.append("short_a not a defined object.")
                    elif cmd == "About Stdlib.A.short_a.":
                        out.append("Stdlib.A.short_a : nat\nExpands to: Constant Stdlib.A.short_a")
                    elif cmd == 'Locate "mod".':
                        out.append('Notation "x mod y" := (Nat.modulo x y) : nat_scope')
                    elif cmd.startswith('Locate "'):
                        out.append("Unknown notation")
                    elif cmd == "Locate short_a.":
                        out.append("Constant Stdlib.A.short_a")
                    elif cmd.startswith("Locate "):
                        out.append("No object of basename")
                    else:
                        raise AssertionError(f"unexpected command: {cmd}")
                return out

            job.query_each = fake_query_each
            results = list(stdlib.describe(
                job, Path("Ctx.v"), ["eq", "let", "mod", "nat", "short_a"],
                standard=True, universes=False,
            ))
            self.assertEqual(
                [name for name, _ in results],
                ["eq", "let", "mod", "nat", "Stdlib.A.short_a"],
            )
            self.assertIn("Require Import Corelib.Init.Logic.", results[0][1])
            self.assertIsNone(results[1][1])
            self.assertEqual(results[2], ("mod", 'Notation "x mod y" := (Nat.modulo x y) : nat_scope'))
            self.assertIn("Require Import Corelib.Init.Datatypes.", results[3][1])
            self.assertIn("Require Import Stdlib.A.", results[4][1])
            # Libraries fetched once and reused for subsequent sibling batches and redirect follow-up.
            self.assertEqual(sum("Print Libraries." in c for c in calls if not any(k in c for k in ("About let.", "About mod."))), 1)
            self.assertEqual(calls[-1], ["About Stdlib.A.short_a."])

            # Broken prefix fails fast via bisection on first leaf without probing remaining siblings.
            prefix_calls = []

            def broken_prefix(target, commands):
                prefix_calls.append(list(commands))
                raise diagnostics.ProofError("Error: broken prefix")

            job.query_each = broken_prefix
            with self.assertRaises(diagnostics.ProofError):
                list(stdlib.describe(job, Path("Ctx.v"), ["a", "b", "c", "d"]))
            self.assertEqual(len(prefix_calls), 4)
            self.assertFalse(any("About c." in c or "About d." in c for c in prefix_calls[1:]))

            # Non-NAME batches do not bisect on ProofError.
            prefix_calls.clear()
            with self.assertRaises(diagnostics.ProofError):
                list(stdlib.describe(job, Path("Ctx.v"), ["+", "&&"]))
            self.assertEqual(len(prefix_calls), 1)

            # RocqTimeout propagates immediately without bisection.
            timeout_calls = []

            def timed_out(target, commands):
                timeout_calls.append(list(commands))
                raise diagnostics.RocqTimeout("timed out")

            job.query_each = timed_out
            with self.assertRaises(diagnostics.RocqTimeout):
                list(stdlib.describe(job, Path("Ctx.v"), ["a", "b"]))
            self.assertEqual(len(timeout_calls), 1)

    def test_about_in_parsing_validation(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws).resolve()
            (root / "Example.v").write_text("Definition x := 1.\n")
            for ctx, expected_at in [("Example.v", "end"), ("Example.v:end", "end"), ("Example.v:1", "1")]:
                with self.subTest(context=ctx):
                    args = types.SimpleNamespace(mode="about", root=root, context=ctx, targets=["x"])
                    proof.normalize_paths(args)
                    self.assertEqual(args.file, Path("Example.v"))
                    self.assertEqual(args.at, expected_at)
            for bad in ("Example.v:0", "Example.v:01", "Example.v:-1", "Example.v:",
                        "Example.v:abc", "Example.v:1:0", ":end", "Example.txt:end"):
                with self.subTest(bad=bad), self.assertRaises(diagnostics.ProofError) as ctx:
                    args = types.SimpleNamespace(mode="about", root=root, context=bad, targets=["x"])
                    proof.normalize_paths(args)
                self.assertEqual(str(ctx.exception), "expected FILE.v[:LINE|:end]")

    def test_describe_compacts_universes_unless_requested(self):
        with tempfile.TemporaryDirectory(dir=os.getenv("SCRATCH_DIR")) as ws:
            root = Path(ws)
            job = self._make_job(root)
            univs = " ".join(["u", *(f"u{i}" for i in range(201))])
            big_output = (
                f"big@{{{univs}}} : forall (A : Type) (x : A), A = x\n"
                "(* u u0 <= u200 |= *)\n"
                "big is universe polymorphic\n"
                "Expands to: Constant HoTT.big"
            )
            abbr_output = (
                f"Notation BigAbbr@{{{univs}}} A := (A -> A)\n"
                "Expands to: Notation HoTT.BigAbbr"
            )
            short_output = "small@{u u0} : nat\nExpands to: Constant HoTT.small"
            calls = []

            def fake_query_each(target, commands):
                calls.append(list(commands))
                out = []
                for cmd in commands:
                    if cmd == "Set Printing Universes.":
                        out.append("")
                    elif cmd == "About big.":
                        out.append(big_output)
                    elif cmd == "About small.":
                        out.append(short_output)
                    elif cmd == "About BigAbbr.":
                        out.append(abbr_output)
                    elif cmd.startswith('Locate "'):
                        out.append("Unknown notation")
                    else:
                        raise AssertionError(f"unexpected command: {cmd}")
                return out

            job.query_each = fake_query_each
            compacted = list(stdlib.describe(job, Path("Ctx.v"), ["big", "small", "BigAbbr"], universes=False))
            self.assertEqual(len(calls), 1)
            self.assertEqual(compacted[0][0], "big")
            self.assertIn("big@{...} : forall (A : Type) (x : A), A = x", compacted[0][1])
            self.assertNotIn("u200", compacted[0][1].splitlines()[0])
            self.assertEqual(compacted[1], ("small", short_output))
            self.assertIn("Notation BigAbbr@{...} A := (A -> A)", compacted[2][1])
            self.assertNotIn("u200", compacted[2][1])

            calls.clear()
            verbatim = list(stdlib.describe(job, Path("Ctx.v"), ["big", "small", "BigAbbr"], universes=True))
            self.assertEqual(len(calls), 1)
            self.assertEqual(verbatim[0], ("big", big_output))
            self.assertIn("u200", verbatim[0][1])
            self.assertEqual(verbatim[1], ("small", short_output))
            self.assertEqual(verbatim[2], ("BigAbbr", abbr_output))

    def test_brief_about_preserves_type_body_under_huge_universes(self):
        univs = " ".join(["u", *(f"u{i}" for i in range(200))])
        constraint_lines = "\n".join(f"  u{i} <= u{i + 1}" for i in range(120))
        huge_univ_about = (
            f"HugeRec@{{{univs}}} :\n"
            f"forall (A : Type@{{u0}}) (x : A), Ret@{{{univs}}} A x = x\n"
            f"(* {univs} |= {constraint_lines} *)\n\n"
            "HugeRec is universe polymorphic\n"
            "Arguments HugeRec A%_type_scope x\n"
            "HugeRec is transparent\n"
            "Expands to: Constant Demo.HugeRec\n"
            "Declared in library Demo, line 10, characters 11-18\n"
        )
        distilled = stdlib.brief_about(huge_univ_about)
        lines = distilled.splitlines()
        self.assertLess(len(lines[0]), 620)
        self.assertIn("HugeRec@{u u0 u1 … (197 more) … u199} :", lines[0])
        self.assertIn("forall (A : Type@{u0}) (x : A), Ret@{u u0 u1 … (197 more) … u199} A x = x", lines[0])
        self.assertTrue(lines[1].startswith("(* u u0 u1 … (197 more) … u199 |= "), lines[1])
        self.assertIn("more constraint lines", lines[1])
        self.assertLess(len(lines[1]), 300)
        self.assertIn("Arguments HugeRec A%_type_scope x", lines)
        self.assertIn("Declared in library Demo, line 10, characters 11-18", lines)
        self.assertNotIn("is universe polymorphic", distilled)
        self.assertNotIn("is transparent", distilled)

        # Wide (>80 chars) list with <=8 levels also compresses; short lists stay intact.
        wide_levels = " ".join(f"Very.Long.Module.Path.u{i}" for i in range(5))
        wide_about = (
            f"Wide@{{{wide_levels}}} : Type@{{u0}} -> nat\n"
            f"(* {wide_levels} |= *)\n\n"
            "Declared in library Demo, line 1, characters 0-4\n"
        )
        wide_lines = stdlib.brief_about(wide_about).splitlines()
        self.assertIn(
            "Wide@{Very.Long.Module.Path.u0 Very.Long.Module.Path.u1 Very.Long.Module.Path.u2 "
            "… (1 more) … Very.Long.Module.Path.u4} : Type@{u0} -> nat",
            wide_lines[0],
        )

        short_about = (
            "Short@{u0 u1 u2 u3} :\n"
            "Type@{u0} -> Type@{u1} -> Type@{max(u0,u1)}\n"
            "(* u0 u1 u2 u3 |= u0 <= u1 *)\n\n"
            "Declared in library Demo, line 2, characters 0-5\n"
        )
        short_lines = stdlib.brief_about(short_about).splitlines()
        self.assertEqual(short_lines[0], "Short@{u0 u1 u2 u3} : Type@{u0} -> Type@{u1} -> Type@{max(u0,u1)}")
        self.assertEqual(short_lines[1], "(* u0 u1 u2 u3 |= u0 <= u1 *)")

    def test_eof_import_header_allow_top_local_defs(self):
        local_defs_src = (
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "Local Open Scope nat_scope.\n"
            "Local Definition d := 1.\n"
            "#[local] Lemma l : d = 1. Proof. reflexivity. Qed.\n"
            "#[universes(polymorphic), local] Definition p := Type.\n"
            "Local Theorem t : True. Proof. exact I. Qed.\n"
            "Local Fact fa : True. Proof. exact I. Qed.\n"
            "Local Remark rk : True. Proof. exact I. Qed.\n"
            "Local Corollary co : True. Proof. exact I. Qed.\n"
            "Local Proposition pr : True. Proof. exact I. Qed.\n"
            "Local Property py : True. Proof. exact I. Qed.\n"
            "Local Example ex : True. Proof. exact I. Qed.\n"
            "Local Fixpoint fx (n : nat) := n.\n"
            "Local CoFixpoint cfx : nat := 0.\n"
            "Local Inductive ind := C.\n"
            "Local CoInductive coind := CC.\n"
            "Local Variant var := V.\n"
            "Local Record rec := { r_x : nat }.\n"
            "Local Structure st := { s_x : nat }.\n"
            "Local Class cl := { c_x : nat }.\n"
            "Local Axiom ax : True.\n"
            "Local Parameter pm : nat.\n"
            "Local Conjecture cj : True.\n"
            "Definition pub := d.\n"
        )
        # Default remains conservative (rejects top-level Local definitions).
        self.assertIsNone(source.eof_import_header(local_defs_src))
        self.assertEqual(
            source.eof_import_header(local_defs_src, allow_top_local_defs=True),
            ["From Stdlib Require Import Arith.PeanoNat.", "Local Open Scope nat_scope."],
        )

        # Unsafe top-level local commands, section/module imports, late headers, and unclosed scopes stay rejected.
        still_rejected = [
            ("local_notation", 'Local Notation "x ++ y" := (x + y).\n'),
            ("local_infix", 'Local Infix "++" := Nat.add.\n'),
            ("local_ltac", "Local Ltac mytac := idtac.\n"),
            ("local_instance", "Local Instance inst : True := I.\n"),
            ("local_existing_instance", "Local Existing Instance inst.\n"),
            ("local_coercion", "Local Coercion id : nat >-> nat.\n"),
            ("local_hint", "Local Hint Resolve eq_refl : core.\n"),
            ("local_arguments", "Local Arguments id {A} x.\n"),
            ("local_module", "Local Module M. Definition x := 1. End M.\n"),
            ("local_where_notation", 'Local Fixpoint f (n : nat) := n where "x @@ y" := (f x).\n'),
            ("attr_local_scope", "#[local] Open Scope nat_scope.\n"),
            ("late_local_set", "Local Definition d := 1.\nLocal Set Implicit Arguments.\n"),
            ("late_local_unset", "Local Definition d := 1.\nLocal Unset Implicit Arguments.\n"),
            ("late_local_scope", "Local Definition d := 1.\nLocal Open Scope nat_scope.\n"),
            ("late_local_import", "Local Definition d := 1.\nLocal Import Nat.\n"),
            ("late_local_export", "Local Definition d := 1.\nLocal Export Nat.\n"),
            ("top_module_import", "Module Import M. Definition x := 1. End M.\n"),
            ("top_let", "Let x := 1.\n"),
            ("top_variable", "Variable A : Type.\n"),
            ("top_variables", "Variables A B : Type.\n"),
            ("top_hypothesis", "Hypothesis H : True.\n"),
            ("top_hypotheses", "Hypotheses H1 H2 : True.\n"),
            ("top_context", "Context (A : Type).\n"),
            ("unclosed_section", "Local Definition d := 1.\nSection S.\nDefinition x := d.\n"),
            ("unclosed_proof", "Local Lemma l : True.\nProof.\n"),
        ]
        for label, src in still_rejected:
            with self.subTest(case=label):
                self.assertIsNone(source.eof_import_header(src, allow_top_local_defs=True))

    def test_about_suggestions_qualified_prefix_and_local_ranking(self):
        maps = [("-Q", ".", "Presheaf")]

        def cand(name: str, file: str, *, local: bool = False) -> dict:
            mod, _, leaf = name.rpartition(".")
            return {
                "kind": "Definition",
                "file": file,
                "line": 1,
                "module": mod,
                "name": name,
                "statement": f"Definition {leaf}",
                "local": local,
            }

        cands = [
            cand("Presheaf.EffRelativeCode.RelativeCode.encode", "EffRelativeCode.v", local=True),
            cand("Presheaf.EffRelativeCode.RelativeCode.encode_spec", "EffRelativeCode.v"),
            cand("Presheaf.EffRelativeCode.RelativeCode.encode_helper", "EffRelativeCode.v", local=True),
            cand("Presheaf.EffRelativeCode.RelativeCode.decode", "EffRelativeCode.v"),
            cand("Presheaf.Other.Other.encode", "Other.v"),
            cand("Presheaf.Other.Other.encode_alt", "Other.v"),
            cand("Presheaf.Consumer.LocalMod.shared", "Consumer.v", local=True),
            cand("Presheaf.Consumer.PubMod.shared", "Consumer.v"),
            cand("Presheaf.Other.Other.shared", "Other.v"),
            cand("Presheaf.Consumer.LocalMod.only_local", "Consumer.v", local=True),
        ]

        # Qualified query: exact suffix match ranks first even when local, ahead of same-module & other-file public.
        hints_exact = stdlib._about_suggestions("RelativeCode.encode", cands, Path("Consumer.v"), maps)
        self.assertEqual(hints_exact[0], "EffRelativeCode.RelativeCode.encode (local)")
        self.assertEqual(hints_exact[1], "EffRelativeCode.RelativeCode.encode_spec")
        self.assertEqual(hints_exact[2], "EffRelativeCode.RelativeCode.encode_helper (local)")
        self.assertLess(hints_exact.index("EffRelativeCode.RelativeCode.decode"), hints_exact.index("Other.Other.encode"))
        self.assertEqual(len(hints_exact), 5)

        # Public exact suffix match still ranks ahead of local exact suffix match.
        both_cands = [
            cand("Presheaf.A.RelativeCode.encode", "A.v", local=True),
            cand("Presheaf.B.RelativeCode.encode", "B.v", local=False),
        ]
        self.assertEqual(
            stdlib._about_suggestions("RelativeCode.encode", both_cands, Path("Consumer.v"), maps),
            ["B.RelativeCode.encode", "A.RelativeCode.encode (local)"],
        )

        # Qualified query from the same file still widens to module-prefixed display instead of repeating query.
        hints_same = stdlib._about_suggestions("RelativeCode.encode", cands, Path("EffRelativeCode.v"), maps)
        self.assertEqual(hints_same[0], "EffRelativeCode.RelativeCode.encode (local)")

        # Qualified typo ranks same-module candidates (public before local on equal similarity) before other-file matches.
        hints_mod = stdlib._about_suggestions("RelativeCode.encod", cands, Path("Consumer.v"), maps)
        self.assertEqual(hints_mod[:3], [
            "EffRelativeCode.RelativeCode.encode_spec",
            "EffRelativeCode.RelativeCode.encode (local)",
            "EffRelativeCode.RelativeCode.encode_helper (local)",
        ])
        self.assertIn("Other.Other.encode", hints_mod[3:])
        self.assertLessEqual(len(hints_mod), 5)

        # Unqualified query: same-file public -> other-file public -> exact local (local), and fuzzy is public-only.
        hints_unqual = stdlib._about_suggestions("shared", cands, Path("Consumer.v"), maps)
        self.assertEqual(hints_unqual, ["PubMod.shared", "Other.Other.shared", "LocalMod.shared (local)"])
        self.assertEqual(
            stdlib._about_suggestions("only_local", cands, Path("Consumer.v"), maps),
            ["LocalMod.only_local (local)"],
        )
        self.assertEqual(stdlib._about_suggestions("only_locl", cands, Path("Consumer.v"), maps), [])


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

    def test_about_in_end_and_validation(self):
        help_out = self.invoke("about", "--help")
        self.assertIn("FILE.v[:LINE|:end]", help_out)
        self.assertIn("--universes", help_out)

        self.file.write_text("Definition a := 1.\nDefinition b := a + 1.\n")
        self.assertIn("b: not found", self.invoke("about", "b", "--in", "Example.v:1", ok=False))
        end_out = self.invoke("about", "b", "--in", "Example.v:end")
        self.assertIn("b : nat", end_out)
        self.assertIn("Expands to: Constant Example.b", end_out)

        for bad in ("Example.v:0", "Example.v:foo", "Example.v:", "Example.v:1:0"):
            with self.subTest(bad=bad):
                err = self.invoke("about", "b", "--in", bad, ok=False)
                self.assertIn("expected FILE.v[:LINE|:end]", err)

    def test_about_universes_standard_project_in_and_error_isolation(self):
        plain = self.invoke("about", "eq")
        self.assertNotIn("Type@{", plain)

        std = self.invoke("about", "--universes", "eq")
        self.assertIn("Type@{eq.u0}", std)
        self.assertIn("Require Import Corelib.Init.Logic.", std)

        # Single-target error isolation preserves --universes on succeeding targets.
        isolated = self.invoke("about", "--universes", "eq", "RocqProofUnknown", ok=False)
        self.assertIn("Type@{eq.u0}", isolated)
        self.assertIn("Require Import Corelib.Init.Logic.", isolated)
        self.assertIn("RocqProofUnknown: not found", isolated)

        # Works for both compiled project declarations and --in FILE.v[:LINE|:end].
        sub = self.root / "sub"
        sub.mkdir()
        (sub / "_CoqProject").write_text("-Q . Demo\n")
        source = sub / "Base.v"
        source.write_text(
            "Polymorphic Definition poly_id {A : Type} (x : A) : A := x.\n"
            "Goal forall (A : Type) (x : A), poly_id x = x.\n"
            "Proof. intros A x.\n"
            "reflexivity. Qed.\n"
        )
        self.invoke("check", str(source))
        proj = self.invoke("about", "--universes", "poly_id", "--root", "sub")
        self.assertIn("Type@{", proj)
        self.assertIn("Demo.Base.poly_id", proj)

        in_end = self.invoke("about", "--universes", "poly_id", "--in", f"{source}:end")
        self.assertIn("Type@{", in_end)
        self.assertIn("poly_id is universe polymorphic", in_end)

        in_line = self.invoke("about", "--universes", "A", "poly_id", "--in", f"{source}:4")
        self.assertIn("Type@{", in_line)
        self.assertRegex(in_line, r"\bA\s*:\s*Type@\{")

    def test_about_parameterized_abbreviations_in_file_and_project(self):
        sub = self.root / "sub"
        sub.mkdir()
        (sub / "_CoqProject").write_text("-Q . Demo\n")
        base = sub / "Base.v"
        base.write_text(
            "Notation MyPred A := (A -> Prop).\n"
            "Notation MyWrap x := (S x).\n"
        )
        main = sub / "Main.v"
        main.write_text("From Demo Require Import Base.\n")

        # Uncompiled project module falls back to source declaration.
        src_out = self.invoke("about", "MyPred", "--root", "sub")
        self.assertIn("Base.v:1  Notation MyPred A := (A -> Prop) (source)", src_out)

        # Compiled project module resolves abbreviations via About fallback, with and without --universes.
        self.invoke("check", str(base))
        for extra in ((), ("--universes",)):
            with self.subTest(mode="project", extra=extra):
                proj_out = self.invoke("about", *extra, "MyPred", "MyWrap", "--root", "sub")
                self.assertIn("Base.v:1  Demo.Base.MyPred", proj_out)
                self.assertIn("Notation Base.MyPred A := (A -> Prop)", proj_out)
                self.assertIn("Expands to: Notation Demo.Base.MyPred", proj_out)
                self.assertIn("Base.v:2  Demo.Base.MyWrap", proj_out)
                self.assertIn("Notation Base.MyWrap x := (S x)", proj_out)
                self.assertIn("Expands to: Notation Demo.Base.MyWrap", proj_out)
                self.assertNotIn("(source)", proj_out)

                missing_proj = self.invoke(
                    "about", *extra, "MyPred", "RocqProofMissingAbbrev", "--root", "sub", ok=False,
                )
                self.assertIn("Notation Base.MyPred A := (A -> Prop)", missing_proj)
                self.assertIn("RocqProofMissingAbbrev: not found", missing_proj)

            with self.subTest(mode="in_end", extra=extra):
                in_out = self.invoke("about", *extra, "MyPred", "MyWrap", "--in", f"{base}:end")
                self.assertIn("Notation MyPred A := (A -> Prop)", in_out)
                self.assertIn("Expands to: Notation Demo.Base.MyPred", in_out)
                self.assertIn("Notation MyWrap x := (S x)", in_out)
                self.assertIn("Expands to: Notation Demo.Base.MyWrap", in_out)

                imported_out = self.invoke("about", *extra, "MyPred", "MyWrap", "--in", f"{main}:end")
                self.assertIn("Expands to: Notation Demo.Base.MyPred", imported_out)
                self.assertIn("Expands to: Notation Demo.Base.MyWrap", imported_out)

                missing_in = self.invoke(
                    "about", *extra, "MyPred", "RocqProofMissingAbbrev", "--in", f"{base}:end", ok=False,
                )
                self.assertIn("Notation MyPred A := (A -> Prop)", missing_in)
                self.assertIn("RocqProofMissingAbbrev: not found", missing_in)

    def test_noinit_about_and_search_with_external_lib(self):
        import subprocess

        ext = self.root / "ext"
        ext.mkdir()
        (ext / "ExtBase.v").write_text(
            'Declare ML Module "rocq-runtime.plugins.ltac".\n'
            'Global Set Default Proof Mode "Classic".\n'
            "Inductive Unit : Type := tt : Unit.\n"
            "Inductive paths {A : Type} (a : A) : forall _ : A, Type := idpath : paths a a.\n"
            'Notation "x === y" := (paths x y) (at level 70).\n'
        )
        (ext / "ExtMod.v").write_text(
            "From ExtLib Require Export ExtBase.\n"
            "Definition id_unit (x : Unit) : Unit := x.\n"
            "Notation MyWrap x := (id_unit x).\n"
            "Lemma id_unit_eq (x : Unit) : MyWrap x === x. Proof. exact (idpath x). Qed.\n"
        )
        for name in ("ExtBase.v", "ExtMod.v"):
            subprocess.run(
                ["rocq", "compile", "-q", "-Q", str(ext), "ExtLib",
                 "-noinit", "-indices-matter", str(ext / name)],
                check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )

        proj = self.root / "proj"
        proj.mkdir()
        (proj / "_CoqProject").write_text(
            "-Q . Demo\n"
            "-Q ../ext ExtLib\n"
            "-arg -noinit\n"
            "-arg -indices-matter\n"
        )
        main = proj / "Main.v"
        main.write_text(
            "From ExtLib Require Import ExtMod.\n"
            "Definition local_tt : Unit := id_unit tt.\n"
            "Theorem local_ok : paths local_tt tt. Proof. exact (idpath tt). Qed.\n"
        )
        pure = proj / "Pure.v"
        pure.write_text("Inductive Solo : Type := solo : Solo.\nDefinition my_solo : Solo := solo.\n")

        # about --in works under -noinit with external lib, including abbreviations.
        about_out = self.invoke("about", "id_unit", "local_tt", "MyWrap", "--in", f"{main}:end")
        self.assertIn("Expands to: Constant ExtLib.ExtMod.id_unit", about_out)
        self.assertIn("Expands to: Constant Demo.Main.local_tt", about_out)
        self.assertIn("Expands to: Notation ExtLib.ExtMod.MyWrap", about_out)

        # about without --in under -noinit does not fail loading Stdlib.
        no_nat = self.invoke("about", "nat", "--root", str(proj), ok=False)
        self.assertIn("nat: not found", no_nat)
        self.assertNotIn("Stdlib", no_nat)

        # search without --in under -noinit returns project source matches without Stdlib fallback.
        src_search = self.invoke("search", "local_tt", "--root", str(proj))
        self.assertIn("Main.v:2  Demo.Main.local_tt", src_search)
        self.assertEqual(
            self.invoke("search", "RocqProofNoSuchNoInit", "--root", str(proj)),
            "No matching declarations\n",
        )

        # search --in FILE.v:end works both with external libs and with zero loaded libs.
        end_search = self.invoke("search", "id_unit", "--in", f"{main}:end")
        self.assertIn("ExtLib.ExtMod  id_unit :", end_search)
        pure_search = self.invoke("search", "my_solo", "--in", f"{pure}:end")
        self.assertIn("Pure.v  my_solo : Solo", pure_search)

        # search --in MODULE under -noinit imports notations and abbreviations from the module.
        mod_search = self.invoke("search", "id_unit", "--in", "ExtLib.ExtMod", "--root", str(proj))
        self.assertIn("ExtLib.ExtMod  id_unit :", mod_search)
        notation_search = self.invoke("search", "(_ === _)", "--in", "ExtLib.ExtMod", "--root", str(proj))
        self.assertIn("ExtLib.ExtMod  id_unit_eq :", notation_search)
        wrap_search = self.invoke("search", "MyWrap _", "--in", "ExtLib.ExtMod", "--root", str(proj))
        self.assertIn("ExtLib.ExtMod  id_unit_eq :", wrap_search)

        # Works identically via CLI flags without _CoqProject.
        (proj / "_CoqProject").unlink()
        cli_flags = ("-Q", str(ext), "ExtLib", "--arg", "-noinit", "--arg", "-indices-matter")
        self.assertIn(
            "ExtLib.ExtMod  id_unit :",
            self.invoke("search", "id_unit", "--in", f"{main}:end", *cli_flags),
        )
        self.assertIn(
            "ExtLib.ExtMod  id_unit :",
            self.invoke("search", "id_unit", "--in", "ExtLib.ExtMod", "--root", str(proj), *cli_flags),
        )
        self.assertIn(
            "ExtLib.ExtMod  id_unit_eq :",
            self.invoke("search", "(_ === _)", "--in", "ExtLib.ExtMod", "--root", str(proj), *cli_flags),
        )
        self.assertIn(
            "ExtLib.ExtMod  id_unit_eq :",
            self.invoke("search", "MyWrap _", "--in", "ExtLib.ExtMod", "--root", str(proj), *cli_flags),
        )
        self.assertIn(
            "Expands to: Constant ExtLib.ExtMod.id_unit",
            self.invoke("about", "id_unit", "--in", f"{main}:end", *cli_flags),
        )

    def test_quoted_notation_search_and_about(self):
        self.file.write_text(
            "Module M.\n"
            '  Notation "x ⋅ᵣ a" := (x + a) (at level 50).\n'
            '  Infix "@@" := plus (at level 50).\n'
            "  Notation Arr n := (n + 1).\n"
            "End M.\n"
        )
        out = self.invoke("outline", "Example.v")
        self.assertIn('Example.v:2  -  Notation "x ⋅ᵣ a" := (x + a) (at level 50)', out)
        self.assertIn('Example.v:3  -  Infix "@@" := plus (at level 50)', out)
        self.assertIn("Example.v:4  Example.M.Arr  Notation Arr n := (n + 1)", out)
        self.assertNotIn("Example.M.x", out)

        # search filters quoted notations by candidate module and never matches placeholder '-'.
        hit = self.invoke("search", '"⋅ᵣ"', "--in", "M")
        self.assertIn('Example.v:2  -  Notation "x ⋅ᵣ a" := (x + a) (at level 50)', hit)
        self.assertEqual(self.invoke("search", '"-"', "--in", "Example.v"), "No matching declarations\n")
        self.assertIn("Example.v:4  Example.M.Arr", self.invoke("search", "Arr", "--in", "M"))

        # Verify source_matches directly on module filtering and '-' non-matching.
        items = list(stdlib.candidates(self.root, [Path("Example.v")], []))
        self.assertEqual(stdlib.source_matches(items, ["⋅ᵣ"], "Other"), ([], []))
        self.assertEqual(stdlib.source_matches(items, ["-"], "M"), ([], []))
        names, sigs = stdlib.source_matches(items, ["⋅ᵣ"], "M")
        self.assertEqual(names, [])
        self.assertEqual([item["line"] for item in sigs], [2])

        # about resolves quoted notations by statement and unquoted abbreviations by qualified name.
        about_not = self.invoke("about", "⋅ᵣ", "@@")
        self.assertIn('Example.v:2  Notation "x ⋅ᵣ a" := (x + a) (at level 50)', about_not)
        self.assertIn('Example.v:3  Infix "@@" := plus (at level 50)', about_not)
        about_abbr = self.invoke("about", "Arr")
        self.assertIn("Example.v:4  Notation Arr n := (n + 1) (source)", about_abbr)

    def test_about_compacts_long_universe_list_unless_universes_flag(self):
        univs = " ".join(f"u{i}" for i in range(10))
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            f"Definition poly@{{{univs}}} (A : Type@{{u0}}) (x : A) : A := x.\n"
        )
        compact_out = self.invoke("about", "poly", "--in", "Example.v:end")
        self.assertIn("poly@{...} : forall A : Type, A -> A", compact_out)
        self.assertNotIn("u9", compact_out)

        full_out = self.invoke("about", "poly", "--in", "Example.v:end", "--universes")
        self.assertIn(f"poly@{{{univs}}}", full_out)
        self.assertIn("|=", full_out)

    def test_about_in_end_mixed_existing_and_missing_single_invocation(self):
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            rel = Path("Example.v")
            (tree / rel).write_text(
                "From Stdlib Require Import Arith.PeanoNat.\n"
                "Local Definition hidden_val := 42.\n"
                "Notation MyPred A := (A -> Prop).\n"
                "Definition ok_val := hidden_val + 1.\n"
            )
            args = types.SimpleNamespace(
                mode="about", root=tree, maps=[], file=rel, at="end",
                targets=["ok_val", "hidden_val", "MyPred", "RocqProofMissing", "Nat.add_comm"],
                universes=False, timeout=30.0, jobs=1, rebuild=False,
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
                with self.assertRaises(SystemExit) as ctx:
                    stdlib.about(job, [rel])
            self.assertEqual(ctx.exception.code, 1)
            self.assertEqual(len(calls), 1)
            out = buf.getvalue()
            positions = [
                out.index("Expands to: Constant Example.ok_val"),
                out.index("Expands to: Constant Example.hidden_val"),
                out.index("Notation MyPred A := (A -> Prop)"),
                out.index("RocqProofMissing: not found"),
                out.index("Expands to: Constant Stdlib.Arith.PeanoNat.Nat.add_comm"),
            ]
            self.assertEqual(positions, sorted(positions))

        # Verify the same mixed --in FILE.v:end query via the real CLI.
        self.file.write_text(
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "Local Definition hidden_val := 42.\n"
            "Notation MyPred A := (A -> Prop).\n"
            "Definition ok_val := hidden_val + 1.\n"
        )
        cli_out = self.invoke(
            "about", "ok_val", "hidden_val", "MyPred", "RocqProofMissing", "Nat.add_comm",
            "--in", "Example.v:end", ok=False,
        )
        cli_positions = [
            cli_out.index("Expands to: Constant Example.ok_val"),
            cli_out.index("Expands to: Constant Example.hidden_val"),
            cli_out.index("Notation MyPred A := (A -> Prop)"),
            cli_out.index("RocqProofMissing: not found"),
            cli_out.index("Expands to: Constant Stdlib.Arith.PeanoNat.Nat.add_comm"),
        ]
        self.assertEqual(cli_positions, sorted(cli_positions))

    def test_about_standard_batched_redirects_and_keyword_isolation(self):
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            args = types.SimpleNamespace(
                mode="about", root=tree, maps=[], file=None, at=None,
                targets=["eq", "Zdivide_dec", "RocqProofMissing", "fact_le"],
                universes=False, timeout=30.0, jobs=1, rebuild=False,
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
                with self.assertRaises(SystemExit) as ctx:
                    stdlib.about(job, [])
            self.assertEqual(ctx.exception.code, 1)
            self.assertEqual(len(calls), 2)
            self.assertEqual(calls[1], [
                "About Stdlib.ZArith.Znumtheory.Zdivide_dec.",
                "About Stdlib.Arith.Factorial.fact_le.",
            ])
            out = buf.getvalue()
            positions = [
                out.index("Require Import Corelib.Init.Logic."),
                out.index("Require Import Stdlib.ZArith.Znumtheory."),
                out.index("RocqProofMissing: not found"),
                out.index("Require Import Stdlib.Arith.Factorial."),
            ]
            self.assertEqual(positions, sorted(positions))

        # Reserved keyword (`let`) and notation keyword (`mod`) isolate cleanly without breaking siblings.
        kw_out = self.invoke("about", "eq", "let", "mod", "Nat.add_comm", ok=False)
        kw_positions = [
            kw_out.index("Require Import Corelib.Init.Logic."),
            kw_out.index("let: not found"),
            kw_out.index("Nat.modulo"),
            kw_out.index("Require Import Stdlib.Arith.PeanoNat."),
        ]
        self.assertEqual(kw_positions, sorted(kw_positions))

    def test_about_and_search_eof_compiled_fast_path_and_fallbacks(self):
        proj = self.root / "eof_fast"
        proj.mkdir()
        (proj / "_CoqProject").write_text("-Q . Presheaf\n")
        (proj / "Base.v").write_text("Definition base_num : nat := 5.\n")
        heavy = proj / "SetNerve.v"
        heavy.write_text(
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "From Presheaf Require Import Base.\n"
            "Local Open Scope nat_scope.\n"
            "Polymorphic Definition poly_id {A : Type} (x : A) : A := x.\n"
            "Module SetNerve.\n"
            "  Local Definition secret : nat := 99.\n"
            "  Definition Name : nat := base_num + 1.\n"
            "  Lemma name_eq : Name = 6. Proof. reflexivity. Qed.\n"
            "End SetNerve.\n"
        )
        local_file = proj / "WithLocal.v"
        local_file.write_text(
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "Local Definition hidden_top : nat := 42.\n"
            "Definition visible_top : nat := hidden_top + 1.\n"
        )
        open_sec = proj / "OpenSec.v"
        open_sec.write_text("Section S.\nVariable sec_var : nat.\n")

        # Baseline CLI outputs BEFORE compiling .vo (forced full replay).
        pre_about = self.invoke("about", "SetNerve.Name", "Nat.add_comm", "poly_id", "--in", f"{heavy}:end")
        pre_about_univ = self.invoke("about", "--universes", "poly_id", "--in", f"{heavy}:end")
        pre_search = self.invoke("search", "Name", "--in", f"{heavy}:end")

        # Populate per-test cache via check.
        self.invoke("check", str(heavy))
        self.invoke("check", str(local_file))

        # CLI outputs AFTER compiling .vo must preserve About, --universes, and Search library attribution.
        post_about = self.invoke("about", "SetNerve.Name", "Nat.add_comm", "poly_id", "--in", f"{heavy}:end")
        post_about_univ = self.invoke("about", "--universes", "poly_id", "--in", f"{heavy}:end")
        post_search = self.invoke("search", "Name", "--in", f"{heavy}:end")
        for expected in (
            "Expands to: Constant Presheaf.SetNerve.SetNerve.Name",
            "Expands to: Constant Stdlib.Arith.PeanoNat.Nat.add_comm",
            "Expands to: Constant Presheaf.SetNerve.poly_id",
        ):
            self.assertIn(expected, pre_about)
            self.assertIn(expected, post_about)
        for expected in ("Type@{", "poly_id is universe polymorphic"):
            self.assertIn(expected, pre_about_univ)
            self.assertIn(expected, post_about_univ)
        self.assertIn("SetNerve.v  SetNerve.Name : nat", pre_search)
        self.assertIn("SetNerve.v  SetNerve.Name : nat", post_search)

        # Spy on _run_repl to prove fast path loads synthetic Require Import context, not SetNerve.v.
        maps = [("-Q", ".", "Presheaf")]
        cache = self.tmpdir / f"rocq-proof-{os.getuid()}"
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="about", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("SetNerve.v"), at="end",
                targets=["SetNerve.Name", "poly_id", "Nat.add_comm"],
                universes=True, timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, cache, args)
            seen_about: list[tuple[Path, str]] = []
            orig_repl = job._run_repl

            def spy_about(target, script, marker, timeout=proof._UNSET):
                seen_about.append((target, (tree / target).read_text()))
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_about
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.about(job, staged)
            self.assertEqual(len(seen_about), 1)
            ctx_path, ctx_text = seen_about[0]
            self.assertNotEqual(ctx_path, Path("SetNerve.v"))
            self.assertIn("From Presheaf Require Import SetNerve.", ctx_text)
            self.assertIn("Local Open Scope nat_scope.", ctx_text)
            self.assertIn("poly_id is universe polymorphic", buf.getvalue())
            self.assertIn("Type@{", buf.getvalue())

        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="search", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("SetNerve.v"), at="end", module=None,
                query=["Name"], queries=[], limit=15,
                timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, cache, args)
            seen_search: list[Path] = []
            orig_repl = job._run_repl

            def spy_search(target, script, marker, timeout=proof._UNSET):
                seen_search.append(target)
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_search
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.search(job, staged)
            self.assertTrue(seen_search)
            self.assertTrue(all(t != Path("SetNerve.v") for t in seen_search))
            self.assertIn("SetNerve.v  SetNerve.Name : nat", buf.getvalue())

        # Fallback path: compiled file with top-level Local Definition replays directly for unqualified Local
        # lookup, while public and qualified Local lookups reuse the compiled .vo fast-path without replaying.
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="about", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("WithLocal.v"), at="end",
                targets=["visible_top", "WithLocal.hidden_top"],
                universes=False, timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, cache, args)
            seen_fast_local: list[Path] = []
            orig_repl = job._run_repl

            def spy_fast_local(target, script, marker, timeout=proof._UNSET):
                seen_fast_local.append(target)
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_fast_local
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.about(job, staged)
            self.assertEqual(len(seen_fast_local), 1)
            self.assertNotEqual(seen_fast_local[0], Path("WithLocal.v"))
            self.assertIn("Expands to: Constant Presheaf.WithLocal.visible_top", buf.getvalue())
            self.assertIn("Expands to: Constant Presheaf.WithLocal.hidden_top", buf.getvalue())

        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="about", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("WithLocal.v"), at="end",
                targets=["hidden_top"],
                universes=False, timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, cache, args)
            seen_local: list[Path] = []
            orig_repl = job._run_repl

            def spy_local(target, script, marker, timeout=proof._UNSET):
                seen_local.append(target)
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_local
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.about(job, staged)
            self.assertEqual(seen_local, [Path("WithLocal.v")])
            self.assertIn("Expands to: Constant Presheaf.WithLocal.hidden_top", buf.getvalue())

        # Dynamic fallback on top-level Local file: unresolved target on relaxed .vo fast-path
        # transparently replays WithLocal.v (resolving module-local or reporting missing accurately).
        shadow_file = proj / "ShadowLocal.v"
        shadow_file.write_text(
            "From Stdlib Require Import Arith.PeanoNat.\n"
            "Import Nat.\n"
            "Local Definition add_comm : nat := 123.\n"
            "Module Inner.\n"
            "  Local Definition inner_secret : nat := 7.\n"
            "End Inner.\n"
            "Definition pub_shadow : nat := add_comm.\n"
        )
        local_not_file = proj / "WithLocalNotation.v"
        local_not_file.write_text(
            'Local Notation "x +++ y" := (x + y) (at level 50).\n'
            "Definition use_not := 1 +++ 2.\n"
        )
        self.invoke("check", str(shadow_file))
        self.invoke("check", str(local_not_file))

        # Shadowed unqualified top-level Local resolves to ShadowLocal.add_comm, NOT Stdlib Nat.add_comm.
        shadow_out = self.invoke("about", "add_comm", "--in", f"{shadow_file}:end")
        self.assertIn("Expands to: Constant Presheaf.ShadowLocal.add_comm", shadow_out)
        self.assertNotIn("Stdlib.Arith.PeanoNat.Nat.add_comm", shadow_out)

        # Unresolved Inner.inner_secret on relaxed .vo context falls back to source replay and resolves.
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="about", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("ShadowLocal.v"), at="end",
                targets=["Inner.inner_secret"],
                universes=False, timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, cache, args)
            seen_dyn: list[Path] = []
            orig_repl = job._run_repl

            def spy_dyn(target, script, marker, timeout=proof._UNSET):
                seen_dyn.append(target)
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_dyn
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.about(job, staged)
            self.assertEqual(len(seen_dyn), 2)
            self.assertNotEqual(seen_dyn[0], Path("ShadowLocal.v"))
            self.assertEqual(seen_dyn[1], Path("ShadowLocal.v"))
            self.assertIn("Expands to: Constant Presheaf.ShadowLocal.Inner.inner_secret", buf.getvalue())

        # Local Notation still skips fast-path completely (single direct replay).
        with tempfile.TemporaryDirectory(dir=self.root) as ws:
            tree = Path(ws)
            staged = proof.stage(proj, tree, maps)
            args = types.SimpleNamespace(
                mode="about", root=proj, maps=maps, external_maps=[], coq_args=[],
                file=Path("WithLocalNotation.v"), at="end",
                targets=["use_not"],
                universes=False, timeout=30.0, jobs=1, rebuild=False,
            )
            job = proof.Project(tree, cache, args)
            seen_not: list[Path] = []
            orig_repl = job._run_repl

            def spy_not(target, script, marker, timeout=proof._UNSET):
                seen_not.append(target)
                return orig_repl(target, script, marker, timeout=timeout)

            job._run_repl = spy_not
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                stdlib.about(job, staged)
            self.assertEqual(seen_not, [Path("WithLocalNotation.v")])
            self.assertIn("Expands to: Constant Presheaf.WithLocalNotation.use_not", buf.getvalue())

        self.assertIn("WithLocal.v  hidden_top : nat", self.invoke("search", "hidden_top", "--in", f"{local_file}:end"))
        self.assertRegex(self.invoke("about", "sec_var", "--in", f"{open_sec}:end"), r"\bsec_var\s*:\s*nat\b")
        self.assertIn("OpenSec.v  sec_var : nat", self.invoke("search", "sec_var", "--in", f"{open_sec}:end"))

    def test_about_in_end_did_you_mean_closed_modules_and_privacy(self):
        proj = self.root / "hints_proj"
        proj.mkdir()
        (proj / "_CoqProject").write_text("-Q . Presheaf\n")
        (proj / "HigherUniverse.v").write_text(
            "Module HigherUniverse.\n"
            "  Definition separate : nat := 1.\n"
            "  Definition Name : nat := 2.\n"
            "End HigherUniverse.\n"
        )
        nerve = proj / "SetNerve.v"
        nerve.write_text(
            "From Presheaf Require HigherUniverse.\n"
            "Module SetNerve.\n"
            "  Local Definition secret : nat := 99.\n"
            "  Definition Name : nat := 10.\n"
            "  Definition alpha_item : nat := 1.\n"
            "End SetNerve.\n"
            "Module Type SecretSig.\n"
            "  Parameter exposed : nat.\n"
            "End SecretSig.\n"
            "Module Sealed : SecretSig.\n"
            "  Local Definition sealed_secret : nat := 77.\n"
            "  Definition exposed : nat := sealed_secret.\n"
            "End Sealed.\n"
            "Module M1. Definition dup : nat := 1. End M1.\n"
            "Module M2. Definition dup : nat := 2. End M2.\n"
            "Module M3. Definition dup : nat := 3. End M3.\n"
            "Module M4. Definition dup : nat := 4. End M4.\n"
            "Module M5. Definition dup : nat := 5. End M5.\n"
            "Module M6. Definition dup : nat := 6. End M6.\n"
        )
        eff = proj / "EffRelativeCode.v"
        eff.write_text(
            "Module RelativeCode.\n"
            "  Local Definition encode (n : nat) : nat := n.\n"
            "  Definition encode_spec (n : nat) : encode n = n := eq_refl.\n"
            "  Local Definition encode_helper (n : nat) : nat := n + 1.\n"
            "End RelativeCode.\n"
        )
        other_code = proj / "OtherCode.v"
        other_code.write_text(
            "Module Other.\n"
            "  Definition encode (n : nat) : nat := n + 2.\n"
            "End Other.\n"
        )
        self.invoke("check", str(nerve))
        self.invoke("check", str(eff))
        self.invoke("check", str(other_code))

        # Short name hidden behind closed Module suggests same-file match first, and suggested name works.
        miss_name = self.invoke("about", "Name", "--in", f"{nerve}:end", ok=False)
        self.assertIn("Name: not found\n  did you mean: SetNerve.Name, HigherUniverse.HigherUniverse.Name\n", miss_name)
        resolved_name = self.invoke("about", "SetNerve.Name", "--in", f"{nerve}:end")
        self.assertIn("Expands to: Constant Presheaf.SetNerve.SetNerve.Name", resolved_name)

        # Single-qualified name from same-name nested module in another file suggests double-qualified name.
        miss_other = self.invoke("about", "HigherUniverse.separate", "--in", f"{nerve}:end", ok=False)
        self.assertIn(
            "HigherUniverse.separate: not found\n  did you mean: HigherUniverse.HigherUniverse.separate\n",
            miss_other,
        )
        resolved_other = self.invoke("about", "HigherUniverse.HigherUniverse.separate", "--in", f"{nerve}:end")
        self.assertIn("Expands to: Constant Presheaf.HigherUniverse.HigherUniverse.separate", resolved_other)

        # Fuzzy typo fallback suggests formatted candidate name.
        miss_typo = self.invoke("about", "alpha_itm", "--in", f"{nerve}:end", ok=False)
        self.assertIn("alpha_itm: not found\n  did you mean: SetNerve.alpha_item\n", miss_typo)

        # Cap at 5 suggestions per missing target.
        miss_dup = self.invoke("about", "dup", "--in", f"{nerve}:end", ok=False)
        self.assertIn("dup: not found\n  did you mean: M1.dup, M2.dup, M3.dup, M4.dup, M5.dup\n", miss_dup)
        self.assertNotIn("M6.dup", miss_dup)

        # Kernel-accessible Local definition inside closed Module is suggested with (local) on exact match,
        # while fuzzy unqualified typos and sealed-module locals are NOT suggested.
        miss_secret = self.invoke("about", "secret", "--in", f"{nerve}:end", ok=False)
        self.assertEqual(miss_secret, "secret: not found\n  did you mean: SetNerve.secret (local)\n")
        miss_secret_typo = self.invoke("about", "secrt", "--in", f"{nerve}:end", ok=False)
        self.assertEqual(miss_secret_typo, "secrt: not found\n")
        miss_sealed = self.invoke("about", "sealed_secret", "--in", f"{nerve}:end", ok=False)
        self.assertEqual(miss_sealed, "sealed_secret: not found\n")

        # Qualified query matching a Local declaration ranks exact qualified local first,
        # followed by same-module candidates ahead of other-file leaf-only matches.
        miss_qual_local = self.invoke("about", "RelativeCode.encode", "--in", f"{nerve}:end", ok=False)
        self.assertEqual(
            miss_qual_local,
            "RelativeCode.encode: not found\n"
            "  did you mean: EffRelativeCode.RelativeCode.encode (local), "
            "EffRelativeCode.RelativeCode.encode_spec, "
            "EffRelativeCode.RelativeCode.encode_helper (local), "
            "OtherCode.Other.encode\n",
        )
        resolved_local = self.invoke("about", "EffRelativeCode.RelativeCode.encode", "--in", f"{eff}:end")
        self.assertIn("Expands to: Constant Presheaf.EffRelativeCode.RelativeCode.encode", resolved_local)

        # Missing symbol with no project matches prints only `<name>: not found` with no extra line.
        miss_none = self.invoke("about", "TotallyAbsentSymbolXYZ", "--in", f"{nerve}:end", ok=False)
        self.assertEqual(miss_none, "TotallyAbsentSymbolXYZ: not found\n")

    def test_about_brief_and_partial_not_found_separation(self):
        # Default about keeps boilerplate; --brief distills to single-line signature, Arguments, and location.
        full_std = self.invoke("about", "Nat.add_comm")
        self.assertIn("Nat.add_comm is not universe polymorphic", full_std)
        self.assertIn("Nat.add_comm is opaque", full_std)

        brief_std = self.invoke("about", "--brief", "Nat.add_comm")
        self.assertIn("Nat.add_comm : forall n m : nat, n + m = m + n", brief_std)
        self.assertIn("Arguments Nat.add_comm", brief_std)
        self.assertIn("Declared in library", brief_std)
        self.assertIn("Require Import Stdlib.Arith.PeanoNat.", brief_std)
        self.assertNotIn("is not universe polymorphic", brief_std)
        self.assertNotIn("is opaque", brief_std)
        self.assertNotIn("Expands to:", brief_std)

        # --brief on polymorphic record/lemma and local hypothesis inside --in FILE.v[:LINE|:end].
        self.file.write_text(
            "Polymorphic Lemma multi_line_thm {A : Type} (x y z : A) :\n"
            "  x = y -> y = z -> x = z.\n"
            "Proof. intros -> ->. reflexivity. Qed.\n"
            "Goal forall (n : nat), n = n.\n"
            "Proof. intro n.\n"
            "reflexivity. Qed.\n"
        )
        brief_end = self.invoke("about", "--brief", "multi_line_thm", "--in", "Example.v:end")
        self.assertIn("multi_line_thm@{", brief_end)
        self.assertIn("x = y -> y = z -> x = z", brief_end)
        self.assertIn("Arguments multi_line_thm", brief_end)
        self.assertIn("Declared in File", brief_end)
        self.assertNotIn("is universe polymorphic", brief_end)
        self.assertNotIn("is opaque", brief_end)

        brief_hyp = self.invoke("about", "--brief", "n", "--in", "Example.v:6")
        self.assertRegex(brief_hyp.strip(), r"^n\s*:\s*nat$")
        self.assertNotIn("Hypothesis of the goal context", brief_hyp)

        # Compiled project declaration with --brief stays concise.
        sub = self.root / "sub_brief"
        sub.mkdir()
        (sub / "_CoqProject").write_text("-Q . Demo\n")
        (sub / "Base.v").write_text("Lemma sample_lem (x : nat) : x = x.\nProof. reflexivity. Qed.\n")
        self.invoke("check", str(sub / "Base.v"))
        proj_brief = self.invoke("about", "--brief", "sample_lem", "--root", "sub_brief")
        self.assertIn("Base.v:1  Demo.Base.sample_lem\n", proj_brief)
        self.assertIn("Arguments Base.sample_lem", proj_brief)
        self.assertNotIn("is not universe polymorphic", proj_brief)
        self.assertNotIn("is opaque", proj_brief)

        # Partial not found across multiple targets clearly prints all found items, separates blocks,
        # and emits a concise missing summary while exiting non-zero.
        partial = self.invoke(
            "about", "--brief", "Nat.add_comm", "RocqProofMissOne", "eq", "RocqProofMissTwo", ok=False,
        )
        self.assertIn("Nat.add_comm : forall n m : nat, n + m = m + n", partial)
        self.assertIn("eq : forall {A : Type}, A -> A -> Prop", partial)
        self.assertIn("\n\nRocqProofMissOne: not found\n\n", partial)
        self.assertIn("\n\nRocqProofMissTwo: not found\n\nmissing (2): RocqProofMissOne, RocqProofMissTwo\n", partial)

        # brief_about bounds oversized signatures cleanly.
        huge_sig = "big : " + " -> ".join(f"arg_{i}" for i in range(200)) + "\n\nbig is opaque\nDeclared in File \"X.v\", line 1\n"
        distilled = stdlib.brief_about(huge_sig)
        self.assertLess(len(distilled.splitlines()[0]), 620)
        self.assertIn(" … ", distilled.splitlines()[0])
        self.assertIn('Declared in File "X.v", line 1', distilled)
        self.assertNotIn("is opaque", distilled)

        # Real CLI --brief --universes on a polymorphic declaration with many universes preserves `: <type>`.
        univs = " ".join(f"u{i}" for i in range(12))
        constraints = ", ".join(f"u{i} <= u{i + 1}" for i in range(11))
        self.file.write_text(
            "Set Universe Polymorphism.\n"
            f"Definition many_u@{{{univs} | {constraints}}} (A : Type@{{u0}}) (x : A) : A := x.\n"
        )
        brief_univ = self.invoke("about", "--brief", "--universes", "many_u", "--in", "Example.v:end")
        brief_lines = brief_univ.splitlines()
        self.assertIn("many_u@{u0 u1 u2 … (8 more) … u11} : forall A : Type@{u0}, A -> A", brief_lines[0])
        self.assertTrue(brief_lines[1].startswith("(* u0 u1 u2 … (8 more) … u11 |= "), brief_lines[1])
        self.assertIn("more constraint lines", brief_lines[1])
        self.assertNotIn("is universe polymorphic", brief_univ)
