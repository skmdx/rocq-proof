"""Rocq Search without a project, against the installed Corelib and Stdlib."""

import importlib
import sys
import unittest
from unittest.mock import patch

from proof_cli import ProofCLI, TOOL

with patch.object(sys, "path", [str(TOOL.parent), *sys.path]):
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
