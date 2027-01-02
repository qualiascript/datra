"""Regression checks for correspondence lookup and component boundaries."""
import re
import unittest

from check_alignment import declarations, lean_declarations, private_component_imports, source_markers


class HaskellInventoryTests(unittest.TestCase):
    def test_infix_refinements_are_recorded_in_source_order(self):
        source = """(>>>) :: a -> a
{-@ (>>) :: ForwardSequence t a b c @-}
{-@ step :: a -> Program t a b @-}
{-@ (>=>) :: ForwardSequence t a b c @-}
{-@ (<=<)
       :: Program t b c -> Program t a b -> Program t a c @-}
"""
        self.assertEqual(declarations(source)["refinements"], ["(>>)", "step", "(>=>)", "(<=<)"])


class SourceMarkerTests(unittest.TestCase):
    def test_identifiers_are_unique_within_each_language(self):
        errors = []
        marker = "-- ALIGN: SEQUENCE-MEMBER-POSITION-ROUNDTRIP.\n"
        haskell = set()
        lean = source_markers(marker, set(), errors)
        self.assertEqual(source_markers(marker, haskell, errors), lean)
        self.assertEqual(errors, [])
        # Repeating the same name in another file or twice in one file is an error.
        source_markers(marker, haskell, errors)
        self.assertEqual(len(errors), 1)
        source_markers(marker + marker, set(), errors)
        self.assertEqual(len(errors), 2)
        self.assertTrue(all("SEQUENCE-MEMBER-POSITION-ROUNDTRIP" in message for message in errors))


class ComponentImportTests(unittest.TestCase):
    def test_scope_constructors_stay_in_their_component(self):
        source = """module Evaluation.Scope.Frame where
import DatraTypes.Scope (Scope)
import Evaluation.Scope.Internal (DeclarationGroup (AdmittedDeclarations))
"""
        self.assertEqual(private_component_imports(source), [])
        outside = source.replace("module Evaluation.Scope.Frame", "module DatraTypes.Scope")
        self.assertEqual(private_component_imports(outside), ["Evaluation.Scope.Internal"])

    def test_qualified_import_cannot_cross_the_component_boundary(self):
        source = """module Evaluation.Inverse where
import qualified DatraTypes.Scope.Internal as Hidden
"""
        self.assertEqual(private_component_imports(source), ["DatraTypes.Scope.Internal"])


class LeanDeclarationIndexTests(unittest.TestCase):
    def assert_matches_original(self, source, names):
        indexed = lean_declarations(source)
        for name in names:
            with self.subTest(name=name, source=source):
                original = bool(re.search(r"\b(?:theorem|def)\s+" + re.escape(name) + r"\b", source))
                self.assertEqual(name in indexed, original)

    def test_missing_and_similarly_named_declarations(self):
        self.assert_matches_original(
            "def mapData_more (x : Nat) := x\ntheorem mapData_valid : True := trivial",
            ["map", "mapData", "mapData_more", "mapData_valid", "mapData_validated"])

    def test_qualified_unicode_and_prime_boundaries(self):
        self.assert_matches_original(
            "theorem Atlas.Hom.map' : True := trivial\ndef αβ.γδ(x : Nat) := x",
            ["Atlas", "Atlas.", "Atlas.Hom", "Atlas.Hom.map", "Atlas.Hom.map'",
             "Atlas.Hom.maps", "α", "αβ", "αβ.γδ", "αβ.γδx"])

    def test_multiline_spacing_and_declaration_keywords(self):
        self.assert_matches_original(
            "private theorem\n  retained : True := trivial\nnoncomputable def\tindexed := 1\n"
            "mydef absent := 1\nlemma untouched : True := trivial\n",
            ["retained", "indexed", "absent", "untouched", "missing"])

    def test_lookup_preserves_comment_handling_and_end_of_input(self):
        # This optimization must not change the separate comment/trust policy.
        self.assert_matches_original(
            "-- def commented := 1\n/- theorem nested : True -/\ndef finalName",
            ["commented", "nested", "final", "finalName"])


if __name__ == "__main__":
    unittest.main()
