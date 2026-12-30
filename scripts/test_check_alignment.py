"""Regression checks for correspondence lookup and component boundaries."""
import re
import unittest

from check_alignment import lean_declarations, private_component_imports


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
