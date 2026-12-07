"""Check that batching cannot turn partial or unrelated failures into a pass."""
import unittest
import ast
from collections import Counter
import contextlib
import io
import json
from pathlib import Path
import tempfile
from unittest.mock import patch

import check_proof_guards as guards
from check_proof_guards import batch_rejected, guard_batch, guard_batches, independent_guard, public_observation_guard


GUARD = """
{-@ proofGuard :: () -> {v:() | False} @-}
proofGuard :: () -> ()
proofGuard value = value
"""


class BatchedGuardTests(unittest.TestCase):
    def test_public_fixtures_cannot_shadow_existing_coverage(self):
        tree = ast.parse(Path(guards.__file__).read_text())
        names = [target.id for node in tree.body if isinstance(node, ast.Assign)
                 for target in node.targets if isinstance(target, ast.Name)
                 and target.id.endswith(("_PUBLIC_SOURCE", "_PUBLIC_GUARDS"))
                 and not any(isinstance(value, ast.Name) and value.id == target.id
                             for value in ast.walk(node.value))]
        duplicates = [name for name, count in Counter(names).items() if count > 1]
        self.assertEqual(duplicates, [])

    def setUp(self):
        self.source = "module ExamplePublicGuard where\n"
        self.text, self.spans = guard_batch(
            self.source, [("first", GUARD), ("second", GUARD)])
        self.target = "/tmp/Example.hs"

    def error(self, line, message="Liquid Type Mismatch"):
        return f"{self.target}:{line}:1: error:\n{message}\n"

    def test_requires_each_distinct_case(self):
        first, second = (span[1] + 1 for span in self.spans)
        complete = self.error(first) + self.error(second)
        self.assertTrue(batch_rejected(1, complete, self.target, self.spans))
        self.assertTrue(batch_rejected(1, "\x1b[0m" + complete, self.target, self.spans))
        self.assertFalse(batch_rejected(0, complete, self.target, self.spans))
        self.assertFalse(batch_rejected(1, self.error(first), self.target, self.spans))
        self.assertFalse(batch_rejected(1, self.error(first) * 2, self.target, self.spans))

    def test_rejects_baseline_and_backend_errors(self):
        first, second = (span[1] + 1 for span in self.spans)
        complete = self.error(first) + self.error(second)
        self.assertFalse(batch_rejected(1, complete + self.error(1), self.target, self.spans))
        self.assertFalse(batch_rejected(
            1, self.error(first) + self.error(second, "Unbound symbol"), self.target, self.spans))
        self.assertFalse(batch_rejected(1, "compiler crashed", self.target, self.spans))
        self.assertFalse(batch_rejected(-11, complete, self.target, self.spans))
        self.assertFalse(batch_rejected(1, complete + "LIQUID: ERROR", self.target, self.spans))
        self.assertFalse(batch_rejected(1, complete + "<no location info>: error: solver failed", self.target, self.spans))
        self.assertFalse(batch_rejected(1, complete + "/tmp/Support.hs:1:1: error:\nLiquid Type Mismatch\n",
                                        self.target, self.spans))

    def test_spans_and_names_are_independent(self):
        lines = self.text.splitlines()
        self.assertTrue(self.text.startswith(self.source))
        for index, (_, start, end) in enumerate(self.spans):
            block = "\n".join(lines[start - 1:end])
            self.assertEqual(block.count(f"proofGuardCase{index}"), 3)
            self.assertNotIn(f"proofGuardCase{1 - index}", block)
        self.assertLess(self.spans[0][2], self.spans[1][1])

    def test_extra_declarations_are_not_batched(self):
        self.assertTrue(independent_guard(GUARD))
        self.assertFalse(independent_guard(GUARD + "helper :: ()\nhelper = ()\n"))
        self.assertFalse(independent_guard("{-@ reflect proofGuard @-}\n" + GUARD))
        self.assertFalse(independent_guard("#if FLAG\n" + GUARD + "#endif\n"))
        with self.assertRaises(ValueError):
            guard_batch(self.source, [("dependent", GUARD + "helper = ()\n")])

    def test_mixed_fixture_batches_only_independent_cases(self):
        isolated = GUARD + "helper = ()\n"
        cases = [("first", GUARD), ("second", GUARD), ("isolated", isolated),
                 ("third", GUARD), ("fourth", GUARD), ("last", GUARD)]
        batches = guard_batches(self.source, cases, 2)
        self.assertEqual([(batch, [name for name, _ in items]) for batch, items in batches],
                         [(True, ["first", "second"]), (False, ["isolated"]),
                          (True, ["third", "fourth"]), (False, ["last"])])
        self.assertEqual([case for _, items in batches for case in items], cases)
        self.assertTrue(all(not batch for batch, _ in guard_batches(self.source, cases, 1)))
        self.assertTrue(all(not batch for batch, _ in guard_batches("module Production where\n", cases, 8)))

    def test_materialized_output_clients_keep_separate_positive_baselines(self):
        for source, cases in (
            (guards.TRANSVERSAL_MATERIALIZED_DATA_PUBLIC_SOURCE,
             guards.TRANSVERSAL_MATERIALIZED_DATA_PUBLIC_GUARDS),
            (guards.CHARTER_UNIT_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_UNIT_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_COUNIT_OBSERVATION_PUBLIC_SOURCE, guards.CHARTER_COUNIT_OBSERVATION_PUBLIC_GUARDS),
            (guards.CHARTER_NATIVE_COMPOSITION_PUBLIC_SOURCE, guards.CHARTER_NATIVE_COMPOSITION_PUBLIC_GUARDS),
            (guards.CHARTER_LIFT_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_LIFT_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_LOWER_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_LOWER_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_LEFT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_LEFT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_RIGHT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_RIGHT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_NATURALITY_LEFT_PUBLIC_SOURCE, guards.CHARTER_HOM_NATURALITY_LEFT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_LEFT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_LEFT_INVERSE_PUBLIC_GUARDS),
            (guards.TRANSVERSAL_TARGET_INDEX_PUBLIC_SOURCE, guards.TRANSVERSAL_TARGET_INDEX_PUBLIC_GUARDS),
            (guards.CHARTER_LOWER_WITNESS_OBSERVATION_PUBLIC_SOURCE, guards.CHARTER_LOWER_WITNESS_OBSERVATION_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_RIGHT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_RIGHT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_NATURALITY_LEFT_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_NATURALITY_LEFT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_WITNESS_NATURALITY_RIGHT_PUBLIC_SOURCE, guards.CHARTER_HOM_WITNESS_NATURALITY_RIGHT_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_LEFT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_LEFT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_RIGHT_INVERSE_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_RIGHT_INVERSE_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_NATURALITY_LEFT_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_NATURALITY_LEFT_PUBLIC_GUARDS),
            (guards.CHARTER_ADJUNCTION_NATURALITY_RIGHT_PUBLIC_SOURCE, guards.CHARTER_ADJUNCTION_NATURALITY_RIGHT_PUBLIC_GUARDS),
            (guards.CHARTER_LIFT_WITNESS_OUTPUT_PUBLIC_SOURCE, guards.CHARTER_LIFT_WITNESS_OUTPUT_PUBLIC_GUARDS),
            (guards.CHARTER_HOM_NATURALITY_RIGHT_PUBLIC_SOURCE, guards.CHARTER_HOM_NATURALITY_RIGHT_PUBLIC_GUARDS),
        ):
            with self.subTest(source=source.split("module ", 1)[1].split()[0]):
                batches = guard_batches(source, list(cases.items()), 16)
                self.assertEqual(len(batches), 1)
                self.assertTrue(batches[0][0])
                self.assertEqual(len(batches[0][1]), len(cases))

    def test_adjunction_clients_use_the_exported_refined_methods(self):
        for suffix, function, method in (
            ("LEFT_INVERSE", "chartHomEquivLeftInverse", "cartographyLeftInverseLaw"),
            ("RIGHT_INVERSE", "chartHomEquivRightInverse", "cartographyRightInverseLaw"),
            ("NATURALITY_LEFT", "chartHomEquivNaturalityLeft", "cartographyNaturalityLeftLaw"),
            ("NATURALITY_RIGHT", "chartHomEquivNaturalityRight", "cartographyNaturalityRightLaw"),
        ):
            with self.subTest(method=method):
                source = getattr(guards, f"CHARTER_ADJUNCTION_{suffix}_PUBLIC_SOURCE")
                cases = getattr(guards, f"CHARTER_ADJUNCTION_{suffix}_PUBLIC_GUARDS")
                call = f"= {method} cartographyAdjunction"
                self.assertIn(f"import Charter.Adjunction (cartographyAdjunction, {method})", source)
                self.assertIn(call, source)
                self.assertNotIn(f"= {function}", source)
                for case in cases.values():
                    self.assertIn(call, case)
                    self.assertNotIn(f"= {function}", case)

    def test_adjunction_shared_closure_keeps_all_four_positive_methods(self):
        source = guards.CHARTER_ADJUNCTION_PUBLIC_SOURCE
        self.assertEqual(source.count("module CharterAdjunctionPublicGuard where"), 1)
        self.assertIn("import Charter (cartographyAdjunction,", source)
        for method in ("observedPublicLeftInverse", "observedPublicRightInverse",
                       "observedPublicNaturalityLeft", "observedPublicNaturalityRight"):
            self.assertIn(f"{{-@ {method} ::", source)
        cases = list(guards.CHARTER_ADJUNCTION_PUBLIC_GUARDS.items())
        self.assertEqual(len(cases), 30)
        batches = guard_batches(source, cases, 16)
        self.assertEqual([(batch, len(items)) for batch, items in batches], [(True, 16), (True, 14)])

    def test_result_delegation_preserves_the_mutated_signature(self):
        source = """
{-@ observed :: value:Int -> {result:Int | result == value} @-}
observed
  :: Int -> Int
observed value = libraryCall value
"""
        direct = public_observation_guard(source, "observed", "result ==", "result /=")
        self.assertIn("proofGuard value = libraryCall value", direct)
        delegated = public_observation_guard(
            source, "observed", "result ==", "result /=", delegate_postcondition=True)
        self.assertIn("result /= value", delegated)
        self.assertIn("proofGuard\n  :: Int -> Int", delegated)
        self.assertTrue(delegated.endswith("proofGuard = observed\n"))
        self.assertNotIn("libraryCall", delegated)

    def test_observation_selection_distinguishes_shared_name_prefixes(self):
        source = """
{-@ observedImageElimination :: value:Int -> {result:Int | result == value} @-}
observedImageElimination :: Int -> Int
observedImageElimination value = value

{-@ observedImage :: value:Int -> {result:Int | result == value} @-}
observedImage :: Int -> Int
observedImage value = observedImageElimination value
"""
        guard = public_observation_guard(source, "observedImage", "result ==", "result /=")
        self.assertTrue(independent_guard(guard))
        self.assertIn("proofGuard value = observedImageElimination value", guard)
        self.assertNotIn("proofGuardElimination", guard)
        self.assertIn("result /= value", guard)

    def test_dry_run_never_invokes_a_compiler(self):
        with tempfile.TemporaryDirectory(prefix="datra-guard-plan-test-") as directory:
            root = Path(directory)
            plan = root / "dist-newstyle/cache/plan.json"
            plan.parent.mkdir(parents=True)
            plan.write_text(json.dumps({"install-plan": [{
                "pkg-name": "datra-haskell", "component-name": "lib", "id": "test-library",
                "depends": ["liquidhaskell-test"], "dist-dir": str(root / "build"),
            }]}))
            output = io.StringIO()
            with patch.object(guards, "HASKELL", root), contextlib.redirect_stdout(output):
                with patch.object(guards.subprocess, "run", side_effect=AssertionError("unexpected compiler")):
                    guards.run(pattern="^counit assembly", dry_run=True)
                    # The alternate plan is authoritative even without a default plan.
                    alternative = root / "experimental"
                    (alternative / "cache").mkdir(parents=True)
                    plan.rename(alternative / "cache/plan.json")
                    guards.run(pattern="^counit assembly", dry_run=True, build_dir=alternative)
            self.assertIn("separate positive baseline", output.getvalue())
            self.assertRegex(output.getvalue(), r"Planned \d+ proof guards in \d+ compiler calls")


if __name__ == "__main__":
    unittest.main()
