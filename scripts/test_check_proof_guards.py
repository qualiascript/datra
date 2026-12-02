"""Check that batching cannot turn partial or unrelated failures into a pass."""
import unittest

from check_proof_guards import batch_rejected, guard_batch, independent_guard, public_observation_guard


GUARD = """
{-@ proofGuard :: () -> {v:() | False} @-}
proofGuard :: () -> ()
proofGuard value = value
"""


class BatchedGuardTests(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
