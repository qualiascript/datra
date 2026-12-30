"""Source-level checks for following an exported law through its contract."""
import unittest

from audit_alignment import contracts, coverage_by_area, remaining_for_module, remaining_rows


class RemainingTests(unittest.TestCase):
    modules = [
        {"module": "A", "haskell_file": "datra-haskell/src/A.hs", "coverage": "partial"},
        {"module": "B", "haskell_file": "datra-haskell/src/B.hs", "coverage": "pending"},
        {"module": "C", "haskell_file": "datra-haskell/src/C.hs", "coverage": "aligned"},
    ]
    row = "| [A](../src/A.hs) | P | check action |\n"
    header = "\n## Remaining module audit\n"

    def test_open_workers_are_separate_from_downstream_clients(self):
        modules = {
            "A": (None, "", ["A.Library"]),
            "A.Library": (None, "", ["A.Internal"]),
            "A.Internal": (None, "", []),
            "AB": (None, "", []),
            "Adapter": (None, "", ["A"]),
            "Client": (None, "", ["Adapter", "A.Library"]),
        }
        unfinished = {"A.Internal", "A", "AB", "Client"}
        self.assertEqual(remaining_for_module(modules, unfinished, "A"),
                         (["A", "A.Internal"], {"Client"}))
        self.assertEqual(remaining_for_module(modules, unfinished, "Adapter"), ([], {"Client"}))
        self.assertIsNone(remaining_for_module(modules, unfinished, "Unknown"))

    def test_source_areas_count_each_worker_once_including_completed_areas(self):
        def entry(path, status):
            return {"haskell_file": "datra-haskell/src/DatraCore/" + path, "coverage": status}

        counts = coverage_by_area([
            entry("Atlases/Core/Atlas/Internal.hs", "partial"),
            entry("Atlases/Derived/Coalitions/Coalition.hs", "aligned"),
            entry("Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Index.hs", "partial"),
            entry("Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Preimage.hs", "aligned"),
            entry("DataTransformations/A.hs", "pending"),
            entry("DataTransformations/B.hs", "partial"),
        ])
        self.assertEqual(counts, {
            "Atlases/Core": {"partial": 1},
            "AtlasTransposals": {"partial": 1, "aligned": 1},
            "Coalitions": {"aligned": 1},
            "DataTransformations": {"pending": 1, "partial": 1},
        })

    def test_only_unfinished_modules_in_audit_section(self):
        plan = (self.row + self.header + self.row + "| [B](../src/B.hs) | R + M | check model |\n"
                + "## References\n" + self.row)
        names, counts, problems = remaining_rows(self.modules, plan)
        self.assertEqual(names, {"A", "B"})
        self.assertEqual(counts, {"P": 1, "R + M": 1})
        self.assertEqual(problems, [])

    def test_duplicate_missing_stale_and_misdirected_links(self):
        plan = self.header + self.row + self.row.replace("A.hs", "B.hs") + self.row.replace("A", "C")
        _, _, problems = remaining_rows(self.modules, plan)
        self.assertCountEqual(problems, ["duplicate row: A", "missing row: B",
                                        "unexpected row: C", "source link differs: A"])


class ContractTests(unittest.TestCase):
    def test_nested_laws_share_the_original_predicate(self):
        definitions = [
            "{-@ bundle :: Laws a @-}",
            "{-@ type Laws a = (Forward a, Backward a) @-}",
            "{-@ type Forward a = x:a -> {y:a | Same x y} @-}",
            "{-@ type Backward a = x:a\n      -> {y:a | Same y x} @-}",
            "{-@ predicate Same X Y = X == Y @-}",
        ]
        source = "\n".join(reversed(definitions)) + "\n{-@ type SameOwner a = a @-}"
        self.assertEqual(list(contracts(source, ["bundle"])), definitions)

    def test_selecting_aliases_and_overlapping_roots(self):
        first = "{-@ type First a = Second a @-}"
        second = "{-@ type Second a = First a @-}"
        source = first + "\n" + second
        self.assertEqual(list(contracts(source, ["First", "Second"])), [first, second])
        self.assertEqual(list(contracts(source, ["Second"])), [second, first])
        self.assertEqual(list(contracts(source, ["Sec"])), [])
