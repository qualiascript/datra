"""Source-level checks for following an exported law through its contract."""
from contextlib import redirect_stdout
from io import StringIO
import unittest
from unittest.mock import patch

from audit_alignment import (Effort, Requirement, contracts, coverage_by_area, lean_checks, remaining_for_module,
                             remaining_rows, report_remaining)


class RemainingTests(unittest.TestCase):
    modules = [
        {"module": "A", "haskell_file": "datra-haskell/src/A.hs", "coverage": "partial"},
        {"module": "B", "haskell_file": "datra-haskell/src/B.hs", "coverage": "pending"},
        {"module": "C", "haskell_file": "datra-haskell/src/C.hs", "coverage": "aligned"},
    ]
    row = "| [A](../src/A.hs) | P | Small | check action |\n"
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
        unfinished = ["A.Internal", "A", "AB", "Client"]
        self.assertEqual(remaining_for_module(modules, unfinished, "A"),
                         (["A.Internal", "A"], {"Client"}))
        self.assertEqual(remaining_for_module(modules, unfinished, "Adapter"), ([], {"Client"}))
        self.assertIsNone(remaining_for_module(modules, unfinished, "Unknown"))

    def test_completed_audit_reports_zero_rows_and_preserves_area_totals(self):
        entries = [{"module": "Example", "haskell_file": "datra-haskell/src/DatraCore/Area/Example.hs",
                    "coverage": "aligned"}]
        with patch("pathlib.Path.read_text", return_value=self.header), redirect_stdout(StringIO()) as output:
            self.assertEqual(report_remaining(entries, []), 0)
            self.assertEqual(report_remaining(entries, [], markdown=True), 0)
        report = output.getvalue()
        self.assertIn("Plan rows: 0\n", report)
        self.assertIn("1 of 1 modules aligned.", report)
        self.assertIn("| Area | 1/1 | 0 | 0 |", report)
        self.assertNotIn("Next by effort", report)
        self.assertNotIn("Open modules", report)
        self.assertNotIn("Partial modules", report)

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

    def test_effort_and_plan_order_cross_area_and_status_boundaries(self):
        entries = [
            {"module": name, "haskell_file": f"datra-haskell/src/DatraCore/{area}/{name}.hs",
             "coverage": status}
            for name, area, status in [("A", "First", "partial"), ("B", "Last", "partial"),
                                       ("C", "Last", "partial"), ("D", "Last", "pending")]
        ]
        plan = self.header + (
            "| [C](../src/DatraCore/Last/C.hs) | C | Small | check constructor |\n"
            "| [B](../src/DatraCore/Last/B.hs) | P | Small | check proof |\n"
            "| [D](../src/DatraCore/Last/D.hs) | P + M | Medium | check model |\n"
            "| [A](../src/DatraCore/First/A.hs) | P | Large | check action |\n")
        with patch("pathlib.Path.read_text", return_value=plan), redirect_stdout(StringIO()) as output:
            self.assertEqual(report_remaining(entries, []), 0)
            self.assertEqual(report_remaining(entries, [], markdown=True), 0)
        report = output.getvalue()
        self.assertIn("Estimated effort: 2 small, 1 medium, 1 large", report)
        self.assertIn("Next by effort: C (small), B (small), D (medium)", report)
        positions = [report.index(f"[{name}]") for name in ("C", "B", "D", "A")]
        self.assertEqual(positions, sorted(positions))
        self.assertIn("| Last | Small | Partial | Construction or contract |", report)
        self.assertEqual(list(coverage_by_area(entries)), ["First", "Last"])

    def test_audit_rejects_unrecognized_or_decreasing_effort(self):
        invalid = self.header + self.row.replace("Small", "Unknown")
        _, _, problems = remaining_rows(self.modules[:1], invalid)
        self.assertEqual(problems, ["unknown effort for A: Unknown"])
        reversed_rows = (self.header + self.row.replace("Small", "Large")
                         + "| [B](../src/B.hs) | C + M | Medium | check model |\n")
        _, _, problems = remaining_rows(self.modules, reversed_rows)
        self.assertEqual(problems, ["effort out of order: B"])

    def test_only_unfinished_modules_in_audit_section(self):
        plan = (self.row + self.header + self.row + "| [B](../src/B.hs) | R + M | Large | check model |\n"
                + "## References\n" + self.row)
        names, work, problems = remaining_rows(self.modules, plan)
        self.assertEqual(names, {"A", "B"})
        self.assertEqual(work, {"A": Requirement("P", Effort.SMALL, "check action"),
                                "B": Requirement("R + M", Effort.LARGE, "check model")})
        self.assertEqual(problems, [])

    def test_markdown_groups_overlapping_families_without_counting_a_facade(self):
        entries = [
            {"module": name, "haskell_file": "datra-haskell/src/DatraCore/Atlases/Core/" + name + ".hs",
             "coverage": status}
            for name, status in [("A.X", "partial"), ("A.Y", "pending"), ("A.Z", "aligned"), ("AB", "aligned")]
        ]
        plan = (self.header +
                "| [A.X](../src/DatraCore/Atlases/Core/A.X.hs) | P | Small | prove action |\n"
                "| [A.Y](../src/DatraCore/Atlases/Core/A.Y.hs) | R + M | Large | check model |\n")
        with patch("pathlib.Path.read_text", return_value=plan), redirect_stdout(StringIO()) as output:
            self.assertEqual(report_remaining(entries, ["A", "A.X"], markdown=True), 0)
        report = output.getvalue()
        self.assertIn("| Atlases/Core | 1/3 | 1 | 1 |", report)
        self.assertIn("| A | 1/3 | 1 | 1 |", report)
        self.assertNotIn("| AB |", report)
        self.assertEqual(report.count("[A.X]"), 1)
        self.assertIn("| Partial | Proof or observation | prove action |", report)
        self.assertIn("| Pending | Representation and model | check model |", report)
        self.assertNotIn("[A.Z]", report)

    def test_model_requirement_matches_module_status_in_both_directions(self):
        plan = self.header + self.row.replace("| P |", "| P + M |") + self.row.replace("A", "B")
        _, _, problems = remaining_rows(self.modules, plan)
        self.assertCountEqual(problems, ["model requirement differs: A", "model requirement differs: B"])

    def test_blank_closure_condition_is_missing(self):
        plan = self.header + self.row.replace("check action", "")
        _, _, problems = remaining_rows(self.modules[:1], plan)
        self.assertEqual(problems, ["missing row: A"])

    def test_duplicate_missing_stale_and_misdirected_links(self):
        plan = self.header + self.row + self.row.replace("A.hs", "B.hs") + self.row.replace("A", "C")
        _, _, problems = remaining_rows(self.modules, plan)
        self.assertCountEqual(problems, ["duplicate row: A", "missing row: B",
                                        "unexpected row: C", "source link differs: A"])


class LeanCheckTests(unittest.TestCase):
    def test_resolve_names_once_and_audit_shared_declarations(self):
        def claim(file, namespace):
            return {"haskell_file": file, "lean_namespace": namespace, "lean_declaration": "step"}

        manifest = {
            "modules": [{"module": "A.Worker", "haskell_file": "worker.hs"},
                        {"module": "AB", "haskell_file": "other.hs"}],
            "theorems": [claim("other.hs", "Other"), claim("other.hs", "Shared"),
                         claim("worker.hs", "Shared"), claim("other.hs", "Shared")],
        }
        self.assertEqual(list(lean_checks(manifest, ["A", "A.Worker"])),
                         ["import datra", "#check Other.step", "#print axioms Shared.step"])
        self.assertEqual(list(lean_checks(manifest, [])),
                         ["import datra", "#check Other.step", "#check Shared.step"])

    def test_shared_walk_has_the_same_roots_as_the_individual_reports(self):
        manifest = {
            "modules": [{"module": "A", "haskell_file": "a.hs"},
                        {"module": "B", "haskell_file": "b.hs"}],
            "theorems": [{"haskell_file": file, "lean_namespace": "M", "lean_declaration": name}
                         for file, name in (("a.hs", "selected"), ("b.hs", "selected"),
                                            ("b.hs", "other"), ("b.hs", "extra"))],
            "axiom_audit": {"modules": ["A"], "declarations": ["M.extra", "M.lemma", "M.selected"]},
        }
        for modules, audited, checked in (
            (None, ["M.extra", "M.lemma", "M.selected"], ["M.other"]),
            (["A"], ["M.selected"], ["M.extra", "M.other"]),
            (["B"], ["M.extra", "M.other", "M.selected"], []),
            ([], [], ["M.extra", "M.other", "M.selected"]),
        ):
            with self.subTest(modules=modules):
                shared = list(lean_checks(manifest, modules, shared=True))
                detailed = list(lean_checks(manifest, modules))
                self.assertEqual(shared.count("#audit_axioms"), int(bool(audited)))
                self.assertEqual([s.strip() for s in shared if s.startswith("  ")], audited)
                self.assertEqual([s.removeprefix("#print axioms ") for s in detailed
                                  if s.startswith("#print axioms ")], audited)
                for report in (shared, detailed):
                    self.assertEqual([s.removeprefix("#check ") for s in report
                                      if s.startswith("#check ")], checked)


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
