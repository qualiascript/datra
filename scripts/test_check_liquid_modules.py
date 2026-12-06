"""Check focused verification's invalidation and failed-build behavior."""
import contextlib
import fcntl
import io
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import check_liquid_modules as driver


class FocusedChecks(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="datra-check-cache-test-")
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        self.haskell = root / "datra-haskell"
        self.cache = self.haskell / "dist-newstyle/alignment-liquid"
        source = self.haskell / "src"
        (source / "DatraCore").mkdir(parents=True)
        (source / "DatraCore/LiquidPlugin.h").write_text("")
        self.leaf = source / "Leaf.hs"
        self.leaf.write_text("module Leaf where\nvalue = ()\n")
        (source / "Facade.hs").write_text("module Facade where\nimport Leaf\nobserved :: ()\nobserved = value\n")
        (source / "Unrelated.hs").write_text("module Unrelated where\n")
        (self.haskell / "cabal.project").write_text("packages: .\n")
        plan = self.haskell / "dist-newstyle/cache/plan.json"
        plan.parent.mkdir(parents=True)
        plan.write_text(json.dumps({"compiler-id": "test-compiler", "install-plan": [{
            "pkg-name": "datra-haskell", "component-name": "lib", "id": "test-library",
            "depends": ["liquidhaskell-test"],
        }]}))
        self.compiled = []
        self.compiler_sources = []
        self.compiler_commands = []
        self.source_snapshots = []
        self.fail = None
        self.solver = "test solver"
        replacement = patch.multiple(driver, ROOT=root, HASKELL=self.haskell, CACHE=self.cache)
        replacement.start()
        self.addCleanup(replacement.stop)
        process = patch.object(driver.subprocess, "run", side_effect=self.run_compiler)
        process.start()
        self.addCleanup(process.stop)

    def run_compiler(self, command, **_):
        if "ghc" not in command:
            return SimpleNamespace(stdout=self.solver)
        target = Path(command[-1])
        self.compiler_commands.append(command)
        if "--make" in command:
            root = next(Path(command[index + 1]) for index, value in enumerate(command) if value == "-hidir")
            self.source_snapshots.append({str(path.relative_to(root)): path.read_text() for path in root.rglob("*.hs")})
        self.compiled.append(target.stem)
        self.compiler_sources.append((target, target.read_text()))
        if target.stem == self.fail:
            raise subprocess.CalledProcessError(1, command)
        for suffix in (".hi", ".o"):
            target.with_suffix(suffix).write_bytes(b"checked test artifact")

    def check(self, dry_run=False, heap_limit=None, binders=None, typecheck=False, ghc_timings=False):
        with contextlib.redirect_stdout(io.StringIO()):
            driver.check(["Facade"], dry_run=dry_run, heap_limit=heap_limit, binders=binders,
                         typecheck=typecheck, ghc_timings=ghc_timings)

    def test_timing_reports_preserve_cache_and_reach_compiler(self):
        self.check(ghc_timings=True)
        self.assertTrue(all('-ddump-timings' in command for command in self.compiler_commands))
        self.assertTrue(all('-s' in command[command.index('+RTS'):command.index('-RTS')]
                            for command in self.compiler_commands))
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, [])

    def test_refinement_change_invalidates_dependent_facade_only(self):
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, [])
        self.leaf.write_text(self.leaf.read_text() + "{-@ value :: {v:() | True} @-}\n")
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_failed_recheck_cannot_reuse_previous_success(self):
        self.check()
        self.leaf.write_text(self.leaf.read_text() + "-- changed refinement\n")
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check()
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.compiled.clear()
        self.fail = None
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_missing_interface_forces_recheck(self):
        self.check()
        (self.cache / "Facade.hi").unlink()
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_solver_change_invalidates_previous_checks(self):
        self.check()
        self.compiled.clear()
        self.solver = "different solver"
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_resource_limit_change_reuses_successful_checks(self):
        self.check(heap_limit="16G")
        self.compiled.clear()
        self.check(heap_limit="24G")
        self.assertEqual(self.compiled, [])

    def test_successful_heap_cap_survives_source_changes_and_failed_rechecks(self):
        self.check(heap_limit="32G")
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check()
        self.assertTrue(all("-M32G" in command for command in self.compiler_commands))
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.fail = None
        self.check()
        self.assertIn("-M32G", self.compiler_commands[-1])

    def test_explicit_heap_cap_overrides_remembered_success(self):
        self.check(heap_limit="32G")
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.compiler_commands.clear()
        self.check(heap_limit="16G")
        self.assertTrue(all("-M16G" in command for command in self.compiler_commands))

    def test_larger_export_cap_remains_local_to_the_required_module(self):
        self.check()
        facade = self.leaf.with_name("Facade.hs")
        facade.write_text(facade.read_text() + "-- changed\n")
        self.check(heap_limit="40G")
        self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
        self.compiler_commands.clear()
        self.check()
        self.assertIn("-M24G", self.compiler_commands[0])
        self.assertIn("-M40G", self.compiler_commands[1])

    def test_resource_hint_alone_cannot_certify_a_module(self):
        self.cache.mkdir(parents=True)
        (self.cache / "Leaf.resources.json").write_text('{"heap_limit": "32G"}')
        self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])
        self.assertIn("-M32G", self.compiler_commands[0])
        self.assertIn("-M24G", self.compiler_commands[1])

    def test_invalid_resource_hints_use_the_normal_cap(self):
        for hint in ('{"heap_limit": "999G"}', '{"heap_limit":', '[]', '{"heap_limit": []}'):
            with self.subTest(hint=hint):
                self.cache.mkdir(parents=True, exist_ok=True)
                (self.cache / "Leaf.resources.json").write_text(hint)
                self.leaf.write_text(self.leaf.read_text() + "-- changed\n")
                self.check()
                self.assertIn("-M24G", self.compiler_commands[-2])

    def test_diagnostics_do_not_record_a_full_export_heap_cap(self):
        self.check()
        hint = self.cache / "Facade.resources.json"
        original = hint.read_bytes()
        self.check(heap_limit="32G", binders=["observed"])
        self.assertIn("-M32G", self.compiler_commands[-1])
        self.assertEqual(hint.read_bytes(), original)

    def test_compiler_option_change_invalidates_previous_checks(self):
        self.check()
        self.compiled.clear()
        with patch.object(driver, "GHC_OPTIONS", driver.GHC_OPTIONS + ["-fno-specialise"]):
            self.check()
        self.assertEqual(self.compiled, ["Leaf", "Facade"])

    def test_dry_run_does_not_compile_or_certify_modules(self):
        self.check(dry_run=True)
        self.assertEqual(self.compiled, [])
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])
        self.assertEqual(list(self.cache.rglob("*.resources.json")), [])

    def test_planning_does_not_wait_for_active_checker(self):
        self.cache.mkdir(parents=True)
        with (self.cache / ".lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.check(dry_run=True)
            with self.assertRaisesRegex(SystemExit, "Another focused"):
                self.check()
            with self.assertRaisesRegex(SystemExit, "Another focused"):
                self.check(typecheck=True)
        self.assertEqual(self.compiled, [])

    def test_partial_stamp_cannot_certify_a_module(self):
        self.check()
        (self.cache / "Facade.checked.json").write_text('{"fingerprint":')
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_binder_diagnostic_never_certifies_target_and_cleans_sources(self):
        self.check(binders=["observed"])
        self.assertTrue((self.cache / "Leaf.checked.json").exists())
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.assertFalse((self.cache / "Facade.hi").exists())
        target, source = self.compiler_sources[-1]
        self.assertIn('--check-var=observed', source)
        self.assertIn('-fno-code', self.compiler_commands[-1])
        self.assertIn('-DDATRA_LIQUID', self.compiler_commands[-1])
        self.assertFalse(target.parent.exists())
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_failed_diagnostic_preserves_existing_full_check_and_cleans_sources(self):
        self.check()
        stamp = (self.cache / "Facade.checked.json").read_bytes()
        interface = (self.cache / "Facade.hi").read_bytes()
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(binders=["observed"])
        self.assertEqual((self.cache / "Facade.checked.json").read_bytes(), stamp)
        self.assertEqual((self.cache / "Facade.hi").read_bytes(), interface)
        self.assertFalse(self.compiler_sources[-1][0].parent.exists())

    def test_successful_diagnostic_cannot_certify_changed_source(self):
        self.check()
        stamp = (self.cache / "Facade.checked.json").read_bytes()
        source = self.haskell / "src/Facade.hs"
        source.write_text(source.read_text() + "{-@ observed :: {v:() | True} @-}\n")
        self.check(binders=["observed"])
        self.assertEqual((self.cache / "Facade.checked.json").read_bytes(), stamp)
        self.compiled.clear()
        self.check()
        self.assertEqual(self.compiled, ["Facade"])

    def test_unknown_binder_is_rejected_before_compilation(self):
        with self.assertRaisesRegex(SystemExit, "explicit top-level signature"):
            self.check(binders=["typo"])
        self.assertEqual(self.compiled, [])

    def test_binder_dry_run_does_not_compile_or_certify(self):
        self.check(dry_run=True, binders=["observed"])
        self.assertEqual(self.compiled, [])
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])

    def test_typecheck_uses_current_source_closure_and_never_certifies(self):
        self.check()
        stamp = (self.cache / "Facade.checked.json").read_bytes()
        interface = (self.cache / "Facade.hi").read_bytes()
        self.leaf.write_text(self.leaf.read_text() + "newDefinition = ()\n")
        self.check(typecheck=True)
        command = self.compiler_commands[-1]
        self.assertIn("-fno-code", command)
        self.assertIn("-D__GHCIDE__", command)
        self.assertNotIn("-DDATRA_LIQUID", command)
        self.assertNotIn("-i" + str(self.cache), command)
        self.assertEqual(set(self.source_snapshots[-1]), {"Leaf.hs", "Facade.hs"})
        self.assertIn("newDefinition", self.source_snapshots[-1]["Leaf.hs"])
        self.assertEqual((self.cache / "Facade.checked.json").read_bytes(), stamp)
        self.assertEqual((self.cache / "Facade.hi").read_bytes(), interface)
        self.assertFalse(self.compiler_sources[-1][0].parent.exists())

    def test_failed_typecheck_cleans_temporary_sources(self):
        self.fail = "Facade"
        with self.assertRaises(subprocess.CalledProcessError):
            self.check(typecheck=True)
        self.assertFalse(self.compiler_sources[-1][0].parent.exists())
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])


class DependencyBoundaries(unittest.TestCase):
    def test_accepted_image_evaluation_excludes_native_and_proof_layers(self):
        modules = driver.source_modules()
        evaluation = driver.dependency_order(modules, ["AtlasTransversal.Image.Evaluation"])
        self.assertIn("Atlas.Morphism.Data", evaluation)
        self.assertIn("AtlasTransversal.Image.Payload", evaluation)
        for heavy in ("AtlasTransversal.Image", "AtlasTransversal.Image.Action",
                      "AtlasTransversal.Image.Normalization", "AtlasTransversal.Image.Application",
                      "AtlasTransposal.Internal", "OrderedAtlasTransposal.Internal",
                      "AtlasTransversal.Internal", "Charter.Internal"):
            self.assertNotIn(heavy, evaluation)
        native = driver.dependency_order(modules, ["AtlasTransversal.Image"])
        self.assertIn("AtlasTransversal.Image.Evaluation", native)
        for proof in ("AtlasTransversal.Image.Action", "AtlasTransversal.Image.Normalization"):
            self.assertNotIn(proof, native)

    def test_transversal_payload_laws_exclude_native_evaluation(self):
        modules = driver.source_modules()
        for module in ("AtlasTransversal.Image.Action", "AtlasTransversal.Image.Normalization",
                       "AtlasTransversal.Image.Materialized", "AtlasTransversal.Image.Symbolic",
                       "AtlasTransversal.CoveredAction", "AtlasTransversal.CoveredAction.Consumer"):
            action = driver.dependency_order(modules, [module])
            self.assertIn("Atlas.Morphism", action)
            self.assertIn("AtlasTransversal.Image.Payload", action)
            self.assertIn("AtlasTransversal.Image.Evaluation", action)
            for heavy in ("AtlasTransversal.Image", "AtlasTransversal.Image.Application",
                          "AtlasTransposal.Internal", "OrderedAtlasTransposal.Internal",
                          "AtlasTransversal.Internal", "Charter.Internal"):
                self.assertNotIn(heavy, action)
        for caller in ("Charter.Unit.Image", "Charter.Counit"):
            closure = driver.dependency_order(modules, [caller])
            self.assertIn("AtlasTransversal.Image.Action", closure)
            self.assertNotIn("AtlasTransversal.Image.Application", closure)
        unit = driver.dependency_order(modules, ["Charter.Unit.Image"])
        self.assertIn("AtlasTransversal.Image.Normalization", unit)
        self.assertNotIn("AtlasTransversal.Image", unit)
        self.assertNotIn("AtlasTransposal.Internal", unit)

    def test_transversal_payload_stays_outside_native_evaluation(self):
        modules = driver.source_modules()
        payload = driver.dependency_order(modules, ["AtlasTransversal.Image.Payload"])
        self.assertIn("AtlasCoveredPageElement", payload)
        for heavy in ("AtlasTransversal.Image", "AtlasTransposal.Internal",
                      "OrderedAtlasTransposal.Internal", "AtlasTransversal.Internal",
                      "Charter.Internal"):
            self.assertNotIn(heavy, payload)
        image = driver.dependency_order(modules, ["AtlasTransversal.Image"])
        self.assertIn("AtlasTransversal.Image.Payload", image)

    def test_complete_action_image_stays_outside_public_evaluation(self):
        modules = driver.source_modules()
        symbolic = driver.dependency_order(modules, ["Atlas.Materialization.Composition"])
        for unrelated in ("Atlas", "Atlas.Materialization", "Atlas.Morphism.Data",
                          "Atlas.Morphism.Complete", "AtlasCoveredPageElement.Internal",
                          "AtlasTransversal.Internal", "Charter.Internal"):
            self.assertNotIn(unrelated, symbolic)
        action = driver.dependency_order(modules, ["Atlas.Morphism.ActionData"])
        self.assertNotIn("Atlas.Morphism.Data", action)
        self.assertNotIn("Atlas.Morphism.Complete", action)
        complete = driver.dependency_order(modules, ["Atlas.Morphism.Complete"])
        self.assertIn("Atlas.Morphism.ActionData", complete)
        self.assertNotIn("Atlas.Morphism.Data", complete)
        for heavy in ("Atlas", "AtlasTransversal.Internal", "Charter.Internal"):
            self.assertNotIn(heavy, complete)

    def test_charted_mapping_value_excludes_adjunction_assembly(self):
        modules = driver.source_modules()
        value = driver.dependency_order(modules, ["Charter.Map.Value"])
        for boundary in ("Charter.Data", "AtlasTransversal", "Atlas.Morphism.Data"):
            self.assertIn(boundary, value)
        for assembly in ("Charter.Map.Action", "Charter.Internal", "Charter.Lower",
                         "Charter.Unit.Transversal", "Charter.Counit.Transversal",
                         "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, value)

    def test_charted_morphism_assembly_keeps_adjunction_branches_separate(self):
        modules = driver.source_modules()
        morphism = driver.dependency_order(modules, ["Charter.Map.Morphism"])
        for boundary in ("Charter.Owner", "Charter.Map.Action", "Charter.Map.Value",
                         "Atlas.Morphism.Data", "AtlasTransversal"):
            self.assertIn(boundary, morphism)
        for assembly in ("Charter.Internal", "Charter.Lower", "Charter.Unit.Transversal",
                         "Charter.Counit.Transversal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, morphism)
        owners = driver.dependency_order(modules, ["Charter.Owner"])
        for assembly in ("Charter.Map.Morphism", "Charter.Map.Action", "Charter.Map.Value",
                         "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, owners)

    def test_charted_image_observations_exclude_transversal_construction(self):
        modules = driver.source_modules()
        image = driver.dependency_order(modules, ["Charter.Map.Image"])
        for boundary in ("Charter.Map.Action", "Charter.Map.Component", "Charter.Insertion",
                         "Atlas.Morphism.Data"):
            self.assertIn(boundary, image)
        for assembly in ("Charter.Map.Morphism", "Charter.Map.Value", "Charter.Internal",
                         "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(assembly, image)

    def test_charted_mapping_insertion_stays_outside_data_and_unit_closures(self):
        modules = driver.source_modules()
        insertion = driver.dependency_order(modules, ["Charter.Map.Insertion"])
        self.assertIn("Charter.Data", insertion)
        for heavy in ("Charter.Allocation", "Charter.Coverage", "Charter.Internal",
                      "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, insertion)
        for target in ("Charter.Data", "Charter.Unit.Transversal", "Charter.Counit.Transversal"):
            self.assertNotIn("Charter.Map.Insertion", driver.dependency_order(modules, [target]))
        component = driver.dependency_order(modules, ["Charter.Map.Component"])
        self.assertIn("Charter.Map.Insertion", component)
        self.assertIn("Atlas.Morphism", component)
        for heavy in ("Charter.Allocation", "Charter.Coverage", "Charter.Internal",
                      "AtlasTransversal.Internal", "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, component)
        allocated = driver.dependency_order(modules, ["Charter.Insertion"])
        self.assertIn("Charter.Allocation", allocated)
        for unrelated in ("Charter.Map.Component", "Charter.Map.Insertion", "Charter.Coverage",
                          "Charter.Internal", "AtlasTransversal.Internal",
                          "StableAtlasTransversal.Internal"):
            self.assertNotIn(unrelated, allocated)
        action = driver.dependency_order(modules, ["Charter.Map.Action"])
        self.assertIn("Charter.Map.Component", action)
        self.assertIn("Charter.Insertion", action)
        for heavy in ("Charter.Coverage", "Charter.Internal", "AtlasTransversal.Internal",
                      "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, action)

    def test_unit_checks_keep_coverage_and_assembly_separate(self):
        modules = driver.source_modules()
        unit = driver.dependency_order(modules, ["Charter.Unit.Ordered"])
        self.assertIn("Charter.Unit.Action", unit)
        self.assertIn("Charter.Unit.Component", unit)
        self.assertIn("AtlasTransposal.Element.Reindex", unit)
        for heavy in ("Charter.Internal", "Charter.Coverage", "AtlasTransversal.Internal",
                      "StableAtlasTransversal.Internal"):
            self.assertNotIn(heavy, unit)
        relabel = driver.dependency_order(modules, ["AtlasTransposal.Element.Reindex"])
        self.assertNotIn("AtlasTransposal.Internal", relabel)
        self.assertNotIn("OrderedAtlasTransposal.Internal", relabel)
        coverage = driver.dependency_order(modules, ["Charter.Unit.Coverage"])
        self.assertIn("Charter.Coverage", coverage)
        self.assertNotIn("Charter.Internal", coverage)
        self.assertNotIn("AtlasTransversal.Internal", coverage)
        assembly = driver.dependency_order(modules, ["Charter.Unit.Transversal"])
        self.assertIn("AtlasTransversal.Internal", assembly)
        self.assertNotIn("Charter.Internal", assembly)

    def test_application_proofs_do_not_invalidate_runtime_transversals(self):
        modules = driver.source_modules()
        runtime = driver.dependency_order(modules, ["AtlasTransversal.Internal"])
        self.assertNotIn("AtlasTransversal.Image.Application", runtime)
        coverage = driver.dependency_order(modules, ["Charter.Counit.Coverage"])
        self.assertIn("AtlasTransversal.Image.Application", coverage)
        self.assertNotIn("AtlasTransversal.Internal", coverage)
        assembly = driver.dependency_order(modules, ["Charter.Counit.Transversal"])
        self.assertIn("AtlasTransversal.Internal", assembly)
        self.assertIn("Charter.Counit.Coverage", assembly)


if __name__ == "__main__":
    unittest.main()
