"""Check focused verification's invalidation and failed-build behavior."""
import contextlib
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
        self.compiled.append(target.stem)
        self.compiler_sources.append((target, target.read_text()))
        if target.stem == self.fail:
            raise subprocess.CalledProcessError(1, command)
        for suffix in (".hi", ".o"):
            target.with_suffix(suffix).write_bytes(b"checked test artifact")

    def check(self, dry_run=False, heap_limit="24G", binders=None):
        with contextlib.redirect_stdout(io.StringIO()):
            driver.check(["Facade"], dry_run=dry_run, heap_limit=heap_limit, binders=binders)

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

    def test_binder_diagnostic_never_certifies_target_and_cleans_sources(self):
        self.check(binders=["observed"])
        self.assertTrue((self.cache / "Leaf.checked.json").exists())
        self.assertFalse((self.cache / "Facade.checked.json").exists())
        self.assertFalse((self.cache / "Facade.hi").exists())
        target, source = self.compiler_sources[-1]
        self.assertIn('--check-var=observed', source)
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


if __name__ == "__main__":
    unittest.main()
