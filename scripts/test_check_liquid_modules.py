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
        (source / "Facade.hs").write_text("module Facade where\nimport Leaf\n")
        (source / "Unrelated.hs").write_text("module Unrelated where\n")
        (self.haskell / "cabal.project").write_text("packages: .\n")
        plan = self.haskell / "dist-newstyle/cache/plan.json"
        plan.parent.mkdir(parents=True)
        plan.write_text(json.dumps({"compiler-id": "test-compiler", "install-plan": [{
            "pkg-name": "datra-haskell", "component-name": "lib", "id": "test-library",
            "depends": ["liquidhaskell-test"],
        }]}))
        self.compiled = []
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
        if target.stem == self.fail:
            raise subprocess.CalledProcessError(1, command)
        for suffix in (".hi", ".o"):
            target.with_suffix(suffix).write_bytes(b"checked test artifact")

    def check(self, dry_run=False):
        with contextlib.redirect_stdout(io.StringIO()):
            driver.check(["Facade"], dry_run=dry_run)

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

    def test_dry_run_does_not_compile_or_certify_modules(self):
        self.check(dry_run=True)
        self.assertEqual(self.compiled, [])
        self.assertEqual(list(self.cache.rglob("*.checked.json")), [])


if __name__ == "__main__":
    unittest.main()
