"""Protect generated sources while allowing a verified recipe upgrade."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from prepare_liquid_toolchain import ROOT, digest, prepared_sources_match


class PreparedSourcesTests(unittest.TestCase):
    def test_missing_stamp_requires_preparation(self):
        with tempfile.TemporaryDirectory() as directory:
            self.assertFalse(prepared_sources_match(Path(directory) / "prepared.json", "new"))

    def test_verified_sources_can_be_reused_or_upgraded(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "Source.hs"
            source.write_text("module Source where\n")
            stamp = root / "prepared.json"
            stamp.write_text(json.dumps({"recipe": "old", "files": {
                "Source.hs": digest(source.read_bytes())}}))
            self.assertTrue(prepared_sources_match(stamp, "old"))
            self.assertFalse(prepared_sources_match(stamp, "new"))
            self.assertEqual(source.read_text(), "module Source where\n")

    def test_modified_sources_block_reuse_and_upgrade(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "Source.hs"
            source.write_text("module Source where\n")
            stamp = root / "prepared.json"
            stamp.write_text(json.dumps({"recipe": "old", "files": {
                "Source.hs": digest(source.read_bytes())}}))
            source.write_text("module Source where\nlocalChange = ()\n")
            for recipe in ("old", "new"):
                with self.subTest(recipe=recipe), self.assertRaises(AssertionError):
                    prepared_sources_match(stamp, recipe)
            self.assertIn("localChange", source.read_text())


class LiquidMakeTests(unittest.TestCase):
    def run_target(self, target, *options):
        # Exercise the actual make rules without touching a compiler or a build cache.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("Makefile", "datra-haskell/Makefile", "scripts/liquid.mk"):
                (root / name).parent.mkdir(exist_ok=True)
                shutil.copyfile(ROOT / name, root / name)
            for name in ("prepare_liquid_toolchain.py", "check_solver.py"):
                (root / "scripts" / name).touch()
            cabal = root / "cabal"
            cabal.write_text(
                '#!/bin/sh\n'
                'printf "%s %s\\n" "${GHCRTS:-default}" "$*"\n'
            )
            cabal.chmod(0o755)
            output = subprocess.check_output(
                ["make", "-s", "--no-print-directory", "-C", "datra-haskell", target, *options],
                cwd=root, text=True,
                env={"PATH": f"{root}:{os.environ['PATH']}", "GHCRTS": "-M64G"},
            )
            return [row.split() for row in output.splitlines()]

    def test_library_keeps_compiler_limit_out_of_setup_and_configures_once(self):
        setup, build = self.run_target("verify-liquid")
        self.assertIn("--only-dependencies", setup)
        self.assertEqual(setup[0], "default")
        self.assertEqual(build[0], "-M64G")
        self.assertEqual(build[-4:], ["build", "lib:datra-haskell", "-fliquid", "-j1"])

    def test_standalone_preparation_configures_without_building_the_library(self):
        setup, configure = self.run_target("prepare-liquid-toolchain")
        self.assertIn("--only-dependencies", setup)
        self.assertIn("--only-configure", configure)

    def test_custom_project_skips_pinned_preparation(self):
        [build] = self.run_target("verify-liquid", "LIQUID_PROJECT=custom.project")
        self.assertIn("--project-file=custom.project", build)
        self.assertEqual(build[0], "-M64G")


if __name__ == "__main__":
    unittest.main()
