"""Protect generated sources while allowing a verified recipe upgrade."""
import json
from pathlib import Path
import tempfile
import unittest

from prepare_liquid_toolchain import digest, prepared_sources_match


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


if __name__ == "__main__":
    unittest.main()
