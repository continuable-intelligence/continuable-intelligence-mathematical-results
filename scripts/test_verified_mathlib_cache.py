"""Offline checks for the Mathlib cache policy. No network or project builds."""
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

api = runpy.run_path(str(Path(__file__).with_name("verified_mathlib_cache.py")))
install = api["install"]
FILE = "abcdef0123456789.ltar"
DATA = b"archive fixture"
PINS = {FILE: hashlib.sha256(DATA).hexdigest()}


class CachePolicy(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.project = Path(folder.name)
        self.lock = self.project / "lake-manifest.json"
        self.lock.write_text(json.dumps({
            "packagesDir": ".lake/packages",
            "packages": [{"name": "mathlib", "type": "git",
                          "rev": api["MATHLIB"], "url": api["REPOSITORY"]}]}))
        (self.project / "lean-toolchain").write_text(api["TOOLCHAIN"] + "\n")

    def test_reviewed_manifest(self):
        self.assertEqual(len(api["pinned_archives"]()), 8690)
        with patch.dict(install.__globals__, MANIFEST_SHA256="0" * 64):
            with self.assertRaisesRegex(ValueError, "manifest"):
                api["pinned_archives"]()

    def test_toolchain_and_revision(self):
        with patch.dict(install.__globals__, TOOLCHAIN="other"):
            with self.assertRaisesRegex(ValueError, "pin"):
                install(self.project)
        with patch.dict(install.__globals__, MATHLIB="0" * 40):
            with self.assertRaisesRegex(ValueError, "pin"):
                install(self.project)

    def test_inventory_and_pre_unpack_order(self):
        for case in ("good", "modified", "missing", "extra", "symlink", "other-revision"):
            with self.subTest(case=case):
                calls = []
                folders = []

                def fake(command, cwd, env, check):
                    self.assertEqual(cwd, self.project)
                    self.assertTrue(check)
                    self.assertEqual(command[:4], ["lake", "--no-cache", "exe", "mathlib/cache"])
                    self.assertNotIn("MATHLIB_CACHE_GET_URL", env)
                    self.assertEqual(env["LAKE_ARTIFACT_CACHE"], "false")
                    self.assertEqual(env["MATHLIB_NO_CACHE_ON_UPDATE"], "1")
                    directory = Path(env["MATHLIB_CACHE_DIR"])
                    folders.append(directory)
                    calls.append(command[4])
                    if len(calls) == 1:
                        self.assertEqual(command[4:], ["get-", "--cache-from=master"])
                        self.assertEqual(list(directory.iterdir()), [])
                        target = directory / FILE
                        if case == "symlink":
                            (self.project / "data").write_bytes(DATA)
                            target.symlink_to(self.project / "data")
                        elif case != "missing":
                            target.write_bytes(b"changed" if case == "modified" else DATA)
                        if case == "extra":
                            (directory / "other.ltar").write_bytes(DATA)
                    else:
                        self.assertEqual(directory, folders[0])
                        self.assertEqual(command[4:], ["unpack!"])

                rev = "0" * 40 if case == "other-revision" else api["MATHLIB"]
                with (patch.dict("os.environ", MATHLIB_CACHE_GET_URL="unused"),
                      patch.dict(install.__globals__, pinned_archives=lambda: PINS),
                      patch("subprocess.check_output", return_value=rev),
                      patch("subprocess.run", side_effect=fake),
                      patch("builtins.print")):
                    if case == "good":
                        install(self.project)
                        self.assertEqual(calls, ["get-", "unpack!"])
                    else:
                        with self.assertRaises(ValueError):
                            install(self.project)
                        self.assertEqual(calls, ["get-"])
                self.assertFalse(folders[0].exists())


if __name__ == "__main__":
    unittest.main()
