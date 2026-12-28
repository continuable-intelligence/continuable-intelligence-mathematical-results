"""Verify the pinned Mathlib archives before unpacking in a fresh CI checkout."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
REPOSITORY = "https://github.com/leanprover-community/mathlib4"
MANIFEST = Path(__file__).with_name("mathlib-cache.sha256")
MANIFEST_SHA256 = "1f83379b45d63defbff498759ed0d1db1cb904c754e502cb7ff4d4bb32475074"


def pinned_archives():
    data = MANIFEST.read_bytes()
    if hashlib.sha256(data).hexdigest() != MANIFEST_SHA256:
        raise ValueError("The committed cache manifest does not match the verifier")
    pins = {}
    for line in data.decode("ascii").splitlines():
        row = re.fullmatch(r"([0-9a-f]{64})  ([0-9a-f]{16}\.ltar)", line)
        if not row or row[2] in pins:
            raise ValueError("Invalid or duplicate cache entry")
        pins[row[2]] = row[1]
    if not pins:
        raise ValueError("Empty cache manifest")
    return pins


def verify(directory, pins):
    actual = {p.name for p in directory.iterdir()}
    if actual != pins.keys():
        raise ValueError(f"Cache inventory mismatch: {len(pins.keys() - actual)} missing, "
                         f"{len(actual - pins.keys())} unexpected")
    for name, digest in pins.items():
        path = directory / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular cache file: {name}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch for {name}")


def install(project):
    lock = json.loads((project / "lake-manifest.json").read_bytes())
    deps = [d for d in lock["packages"] if d["name"] == "mathlib"]
    if not deps:
        return
    if (len(deps) != 1 or deps[0]["type"] != "git" or deps[0]["rev"] != MATHLIB
            or deps[0]["url"] != REPOSITORY or deps[0].get("subDir") is not None
            or lock["packagesDir"] != ".lake/packages"
            or (project / "lean-toolchain").read_text().strip() != TOOLCHAIN):
        raise ValueError("Review the toolchain, Mathlib pin and archive manifest together")
    pins = pinned_archives()
    verifier = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(f"Toolchain {TOOLCHAIN}, Mathlib {MATHLIB}, cache master, "
          f"manifest SHA-256 {MANIFEST_SHA256}, verifier SHA-256 {verifier}", flush=True)
    with tempfile.TemporaryDirectory(prefix="mathlib-archives-") as directory:
        env = {k: v for k, v in os.environ.items() if not k.startswith("MATHLIB_CACHE")}
        env.update(MATHLIB_CACHE_DIR=directory, MATHLIB_NO_CACHE_ON_UPDATE="1",
                   LAKE_ARTIFACT_CACHE="false")
        command = ["lake", "--no-cache", "exe", "mathlib/cache"]
        # get- disables both the existing-file and streaming unpack paths.
        subprocess.run([*command, "get-", "--cache-from=master"], cwd=project, env=env, check=True)
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                           cwd=project / ".lake/packages/mathlib", text=True)
        if revision.strip() != MATHLIB:
            raise ValueError("The Mathlib checkout differs from its manifest")
        verify(Path(directory), pins)
        print(f"Verified all {len(pins)} cache archives before unpacking", flush=True)
        subprocess.run([*command, "unpack!"], cwd=project, env=env, check=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: verified_mathlib_cache.py PROJECT")
    install(Path(sys.argv[1]).resolve())
