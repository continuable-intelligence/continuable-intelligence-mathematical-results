#!/usr/bin/env python3
"""Check the public notes and guides. Requires Poppler's pdfinfo on PATH."""

import os
from pathlib import Path
import shutil
import subprocess
import sys


def check(path):
    report = subprocess.run(
        ["pdfinfo", "-rawdates", "-enc", "UTF-8", str(path)],
        env={**os.environ, "LC_ALL": "C"},
        capture_output=True,
        timeout=30,
    )
    if report.returncode:
        return ["pdfinfo could not read the file"]
    fields = {}
    for line in report.stdout.decode("utf-8", errors="replace").splitlines():
        key, sep, value = line.partition(":")
        if sep:
            fields.setdefault(key, []).append(value.strip())
    errors = []
    if fields.get("Author") != ["SOTA PROJECT"]:
        errors.append("expected the collective Author byline")
    for key in ("CreationDate", "ModDate"):
        if key in fields:
            errors.append(f"omit the PDF build timestamp {key}")
    # The collection uses the PDF Info dictionary only. A second metadata
    # source needs a separate review for stale dates or a conflicting byline.
    if fields.get("Metadata Stream") != ["no"]:
        errors.append("unexpected or unreadable XMP metadata")
    return errors


def main():
    if not shutil.which("pdfinfo"):
        sys.exit("Install Poppler's pdfinfo before checking the documents.")
    problems = Path("problems")
    records = sorted(p for p in problems.iterdir() if p.is_dir()) if problems.is_dir() else []
    if not records:
        sys.exit("Run this check from the repository root with problems/ present.")
    expected = {d / name for d in records for name in ("GUIDE.pdf", f"{d.name}.pdf")}
    actual = set(problems.glob("*/*.pdf"))
    failures = []
    for path in sorted(expected ^ actual):
        failures.append((path, "missing PDF" if path in expected else "unexpected PDF"))
    for path in sorted(expected & actual):
        if path.is_symlink() or path.parent.is_symlink() or not path.is_file():
            failures.append((path, "expected a regular file"))
            continue
        try:
            failures.extend((path, error) for error in check(path))
        except (OSError, subprocess.TimeoutExpired):
            failures.append((path, "pdfinfo failed"))
    for path, error in failures:
        print(f"{path}: {error}", file=sys.stderr)
    if failures:
        sys.exit(f"PDF metadata check failed with {len(failures)} finding(s).")
    print(f"Checked {len(records)} research notes and {len(records)} guides.")


if __name__ == "__main__":
    main()
