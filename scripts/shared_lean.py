#!/usr/bin/env python3
"""Report exact overlaps among the Lean sources in the Git index, with links."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from subprocess import check_output
import argparse
import re
import sys


def scan():
    paths = check_output(["git", "ls-files", "-z", "--", "problems"]).decode().split("\0")
    groups = defaultdict(list)
    by_record = defaultdict(Counter)
    entry_points = defaultdict(list)
    for name in paths:
        p = Path(name)
        if p.suffix != ".lean":
            continue
        record = p.parts[1]
        digest = sha256(p.read_bytes()).hexdigest()
        groups[digest].append(p)
        by_record[record][digest] += 1
    shared = [files for files in groups.values() if len({f.parts[1] for f in files}) > 1]
    pairs = Counter()
    for files in shared:
        pairs.update(combinations(sorted({f.parts[1] for f in files}), 2))
    embedded = []
    for a, b in sorted(pairs):
        for x, y in ((a, b), (b, a)):
            counts = by_record[x]
            if all(n <= by_record[y][key] for key, n in counts.items()):
                embedded.append((x, y, sum(counts.values())))
    # These are the published declarations discussed in the companion notes.
    # Look them up in the sources and require matching links in both READMEs.
    targets = {
        "G1AbsStability.robustlyStable_of_cert9": (
            "g1-absolute-stability-interval/lean/G1AbsStability/StrictLMI.lean",
            "g1-stability-and-zames-falb/lean/G1Window/G1AbsStability/StrictLMI.lean"),
        "CayleyPGroupTimesTwo.layer_hamiltonian": (
            "hamiltonian-cayley-p-times-two/lean/CayleyPGroupTimesTwo/Witte.lean",
            "witte-pgroup-hamiltonian/lean/CayleyPGroupTimesTwo/Witte.lean"),
        "ExactUnbalanceEight.main": (
            "exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Main.lean",
            "exact-query-unbalance-eight/lean/ExactUnbalanceEight/Main.lean"),
    }
    for declaration, locations in targets.items():
        namespace, theorem = declaration.rsplit(".", 1)
        for location in locations:
            path = Path("problems") / location
            code = path.read_text(encoding="utf-8")
            if not re.search(r"(?m)^namespace\s+" + re.escape(namespace) + r"\b", code):
                raise ValueError("Check the namespace in " + location)
            line, = [i for i, s in enumerate(code.splitlines(), 1)
                     if re.match(r"^\s*(?:protected\s+)?theorem\s+" + re.escape(theorem) + r"\b", s)]
            record, relative = location.split("/", 1)
            readme = (Path("problems") / record / "README.md").read_text(encoding="utf-8")
            target = f"{relative}#L{line}"
            if not re.search(r"\]\(" + re.escape(target) + r'(?:\)|\s+")', readme):
                raise ValueError("Missing record link for " + location)
            entry_points[declaration].append(f"[{record}](problems/{record}/{target})")
    records = set(r for pair in pairs for r in pair)
    out = [
        "## Exact file matches", "",
        f"Across {len(by_record)} records, {len(records)} share at least one source file. "
        f"There are {len(shared)} distinct shared contents at {sum(map(len, shared))} paths "
        f"and {len(pairs)} pairs of records with a match.", "",
        "### Complete inclusions", "",
    ]
    for a, b, count in embedded:
        out.append(f"- All {count} Lean files of [{a}](problems/{a}/) occur in [{b}](problems/{b}/).")
    out.extend(["", "### Selected statements linked from two records", ""])
    for declaration, links in entry_points.items():
        out.append(f"- `{declaration}` appears in " + " and ".join(links) + ".")
    out.extend(["", "### Pairs of records", "",
                "Each count is the number of distinct file contents found in both records. "
                "The same content can contribute to several pairs.", "",
                "<details>", "<summary>Show all matching pairs</summary>", ""])
    for (a, b), count in sorted(pairs.items(), key=lambda t: (-t[1], t[0])):
        out.append(f"- [{a}](problems/{a}/) and [{b}](problems/{b}/) · {count}")
    out.extend(["", "</details>", ""])
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the report to SHARED_LEAN.md")
    args = parser.parse_args()
    text = scan()
    if args.check:
        if not Path("SHARED_LEAN.md").read_text(encoding="utf-8").endswith(text):
            sys.exit("Regenerate the exact matches in SHARED_LEAN.md for this checkout.")
        print("The checked-in report matches the working tree.")
    else:
        print(text, end="")
