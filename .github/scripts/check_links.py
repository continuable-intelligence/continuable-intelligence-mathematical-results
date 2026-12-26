#!/usr/bin/env python3
"""Check Markdown links in the catalogue and optionally resolve citations."""

from __future__ import annotations

import argparse
import bisect
import concurrent.futures
import http.client
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ARXIV_HOSTS = frozenset({"arxiv.org", "www.arxiv.org"})
DOI_HOSTS = frozenset({"doi.org", "www.doi.org", "dx.doi.org"})

# Known-unresolvable targets: project Zenodo deposits that public metadata services have not resolved from CI.
# Remove an entry once the target resolves.
KNOWN_UNRESOLVABLE = frozenset(
    {
        "10.5281/zenodo.23509172",
        "10.5281/zenodo.23539836",
        "10.5281/zenodo.24865975",
        "10.5281/zenodo.25252842",
    }
)

ARXIV_ID_RE = re.compile(
    r"(?:"
    r"\d{2}(?:0[1-9]|1[0-2])\.\d{4,5}"
    r"|"
    r"[a-z]+(?:-[a-z]+)?(?:\.[A-Za-z-]+)?/\d{2}(?:0[1-9]|1[0-2])\d{3}"
    r")"
    r"(?:v[1-9]\d*)?"
)
DOI_RE = re.compile(r"10\.\d{4,9}/\S+")

_LABEL = r"(?:[^\[\]\\]|\\.|\[(?:[^\[\]\\]|\\.)*\])*"
INLINE_LINK_RE = re.compile(r"!?\[" + _LABEL + r"\]\(")
REFERENCE_DEF_RE = re.compile(
    r"^[ \t]{0,3}\[[^\]\n]+\]:[ \t]*(?:<([^>\n]*)>|(\S+))",
    re.MULTILINE,
)
AUTOLINK_RE = re.compile(r"<((?:https?|mailto):[^<>\s]+)>")
FENCE_RE = re.compile(r"^[ \t]*(`{3,}|~{3,})")

USER_AGENT = (
    "continuable-intelligence-link-check/1.0 "
    "(+https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results)"
)
REQUEST_TIMEOUT = 15.0
REQUEST_RETRIES = 2
DEFAULT_JOBS = 6
RETRYABLE_STATUS = frozenset({408, 425, 429, 500, 502, 503, 504})


def _strip_fenced_code(text: str) -> str:
    """Blank fenced code blocks while preserving line count and offsets."""
    out = []
    fence = None
    for line in text.splitlines(keepends=True):
        match = FENCE_RE.match(line)
        blank = "\n" if line.endswith("\n") else ""
        if fence is None:
            if match:
                fence = match.group(1)
                out.append(blank)
            else:
                out.append(line)
            continue
        if match:
            token = match.group(1)
            remainder = line[line.index(token) + len(token) :].strip()
            if token[0] == fence[0] and len(token) >= len(fence) and not remainder:
                fence = None
        out.append(blank)
    return "".join(out)


def extract_links(text: str) -> list[tuple[int, str]]:
    """Return (line, destination) pairs for Markdown links in text."""
    text = _strip_fenced_code(text)
    newlines = [i for i, char in enumerate(text) if char == "\n"]

    def line_of(offset: int) -> int:
        return bisect.bisect_left(newlines, offset) + 1

    links: list[tuple[int, str]] = []
    n = len(text)

    for match in INLINE_LINK_RE.finditer(text):
        i = match.end()
        while i < n and text[i] in " \t\r\n":
            i += 1
        if i >= n:
            continue
        if text[i] == "<":
            end = text.find(">", i + 1)
            if end == -1:
                continue
            dest = text[i + 1 : end].strip()
        else:
            depth = 1
            buf = []
            j = i
            while j < n:
                char = text[j]
                if char == "\\" and j + 1 < n:
                    buf.append(char)
                    buf.append(text[j + 1])
                    j += 2
                    continue
                if char == "(":
                    depth += 1
                    buf.append(char)
                    j += 1
                    continue
                if char == ")":
                    depth -= 1
                    if depth == 0:
                        break
                    buf.append(char)
                    j += 1
                    continue
                if char in " \t\r\n" and depth == 1:
                    break
                buf.append(char)
                j += 1
            if depth != 0 and not (depth == 1 and j < n and text[j] in " \t\r\n"):
                continue
            dest = "".join(buf).strip()
        if dest:
            links.append((line_of(match.start()), dest))

    for match in REFERENCE_DEF_RE.finditer(text):
        dest = (
            match.group(1) if match.group(1) is not None else match.group(2)
        ) or ""
        dest = dest.strip()
        if dest:
            links.append((line_of(match.start()), dest))

    for match in AUTOLINK_RE.finditer(text):
        links.append((line_of(match.start()), match.group(1)))

    return links


def parse_arxiv_url(parsed: urllib.parse.SplitResult) -> tuple[str, str]:
    if parsed.query:
        return "arXiv URL has an unexpected query string", ""
    path = parsed.path.rstrip("/")
    if not path.startswith("/"):
        return "arXiv URL path must start with /", ""
    parts = path.split("/")
    if len(parts) < 3 or parts[1] not in ("abs", "pdf", "html"):
        return "arXiv URL must use an /abs/, /pdf/ or /html/ path", ""
    kind = parts[1]
    rest = "/".join(parts[2:])
    if not rest:
        return "arXiv URL is missing an identifier", ""
    if kind == "pdf":
        if rest.endswith(".pdf"):
            rest = rest[:-4]
    elif rest.endswith(".pdf"):
        return "arXiv /abs/ and /html/ URLs must not end in .pdf", ""
    if not ARXIV_ID_RE.fullmatch(rest):
        return f"invalid arXiv identifier {rest!r}", ""
    return "", rest


def parse_doi_url(parsed: urllib.parse.SplitResult) -> tuple[str, str]:
    path = parsed.path
    if not path.startswith("/10."):
        return "DOI URL must use a /10.<registrant>/<suffix> path", ""
    doi = path[1:]
    if not DOI_RE.fullmatch(doi):
        return f"invalid DOI {doi!r}", ""
    if doi.count("(") != doi.count(")"):
        return f"unbalanced parentheses in DOI {doi!r}", ""
    suffix = doi.split("/", 1)[1]
    if not suffix or suffix.endswith("/"):
        return f"invalid DOI suffix in {doi!r}", ""
    if suffix[-1] in ".,;:":
        return f"trailing punctuation in DOI {doi!r}", ""
    return "", doi


def classify_destination(dest: str) -> tuple[str, str, str]:
    """Return (kind, value, error) for a Markdown link destination."""
    if dest.startswith("#"):
        return "anchor", "", ""
    try:
        parsed = urllib.parse.urlsplit("https:" + dest if dest.startswith("//") else dest)
    except ValueError as exc:
        return "malformed", dest, f"invalid URL: {exc}"
    scheme = parsed.scheme.lower()
    if scheme in ("http", "https"):
        host = (parsed.hostname or "").lower()
        if host in ARXIV_HOSTS:
            error, canonical_id = parse_arxiv_url(parsed)
            if error:
                return "malformed", dest, error
            return "arxiv", canonical_id, ""
        if host in DOI_HOSTS:
            error, doi = parse_doi_url(parsed)
            if error:
                return "malformed", dest, error
            return "doi", doi, ""
        return "external", dest, ""
    if scheme:
        return "other", dest, ""
    if dest.startswith("/"):
        return "relative", dest, ""
    return "relative", dest, ""


def _resolve_relative(root: Path, source: Path, dest: str) -> Path | None:
    parsed = urllib.parse.urlsplit(dest)
    raw_path = urllib.parse.unquote(parsed.path)
    if not raw_path:
        return None
    if raw_path.startswith("/"):
        return (root / raw_path.lstrip("/")).resolve()
    return (source.parent / raw_path).resolve()


def _is_inside(root: Path, target: Path) -> bool:
    try:
        target.relative_to(root)
        return True
    except ValueError:
        return False


def _is_allowlisted(kind: str, value: str, url: str) -> bool:
    candidates = {
        value.lower(),
        url.lower(),
        url.rstrip("/").lower(),
        f"{kind}:{value}".lower(),
    }
    return not KNOWN_UNRESOLVABLE.isdisjoint(candidates)


def _fetch_status(url: str, timeout: float = REQUEST_TIMEOUT, retries: int = REQUEST_RETRIES) -> tuple[int | None, str]:
    last_detail = "no attempt"
    for attempt in range(retries + 1):
        request = urllib.request.Request(
            url,
            headers={"User-Agent": USER_AGENT, "Accept": "*/*"},
        )
        try:
            with urllib.request.urlopen(request, timeout=timeout) as response:
                return response.status, f"HTTP {response.status}"
        except urllib.error.HTTPError as exc:
            last_detail = f"HTTP {exc.code}"
            if exc.code in RETRYABLE_STATUS and attempt < retries:
                time.sleep(min(0.5 * (2 ** attempt), 4.0))
                continue
            return exc.code, last_detail
        except (urllib.error.URLError, http.client.HTTPException, TimeoutError, OSError) as exc:
            reason = getattr(exc, "reason", exc)
            last_detail = f"network error: {reason}"
            if attempt < retries:
                time.sleep(min(0.5 * (2 ** attempt), 4.0))
                continue
            return None, last_detail
    return None, last_detail


def resolve_citation(
    kind: str,
    value: str,
    timeout: float = REQUEST_TIMEOUT,
    retries: int = REQUEST_RETRIES,
) -> tuple[bool, str]:
    if kind == "arxiv":
        url = "https://arxiv.org/abs/" + urllib.parse.quote(value, safe="/")
        status, detail = _fetch_status(url, timeout=timeout, retries=retries)
        if status is not None and 200 <= status < 300:
            return True, detail
        return False, detail

    encoded = urllib.parse.quote(value, safe="/():._;-")
    if value.lower().startswith("10.5281/zenodo."):
        record = value[len("10.5281/zenodo.") :].split("/", 1)[0]
        if record.isdigit():
            urls = [f"https://zenodo.org/api/records/{record}"]
        else:
            urls = [
                f"https://api.crossref.org/works/{encoded}",
                f"https://api.datacite.org/dois/{encoded}",
            ]
    else:
        urls = [
            f"https://api.crossref.org/works/{encoded}",
            f"https://api.datacite.org/dois/{encoded}",
        ]

    errors = []
    for url in urls:
        status, detail = _fetch_status(url, timeout=timeout, retries=retries)
        if status is not None and 200 <= status < 300:
            return True, detail
        host = urllib.parse.urlsplit(url).hostname
        errors.append(f"{host}: {detail}")
    return False, "; ".join(errors)


def _resolve_pending(
    targets: dict[tuple[str, str], tuple[str, str]],
    jobs: int,
) -> dict[tuple[str, str], tuple[bool, str]]:
    results: dict[tuple[str, str], tuple[bool, str]] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        future_to_key = {
            pool.submit(resolve_citation, kind, value): key
            for key, (kind, value) in targets.items()
        }
        for future in concurrent.futures.as_completed(future_to_key):
            key = future_to_key[future]
            try:
                results[key] = future.result()
            except Exception as exc:  # Keep one failed request from hiding the rest.
                results[key] = (False, f"check failed: {exc}")
    return results


def check_repository(root: Path, external: bool, jobs: int) -> int:
    root = root.resolve()
    root_readme = root / "README.md"
    if not root_readme.is_file():
        print(f"Root README.md not found: {root_readme}", file=sys.stderr)
        return 2

    files = [root_readme]
    problems = root / "problems"
    if problems.is_dir():
        files.extend(sorted(path for path in problems.glob("**/README.md") if path.is_file()))

    violations: list[str] = []
    relative_checked = 0
    broken_relative = 0
    malformed_count = 0
    links_found = 0
    external_skipped = 0
    citation_occurrences = 0
    allowed_occurrences = 0
    allowed_keys: set[tuple[str, str]] = set()
    citation_keys: set[tuple[str, str]] = set()
    citation_targets: dict[tuple[str, str], tuple[str, str]] = {}
    citation_sites: dict[tuple[str, str], list[tuple[str, int, str]]] = {}

    for path in files:
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding="utf-8")
        for line, dest in extract_links(text):
            links_found += 1
            kind, value, error = classify_destination(dest)
            if kind in ("anchor", "other"):
                continue
            if kind == "relative":
                relative_checked += 1
                target = _resolve_relative(root, path, dest)
                if target is None:
                    continue
                inside = _is_inside(root, target)
                if not inside or not target.exists():
                    broken_relative += 1
                    if inside:
                        target_desc = target.relative_to(root).as_posix()
                        violations.append(
                            f"{rel}:{line}: broken relative link {dest!r} (missing {target_desc})"
                        )
                    else:
                        violations.append(
                            f"{rel}:{line}: broken relative link {dest!r} (outside repository)"
                        )
                continue
            if kind == "malformed":
                malformed_count += 1
                violations.append(f"{rel}:{line}: malformed link {dest!r}: {error}")
                continue
            if kind == "external":
                external_skipped += 1
                continue

            citation_occurrences += 1
            key_value = value.lower() if kind == "doi" else value
            key = (kind, key_value)
            citation_keys.add(key)
            citation_targets.setdefault(key, (kind, value))
            if _is_allowlisted(kind, value, dest):
                allowed_occurrences += 1
                allowed_keys.add(key)
                continue
            citation_sites.setdefault(key, []).append((rel, line, dest))

    resolved_unique = 0
    failed_unique = 0
    if external and citation_sites:
        targets = {key: citation_targets[key] for key in citation_sites}
        results = _resolve_pending(targets, jobs)
        failed_sites = []
        for key, sites in citation_sites.items():
            ok, detail = results[key]
            if ok:
                resolved_unique += 1
            else:
                failed_unique += 1
                for rel, line, dest in sites:
                    failed_sites.append((rel, line, dest, detail))
        failed_sites.sort(key=lambda item: (item[0], item[1], item[2]))
        for rel, line, dest, detail in failed_sites:
            violations.append(f"{rel}:{line}: unresolved citation {dest!r}: {detail}")

    if external:
        resolution = (
            f"{resolved_unique} resolved, {failed_unique} failed, "
            f"{len(allowed_keys)} allowlisted ({allowed_occurrences} occurrence(s))"
        )
    else:
        resolution = (
            f"skipped (pass --external); {len(allowed_keys)} allowlisted "
            f"({allowed_occurrences} occurrence(s))"
        )

    print(f"Scanned {len(files)} README files and {links_found} Markdown links.")
    print(f"Relative local links: {relative_checked} checked, {broken_relative} broken.")
    print(
        f"Citations: {citation_occurrences} valid occurrence(s), "
        f"{len(citation_keys)} unique target(s), {malformed_count} malformed URL(s)."
    )
    print(
        f"External resolution: {resolution}; "
        f"{external_skipped} non-citation external link(s) skipped."
    )
    if violations:
        print(f"{len(violations)} violation(s):")
        for violation in violations:
            print(f"  {violation}")
        return 1
    print("All checked links passed.")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Check Markdown links and citation URLs in the catalogue."
    )
    parser.add_argument(
        "--external",
        action="store_true",
        help="resolve arXiv and DOI links through public endpoints",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="repository root (default: inferred from this script)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=DEFAULT_JOBS,
        help=f"maximum concurrent external requests (default: {DEFAULT_JOBS})",
    )
    args = parser.parse_args(argv)
    root = args.root if args.root is not None else Path(__file__).resolve().parents[2]
    return check_repository(root, external=args.external, jobs=args.jobs)


if __name__ == "__main__":
    sys.exit(main())
