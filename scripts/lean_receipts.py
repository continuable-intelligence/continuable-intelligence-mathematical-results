"""Identify the successful build job behind each reused Lake project.

The caller still compares every Lake input. A plan, aggregate check, or skipped
job by itself never certifies any project. A successful plan alone cannot certify a project.
"""
import json
import os
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import csv
import hashlib
import re
import subprocess
import sys

WORKFLOW = ".github/workflows/lean.yml"
BUILD = "Build each project from its own sources and configuration"
PLAN = "Discover proof projects"


def git(*args):
    return subprocess.check_output(["git", *args], text=True, stderr=subprocess.PIPE).strip()


def api(path):
    cmd = ["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"]
    try:
        data = subprocess.check_output(cmd, text=True, stderr=subprocess.PIPE, timeout=30)
    except subprocess.CalledProcessError as exc:
        if not path.endswith("/logs") or "--allow-escape-sequences" not in exc.stderr:
            raise
        data = subprocess.check_output(cmd + ["--allow-escape-sequences"], text=True,
                                       stderr=subprocess.PIPE, timeout=30)
    return data if path.endswith("/logs") else json.loads(data)


def checkout(log):
    # actions/checkout records the actual synthetic merge independently of the PR head SHA.
    values = re.findall(r"^\S+Z \[command\]\S*/git log -1 --format=%H\r?\n\S+Z ([a-f0-9]{40})\r?$",
                        log, re.M)
    if len(values) != 1:
        raise ValueError("ambiguous checkout")
    return values[0]


def successful_groups(run, fetch=api):
    sha, run_id, attempt = run["head_sha"], run["id"], run["run_attempt"]
    jobs = fetch(f"actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100")
    if len(jobs["jobs"]) != jobs["total_count"]:
        return {}
    good = {}
    for job in jobs["jobs"]:
        if (job["run_id"], job["run_attempt"], job["head_sha"]) != (run_id, attempt, sha):
            return {}
        if job["conclusion"] != "success":
            continue
        name = job["name"]
        if name in good:
            return {}
        if name == PLAN or any(step["name"] == BUILD and step["conclusion"] == "success"
                               for step in job["steps"]):
            good[name] = job["id"]
    if PLAN not in good or len(good) < 2:
        return {}
    log = fetch(f"actions/jobs/{good[PLAN]}/logs")
    merge = checkout(log)
    if run["event"] == "pull_request":
        commit = fetch(f"git/commits/{merge}")
        parents = [p["sha"] for p in commit["parents"]]
        if (commit["sha"] != merge or len(parents) != 2 or parents[1] != sha
                or commit["tree"]["sha"] != git("rev-parse", f"{sha}^{{tree}}")):
            return {}
    elif merge != sha:
        return {}
    done = {}
    for group, targets in re.findall(r"^\S+Z group (\d+): (problems/[^\r\n]+)", log, re.M):
        job = good.get(f"Build proof projects (group {group})")
        if not job:
            continue
        # Require the same checkout and the same ordered projects in the build log.
        try:
            output = fetch(f"actions/jobs/{job}/logs")
            if checkout(output) != merge:
                continue
        except (subprocess.SubprocessError, KeyError, ValueError, TypeError):
            print(f"Incomplete log for job {job}", file=sys.stderr)
            continue
        actual = re.findall(r"^\S+Z ##\[group\](problems/[^\r\n]+)", output, re.M)
        if actual != targets.split(", "):
            continue
        for path in actual:
            if path in done:
                return {}
            done[path] = job
    return done


def inventory(ref):
    # Read file modes and blob IDs at each revision, independent of the checkout path.
    tree = subprocess.check_output(["git", "ls-tree", "-rz", ref, "--", "problems"])
    bundles = defaultdict(dict)
    for row in tree.split(b"\0"):
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        parts = Path(os.fsdecode(path)).parts
        if len(parts) < 3:
            continue
        bundle = Path(*parts[:2]) / "lean"
        files = bundles[bundle]
        if parts[2] == "lean":
            files[Path(*parts[3:])] = meta
    for bundle, files in sorted(bundles.items()):
        # One Lake root directly in lean/, or one root per child of lean/.
        roots = {p.parent for p in files if p.name in ("lakefile.lean", "lakefile.toml")}
        if not roots or any(len(p.parts) > 1 for p in roots) or (Path(".") in roots and len(roots) > 1):
            raise ValueError(f"Missing or ambiguous Lake layout in {bundle}")
        if Path(".") not in roots:
            for path in files:
                if path != Path("README.md") and Path(path.parts[0]) not in roots:
                    raise ValueError(f"Unassigned file in {bundle}: {path}")
        for root in sorted(roots):
            project = bundle / root
            inputs = {p.relative_to(root): meta for p, meta in files.items() if p.is_relative_to(root)}
            inputs.pop(Path("README.md"), None)
            if not {Path("lean-toolchain"), Path("lake-manifest.json")} <= inputs.keys():
                raise ValueError(f"Missing lock file or toolchain in {project}")
            yield project, tuple(sorted(inputs.items()))



# The historical index is a single reviewed migration, not a wildcard for
# projects sharing an old workflow. Both the release and the index are fixed.
RELEASE = "bcea06da6e70fce0b7b64dacc5a9d82edaa927d7"
TABLE = "scripts/lean-builds.tsv"
ANCHOR = ".github/lean-baseline"
POLICY = ".github/lean-policy"
REVIEWED_INDEX = "f0360f1fd94c5a7ab0d5706f5acbeb27df16228a"


def fingerprint(inputs):
    data = {str(path): meta.decode("ascii") for path, meta in inputs}
    packed = json.dumps(data, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


@lru_cache(None)
def protocol(ref):
    # Include executable modes, paths, additions and deletions. The table and
    # this reader are under scripts/. Treat a changed checker conservatively.
    return git("ls-tree", "-r", ref, "--", WORKFLOW, "scripts", ANCHOR)


def reviewed_policy(anchor):
    # Carry only the original index across an explicitly reviewed policy change.
    # Subsequent build jobs still require the exact workflow and scripts.
    if anchor != REVIEWED_INDEX:
        return False
    if git("rev-parse", f"{anchor}:{TABLE}") != git("rev-parse", f"HEAD:{TABLE}"):
        return False
    return hashlib.sha256(protocol("HEAD").encode()).hexdigest() == git("show", f"HEAD:{POLICY}")


def queue_key(project, inputs):
    parts = [str(project), fingerprint(inputs), protocol("HEAD")]
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()


def ancestor(ref):
    return subprocess.run(["git", "merge-base", "--is-ancestor", ref, "HEAD"],
                          stderr=subprocess.DEVNULL).returncode == 0


def history(current, anchor):
    if not re.fullmatch("[0-9a-f]{40}", anchor) or not ancestor(anchor):
        raise ValueError("Missing reviewed build index revision")
    if git("show", "-s", "--format=%P", anchor) != RELEASE:
        raise ValueError("Unexpected parent for the historical index")
    if protocol(anchor) != protocol("HEAD") and not reviewed_policy(anchor):
        return {}
    release = dict(inventory(RELEASE))
    sources, workflows = {}, {}
    verified, seen = {}, set()
    rows = csv.DictReader(git("show", f"{anchor}:{TABLE}").splitlines(), delimiter="\t")
    for row in rows:
        path, ref = Path(row["project"]), row["revision"]
        if path in seen or path not in release:
            raise ValueError("Unexpected historical project")
        seen.add(path)
        if ref not in sources:
            if not re.fullmatch("[0-9a-f]{40}", ref) or not ancestor(ref):
                raise ValueError("Unexpected historical revision")
            sources[ref] = dict(inventory(ref))
            workflows[ref] = git("rev-parse", f"{ref}:{WORKFLOW}")
        built = sources[ref][Path(row["built_project"])]
        if (built != release[path] or fingerprint(built) != row["inputs"]
                or workflows[ref] != row["workflow"]
                or any(int(row[k]) <= 0 for k in ("run", "attempt", "job"))):
            raise ValueError(f"Inconsistent historical receipt for {path}")
        verified[built] = (f"{row['built_project']} at {ref} in run {row['run']}, "
                           f"attempt {row['attempt']}, job {row['job']}")
    if seen != set(release):
        raise ValueError("Incomplete build index")
    return {k: verified[k] for k in set(current.values()) if k in verified}


def candidates(fetch, include_active=False):
    # Only local revisions in this repository can supply post-migration jobs.
    # A workflow_dispatch on the review branch can certify a new protocol.
    index = 1
    while True:
        page = fetch(f"actions/workflows/lean.yml/runs?per_page=100&page={index}")
        for run in page["workflow_runs"]:
            ref = run["head_sha"]
            completed = (run["status"] == "completed"
                         and run["conclusion"] in ("success", "failure", "cancelled"))
            active = (include_active and run["event"] == "push" and run.get("head_branch") == "main"
                      and run["status"] in ("queued", "in_progress"))
            if (not re.fullmatch("[0-9a-f]{40}", ref)
                    or run["path"] != WORKFLOW
                    or run["event"] not in ("push", "pull_request", "workflow_dispatch")
                    or not (completed or active)
                    or run["id"] == int(os.environ.get("GITHUB_RUN_ID", "0"))
                    or (run["event"] != "pull_request" and
                        (run.get("head_repository") or {}).get("full_name") != os.environ["GITHUB_REPOSITORY"])
                    or not ancestor(ref) or protocol(ref) != protocol("HEAD")):
                continue
            yield run
        if len(page["workflow_runs"]) < 100:
            break
        index += 1


def resolve(current, fetch=api, queues=None, waiting=None):
    if os.environ.get("SCOPE") == "all":
        return {}
    anchor = git("show", f"HEAD:{ANCHOR}")
    base = os.environ.get("BASE", "")
    if base and base != RELEASE:
        if not re.fullmatch("[0-9a-f]{40}", base) or not ancestor(base):
            raise ValueError("Unexpected comparison base")
        if git("show", f"{base}:{ANCHOR}") != anchor:
            raise ValueError("The reviewed historical index revision must stay fixed")
    verified = history(current, anchor)
    missing = set(current.values()) - verified.keys()
    if not missing:
        return verified

    # No entire ancestor tree is evidence. Even on a red or cancelled run we
    # admit only groups with positive evidence for every listed project.
    for run in candidates(fetch, include_active=bool(queues)):
        ref = run["head_sha"]
        sources = dict(inventory(ref))
        if missing.isdisjoint(sources.values()):
            continue
        if queues and run["status"] != "completed":
            # An active run only permits a later receipt check. It proves nothing.
            for name in queues:
                project = Path(name)
                if current[project] in missing and sources.get(project) == current[project]:
                    waiting.add(name)
        try:
            done = successful_groups(run, fetch)
        except (subprocess.SubprocessError, KeyError, ValueError, TypeError):
            print(f"Unavailable job evidence for run {run['id']}", file=sys.stderr)
            continue
        for project, job in done.items():
            key = sources.get(Path(project))
            if key in missing:
                verified[key] = (f"{project} at {ref} in run {run['id']}, "
                                 f"attempt {run['run_attempt']}, job {job}")
                missing.remove(key)
        if not missing:
            return verified
    # Avoid silently scheduling a full rebuild on a protocol change or when
    # historical logs expire. A maintainer can explicitly request scope=all.
    if not verified:
        raise ValueError("No compatible build receipts. Review the protocol and explicitly "
                         "run scope=all on the review branch before retrying this plan.")
    if base:
        older = set(dict(inventory(base)).values())
        # A two-parent merge on main also has a checked review tree. Missing
        # evidence there must not silently duplicate a just-completed build.
        if os.environ.get("PREVIOUS_PUSH") == base:
            parents = git("show", "-s", "--format=%P", "HEAD").split()
            if len(parents) == 2 and parents[0] == base:
                older.update(dict(inventory(parents[1])).values())
        uncovered = sorted(str(p) for p, key in current.items()
                           if key in missing and key in older and str(p) not in (waiting or set()))
        if uncovered:
            raise ValueError("Missing job evidence for unchanged projects: " + ", ".join(uncovered))
    return verified


def check_queue(env, fetch=api):
    project = Path(env["QUEUED_PROJECT"])
    inputs = dict(inventory("HEAD"))[project]
    if (env["GITHUB_EVENT_NAME"] != "push" or env["GITHUB_REF"] != "refs/heads/main"
            or env["GITHUB_SHA"] != git("rev-parse", "HEAD")
            or queue_key(project, inputs) != env["QUEUE_KEY"]):
        raise ValueError("Unexpected queued project or checkout")
    for run in candidates(fetch, include_active=True):
        sources = dict(inventory(run["head_sha"]))
        if inputs not in sources.values():
            continue
        for name, job in successful_groups(run, fetch).items():
            if sources.get(Path(name)) == inputs:
                print(f"Reuse {project} from run {run['id']}, attempt {run['run_attempt']}, job {job}")
                return True
    if env["WAITING"] != "false":
        raise ValueError("Still missing a build receipt. Check the earlier run and retry discovery.")
    print(f"No matching completed job for {project}. Build this revision.")
    return False


if __name__ == "__main__":
    if check_queue(os.environ):
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("reuse=true", file=output)
