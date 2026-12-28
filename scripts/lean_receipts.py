"""Identify completed builds on the same in-repository commit chain.

The caller still compares every Lake input. A plan, aggregate check, or skipped
job by itself never certifies any project. Missing evidence means build again.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

WORKFLOW = ".github/workflows/lean.yml"
HELPER = "scripts/lean_receipts.py"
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


def matching_policy(ref, base):
    workflow = git("show", f"{ref}:{WORKFLOW}")
    current = git("show", f"HEAD:{WORKFLOW}")
    if workflow == current:
        return git("rev-parse", f"{ref}:{HELPER}") == git("rev-parse", f"HEAD:{HELPER}")
    # A first installation can read builds made by the unchanged main
    # workflow only if the entire change is the new receipt lookup.
    before, start, tail = current.partition("              # Begin PR build lookup\n")
    _, end, after = tail.partition("              # End PR build lookup\n")
    return bool(start and end and workflow == before + after == git("show", f"{base}:{WORKFLOW}"))


def successful_groups(run, base, fetch=api):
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
    commit = fetch(f"git/commits/{merge}")
    if (commit["sha"] != merge or [p["sha"] for p in commit["parents"]] != [base, sha]
            or commit["tree"]["sha"] != git("rev-parse", f"{sha}^{{tree}}")):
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


def receipts(event, fetch=api):
    repository = os.environ["GITHUB_REPOSITORY"]
    name = os.environ["GITHUB_EVENT_NAME"]
    if name not in ("push", "pull_request") or os.environ.get("SCOPE") == "all":
        return []
    parents = git("show", "-s", "--format=%P", "HEAD").split()
    if len(parents) != 2:
        return []
    base, head = parents
    if name == "pull_request":
        pr = event["pull_request"]
        if (pr["head"]["repo"]["full_name"] != repository or pr["head"]["sha"] != head
                or pr["base"]["sha"] != base):
            return []
    elif os.environ.get("PREVIOUS_PUSH") != base:
        return []
    if git("rev-parse", "HEAD^{tree}") != git("rev-parse", f"{head}^{{tree}}"):
        return []
    chain = set(git("rev-list", "--first-parent", f"{base}..{head}").splitlines())
    runs = fetch("actions/workflows/lean.yml/runs?event=pull_request&per_page=100")
    found = []
    for run in runs["workflow_runs"]:
        sha = run["head_sha"]
        if (sha not in chain or run["event"] != "pull_request" or run["path"] != WORKFLOW
                or run["status"] != "completed" or run["conclusion"] not in ("success", "failure")
                or (run.get("head_repository") or {}).get("full_name") != repository):
            continue
        if name == "pull_request" and run["head_branch"] != pr["head"]["ref"]:
            continue
        try:
            if matching_policy(sha, base):
                projects = successful_groups(run, base, fetch)
                if projects:
                    found.append([sha, run["id"], run["run_attempt"], projects])
        except (subprocess.SubprocessError, KeyError, ValueError, TypeError):
            print(f"Unavailable build evidence for run {run['id']}", file=sys.stderr)
    return found


if __name__ == "__main__":
    print(json.dumps(receipts(json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes()))))
