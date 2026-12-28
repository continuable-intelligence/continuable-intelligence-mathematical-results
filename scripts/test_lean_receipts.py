"""Offline examples for the Lean plan. No project builds or API calls."""
import os
from pathlib import Path
import runpy
from types import SimpleNamespace
import unittest
from unittest.mock import patch

module = runpy.run_path(str(Path(__file__).with_name("lean_receipts.py")))
api = SimpleNamespace(**module)
SOURCE = "a" * 40
CHECKOUT = "b" * 40
TREE = "c" * 40
PROJECT = "problems/example/lean"
BASE = Path(PROJECT)
PIN = "f" * 40


class Groups(unittest.TestCase):
    def setUp(self):
        self.run = dict(id=100, head_sha=SOURCE, run_attempt=2, event="push")
        self.plan = dict(id=1, name=api.PLAN, conclusion="success", steps=[],
                         head_sha=SOURCE, run_id=100, run_attempt=2)
        self.job = dict(self.plan, id=2, name="Build proof projects (group 1)",
                        steps=[dict(name=api.BUILD, conclusion="success")])
        self.jobs = [self.plan, self.job]
        self.logs = [f"1Z group 1: {PROJECT}", f"1Z ##[group]{PROJECT}"]
        self.shas = [SOURCE, SOURCE]

    def fetch(self, route):
        if route == "actions/runs/100/attempts/2/jobs?per_page=100":
            return dict(total_count=len(self.jobs), jobs=self.jobs)
        if route == f"git/commits/{CHECKOUT}":
            return dict(sha=CHECKOUT, parents=[dict(sha=PIN), dict(sha=SOURCE)],
                        tree=dict(sha=TREE))
        idx = ["actions/jobs/1/logs", "actions/jobs/2/logs"].index(route)
        return "0Z [command]/usr/bin/git log -1 --format=%H\n0Z " + self.shas[idx] + "\n" + self.logs[idx]

    def check(self, ok):
        result = api.successful_groups(self.run, self.fetch)
        self.assertEqual(result, {PROJECT: 2} if ok else {})

    def test_push_or_dispatch(self):
        self.check(True)
        self.run["event"] = "workflow_dispatch"
        self.check(True)

    def test_pr_checkout_tree(self):
        self.run["event"] = "pull_request"
        self.shas = [CHECKOUT, CHECKOUT]
        for tree in (TREE, SOURCE):
            with patch.dict(api.successful_groups.__globals__, git=lambda *args: tree):
                self.check(tree == TREE)

    def test_zero_build(self):
        self.jobs.pop()
        self.check(False)

    def test_failed_step(self):
        self.job["steps"][0]["conclusion"] = "skipped"
        self.check(False)

    def test_failed_group(self):
        self.job["conclusion"] = "cancelled"
        self.check(False)

    def test_changed_attempt(self):
        self.job["run_attempt"] = 1
        self.check(False)

    def test_wrong_checkout(self):
        self.shas[1] = CHECKOUT
        self.check(False)

    def test_wrong_project(self):
        self.logs[1] += "-other"
        self.check(False)


class Selection(unittest.TestCase):
    def test_manual_all(self):
        with patch.dict(os.environ, SCOPE="all"):
            self.assertEqual(api.resolve({BASE: 1}), {})

    def test_history_needs_current_policy(self):
        def git(*args):
            if args[0] == "ls-tree":
                return args[2]
            return api.RELEASE
        with patch.dict(api.history.__globals__, git=git, ancestor=lambda x: True):
            api.protocol.cache_clear()
            self.assertEqual(api.history({BASE: 1}, PIN), {})
            api.protocol.cache_clear()

    def test_mode_path_content(self):
        kv = [(Path("A.lean"), b"100644 blob 123")]
        fp = api.fingerprint(kv)
        for k, v in (("A.lean", b"100755 blob 123"), ("B.lean", kv[0][1]),
                     ("A.lean", b"100644 blob 456")):
            self.assertNotEqual(fp, api.fingerprint([(Path(k), v)]))

    def plan(self, known, old, new, jobs):
        stub = dict(git=lambda *args: PIN, history=lambda current, anchor: known,
                    candidates=lambda f: [dict(id=100, run_attempt=1, head_sha=SOURCE)],
                    inventory=lambda ref: [(BASE, old if ref == api.RELEASE else new)],
                    successful_groups=lambda run, fetch: jobs)
        with patch.dict(os.environ, SCOPE="changed", BASE=api.RELEASE, PREVIOUS_PUSH=""):
            with patch.dict(api.resolve.__globals__, **stub):
                return api.resolve({BASE: new, Path("stable"): 1})

    def test_no_implicit_full_build(self):
        with self.assertRaisesRegex(ValueError, "scope=all"):
            self.plan({}, 2, 2, {})

    def test_no_evidence_for_unchanged(self):
        with self.assertRaisesRegex(ValueError, "unchanged"):
            self.plan({1: "job 9"}, 2, 2, {})

    def test_changed_project_without_receipt(self):
        self.assertEqual(self.plan({1: "job 9"}, 2, 3, {}), {1: "job 9"})

    def test_second_page_and_changed_protocol(self):
        run = dict(id=13, head_sha=SOURCE, path=api.WORKFLOW, event="pull_request",
                   conclusion="success", status="completed")
        def fetch(route):
            return dict(workflow_runs=[dict(run, status="queued")] * 100
                        if route.endswith("page=1") else [run])
        for same in (False, True):
            with patch.dict(api.candidates.__globals__, ancestor=lambda ref: True,
                            protocol=lambda ref: 1 if same else ref):
                self.assertEqual(list(api.candidates(fetch)), [run] if same else [])

    def test_matching_job(self):
        self.assertIn("job 2", self.plan({1: "job 9"}, 2, 3, {PROJECT: 2})[3])


if __name__ == "__main__":
    unittest.main()
