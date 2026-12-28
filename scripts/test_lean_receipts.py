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
                    candidates=lambda f, **kw: [dict(id=100, run_attempt=1, head_sha=SOURCE)],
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


class Queues(unittest.TestCase):
    def setUp(self):
        self.project = Path(PROJECT)
        self.inputs = [(Path("A.lean"), b"100644 blob 123")]
        self.run = dict(id=101, run_attempt=2, status="in_progress", head_sha=SOURCE,
                        event="push", path=api.WORKFLOW, head_branch="main",
                        head_repository=dict(full_name="example/repo"))
        self.env = dict(GITHUB_EVENT_NAME="push", GITHUB_REF="refs/heads/main",
                        GITHUB_SHA=CHECKOUT, QUEUED_PROJECT=PROJECT,
                        QUEUE_KEY="queue", WAITING="true")

    def test_protocol_migration(self):
        import hashlib
        digest = hashlib.sha256(b"reviewed").hexdigest()
        for policy, table, anchor, accepted in [
                ("reviewed", PIN, api.REVIEWED_INDEX, True),
                ("new", PIN, api.REVIEWED_INDEX, False),
                ("reviewed", SOURCE, api.REVIEWED_INDEX, False),
                ("reviewed", PIN, SOURCE, False)]:
            def git(*args):
                if args[0] == "show":
                    return digest
                return table if args[-1].startswith("HEAD:") else PIN
            with patch.dict(api.reviewed_policy.__globals__, git=git, protocol=lambda ref: policy):
                self.assertEqual(api.reviewed_policy(anchor), accepted)

    def test_queued_inputs(self):
        with patch.dict(api.queue_key.__globals__, protocol=lambda ref: "reviewed"):
            key = api.queue_key(self.project, self.inputs)
            self.assertNotEqual(key, api.queue_key(self.project / "other", self.inputs))
            self.assertNotEqual(key, api.queue_key(self.project, [(Path("A.lean"), b"100644 blob 456")]))
        with patch.dict(api.queue_key.__globals__, protocol=lambda ref: "changed"):
            self.assertNotEqual(key, api.queue_key(self.project, self.inputs))

    def test_active_push_is_not_a_receipt(self):
        def fetch(route):
            return dict(workflow_runs=[self.run])
        with patch.dict(os.environ, GITHUB_REPOSITORY="example/repo", GITHUB_RUN_ID="199"):
            with patch.dict(api.candidates.__globals__, ancestor=lambda _: True, protocol=lambda _: "same"):
                self.assertEqual(list(api.candidates(fetch)), [])
                self.assertEqual(list(api.candidates(fetch, include_active=True)), [self.run])
                self.run["event"] = "pull_request"
                self.assertEqual(list(api.candidates(fetch, include_active=True)), [])

    def test_overlap_defers_only_identical_queued_project(self):
        def run(current, earlier, queues):
            waiting = set()
            stub = dict(git=lambda *args: PIN, history=lambda *args: {1: "historical"},
                        candidates=lambda *a, **k: [self.run],
                        inventory=lambda ref: [(self.project, earlier if ref == SOURCE else current)],
                        successful_groups=lambda *a: {})
            with patch.dict(os.environ, SCOPE="changed", BASE=api.RELEASE, PREVIOUS_PUSH=api.RELEASE):
                with patch.dict(api.resolve.__globals__, **stub):
                    done = api.resolve({self.project: current, Path("other"): 1},
                                       queues=queues, waiting=waiting)
                    return done, waiting
        self.assertEqual(run(2, 2, {PROJECT: "queue"}), ({1: "historical"}, {PROJECT}))
        for earlier, queues in [(3, {PROJECT: "queue"}), (2, {})]:
            with self.assertRaisesRegex(ValueError, "unchanged"):
                run(2, earlier, queues)

    def test_recheck(self):
        def check(passed, same=True):
            def inventory(ref):
                return [(self.project, 1 if ref == "HEAD" or same else 2)]
            stub = dict(inventory=inventory, candidates=lambda *a, **k: [self.run],
                        queue_key=lambda *a: "queue", git=lambda *a: CHECKOUT,
                        successful_groups=lambda *a: {PROJECT: 42} if passed else {})
            with patch.dict(api.check_queue.__globals__, **stub):
                return api.check_queue(self.env)
        self.assertTrue(check(True))
        for passed, same in [(False, True), (True, False)]:
            with self.assertRaisesRegex(ValueError, "missing a build receipt"):
                check(passed, same)
        self.env["WAITING"] = "false"
        self.assertFalse(check(False))
        self.env["QUEUE_KEY"] = "wrong"
        with self.assertRaisesRegex(ValueError, "Unexpected queued"):
            check(True)



if __name__ == "__main__":
    unittest.main()
