# Contributing

This repository publishes new mathematical results and independent Lean proofs
of existing results. Each entry is a directory under `problems/` containing a
`README.md`, a `GUIDE.pdf`, a research note PDF and one or more Lean projects
under `lean/`. Corrections, proof improvements and documentation fixes are
welcome.

## Reuse

We publish our original work under the [Apache License 2.0](LICENSE).
Please submit only contributions you are entitled to license under these
terms. Identify the source and applicable licence of any third-party material.
See [Reuse](REUSE.md) for the scope of the licence and earlier contributions.

## Reporting errors

Choose a template for your report.

- [Correction or bug report](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/new?template=bug_report.md)
  for mathematical errors, mismatches between a claim and its Lean
  formalization, broken links or build problems.
- [Feature request](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/new?template=feature_request.md)
  for improvements to the repository or its presentation.

For a mathematical correction, identify the result directory and the exact file,
statement or Lean declaration, and describe the discrepancy. Include a
counterexample, derivation or source reference where possible, and keep each
issue focused on one claim or problem. Check the statement against the commit
you reviewed and state that commit in the report.

Do not include security vulnerability details in public issues. Report them
privately as described in [SECURITY.md](SECURITY.md).

## Contributing changes

Pull requests may correct statements, add details to guides or formalization
notes, repair links or improve Lean projects. Keep each pull request focused,
explain the reason for the change and cite supporting evidence where relevant.

The [Verify a result](README.md#verify-a-result) section of `README.md`
describes the pinned Lean 4.33.1 toolchain and build commands. Build the
affected Lean project locally before submitting a change that touches it. The
workflow in `.github/workflows/lean.yml` builds new and changed Lean projects on
pull requests and pushes to `main`. It reuses checks for matching verified projects.

If you change a heartbeat limit or disable a linter, explain the reason near the
command and update the [module index](LEAN_BUILD.md#module-index). Prefer an
exception scoped to one command with `in`.

## Review and verification

Read the proposed mathematical statement against the linked declaration.
Check each hypothesis, quantifier and reference, including any corresponding
summary on the website. Document corrections in [the log](CORRECTIONS.md).
Please keep personal information and private correspondence out of reports.

Before approving a fork run, a maintainer reviews the proposed revision,
including any changes to workflows, Lake files, native code and dependencies.
A build may execute code from the submission. GitHub requires approval
for external fork contributors. Check the revision again after each update.
Approval to run a check is separate from approval to merge.

The current [workflow](.github/workflows/lean.yml) runs on GitHub-hosted
runners. It requests read access to repository contents and Actions metadata.
Checkout does not persist credentials. It schedules at most five build
groups in parallel, with a 300-minute limit per group. Groups that include
ExactGapFamilyTwo or DepolarizingThreshold have a 355-minute limit. Manual full runs are reserved for
cases that require rebuilding all projects. The required check on `main` is
**Lean verification**. Review changes to the workflow itself before relying
on a result from that revision.

### Reading a build plan

Each reused project in the plan log names the original project, revision,
run, attempt and successful build job. The [historical index](LEAN_BUILD.md#build-history)
covers the original inputs at the transition. The [reader](scripts/lean_receipts.py)
compares their Git entries and restricts the index to the workflow and scripts
at the [recorded revision](.github/lean-baseline).

For later changes, the reader looks for matching jobs in the repository’s
Lean workflow runs, newest first. It checks the revision, checkout, workflow, scripts,
job result and ordered project list. A successful job can count even when
another group failed. A skipped build or a plan alone supplies no evidence.
Relative dependencies always keep their own build context.

Changes to the workflow, build scripts or index invalidate automatic reuse.
The original build index remains fixed. For a reviewed policy change that
preserves its scope, [record the exact policy digest](LEAN_BUILD.md#build-history).
A carried build only covers the checks performed by its original job.
An [axiom receipt](LEAN_BUILD.md#lean-source-and-axiom-checks) requires
a separate declaration check. Review the workflow diff, checker sources,
pinned inputs and test results before merging. A green status alone cannot
establish that a pull request preserved the meaning of that status.

A pull request that changes the workflow or scripts also runs a separate
job with small Lean fixtures and the pinned Mathlib archives. It uses the
token-sliding dependency lock without rebuilding its proofs. If no compatible
build records remain, recover the missing evidence before proceeding. Use
`scope=all` only for an intentional full build. Preserve reviewed commits
in the merge history when the plan depends on their build records.

### Checking references

Run `python3 -I -B .github/scripts/check_links.py` from the repository root to
check relative links, heading and line references, and arXiv and DOI syntax
in the README files and the corrections log. The [weekly check](.github/workflows/links.yml)
also looks up identifiers in DataCite and Crossref. For arXiv it checks the
registration of the paper and the syntax of any version suffix. Read the cited
version to check that it supports the mathematical claim.

## Publishing a revision

New commits on `main` must carry a signature verified by GitHub. Sign local
commits with a [registered signing key](https://docs.github.com/en/authentication/managing-commit-signature-verification/signing-commits).
Check the **Verified** status on GitHub for the exact revision before release.
Earlier commits retain their original signature status.

1. Submit changes through a pull request. Include the publication log entry
   for new records and a corrections entry for revised records. Keep the
   original publication date and distinguish later revisions. Never use a
   commit directive that skips verification.
2. Check the proposed tree and the required **Lean verification** result
   against the current base. Inspect the plan for changed and reused projects.
   If the tree changes during integration, check that revision on `main` before
   presenting it as verified.
3. When tagging a release, use the verified commit on `main`. Link the tag,
   the exact revision and its successful run from the release notes. Link
   the corresponding tag or successful run from the publication history
   when recording a subsequent update. Keep earlier cancellations and
   failed attempts in the history.
4. Publish the website from the same verified revision. Check that the
   catalogue, public archive, notes and downloadable projects agree.
