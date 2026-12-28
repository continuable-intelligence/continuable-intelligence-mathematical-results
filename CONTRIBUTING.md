# Contributing

This repository publishes new mathematical results and independent Lean proofs
of existing results. Each entry is a directory under `problems/` containing a
`README.md`, a `GUIDE.pdf`, a research note PDF and one or more Lean projects
under `lean/`. Corrections, proof improvements and documentation fixes are
welcome.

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
groups in parallel, with a 300-minute limit per group or 355 minutes for
the group containing ExactGapFamilyTwo. Manual full runs are reserved for
cases that require rebuilding all projects. The required check on `main` is
**Lean verification**. Review changes to the workflow itself before relying
on a result from that revision.
