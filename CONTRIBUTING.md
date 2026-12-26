# Contributing

This repository publishes new mathematical results and independent Lean proofs
of existing results. Each entry is a directory under `problems/` containing a
`README.md`, a `GUIDE.pdf`, a research note PDF and one or more Lean projects
under `lean/`. Corrections, proof improvements and documentation fixes are
welcome.

## Reporting errors

Open an issue using the appropriate template:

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
pushes and pull requests and reuses checks for matching verified projects.
