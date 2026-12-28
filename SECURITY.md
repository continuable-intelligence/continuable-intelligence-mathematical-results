# Security policy

## Scope

This repository publishes mathematical results as guides, research notes, README
entries and Lean projects, together with the GitHub Actions workflow that builds
the Lean projects.

Security reports are appropriate for problems in repository content or tooling
that could harm a reader, contributor or automated run, such as malicious code
in a Lean project or build configuration, or a flaw in the workflow that exposes
credentials or enables unintended execution.

For mathematical errors, incorrect citations, broken links and Lean build
failures, use the [correction template](.github/ISSUE_TEMPLATE/bug_report.md).

Vulnerabilities in Lean, Mathlib or other pinned external dependencies should be
reported to the corresponding upstream project.

## Reporting a vulnerability

Use the [private vulnerability report form](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/security/advisories/new) on GitHub.

Please include the affected path, commit and a description of the issue, with
steps to reproduce where possible. Do not open a public issue containing
vulnerability details. If you cannot use the private advisory form, open a public
issue asking for a private channel and leave out the sensitive details.
