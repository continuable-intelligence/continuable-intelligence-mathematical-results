# Corrections and documentation updates

We record changes to published results and their documentation here. [Browse the catalogue](README.md#catalogue) · [Report an issue](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues)

## 27 December 2026

### 21 December release and 23 December composition

On 21 December 2026 we published 13 results, bringing the collection to 197. We withdrew that release the same day, returning the collection to 184. On 23 December 2026 the collection reached 202 with 18 entries: 9 new results and 9 restored or consolidated records covering the 13 withdrawn records. All 13 withdrawn records returned.

| Withdrawn 21 December record | Current record | Status |
| --- | --- | --- |
| `borcea-one-variance-degree-four` | [borcea-one-variance-degree-four](problems/borcea-one-variance-degree-four/) | Same-path restoration |
| `bordered-horn-copositive-six-parrilo` | [bordered-horn-copositive-six-parrilo](problems/bordered-horn-copositive-six-parrilo/) | Same-path restoration |
| `casas-alvero-support-f1` | [casas-alvero-support-f1](problems/casas-alvero-support-f1/) | Same-path restoration |
| `harmonic-interval-value-two-count` | [harmonic-interval-value-two-count](problems/harmonic-interval-value-two-count/) | Same-path restoration |
| `ppt-squared-four-cptp-bridge` | [ppt-squared-four-cptp-bridge](problems/ppt-squared-four-cptp-bridge/) | Same-path restoration |
| `g1-absolute-stability-exact` | [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/) | Consolidated |
| `g1-odd-zames-falb-threshold` | [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/) | Consolidated |
| `g1-window-hierarchy-reaches-margin` | [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/) | Consolidated |
| `column-two-pencil-separated-regime` | [harmonic-valence-quadratic-pencils](problems/harmonic-valence-quadratic-pencils/) | Consolidated |
| `lundberg-family-column-two-cap` | [harmonic-valence-quadratic-pencils](problems/harmonic-valence-quadratic-pencils/) | Consolidated |
| `pair-mortality-finitely-many-bases` | [pair-mortality-rational-parameters](problems/pair-mortality-rational-parameters/) | Consolidated |
| `pair-mortality-orbit-padic-trap` | [pair-mortality-rational-parameters](problems/pair-mortality-rational-parameters/) | Consolidated |
| `symmetrized-tridisc-parrott-four-by-four` | [tridisc-tetrablock-least-size-three](problems/tridisc-tetrablock-least-size-three/) | Restructured replacement |

### Verification and autonomous research

Thanks to [Daniel Ari Friedman (@docxology)](https://github.com/docxology) for raising [#1](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/1) and [#2](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/2).

All 202 guides now describe Lean verification and link to the accompanying Lean project. In the [previous revision](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/4ccbec3c3a2cd9d9ef536eb9841662b2ff3b2842), 195 guides used “independent audit” for checks conducted within the project. The other seven now include the same verification statement. The [README](README.md#autonomous-research) explains the work performed by Continuable Intelligence, the role of the team and the scope of internal checks.

The first 45 guides also described checks of the archived packages prepared for the [27 November release](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/dc2042a72892bfa7567084dca72cba2077774a04). At that time we rebuilt the extracted projects with pinned dependencies and checked their axiom dependencies. These records apply to the versions checked at the time. Readers can [rebuild the current projects](README.md#verify-a-result) and compare their formal statements with the papers.

This update changes the guides and documentation only. The research papers, Lean statements and proof sources are unchanged.

### Contributor updates

[Daniel Ari Friedman (@docxology)](https://github.com/docxology) contributed the following four changes. The [combined changes](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/compare/d4a06d49ec8641a3e308f8447216cdc5d2685bb2...4ccbec3c3a2cd9d9ef536eb9841662b2ff3b2842) affect eight README files across six records. These four changes left the theorem statements, proofs, papers and guides unchanged.

#### Conway’s thrackle conjecture

The two verification tables now distinguish the definition of Conway’s thrackle conjecture from the statements proved in Theorem 1. The conjecture remains open in this package.

[Issue #54](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/54) · [PR #85](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/85) · [c47655f](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/c47655f4a3a20a84c62339b45d2ba519f72cb959) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166551930)

#### Links to formal statements

Three records now link directly to five headline Lean declarations and include the Mathlib cache command in their build instructions. This update covers direct lifts of flow moves, exact mass closure and fixed signal realization.

[Issue #41](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/41) · [Issue #68](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/68) · [PR #103](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/103) · [0c444af](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/0c444af5e580929ba700117827f77d0a38aa30d6) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166618315)

#### G₁ stability and Zames–Falb multipliers

The G1Odd and G1Window projects now each have a README with the mathematical scope, build instructions and Lean entry point.

[Issue #67](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/67) · [PR #104](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/104) · [a74e1c6](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/a74e1c6dfa3dadd40ec59bb20ecda87ad50455b3) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166673788)

#### Hamiltonian Cayley graphs

The Hamiltonian Cayley graph record now links four arXiv identifiers to the cited papers. This change covers that record only.

[Issue #62](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/issues/62) · [PR #128](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/pull/128) · [4ccbec3](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/4ccbec3c3a2cd9d9ef536eb9841662b2ff3b2842) · [Verification](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/52166729509)

GitHub Actions reused the existing verification of all 210 Lean projects after each merge. No proof required rebuilding.
