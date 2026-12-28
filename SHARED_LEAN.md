# Shared Lean proofs

[Catalogue](README.md#catalogue) · [Exact file matches](#exact-file-matches) · [Proofs linked from two records](#selected-statements-linked-from-two-records)

The catalogue counts research records. A record can contain several theorems, and a theorem used in two records can have a single proof. We intentionally include local copies so each project can be built on its own. When citing a proof, use the record for the result you rely on and credit its companion when the argument comes from that work.

## How the results fit together

- **Quantum queries.** The [even-gap study](problems/exact-query-all-gaps/) includes all 25 files from the [gap-eight proof](problems/exact-query-unbalance-eight/). Its Theorem 3 uses `ExactUnbalanceEight.main`. The finite reductions for arbitrary even gaps of at least four are separate.
- **Harmonic intervals.** The [counting study](problems/harmonic-interval-value-two-count/) includes all nine files of the [bounded-gcd study](problems/harmonic-interval-value-two/). It also gives a bound on the count with an endpoint cutoff and no gcd restriction.
- **Incompatible measurements.** The [block construction](problems/qubit-mub-blocks/) uses 21 of the 25 files from the [dimension-three study](problems/qubit-mub-incompatibility/). The dimension-three theorem supplies one type of block. The construction combines blocks of sizes up to three.
- **Absolute stability.** The [exact-margin study](problems/g1-stability-and-zames-falb/) uses 18 files of the [earlier interval bound](problems/g1-absolute-stability-interval/) in `G1Window`. Eleven also occur in `G1Odd`. The family of certificates applies `G1AbsStability.robustlyStable_of_cert9` over the remaining interval from 107/50 up to, but excluding, 73/34.
- **Column selection.** [Two columns](problems/two-column-equality/) and [all but two columns](problems/seidel-volume-sampling/) share seven files, including the criterion for equality. They give different constructions at spectra with distinct eigenvalues.
- **Hamiltonian cycles.** The [p-group theorem](problems/witte-pgroup-hamiltonian/) and the [product-group study](problems/hamiltonian-cayley-p-times-two/) share four files byte for byte. Four more differ only in comments, including `Witte.lean`, which proves `CayleyPGroupTimesTwo.layer_hamiltonian`. Extending to a product with the group of order two requires further arguments.
- **Copositive matrices.** The [circulant](problems/circulant-copositive-six-parrilo/) and [bordered Horn](problems/bordered-horn-copositive-six-parrilo/) families share cone definitions and polynomial arguments with the [strict inclusion study](problems/copositive-hierarchy-strictness/). Their sufficient levels are two and one, respectively.

## Renamed and adapted modules

Identical-file counts miss a shared argument as soon as a comment, import or namespace changes. The following examples come from a separate reading of the public sources. Each link leads to the scope of a result and its Lean project.

### Harmonic intervals

- [harmonic-interval-comparable](problems/harmonic-interval-comparable/). The Lean proof copies [Theorem 1 on connected unions](problems/harmonic-interval-connected/) under a new namespace, including `StatementConnected`, `StatementTwo`, `connected_finite`, `two_finite` and the modules Bound, Valuation and Transfer. Part (a) at k = 2 covers intersecting and adjacent pairs. By localization and `finite_iff_exists_Q`, finiteness for the remaining pairs separated by a gap is equivalent to finiteness of $`\mathcal Q_K`$ for some fixed K, which would imply it for every K.
- [harmonic-interval-connected](problems/harmonic-interval-connected/). The [companion study](problems/harmonic-interval-comparable/) copies both parts of Theorem 1 under a new Lean namespace. Part (a) at k = 2 covers intersecting and adjacent pairs. For each fixed K, localization leaves only finitely many exceptions. By `finite_iff_exists_Q`, finiteness for pairs separated by a gap is equivalent to finiteness of $`\mathcal Q_K`$ for some fixed K, which would imply it for every K.

### Spectral sets and dilation

- [tridisc-tetrablock-least-size-three](problems/tridisc-tetrablock-least-size-three/). The Lean proof reuses YesNormal and YesBlock from the [four-by-four tetrablock study](problems/tetrablock-parrott-four-by-four/) and the YesCalculus and YesSpectrum modules that study adapted from the [pentablock project](problems/pentablock-rational-dilation/).

### Other adaptations

- [path-cover-route-search](problems/path-cover-route-search/). RouteSearch reuses Basic, Fill, Packed and related Lean modules from the [cubic-distance proof](problems/tree-slides-not-quadratic/). Its MainC carries over the Upper module.
- [tree-path-covers](problems/tree-path-covers/). The Lean proof shares Packed and the argument from Upper with the [cubic-distance study](problems/tree-slides-not-quadratic/). The counting lemmas in Line also appear in the Leg module of the [spider study](problems/spider-path-covers/).
- [quadratic-line-coprime-mappings](problems/quadratic-line-coprime-mappings/). QuadraticLine reuses the [Gaussian-line proof](problems/gaussian-line-coprime-mappings/) in the Lean modules Sieve, MulDense and Hall under a new namespace.
- [orthonormal-bases-dimensions](problems/orthonormal-bases-dimensions/). The Lean proof reuses Sums, Necessity, Rotate, Field and Bound from the [sharpness study](problems/orthonormal-bases-sharpness/) and extends coefficient lemmas in Blocks and Simplex to include the case L = 2.
- [orthonormal-bases-spark](problems/orthonormal-bases-spark/). The Lean modules Sums and Rotate reproduce their [spark sharpness counterparts](problems/orthonormal-bases-sharpness/) under a new namespace.
- [harmonic-interval-region](problems/harmonic-interval-region/). The Lean proof shares Coth, Quality and Integrals with the [continued-fraction study](problems/harmonic-interval-second-floor/) and adapts the error estimate in Sharp.
- [isoholonomic-mixed-tightness](problems/isoholonomic-mixed-tightness/). The Lean module Spectrum adapts the spectral logarithm argument in IsoholonomicSpectrum from the [minimum-length study](problems/isoholonomic-exact-minimum/).
- [zaremba-bound-five-powers-of-seven](problems/zaremba-bound-five-powers-of-seven/). The Lean module Words differs from its [powers of ten](problems/zaremba-powers-of-ten/) and [two-seven family](problems/zaremba-two-seven-family/) counterparts only in the import and namespace.

### Companion proofs

- [evolution-dilations](problems/evolution-dilations/). The Lean code shares FiniteKernel, ChronologicalGram, KernelFeatures and four Counterexample modules with the [unitary dilation criterion](problems/unitary-evolution-dilations/). The unitary version extends four of these seven modules.
- [gaussian-ridge-approximation](problems/gaussian-ridge-approximation/). The Lean modules Oscillation and Profile share proof blocks with Energy and Density, respectively, in the [depth-separation study](problems/ridge-depth-separation/).

### Support libraries

- [binary-tree-minors-in-bipartite-doubles](problems/binary-tree-minors-in-bipartite-doubles/). The Lean library shares eight ResidualFlow files with the [vertex-cover kernel project](problems/vertex-cover-reconfiguration-kernel/), flow and search proofs with the [arborescence project](problems/arborescence-exchange-distances/) and WalkModel definitions with the [token-sliding study](problems/token-sliding-distances/).
- [arborescence-exchange-distances](problems/arborescence-exchange-distances/). The Lean proof shares AugmentFlow and BreadthTrace with the [vertex-cover kernel](problems/vertex-cover-reconfiguration-kernel/) and [binary-tree minor](problems/binary-tree-minors-in-bipartite-doubles/) projects, cost estimates with the former and the WalkModel definitions with the [token-sliding study](problems/token-sliding-distances/).
- [low-rank-kalman-bucy](problems/low-rank-kalman-bucy/). The Lean modules FundamentalSolution and FundSol share proof code under renamed namespaces across this study and the studies of [quantum control](problems/cell-gramian-output-control/) and [Oja flow](problems/oja-subspace-tracking/).
- [isoholonomic-exact-minimum](problems/isoholonomic-exact-minimum/). The Lean proof shares CircleParseval and other frame modules with the [Gaussian matrix dilation study](problems/wigner-dilation-bounds/), and SpectralApproximation and two further linear algebra modules with the [competitive spectral radius study](problems/dominated-competitive-spectral-radius/).

## Reproducing the comparison

Run the following commands from the repository root in a clean checkout with Python 3 and Git. The first prints the exact matches. The second checks the report below, including the locations and README links for the three selected declarations.

```sh
python3 scripts/shared_lean.py
python3 scripts/shared_lean.py --check
```

The script hashes the bytes of every tracked Lean source under `problems/` in the working tree. It counts a hash once per pair even if it occurs in multiple subprojects of one record. A complete inclusion requires all files, with multiplicities. Identical bytes establish a match, without establishing who wrote the proof first. The script does not infer matches across renamings or certify mathematical equivalence.

## Exact file matches

Across 202 records, 43 share at least one source file. There are 177 distinct shared contents at 428 paths and 88 pairs of records with a match.

### Complete inclusions

- All 25 Lean files of [exact-query-unbalance-eight](problems/exact-query-unbalance-eight/) occur in [exact-query-all-gaps](problems/exact-query-all-gaps/).
- All 9 Lean files of [harmonic-interval-value-two](problems/harmonic-interval-value-two/) occur in [harmonic-interval-value-two-count](problems/harmonic-interval-value-two-count/).

### Selected statements linked from two records

- `G1AbsStability.robustlyStable_of_cert9` appears in [g1-absolute-stability-interval](problems/g1-absolute-stability-interval/lean/G1AbsStability/StrictLMI.lean#L207) and [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsStability/StrictLMI.lean#L207).
- `CayleyPGroupTimesTwo.layer_hamiltonian` appears in [hamiltonian-cayley-p-times-two](problems/hamiltonian-cayley-p-times-two/lean/CayleyPGroupTimesTwo/Witte.lean#L465) and [witte-pgroup-hamiltonian](problems/witte-pgroup-hamiltonian/lean/CayleyPGroupTimesTwo/Witte.lean#L466).
- `ExactUnbalanceEight.main` appears in [exact-query-all-gaps](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Main.lean#L79) and [exact-query-unbalance-eight](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Main.lean#L79).

### Pairs of records

Each count is the number of distinct file contents found in both records. The same content can contribute to several pairs.

<details>
<summary>Show all matching pairs</summary>

- [atomic-dual-ternary-sextics](problems/atomic-dual-ternary-sextics/) and [order-convexity-of-exact-masses](problems/order-convexity-of-exact-masses/) · 53
- [order-convexity-of-exact-masses](problems/order-convexity-of-exact-masses/) and [positive-polynomial-adiabatic-reductions](problems/positive-polynomial-adiabatic-reductions/) · 52
- [atomic-dual-ternary-sextics](problems/atomic-dual-ternary-sextics/) and [positive-polynomial-adiabatic-reductions](problems/positive-polynomial-adiabatic-reductions/) · 50
- [exact-query-all-gaps](problems/exact-query-all-gaps/) and [exact-query-unbalance-eight](problems/exact-query-unbalance-eight/) · 25
- [qubit-mub-blocks](problems/qubit-mub-blocks/) and [qubit-mub-incompatibility](problems/qubit-mub-incompatibility/) · 21
- [g1-absolute-stability-interval](problems/g1-absolute-stability-interval/) and [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/) · 18
- [exact-mass-closure](problems/exact-mass-closure/) and [order-convexity-of-exact-masses](problems/order-convexity-of-exact-masses/) · 13
- [harmonic-interval-value-two](problems/harmonic-interval-value-two/) and [harmonic-interval-value-two-count](problems/harmonic-interval-value-two-count/) · 9
- [binary-tree-minors-in-bipartite-doubles](problems/binary-tree-minors-in-bipartite-doubles/) and [vertex-cover-reconfiguration-kernel](problems/vertex-cover-reconfiguration-kernel/) · 8
- [seidel-volume-sampling](problems/seidel-volume-sampling/) and [two-column-equality](problems/two-column-equality/) · 7
- [bipyramid-fuglede](problems/bipyramid-fuglede/) and [five-point-fuglede](problems/five-point-fuglede/) · 4
- [hamiltonian-cayley-p-times-two](problems/hamiltonian-cayley-p-times-two/) and [witte-pgroup-hamiltonian](problems/witte-pgroup-hamiltonian/) · 4
- [atomic-dual-ternary-sextics](problems/atomic-dual-ternary-sextics/) and [sparse-moment-extensions](problems/sparse-moment-extensions/) · 3
- [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/) and [zames-falb-discrete-no-multiplier](problems/zames-falb-discrete-no-multiplier/) · 2
- [graph-complement-nu](problems/graph-complement-nu/) and [tree-cover-degeneracy](problems/tree-cover-degeneracy/) · 2
- [harmonic-valence-quadratic-pencils](problems/harmonic-valence-quadratic-pencils/) and [wilmshurst-column-two-excess](problems/wilmshurst-column-two-excess/) · 2
- [partition-polytope-diameter](problems/partition-polytope-diameter/) and [partition-polytope-distances](problems/partition-polytope-distances/) · 2
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k1-h1](problems/bcmp-k1-h1/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k10-reset-uniformisation](problems/bcmp-k10-reset-uniformisation/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k11-landing-ambiguity](problems/bcmp-k11-landing-ambiguity/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k12-segment-coherence](problems/bcmp-k12-segment-coherence/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) and [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) · 1
- [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) and [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) · 1
- [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) and [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) · 1
- [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k14-public-bound](problems/bcmp-k14-public-bound/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) and [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) · 1
- [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) and [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) · 1
- [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k2-gs-memory](problems/bcmp-k2-gs-memory/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) and [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) · 1
- [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k3-theorem-r](problems/bcmp-k3-theorem-r/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) and [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) · 1
- [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k4-compressed-gs](problems/bcmp-k4-compressed-gs/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) and [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) · 1
- [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k5-binary-simulation](problems/bcmp-k5-binary-simulation/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) and [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) · 1
- [bcmp-k6-profile-tower](problems/bcmp-k6-profile-tower/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [bcmp-k7-hs-memory](problems/bcmp-k7-hs-memory/) and [bcmp-k8-residual-index](problems/bcmp-k8-residual-index/) · 1
- [g1-absolute-stability-interval](problems/g1-absolute-stability-interval/) and [kalman-discrete-period-three](problems/kalman-discrete-period-three/) · 1
- [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/) and [kalman-discrete-period-three](problems/kalman-discrete-period-three/) · 1
- [g1-stability-and-zames-falb](problems/g1-stability-and-zames-falb/) and [zames-falb-two-frequencies](problems/zames-falb-two-frequencies/) · 1
- [harmonic-valence-column-two](problems/harmonic-valence-column-two/) and [harmonic-valence-quadratic-pencils](problems/harmonic-valence-quadratic-pencils/) · 1
- [zames-falb-discrete-no-multiplier](problems/zames-falb-discrete-no-multiplier/) and [zames-falb-two-frequencies](problems/zames-falb-two-frequencies/) · 1

</details>
