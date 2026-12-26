# Multipliers for data-driven stabilization under pointwise bounded noise: the scalar state

A system `x(t+1) = A x(t) + B u(t) + w(t)` with scalar state, `m` inputs and noise `w(t)² ≤ ε` has
produced `T` samples. The linear matrix inequality with one multiplier per sample implies that one
feedback gain stabilizes all compatible systems; the library decides when the converse holds.

## Build

```sh
lake exe cache get
lake build
```

## Formal scope

| Note | Lean declarations |
| --- | --- |
| `thm:exact` | `PointwiseNoise.Statement`, `PointwiseNoise.main`, `PointwiseNoise.hasMultipliers_of_informative`, `PointwiseNoise.informative_of_hasMultipliers` |
| `thm:gap` | `PointwiseNoise.GapStatement`, `PointwiseNoise.gap_main`, `PointwiseNoise.HasMultipliers.mono`, `PointwiseNoise.informative_two`, `PointwiseNoise.not_hasMultipliers_two`, `PointwiseNoise.compatible_two`, `PointwiseNoise.informative_full`, `PointwiseNoise.not_hasMultipliers_full`, `PointwiseNoise.compatible_full`, `PointwiseNoise.span_full` |
| `prop:rank` | `PointwiseNoise.card_le_of_independent`, `PointwiseNoise.full_rank` |
| `prop:sanity` | `PointwiseNoise.stable_iff`, `PointwiseNoise.informative_iff`, `PointwiseNoise.not_informative_zero`, `PointwiseNoise.dependent_two`, `PointwiseNoise.dependent_full` |
| `lem:form` | `PointwiseNoise.hasMultipliers_iff`, `PointwiseNoise.form_stab`, `PointwiseNoise.form_sample`, `PointwiseNoise.form_corner`, `PointwiseNoise.compatible_iff` |
| `lem:coefficients` | `PointwiseNoise.exists_coefficients`, `PointwiseNoise.exists_dotProduct_eq`, `PointwiseNoise.exists_orthogonal` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark on sources (Section 1): Proposition 1(ii) of Huang, Camlibel and van Waarde;
  the use of several multipliers in Section VII of van Waarde, Camlibel and Mesbahi, with their remark that the
  procedure is likely to be conservative, and the strict form of their inequality; the observation of Bisoffi,
  De Persis and Tesi that for `n = m = 1` the compatible systems form an intersection of ellipsoids.

### Reading of the source
* That for `T = 1` the equivalence of `thm:exact` is Proposition 1(ii) of Huang, Camlibel and van Waarde with
  `Ψ = diag(ε, -1)`, and that no source asking for which data the multipliers are necessary was found.

### Scope
* States of dimension at least two, also for independent columns; necessary and sufficient conditions, with few
  multipliers, for dependent columns; and the size of the gap are the next questions (Section 2, end).
