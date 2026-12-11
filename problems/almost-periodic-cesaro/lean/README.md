# Cesàro means of periodic and almost periodic evolution families

This Lean project accompanies the note "Cesàro means of periodic and almost periodic evolution families" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `AlmostPeriodicCesaro.lean`. The main theorems are `AlmostPeriodicCesaro.main` and
`AlmostPeriodicCesaro.main_almost_periodic`; the definitions and the statements are in
`AlmostPeriodicCesaro/Statement.lean`.

## Formal scope

`IsEvolutionFamily`, `IsPeriodicFamily`, `IsBohrAlmostPeriodic` (relatively dense `ε`-periods),
`IsAlmostPeriodicFamily`, the forward mean `cesaro`, `IsReflexive` (the inclusion in the double dual is onto)
and `phaseFamily` are defined in `Statement.lean`.

| Note | Lean declarations |
| --- | --- |
| `thm:periodic` | `AlmostPeriodicCesaro.main`, `AlmostPeriodicCesaro.fixed_unique` |
| `thm:almost` | `AlmostPeriodicCesaro.main_almost_periodic` |
| `prop:limits` | `AlmostPeriodicCesaro.spiral`, `AlmostPeriodicCesaro.periodic_generator`, `AlmostPeriodicCesaro.phaseFamily_uniform`, `AlmostPeriodicCesaro.cesaro_zero`, `AlmostPeriodicCesaro.cesaro_const_one` |
| `lem:ergodic` | `AlmostPeriodicCesaro.exists_fixed`, `AlmostPeriodicCesaro.fixed_unique`, `AlmostPeriodicCesaro.tendsto_powerMean` |
| `lem:bump` | `AlmostPeriodicCesaro.exists_mean_bump` |
| `lem:average` | `AlmostPeriodicCesaro.norm_integral_periods_sub_le` |
| `lem:modulus` | `AlmostPeriodicCesaro.exists_modulus`, `AlmostPeriodicCesaro.exists_step` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, the orbit of a periodic family | `AlmostPeriodicCesaro.orbit_shift`, `AlmostPeriodicCesaro.integral_periods`, `AlmostPeriodicCesaro.exists_bound`, `AlmostPeriodicCesaro.tendsto_cesaro` |
| Section 1, `x' = i a(t) x`, joint continuity | `AlmostPeriodicCesaro.hasDerivAt_phaseFamily`, `AlmostPeriodicCesaro.continuous_phaseFamily` |
| Section 2, the function `a` | `AlmostPeriodicCesaro.genA`, `AlmostPeriodicCesaro.genA_uniform_limit`, `AlmostPeriodicCesaro.bigA`, `AlmostPeriodicCesaro.isBohrAlmostPeriodic_genA`, `AlmostPeriodicCesaro.tendsto_mean_genA`, `AlmostPeriodicCesaro.partA_periodic`, `AlmostPeriodicCesaro.abs_bigA_sub_le'` |
| Section 2, the means | `AlmostPeriodicCesaro.exists_mean`, `AlmostPeriodicCesaro.tendsto_phase`, `AlmostPeriodicCesaro.not_tendsto_mean`, `AlmostPeriodicCesaro.not_tendsto_cesaro` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: the examples of Furstenberg (cited, not read), the criterion of Schreiber (Theorem 2.8) and the
  examples he quotes, the theorem and the example of Chojnacki, the functions of Johnson, and the mean ergodic theorem for power
  bounded operators on reflexive spaces as given by Batty and Seifert.

### Reading of the source
* The comparisons in the remark of Section 1: the trajectory of Chojnacki's example has the form of `e^{iA}` of Section 2;
  Theorem 2 gives a definite function of this kind with mean value zero and forward means at every point, which the sources read
  (search of 24 November 2026) do not contain; Theorem 1 combines the mean ergodic theorem with the standard reduction to the
  monodromy operator.
* That no source known to us asks for Theorem 2 (first sentence of the remark of Section 1).

### Scope
* Criteria for almost periodic families on spaces of infinite dimension, in particular of contractions on reflexive spaces, are
  the next question, stated in "Scope and further questions".
