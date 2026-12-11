# The Polyak subgradient step with an underestimated optimal value

This Lean project accompanies the note "The Polyak subgradient step with an underestimated optimal
value: the exact radius on sharp convex functions" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `PolyakMisspecified.lean`. The main theorem is `PolyakMisspecified.main`, of type
`PolyakMisspecified.Statement`; the definitions and the statement are in
`PolyakMisspecified/Statement.lean`.

## Formal scope

In a real inner product space, let `f` be convex and `G`-Lipschitz with a nonempty set of minimizers
`X⋆` and `f x - f⋆ ≥ s * dist(x, X⋆)`, `0 < s ≤ G`. The Polyak subgradient step with the target
`f⋆ - δ` is `x' = x - ((f x - f⋆ + δ) / ‖g‖ ^ 2) • g`, `g ∈ ∂f(x)`, at points that are not
minimizers; the method stops at a minimizer. Any subgradient may be used at each step. `Statement`
is the conjunction of `Upper`, `Attained` and `FactorAttained`, parts (a), (b) and (c) of the theorem
in the note.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `PolyakMisspecified.main`, `PolyakMisspecified.upper`, `PolyakMisspecified.attained`, `PolyakMisspecified.factorAttained` |
| `lem:step` | `PolyakMisspecified.norm_step_sq_le` |
| `lem:contract` | `PolyakMisspecified.step_contracts` |
| `thm:main`, the sentences after it: the largest radius, the limit and the lower limit in (b) | `PolyakMisspecified.radius_isGreatest`, `PolyakMisspecified.attained_tendsto` |
| `prop:land` | `PolyakMisspecified.exists_orbit_landing` |
| `prop:one` | `PolyakMisspecified.factor_strict_of_finrank_one` |
| `prop:stop` | `PolyakMisspecified.no_radius_without_stopping` |
| `prop:value` | `PolyakMisspecified.value_upper`, `PolyakMisspecified.value_attained` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, zero is a subgradient exactly at the minimizers | `PolyakMisspecified.isSubgradientAt_zero_iff`, `PolyakMisspecified.IsSubgradientAt.ne_zero` |
| Section 4, the two-cycle of `s * ‖x‖` | `PolyakMisspecified.norm_two_cycle` |
| Section 4, the class and exact constants of the radial function | `PolyakMisspecified.sharpLipschitz_radialModel`, `PolyakMisspecified.le_of_lipschitzWith`, `PolyakMisspecified.le_of_isSharp` |
| Section 4, the steps of the radial function | `PolyakMisspecified.step_radial`, `PolyakMisspecified.norm_of_polyakStep`, `PolyakMisspecified.exists_polyakStep` |
| Section 5, the class of the function in the proof of (c) | `PolyakMisspecified.sharpLipschitz_coneModel` |
| Section 8, the radius of the best iterate from the values | `PolyakMisspecified.best_iterate` |

Neither completeness of the space nor attainment of the distance is assumed. `distMin f x` is
`Metric.infDist x (minimizers f)`; the set of minimizers is nonempty in the class.

## Outside the Lean project

Of the remarks of Section 8, the implication from the best iterate to the radius is in Lean
(`best_iterate`); the rest is listed here.

### Cited from the literature
* The results quoted in the remarks of Section 8: Theorems 3 and 4 of Polyak; Proposition 6 of Orabona and
  D'Orazio; the relaxed sharp minimum of Ablaev et al.; Propositions 3.3 and 3.4 of Nedić and Bertsekas; the
  extension of Polyak's result by Allen et al. (cited, not read; abstract only).

### Reading of the source
* The readings in the remarks of Section 8: that the proof of Theorem 4 of Polyak rests on the inequality of
  `lem:step`; that for `δ = 0` the contraction by `1 - s²/G²` is in the proof of his Theorem 3; what is added
  here to his results; the translation `h⋆ = δ`, `L = G`, `μ = s` of the notation of Orabona and D'Orazio and
  the question their Section 7 leaves open.
* The question of the exact radius was not found in the sources cited in the note; the formulation is ours.

### Scope
* Attainment of the radius in function values by a function with a single minimizer in dimension at least two
  is the next question: the function of `value_attained` has a hyperplane of minimizers.
* Whether the restriction to orbits outside the minimizer is needed for every function is a further question:
  `exists_orbit_landing` concerns the function of `attained`.
* Whether the factor `q ^ k` is attained along a whole orbit is the next question.
* Targets above `f⋆`, errors in the subgradient, and relaxed or projected steps are further questions.
