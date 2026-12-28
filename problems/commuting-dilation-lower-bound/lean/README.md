# Lower bounds for commuting dilation constants

This Lean project accompanies the note "Lower bounds for commuting dilation constants" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CommutingDilation.lean`. The main theorems are `CommutingDilation.main`, of type
`CommutingDilation.Statement`, and `CommutingDilation.main437`, of type
`CommutingDilation.Statement437`; the definitions and both statements are in
`CommutingDilation/Statement.lean`.

## Formal scope

`CommutingDilation.IsDilationBound T c` says that the operators of the tuple `T` are a simultaneous
compression of commuting normal operators of norm at most `c` on some Hilbert space;
`CommutingDilation.dilationConstant T` is the infimum of these `c`, and
`CommutingDilation.universalConstant d` the infimum of the `c` that serve all `d`-tuples of
contractions ([arXiv:2510.12540v2](https://arxiv.org/abs/2510.12540v2), abstract and Section 1; [arXiv:2006.01869v3](https://arxiv.org/abs/2006.01869v3), Problem 1.2). Both
are infima of nonempty sets (`CommutingDilation.dilationSet_nonempty`,
`CommutingDilation.isUniversalBound_two_mul`).

`CommutingDilation.Statement` says:

1. For all tuples `U`, `A` of `n × n` matrices with `symbolMax A > 0`, where `symbolMax A` is the
   supremum over the torus of the largest eigenvalue of `Re (∑ z i A i)`, the dilation constant of
   `U` is at least `Re (∑ tr (A i U i)) / (n symbolMax A)`.
2. If the zero-phase Harper matrix at the angle `p / r` has a positive supersolution with bound `t`,
   then `C_{2k} ≥ √k (4 / t)` and `C_{2k+1} ≥ √(k (4 / t)² + 1)` for all `k ≥ 0`.
3. `C_2 ≥ 4 / 2.59462 > 1.5416`, the bounds of item 2 for this `t`, and `C_d > 1.09 √d` for even
   `d > 0` (the pair of `12 × 12` matrices at the angle `5 / 12`).

`CommutingDilation.Statement437` is the same with `t = 2.591046794` (angle `181 / 437`):
`C_2 ≥ 4 / 2.591046794 > 1.5437775995`, and `C_d > 1.0916156 √d` for even `d > 0`. The angle and the
bound `2.591046794` are from Shchukin and van Loock, [arXiv:2611.23265v1](https://arxiv.org/abs/2611.23265v1); the integer certificate is
ours. The constant `4 / ‖h_θ‖` of q-commuting pairs is from [arXiv:1902.10362](https://arxiv.org/abs/1902.10362) and the bound for
anticommuting blocks from [arXiv:2606.12506](https://arxiv.org/abs/2606.12506). Lean proves `C_2 ≥ 4 / 2.591046794 > 1.5437775995`,
`C_{2k} ≥ √k (4 / 2.591046794)`, `C_{2k+1} ≥ √(k (4 / 2.591046794)² + 1)` for all `k ≥ 0`, and
`C_d > 1.0916156 √d` for even `d > 0`, from the integer certificate; the bounds for `C_2` and even `d`
are derived from these three results of the literature in the note (see "Argued in the note").

| Note | Lean declarations |
| --- | --- |
| `thm:witness` | `CommutingDilation.Statement`, `CommutingDilation.main`, `CommutingDilation.witness_le`, `CommutingDilation.witness_le_unitary`, `CommutingDilation.posSemidef_polydisc`, `CommutingDilation.posSemidef_symbolMax`, `CommutingDilation.witness_le_dilationConstant` |
| `thm:harper` | `CommutingDilation.HarperSupersolution.hasWitness`, `CommutingDilation.HasWitness.le_universalConstant`, `CommutingDilation.HasWitness.even_le`, `CommutingDilation.HasWitness.odd_le` |
| `thm:numbers` | `CommutingDilation.Statement437`, `CommutingDilation.main437`, `CommutingDilation.harper_twelve_witness`, `CommutingDilation.harper_437_witness` |
| `lem:square` | `CommutingDilation.exists_eq_star_mul_self`, `CommutingDilation.quad_nonneg`, `CommutingDilation.form_le` |
| `lem:blocks` | `CommutingDilation.HasWitness`, `CommutingDilation.HasWitness.add` |
| `lem:harper` | `CommutingDilation.shift_form_le`, `CommutingDilation.fourier_form`, `CommutingDilation.harper_form_le` |
| `prop:certificates` | `CommutingDilation.harper_twelve`, `CommutingDilation.harperSupersolution_of_half`, `CommutingDilation.cos_angle`, `CommutingDilation.sin_angle`, `CommutingDilation.certList_test`, `CommutingDilation.harper_437` |
| remark "sources" (not numbered): Thompson's odd bound is larger than ours for odd `d ≤ 2797` | `CommutingDilation.thompson_odd_gt`, `CommutingDilation.thompson_odd_gt_witness` |

## Outside the Lean project

### Cited from the literature
* The remark on the sources: the lower bound `4 / ‖h_θ‖` for `C_2` and the reduction to one phase of
  [arXiv:1902.10362](https://arxiv.org/abs/1902.10362), with the value `4 / φ² = 1.527...` at `θ = 4π/5`; the theorem of Thompson ([arXiv:2606.12506](https://arxiv.org/abs/2606.12506)) on
  `C_d ≥ (∑ c_{Θ_j}²)^{1/2}`, his numerical bounds `1.0916 √d` for even `d` and `√(1.1916 d - 0.1227)` for odd `d`
  with `C_3 ≳ 1.858`; the angle `181 / 437`, the estimate
  `‖h_{2π·181/437}‖ < 2.591046794` and the formula `c_{2πα} = 4 / E(α)` recalled by Shchukin and van Loock
  ([arXiv:2611.23265](https://arxiv.org/abs/2611.23265)); the semidefinite program of Section 3 of [arXiv:2510.12540](https://arxiv.org/abs/2510.12540).

* [Ian Thompson, arXiv:2606.12506v1](https://arxiv.org/abs/2606.12506v1) (10 June 2026),
  Theorems A and B(i). He gives `C_2 ≤ 2 / √φ` for the golden ratio `φ` and
  `√d < C_d < √(2d)` for `d ≥ 2`.
* [Atanu Dhang and Mithun Mukherjee, arXiv:2612.30405v1](https://arxiv.org/abs/2612.30405v1)
  (18 December 2026, after this note’s 11 December release), Theorem 3.2 and Remark 3.3.
  They improve the pair bound to `C_2 ≤ π/2` and use Thompson’s Theorem 3.6 to obtain
  `C_3 ≤ 2.0243`. These upper estimates are outside Lean. The formal witness
  `isUniversalBound_two_mul` supplies the elementary scale `2d` for nonemptiness.

### Argued in the note
* Our observation in the remark on the sources that the estimate of Shchukin and van Loock, with `C_2 ≥ c_θ` of
  [arXiv:1902.10362](https://arxiv.org/abs/1902.10362), gives `C_2 > 4 / 2.591046794` at once, and with the theorem of Thompson `C_{2k} > √k 4 / 2.591046794`;
  the bounds `C_2 ≥ 4 / 2.591046794` and `C_{2k} ≥ √k 4 / 2.591046794` themselves are proved in Lean as `thm:numbers`.
* The identification, in the remark on the sources, of `thm:witness` as the weak duality for the semidefinite program of
  Section 3 of [arXiv:2510.12540](https://arxiv.org/abs/2510.12540).

### Reading of the source
* Shchukin and van Loock ([arXiv:2611.23265](https://arxiv.org/abs/2611.23265)) do not mention `C_2` or `C_d` (remark on the sources).

### Scope
* The value of `C_d`, `d ≥ 2`, is the next question.
* `C_{2k} ≥ √k C_2` for the exact constant `C_2` is the next question.
* Can one narrow `4 / 2.591046794 ≤ C_2 ≤ π/2` or sharpen the upper bounds for `d ≥ 3`?
