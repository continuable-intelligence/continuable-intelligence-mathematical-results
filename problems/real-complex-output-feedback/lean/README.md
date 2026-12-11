# Real and complex static output feedback with one input and one output

This Lean project accompanies the note "Real and complex static output feedback with one input and
one output" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `OutputFeedbackGap.lean`. The main theorem is `OutputFeedbackGap.main`, of type
`OutputFeedbackGap.Statement`; the definitions and the statement are in
`OutputFeedbackGap/Statement.lean`.

## Formal scope

A plant is a triple of real matrices `A`, `B`, `C` with one input and one output. A gain `K`
stabilizes it when every element of `spectrum ℂ` of `A + B * K * C` has negative real part; `K` is
real in `RealStabilizable` and complex in `ComplexStabilizable`. `Controllable` and `Observable` are
the Kalman rank conditions. `HasGap n` says that some plant with `n` states is stabilized by a
complex gain and by no real gain; `HasMinimalGap n` says the same of some controllable and
observable plant. `Statement` is `∀ n : ℕ, (HasGap n ↔ 3 ≤ n) ∧ (HasMinimalGap n ↔ 3 ≤ n)`. It
includes `n = 0`, where there is no gap; the theorem of the note is the case `n ≥ 1`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `OutputFeedbackGap.main`, `OutputFeedbackGap.hasMinimalGap`, `OutputFeedbackGap.not_hasGap_one`, `OutputFeedbackGap.not_hasGap_two` |
| `lem:two` | `OutputFeedbackGap.IsHurwitz.two` |
| `thm:several` | `OutputFeedbackGap.hasGapOf_iff`, `OutputFeedbackGap.HasGapOf`, `OutputFeedbackGap.HasMinimalGapOf`, `OutputFeedbackGap.realStabilizable_two`, `OutputFeedbackGap.not_hasGapOf`, `OutputFeedbackGap.HasMinimalGap.of` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, stability | `OutputFeedbackGap.IsHurwitz`, `OutputFeedbackGap.RealStabilizable`, `OutputFeedbackGap.ComplexStabilizable` |
| Section 1, minimality | `OutputFeedbackGap.Controllable`, `OutputFeedbackGap.Observable` |
| Section 1, statements (i) and (ii) | `OutputFeedbackGap.HasGap`, `OutputFeedbackGap.HasMinimalGap` |
| Section 1, the gain as a scalar | `OutputFeedbackGap.hasGap_iff_scalar` |
| Section 1, (ii) implies (i) | `OutputFeedbackGap.HasMinimalGap.hasGap` |
| Section 1, the closed-loop characteristic polynomial `a + k b` of any plant | `OutputFeedbackGap.numerator`, `OutputFeedbackGap.closedLoop_charpoly` |
| Section 1, the degree of `b` | `OutputFeedbackGap.numerator_degree_lt` |
| Section 1, remark: spectrum of the block matrix | `OutputFeedbackGap.spectrum_fromBlocks` |
| Section 1, remark: two copies under coupled real feedback | `OutputFeedbackGap.coupled_closedLoop`, `OutputFeedbackGap.coupled_spectrum`, `OutputFeedbackGap.coupled_isHurwitz_iff`, `OutputFeedbackGap.isHurwitz_conj` |
| Section 2, real matrices with negative trace and positive determinant | `OutputFeedbackGap.isHurwitz_two` |
| Section 3, the number `w` | `OutputFeedbackGap.exp_pi_div_properties`, `OutputFeedbackGap.exists_w` |
| Section 3, the expansion of `(z + w) ^ n` | `OutputFeedbackGap.coeffs`, `OutputFeedbackGap.add_pow_eq` |
| Section 3, the formulas for `a` and `b` | `OutputFeedbackGap.coeffs_exp` |
| Section 3, the plant, its minimality and the two gains | `OutputFeedbackGap.plantA`, `OutputFeedbackGap.lastInput`, `OutputFeedbackGap.plantC`, `OutputFeedbackGap.gainI`, `OutputFeedbackGap.plant_gap` |
| Section 3, companion matrix under feedback | `OutputFeedbackGap.companion`, `OutputFeedbackGap.companion_add_feedback` |
| Section 3, characteristic polynomials | `OutputFeedbackGap.companion_charpoly`, `OutputFeedbackGap.plant_charpoly`, `OutputFeedbackGap.plant_charpoly_real`, `OutputFeedbackGap.plant_charpoly_gainI` |
| Section 3, the spectrum under the gain `i` | `OutputFeedbackGap.plant_spectrum_gainI` |
| Section 3, eigenvalues and eigenvectors of companion matrices | `OutputFeedbackGap.companion_root`, `OutputFeedbackGap.companion_mulVec_pow`, `OutputFeedbackGap.companion_eigenvector`, `OutputFeedbackGap.companion_transpose_eigenvector` |
| Section 3, the positive root | `OutputFeedbackGap.exists_pos_root` |
| Section 3, eigenvector tests | `OutputFeedbackGap.observable_of_eigenvector`, `OutputFeedbackGap.controllable_of_eigenvector` |
| Section 3, remark: `w`, `a`, `b` and the plant for `n = 3`, the plant for `n = 2`, the sign of `cos (π / n)` | `OutputFeedbackGap.exp_pi_div_three`, `OutputFeedbackGap.cube_three`, `OutputFeedbackGap.plant_three_construction`, `OutputFeedbackGap.plant_three`, `OutputFeedbackGap.plant_two`, `OutputFeedbackGap.cos_pi_div_pos_iff` |
| Section 3, remark: dynamic compensators | `OutputFeedbackGap.IsHurwitz.det_neg_pos`, `OutputFeedbackGap.plant_det`, `OutputFeedbackGap.not_isHurwitz_compensator`, `OutputFeedbackGap.plant_not_compensated` |
| Section 4, the case `m = p = 1` | `OutputFeedbackGap.hasGap_iff_hasGapOf` |
| Section 5, open-loop stable plants | `OutputFeedbackGap.realStabilizable_of_isHurwitz` |

`OutputFeedbackGap.statement_iff` splits `Statement` into the existence part for `n ≥ 3` and the
nonexistence part for `n ≤ 2`. `OutputFeedbackGap.Statement.isLeast` derives from `Statement` that
`3` is the least gap dimension, among all plants and among controllable and observable ones.

`OutputFeedbackGap.hasGapOf_iff` is stated for all `n` and for `0 < m`, `0 < p`. In the compensator
theorems the state of the compensator is indexed by an arbitrary finite type, which may be empty.
The spectrum of the block matrix is an equality of sets, without multiplicities.

Not claimed in Lean:

* the equivalence of minimality with coprimality of `a` and `b`, which the note does not use;
* for several inputs and outputs, the dimensions in which a gap occurs with `B` of rank `m` and `C`
  of rank `p`;
* compensators with an unstable state matrix;
* a criterion for a given plant with three states;
* discrete time, plants with feedthrough, or complex plants;
* any statement about the literature.

The question was not found in the sources cited in the note; the formulation is ours.
