# Degree of a polynomial barrier against the safety margin

This Lean project accompanies the note "Degree of a polynomial barrier against the safety margin" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `BarrierDegreeMargin.lean`. The main theorems are `BarrierDegreeMargin.main`,
`BarrierDegreeMargin.main_class` and `BarrierDegreeMargin.main_irrational`; the definitions and the
statements are in `BarrierDegreeMargin/Statement.lean`.

## Formal scope

The field is `(-x, -lam y)`, the trajectory starts at `(1, 1)`, the unsafe set is the arc of
`y = (1 + δ) x ^ lam` over `[a, 1]`, the state set is `[0, 1] × [0, 2]`. `Separates` requires `B ≤ 0` on
the trajectory and `B > 0` on the arc; `IsBarrier` is the exponential class of a given real rate.
`Statement` is the two-sided bound for `0 < lam < 1` irrational and not Liouville, `δ ≤ 1 / 3`; the
constants depend on `lam` and `a`; `bounds_all` is the same for all `lam > 0` irrational and not Liouville. `StatementClass` is the statement for finite-dimensional classes,
`StatementIrrational` the characterization of irrational exponents.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BarrierDegreeMargin.bounds_all`, `BarrierDegreeMargin.main`, `BarrierDegreeMargin.main_algebraic`, `BarrierDegreeMargin.barrier_bounds` |
| `thm:class` | `BarrierDegreeMargin.main_class`, `BarrierDegreeMargin.not_separates_of_finiteDimensional`, `BarrierDegreeMargin.span_separates` |
| `thm:irr` | `BarrierDegreeMargin.main_irrational`, `BarrierDegreeMargin.not_separates_of_irrational`, `BarrierDegreeMargin.rational_isBarrier` |
| `lem:coeff` | `BarrierDegreeMargin.abs_coeff_le` |
| `lem:sep` | `BarrierDegreeMargin.one_le_of_separation` |
| `prop:margin` | `BarrierDegreeMargin.margin_lower` |
| `lem:taylor` | `BarrierDegreeMargin.taylor_ode`, `BarrierDegreeMargin.taylor_lt` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, trajectory, unsafe arc, state set, separation, barriers | `BarrierDegreeMargin.trajectory`, `BarrierDegreeMargin.unsafeArc`, `BarrierDegreeMargin.stateSet`, `BarrierDegreeMargin.Separates`, `BarrierDegreeMargin.lieDerivative`, `BarrierDegreeMargin.IsBarrier` |
| Section 1, the trajectory solves the equation; barriers separate | `BarrierDegreeMargin.trajectory_solves`, `BarrierDegreeMargin.IsBarrier.separates` |
| Section 2, polynomials along the curves, the number of monomials | `BarrierDegreeMargin.polyFun_arc`, `BarrierDegreeMargin.card_support_le` |
| Section 2, the Diophantine condition and the distances of the exponents | `BarrierDegreeMargin.exists_diophantine`, `BarrierDegreeMargin.expo_gap`, `BarrierDegreeMargin.exp_gap` |
| Section 2, logarithms | `BarrierDegreeMargin.log_margin_le`, `BarrierDegreeMargin.sqrt_le_of_log_le` |
| Section 3, the weights are nonnegative | `BarrierDegreeMargin.w_nonneg`, `BarrierDegreeMargin.mul_w_le` |
| Section 3, the barrier `y - x ^ m p_n(x)` | `BarrierDegreeMargin.shiftedBarrier_isBarrier`, `BarrierDegreeMargin.totalDegree_shiftedBarrier_le`, `BarrierDegreeMargin.upper_bound_all` |
| Section 3, the barrier `y - p_n(x)` | `BarrierDegreeMargin.taylorBarrier_isBarrier`, `BarrierDegreeMargin.totalDegree_taylorBarrier_le`, `BarrierDegreeMargin.upper_bound` |

Not used in the note: `BarrierDegreeMargin.margin_lower_sqrt_two` and
`BarrierDegreeMargin.diophantine_sqrt_two_sub_one` (the explicit exponent `√2 - 1`),
`BarrierDegreeMargin.eq_zero_of_arc` and `BarrierDegreeMargin.polyClass_conditions` (polynomials satisfy the
conditions of `thm:class` for irrational exponents), `BarrierDegreeMargin.linear_isBarrier_of_one` (at `a = 1` a
linear barrier works at every margin), and the witnesses.

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: Theorem 4.3 and Remark 4.1 of Ahmadi and Parrilo, Theorem 3 of Murali, Trivedi
  and Zamani, the exponential barriers of Kong, He, Song, Hung and Gu (Theorem 1), and the estimates of Coman and Poletsky
  (Theorem 1.1, Corollary 1.3).

* Zhao, Zhao and Gan, [arXiv:2612.07542v1](https://arxiv.org/abs/2612.07542v1) (4 December 2026),
  Theorem 1. With fixed structural bounds, safety under additive disturbances of radius `ε` gives
  polynomial barriers of degree `O(1/ε)` at radius `ε/2`. Their examples attain that order in the worst
  case in discrete and continuous time. Proposition 6 treats planar discrete-time contracting rotations.
* The same authors, [arXiv:2612.03890v1](https://arxiv.org/abs/2612.03890v1) (2 December 2026),
  Theorem 2. For fixed overshoot greater than one, the worst-case minimum degree of strict polynomial
  Lyapunov functions on a ball is exponential in the Lipschitz-to-decay ratio in two specified regimes
  of dimension and field degree.

### Comparison with the literature
* In our formulation of 11 December 2026, `δ` changes `unsafeArc` while the continuous-time field stays
  fixed. There is no additive disturbance. The lower bound uses only the signs in `Separates`.
* The mechanism of Theorem 2 is that of Ahmadi and Parrilo. The estimate of Coman and Poletsky is the analogue for the complex disc
  of the estimate behind Proposition 6.

### Scope
* The order of the least degree between the two bounds, and constants independent of `lam` and `a`, are the next questions.
* The bounds for Liouville numbers `lam`, rational or semialgebraic data, and barriers with a nonpositive derivative on the state
  set are the next questions, stated in "Further questions".

### Argued in the note
* For irrational `lam` the coefficient `lam` is not rational and the unsafe arc `U_δ` is not
  semialgebraic. The comparison after the proofs explains the latter point outside Lean.
