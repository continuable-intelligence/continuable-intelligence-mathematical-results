# A logarithmic lower bound for the balanced Nyman-Beurling energy under a positivity constraint

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `BalancedNymanPositive.lean`. The main theorem is `BalancedNymanPositive.main`, of type
`BalancedNymanPositive.Statement`; the definitions and the statement are in `BalancedNymanPositive/Statement.lean`.

## Formal scope

`BalancedNymanPositive.main` proves `Statement`, the conjunction of four claims. A finite signed Borel measure
`α` on `[1, N]` is a pair of finite Borel measures `(μp, μn)` on `ℝ` vanishing off `[1, N]`, `α = μp - μn`; it is
balanced if `∫ a⁻¹ dα(a) = 1`, and admissible if moreover `q_α(t) = 1 - ∫ {t/a} dα(a) ≥ 0` for all `t ≥ 1`
(`{x} = Int.fract x`). `energy` is `∫_1^∞ q_α(t)^2 t^{-2} dt` in `ℝ≥0∞`; `dPlus N` and `dSigned N` are its infima
over the admissible and over the balanced measures (`⊤` for an empty class); `lowerConstant` and
`unrestrictedLower` are `liminf_{N → ∞} (log N) dPlus N` and `liminf_{N → ∞} (log N) dSigned N`, `N` real. The
zeros are `ρ = 1/2 + iτ` of `riemannZeta` with `τ > 0`, each once, `multiplicity` is the analytic order,
`b = 1/(1/4 + τ^2) = |ρ|^{-2}`, `burnolS = S = 2 ∑ m^2 b`, `quarticQ = Q = ∑ m^2 b^2`. The four claims:

1. `∑ m^2 b` converges;
2. `2Q ≤ unrestrictedLower`;
3. `4 Q S^2 / (2 S^2 - Q) ≤ lowerConstant`;
4. `2Q < 4 Q S^2 / (2 S^2 - Q)`.

Only zeros on the critical line enter; no hypothesis on the other zeros is made. The comparison of
`lowerConstant` with `2 + γ - log(4π)` asked in the source of the question is not part of `Statement`; the note
states it as a further question.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BalancedNymanPositive.main`, `BalancedNymanPositive.Statement`, `BalancedNymanPositive.summable_mb`, `BalancedNymanPositive.gain_strict`, `BalancedNymanPositive.gainVal`, `BalancedNymanPositive.gainVal_quarticQ` |
| `prop:sanity` | `BalancedNymanPositive.residual_dirac`, `BalancedNymanPositive.balanced_dirac`, `BalancedNymanPositive.admissible_dirac`, `BalancedNymanPositive.dPlus_le_dirac`, `BalancedNymanPositive.dPlus_eq_top`, `BalancedNymanPositive.dSigned_le_dPlus` |
| `lem:dual` | `BalancedNymanPositive.energy_eq`, `BalancedNymanPositive.posG_decomp`, `BalancedNymanPositive.sideD_pair`, `BalancedNymanPositive.pair_posG`, `BalancedNymanPositive.posG_nonneg`, `BalancedNymanPositive.dual_signed`, `BalancedNymanPositive.dual_pos`, `BalancedNymanPositive.dilR_le`, `BalancedNymanPositive.pairP` |
| `lem:tests` | `BalancedNymanPositive.arithmeticTest_dilate`, `BalancedNymanPositive.dil_shift`, `BalancedNymanPositive.testVec`, `BalancedNymanPositive.testVec_ann`, `BalancedNymanPositive.target_value`, `BalancedNymanPositive.pairP_tendsto`, `BalancedNymanPositive.testVec_wave`, `BalancedNymanPositive.modelVec_eq`, `ArithmeticHeight.AbelPacket.limitJet_annihilates_dilate`, `ArithmeticHeight.TargetProfiles.projected_targets`, `ArithmeticHeight.AbelPacket.arithmeticTest_wave_limit`, `ArithmeticHeight.Endpoint.kernel_polynomial`, `ArithmeticHeight.Endpoint.polynomialCoeff_zero` |
| `lem:window` | `BalancedNymanPositive.cos_mode_limit`, `BalancedNymanPositive.windowA_tendsto`, `BalancedNymanPositive.windowB_tendsto`, `BalancedNymanPositive.abs_kernel_le`, `BalancedNymanPositive.sq_eval_le`, `BalancedNymanPositive.abs_window_le`, `BalancedNymanPositive.pos_sq_le_gain` |
| `lem:zeros` | `BalancedNymanPositive.im_gt_two`, `BalancedNymanPositive.order_ne_top`, `BalancedNymanPositive.multiplicity_pos`, `BalancedNymanPositive.summable_mb`, `BalancedNymanPositive.summable_mb2`, `BalancedNymanPositive.exists_zero`, `BalancedNymanPositive.quarticQ_pos`, `BalancedNymanPositive.massM_pos`, `BalancedNymanPositive.quarticQ_le`, `ArithmeticHeight.Coefficients.squared_multiplicities_summable`, `ArithmeticHeight.Coefficients.upper_zero_exists`, `ArithmeticHeight.LowZero.zeta_ne_zero_of_small_critical_ordinate` |
| `prop:finite` | `BalancedNymanPositive.finite_bounds`, `BalancedNymanPositive.finQ`, `BalancedNymanPositive.step_pos`, `BalancedNymanPositive.step_signed`, `BalancedNymanPositive.liminf_transfer`, `BalancedNymanPositive.model_norm`, `BalancedNymanPositive.model_pos_norm`, `BalancedNymanPositive.windowQ_eq`, `BalancedNymanPositive.windowM_le`, `BalancedNymanPositive.gainBound_half`, `BalancedNymanPositive.gainBound_pos` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| class, residual, energy, infima, coefficients | `BalancedNymanPositive.Balanced`, `BalancedNymanPositive.Admissible`, `BalancedNymanPositive.residual`, `BalancedNymanPositive.energy`, `BalancedNymanPositive.dPlus`, `BalancedNymanPositive.dSigned`, `BalancedNymanPositive.lowerConstant`, `BalancedNymanPositive.unrestrictedLower` |
| zeros and constants | `BalancedNymanPositive.UpperCriticalZero`, `BalancedNymanPositive.multiplicity`, `BalancedNymanPositive.b`, `BalancedNymanPositive.burnolS`, `BalancedNymanPositive.quarticQ`, `BalancedNymanPositive.massM`, `BalancedNymanPositive.unrestrictedConstant`, `BalancedNymanPositive.positiveGainConstant` |
| logarithmic coordinate | `BalancedNymanPositive.chiR`, `BalancedNymanPositive.etaR`, `BalancedNymanPositive.dilR`, `BalancedNymanPositive.posG`, `BalancedNymanPositive.sideD` |
| tests, windows, kernel | `ArithmeticHeight.AbelPacket.arithmeticTest`, `ArithmeticHeight.CriticalSymbols.coordinate`, `ArithmeticHeight.Endpoint.kernel`, `BalancedNymanPositive.windowW`, `BalancedNymanPositive.windowA`, `BalancedNymanPositive.windowB`, `BalancedNymanPositive.modelVec`, `BalancedNymanPositive.gainBound` |

The files of `BalancedNymanPositive/AH/` (namespaces `ArithmeticHeight.*` and `ABT.*`) are adapted from an earlier
unpublished Lean formalization by SOTA PROJECT on reciprocal-integer approximation with a nonnegative residual: the arithmetic jet tests and their target and wave limits, the endpoint kernel,
the summability of squared multiplicities, the low-ordinate exclusion and the existence of a zero on the critical
line. Only the imports were renamed. `Dilation.lean` extends the integer-grid shift identity of that project to every
real dilation `θ ∈ (0, 1]`.

## Outside the Lean project

### Sources for the results cited
* Burnol's lower bound for the distance `D(λ)` from `1_(0,1]` to the span of `t ↦ {θ/t}`, `λ ≤ θ ≤ 1`, in
  `L^2((0, ∞), dt)` (Section 1, Theorem 1.3): J.-F. Burnol, [arXiv:math/0103058v2](https://arxiv.org/pdf/math/0103058v2#page=4)
  ([Adv. Math. 170 (2002), 56–70](https://doi.org/10.1006/aima.2001.2066)).
* The bound with multiplicity one of Báez-Duarte, Balazard, Landreau and Saias (Adv. Math. 149 (2000), 130-144),
  cited, not read, as quoted in Burnol, Theorem 1.2; the criterion of Nyman (thesis, Uppsala, 1950) and Beurling
  ([Proc. Nat. Acad. Sci. 41 (1955), 312-314](https://doi.org/10.1073/pnas.41.5.312)), cited, not read, as quoted in Burnol, Theorem 1.1.
* Burnol's bound in the form `liminf d_N^2 log N ≥ ∑_{Re ρ = 1/2} m(ρ)^2/|ρ|^2` for the
  Nyman-Beurling-Báez-Duarte distance, the identity `∑_{Re ρ = 1/2} m(ρ)/|ρ|^2 = 2 + γ - log 4π` under the Riemann
  hypothesis, and the asymptotic of Theorem 1 under the Riemann hypothesis and a moment hypothesis on
  `1/|ζ'(ρ)|^2` (Section 1): S. Bettin, J. B. Conrey, D. W. Farmer, [arXiv:1211.5191v1](https://arxiv.org/abs/1211.5191v1) (Proc. Steklov Inst. Math. 280
  (2013)).
* Earlier unpublished work by SOTA PROJECT on balanced approximation proves the squared-distance identity for
  `E(α)`, the unrestricted lower bound for balanced measures with support in `[1, K]`, and the convergence of
  `∑ m²/|ρ|²`. It also gives a positive energy floor when there is a zero right of the critical line and a
  finite-set lower bound for the logarithmic energy coefficient under a bound on negative mass.
* Earlier unpublished work by SOTA PROJECT on reciprocal-integer approximation gives `L_+ ≥ 2S - Q > S`
  (Theorem A) for the reciprocal-integer grid with free balance and positivity on the whole half-line.

### Reading of the source
* The admissible measures of every cutoff `N` lie in the class of balanced measures on `[1, ∞)` with
  nonnegative residual. The earlier work's infimum `e(K)` is `dSigned K`, and its constant `S_cont` is
  `unrestrictedConstant`.
* The constant `2 + γ - log(4π)` of the question belongs to the normalization of Burnol and of Bettin, Conrey and
  Farmer (target `1_(0,1)`, no balance condition).
* We did not find the positive balanced bound with a support cutoff in the earlier unpublished work or in
  the literature we consulted.
