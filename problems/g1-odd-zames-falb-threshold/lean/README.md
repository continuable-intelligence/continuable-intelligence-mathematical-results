# Odd Zames-Falb multipliers are exact for the plant G1: robust stability over odd nonlinearities holds exactly for slope bounds below 37/17

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `G1OddZamesFalb.lean`. The main theorem is `G1OddZamesFalb.main`, of type
`G1OddZamesFalb.Statement`; the statement and its definitions are in `G1OddZamesFalb/Statement.lean`, which imports
only definitions (`G1OddZamesFalb/ZF/Statement.lean`, `G1OddZamesFalb/ZF/Frequencies.lean`,
`G1AbsStability/Statement.lean`).

## Formal scope

`G1OddZamesFalb.main` proves `Statement`: for every slope bound `κ > 0`,

    (OddRobustlyStable κ ↔ κ < 37/17) ∧ (κ < 37/17 ↔ OddOZFTest G₁ κ).

* `G₁(z) = (1.1 z + 0.6)/(z² + 1.8 z + 0.9)` (`ZamesFalbDiscrete.G1`) with zero initial conditions
  (`G1AbsStability.G1Out`), in the loop `e₂ - u₂ = G₁ e₁`, `e₁ = u₁ + φ(e₂)` (`G1AbsStability.Loop`, the
  interconnection (1) of arXiv:2210.14992v1, positive feedback).
* `OddRobustlyStable κ`: for every `φ` with `φ(0) = 0`, every difference quotient in `[0, κ]`
  (`G1AbsStability.SlopeRestricted κ`) and `φ(-x) = -φ(x)` (`IsOddFun`), the loop is total and causal, and one gain
  `γ` gives `‖P_N e‖ ≤ γ ‖P_N u‖ + β` for every such `φ`, the offset `β` depending on `φ` (the notion of
  arXiv:2210.14992v1, Section 2.2, restricted to the odd members).
* `OddOZFTest G κ`: some real sequence `h` with `h₀ = 0`, `∑ |h_j|` summable and `≤ 1`
  (`ZamesFalbFrequencies.IsOddMultiplier`, the class `M_odd` of arXiv:2008.11975, Definition 4) has
  `Re {M(e^{iω}) (G(e^{iω}) - 1/κ)} < 0` for every `ω ∈ [0, 2π]`, where `M(e^{iω}) = 1 - ∑_j h_j e^{-iωj}`
  (`ZamesFalbFrequencies.multiplierResponse`).

The question (our note on the plant `G₁` at slope bound 2, Section 3, paragraph (B)) is ours, "which
we did not read in a source"; the statement is its instance at the plant `G₁`, for every slope bound, in both directions.
It says nothing about other plants.

The storage function of `Stability/Kyp.lean` was found by a floating-point search and rounded to rationals; the
coefficients of the one-tap identity of `Test/OneTap.lean` were computed in exact rational arithmetic. Neither
computation is part of the proof: the kernel checks both identities (`ring`, `linear_combination`). No
`decide` in the modules of `G1OddZamesFalb` (the copied `G1AbsStability/K73/Threshold.lean` and `Orbit.lean` use
it on fixed facts of `ZMod 3` and of numerals), no `maxHeartbeats` option.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `G1OddZamesFalb.main`, `G1OddZamesFalb.Statement`, `G1OddZamesFalb.oddRobustlyStable_iff`, `G1OddZamesFalb.oddRobustlyStable_iff_test` |
| `prop:sanity` | `G1OddZamesFalb.statement_witness`, `G1OddZamesFalb.oddMember_linear`, `G1OddZamesFalb.sat`, `G1OddZamesFalb.oddMember_sat`, `G1OddZamesFalb.lhs_witness`, `G1OddZamesFalb.rhs_witness`, `G1OddZamesFalb.oddRobustlyStable_zero`, `G1OddZamesFalb.not_oddRobustlyStable_boundary`, `G1OddZamesFalb.side_condition_needed`, `G1OddZamesFalb.side_condition_needed_zero`, `G1OddZamesFalb.OddRobustlyStable.of_robustlyStable`, `G1OddZamesFalb.OddRobustlyStable.mono`, `G1OddZamesFalb.isOddMultiplier_zero`, `G1OddZamesFalb.multiplierResponse_zero`, `G1OddZamesFalb.isOddMultiplier_of_isMultiplier`, `G1OddZamesFalb.oddOZFTest_zero_plant`, `G1OddZamesFalb.not_oddOZFTest_zero_plant_neg`, `G1AbsStability.total`, `G1AbsStability.causal` |
| `lem:dc` | `G1OddZamesFalb.multiplierResponse_zero_freq`, `G1OddZamesFalb.tsum_le_one`, `G1OddZamesFalb.not_oddOZFTest_of_dc`, `G1OddZamesFalb.G1_one`, `G1OddZamesFalb.not_oddOZFTest_G1` |
| `lem:onetap` | `G1OddZamesFalb.oneTap`, `G1OddZamesFalb.isOddMultiplier_oneTap`, `G1OddZamesFalb.oneTap_response`, `G1OddZamesFalb.disc`, `G1OddZamesFalb.aStar`, `G1OddZamesFalb.disc_aStar`, `G1OddZamesFalb.disc_eq`, `G1OddZamesFalb.bounds_of_disc`, `G1OddZamesFalb.normSq_den`, `G1OddZamesFalb.normSq_den_pos`, `G1OddZamesFalb.oneTap_test`, `G1OddZamesFalb.oneTap_explicit` |
| `prop:test` | `G1OddZamesFalb.oddOZFTest_threshold`, `G1OddZamesFalb.rung_a1` (the odd test holds for G₁ at κ = 2) |
| `prop:linear` | `G1OddZamesFalb.linResp`, `G1OddZamesFalb.delta1`, `G1OddZamesFalb.linear_slopeRestricted`, `G1OddZamesFalb.linear_isOdd`, `G1OddZamesFalb.linResp_loop`, `G1OddZamesFalb.linResp_ge_one`, `G1OddZamesFalb.linResp_energy`, `G1OddZamesFalb.delta1_energy`, `G1OddZamesFalb.not_oddRobustlyStable` |
| `lem:window` | `G1OddZamesFalb.window_rearrangement`, `G1OddZamesFalb.prim`, `G1OddZamesFalb.prim_lower_mono`, `G1OddZamesFalb.prim_lower`, `G1OddZamesFalb.prim_key`, `G1OddZamesFalb.prim_neg`, `G1OddZamesFalb.oddX`, `G1OddZamesFalb.oddP`, `G1OddZamesFalb.two_point`, `G1OddZamesFalb.oddP_nonneg`, `G1OddZamesFalb.oddP_le`, `G1OddZamesFalb.abs_pair`, `G1OddZamesFalb.abs_pair_mono`, `G1OddZamesFalb.toeplitz_row`, `G1OddZamesFalb.toeplitz_col`, `G1OddZamesFalb.odd_rearrangement`, `G1OddZamesFalb.odd_rearrangement_slope`, `G1OddZamesFalb.tsum_conv_eq`, `G1OddZamesFalb.odd_zames_falb_window`, `G1OddZamesFalb.odd_zames_falb_window_slope` |
| `lem:kyp` | `G1OddZamesFalb.stor`, `G1OddZamesFalb.stor_eq`, `G1OddZamesFalb.stor_nonneg`, `G1OddZamesFalb.supply`, `G1OddZamesFalb.kyp_eq`, `G1OddZamesFalb.kyp` |
| `prop:lower` | `G1OddZamesFalb.qseq`, `G1OddZamesFalb.pout`, `G1OddZamesFalb.g1Out_pout`, `G1OddZamesFalb.loop_decomp`, `G1OddZamesFalb.prev`, `G1OddZamesFalb.zf_sum`, `G1OddZamesFalb.step_le`, `G1OddZamesFalb.margin`, `G1OddZamesFalb.margin_pos`, `G1OddZamesFalb.gainSq`, `G1OddZamesFalb.odd_loop_energy`, `G1OddZamesFalb.oddRobustlyStable`, `KalmanPeriodThree.g1_energy_le`, `G1AbsStability.cutNorm_eq` |
| `cor:compare` | `G1OddZamesFalb.kappaAbsOdd`, `G1OddZamesFalb.kappaAbsOdd_eq`, `G1OddZamesFalb.a2_prime` (the four parts of the corollary in one statement), `G1AbsStability.kappaAbs`, `G1AbsStability.kappaAbs_le`, `G1AbsStability.not_robustlyStable` |
| `prop:lin` | `G1OddZamesFalb.LinearStable`, `G1OddZamesFalb.kappaLin`, `G1OddZamesFalb.linearStable_of_lt`, `G1OddZamesFalb.not_linearStable`, `G1OddZamesFalb.kappaLin_eq`, `G1OddZamesFalb.kappaAbsOdd_eq_kappaLin` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| plant, class, odd, loop, `P_N`, total, causal, robust stability, odd robust stability, multiplier class, test | `ZamesFalbDiscrete.G1`, `G1AbsStability.G1Out`, `G1AbsStability.SlopeRestricted`, `G1OddZamesFalb.IsOddFun`, `G1AbsStability.Loop`, `G1AbsStability.cutNorm`, `G1AbsStability.Total`, `G1AbsStability.Causal`, `G1AbsStability.RobustlyStable`, `G1OddZamesFalb.OddRobustlyStable`, `ZamesFalbFrequencies.IsOddMultiplier`, `ZamesFalbFrequencies.IsMultiplier`, `ZamesFalbFrequencies.multiplierResponse`, `G1OddZamesFalb.OddOZFTest` |

## Modules

* `G1OddZamesFalb/Statement.lean`: `IsOddFun`, `OddRobustlyStable`, `OddOZFTest`, `Statement` (definitions only).
* `G1OddZamesFalb/Main.lean`: `main : Statement`.
* `G1OddZamesFalb/Sanity.lean`: witnesses of the hypotheses of both sides, degenerate slope bounds, `κ = -1`.
* `G1OddZamesFalb/Dc.lean`: the test at `ω = 0`; `G₁(1) = 17/37`; no odd multiplier for `κ ≥ 37/17`.
* `G1OddZamesFalb/Test/Witnesses.lean`, `Test/OneTap.lean`: odd multipliers (zero, one tap, monotone class inside), the one-tap identity, the threshold of the test.
* `G1OddZamesFalb/Stability/Defs.lean`: `kappaAbsOdd`, monotonicity in `κ`, robust stability over all members gives it over the odd ones.
* `G1OddZamesFalb/Stability/Linear.lean`: the linear member at `κ ≥ 37/17`.
* `G1OddZamesFalb/Stability/Rearrangement.lean`: the odd window inequality for every real `h` with `∑ |h_j| ≤ 1`.
* `G1OddZamesFalb/Stability/Kyp.lean`: the rational storage and the boundary dissipation identity.
* `G1OddZamesFalb/Stability/Lower.lean`: robust stability over the odd members for `0 < κ < 37/17`.
* `G1OddZamesFalb/Stability/Threshold.lean`: the two equivalences, `κ_abs^odd(G₁) = 37/17`, the comparison with `κ_abs(G₁)`.
* `G1OddZamesFalb/Extras.lean`: the linear members' threshold, `κ = 0`, the minimiser of the discriminant.
* `G1OddZamesFalb/ZF/*.lean`: copies of the definition modules of our notes on `G₁` at slope bound 2 (`G1`) and on two frequencies that exclude a Zames-Falb multiplier (`IsOddMultiplier`, `multiplierResponse`).
* `G1AbsStability/*.lean`, `G1AbsStability/K73/*.lean`: copies from the project of our note on the absolute-stability interval of `G₁` (the loop, the class, robust stability, `κ_abs(G₁) ≤ 73/34`, the gain bound `∑ (G₁ v)² ≤ 900 ∑ v²`); namespaces `G1AbsStability` and `KalmanPeriodThree` kept.

The copied modules are byte-identical to their sources.

## Outside the Lean project

### Cited from the literature
* The class `M_odd` (Definition 4, p. 3) and Remark 4 (`M ⊂ M_odd`); the Nyquist value `k_N` (Definition 7,
  p. 10), the Kalman conjecture (Conjecture 1, p. 10), "Trivially, `k_LTIZF ≤ k_ZF ≤ k_AS ≤ k_N`" with footnote 1 on
  the odd constants and the second-order discrete-time counterexamples (p. 11), the odd test after the loop
  transformation (Corollary 6, (64), with its dual exclusion (63), p. 11), the plant `G₆` with `k_N = 37.36307`
  and the numerical bounds `22.686904` and `22.73067` for odd nonlinearities (Tables I, II, IV, pp. 12-13):
  J. Zhang, J. Carrasco and W. P. Heath, arXiv:2008.11975.
* Boundedness of a relation (Section 2.1, p. 1); the interconnection (1), well-posedness and the uniform notion of
  robust stability (Section 2.2, p. 2); the plant and "The Nyquist value is given by κ = 2.17" (Section 4, p. 5):
  A. Kharitenko and C. W. Scherer, arXiv:2210.14992v1.
* The loop transform `G ↦ G - 1/κ` (Section 2.2, p. 3), Corollary 1 with condition (9) and Example 2: A. Kharitenko,
  arXiv:2607.23599v1.
* Theorem II.8 (p. 3; discrete-time Zames-Falb multipliers, odd case, `∑ |h_i| < 1`, `ℓ₂`-stability), credited there
  to its references [14] and [43] (Willems and Brockett, 1968; Willems, 1971; cited, not read), and Conjecture I.2
  (p. 2): S. Wang, J. Carrasco and W. P. Heath, arXiv:1704.02484v2. The Lean proof of the window inequality and of
  robust stability here is our own and does not use it.
* "Uniformly robustly stable" (Definition 3, p. 5): L. Su, P. Seiler, J. Carrasco and S. Z. Khong, arXiv:2112.07456;
  the notion proved here is that of arXiv:2210.14992v1, Section 2.2, with a per-member offset.
* For the plant `G(z) = z/(z² - 1.8z + 0.81)` in negative feedback: "the feedback interconnection of G and a (linear)
  gain k is stable if 0 ≤ k < 3.61", and, for odd nonlinearities, Proposition 2 (p. 4, its proof omitted there) applied
  over many pairs `(α, β)`, the minimum at `α = 1`, `β = 3` and "periodic behaviour for all k ≥ 1.3575410"
  (Section VII-C, pp. 5-6): P. Seiler and J. Carrasco, arXiv:2009.02468v1.
