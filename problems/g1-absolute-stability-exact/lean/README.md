# The absolute-stability margin of the plant G1 of Kharitenko and Scherer is exactly 73/34

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `G1AbsExact.lean`. The main theorem is `G1AbsExact.main`, of type `G1AbsExact.Statement`; the
statement is in `G1AbsExact/Statement.lean`, which imports only the definitions of `G1AbsStability/Statement.lean`.
The twelve modules `G1AbsExact/CertK0/Cones0.lean` .. `Cones5.lean` and `G1AbsExact/Family/Cones0.lean` .. `Cones5.lean`
are kernel checks of certificate data and dominate the build time.

## Formal scope

`G1AbsExact.main` proves `Statement`:

    (∀ κ : ℝ, RobustlyStable κ ↔ κ < 73/34) ∧ kappaAbs = 73/34

for the plant `G1(z) = (1.1 z + 0.6)/(z^2 + 1.8 z + 0.9)` with zero initial conditions (`G1AbsStability.G1Out`), in
the loop `e₂ - u₂ = G1 e₁`, `e₁ = u₁ + φ(e₂)` (`G1AbsStability.Loop`, the interconnection (1) of arXiv:2210.14992v1,
positive feedback) and the class of functions `φ` with `φ(0) = 0` and every difference quotient in `[0, κ]`
(`G1AbsStability.SlopeRestricted κ`):

* `RobustlyStable κ`: the loop of every member is total and causal, and one gain `γ` bounds
  `‖P_N e‖ ≤ γ ‖P_N u‖ + β` for every member, the offset `β` depending on the member (the uniform notion of
  arXiv:2210.14992v1, Section 2.2). For `κ < 0` the class is empty and `RobustlyStable κ` holds vacuously
  (`G1AbsStability.robustlyStable_of_neg`).
* `kappaAbs = sSup {κ | 0 < κ ∧ RobustlyStable κ}` is `k_AS` of arXiv:2009.02468v1, Section I, for this plant, read
  with the loop and the uniform notion of arXiv:2210.14992v1.

The equation `kappaAbs = 73/34` follows from the equivalence; the statement carries both as one result. It says nothing about the
window numbers `κ_N` of Kharitenko's test, about other plants or about other classes.

The question (is `sup_N κ_N(G) = κ_abs(G)` for every stable `G` of order 2) and its step "the value"
(`∀ κ < 73/34, RobustlyStable κ`, or its negation) are posed in our note on the interval `107/50 ≤ κ_abs(G1) ≤ 73/34`,
Section 4, not in a read source. The direction `RobustlyStable κ → κ < 73/34` and `kappaAbs ≤ 73/34` are theorems of
that note (copied modules `G1AbsStability/*`); the theorem of this project is robust stability on `[107/50, 73/34)`
(`G1AbsExact.Family.robustlyStable_family`).

Both certificates were found numerically with the conic solver Clarabel 0.11.1 in double precision. The point
certificate at `κ = 2147/1000` (`CertK0/Data.lean`, `CertK0/Cones0..5.lean`) was rounded to multiples of `10^-12`. The
family certificate (`Family/Data.lean`, `Family/Cones0..5.lean`) was computed with equalities at `s = 0` imposed to
tolerance `10^-12` that make the windows of the period-three orbit null directions of the blocks at `s = 0`, rounded to
multiples of `10^-12`; the data at `s = 0` were projected exactly onto these equalities in rational arithmetic, the blocks of `A₀`, `A₁` fixed by the four coefficient identities were computed from them exactly, and every condition was checked in exact rational
arithmetic. None of this is part of the proof: the kernel checks every condition with `decide +kernel` on the fixed
data (`ExactPsd.psdCheck`, `Family.psdCheck0`; no `native_decide`, no compiled code). The family's data are one
fixed list for every `κ`; `κ` enters only through the parameter `s` of the law `1/κ = 34/73 + (12/7811) s`.
No `maxHeartbeats` option.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `G1AbsExact.main`, `G1AbsExact.Statement`, `G1AbsExact.robustlyStable_of_lt` |
| `prop:sanity` | `G1AbsStability.total`, `G1AbsStability.causal`, `G1AbsStability.slopeRestricted_zero_eq`, `G1AbsStability.robustlyStable_zero`, `G1AbsStability.not_slopeRestricted_of_neg`, `G1AbsStability.robustlyStable_of_neg`, `G1AbsStability.SlopeRestricted.mono`, `G1AbsStability.RobustlyStable.mono`, `G1AbsStability.slopeRestricted_linear`, `G1AbsStability.loop_zero`, `G1AbsExact.member_linear`, `G1AbsExact.lhs_witness`, `G1AbsExact.statement_witness`, `G1AbsExact.robustlyStable_zero_holds` |
| `prop:upper` | `KalmanPeriodThree.phiStar`, `KalmanPeriodThree.slopeRestricted_phiStar`, `KalmanPeriodThree.inputStar`, `KalmanPeriodThree.respE₁`, `KalmanPeriodThree.respE₂`, `KalmanPeriodThree.resp_loop`, `KalmanPeriodThree.resp_periodic`, `KalmanPeriodThree.respE₁_mod`, `KalmanPeriodThree.not_bounded_phiStar`, `G1AbsStability.hasFreeOscillation`, `G1AbsStability.not_robustlyStable`, `G1AbsStability.lt_of_robustlyStable`, `G1AbsStability.kappaAbs_le`, `G1AbsStability.le_kappaAbs`, `G1AbsExact.forward_direction`, `G1AbsExact.not_robustlyStable_boundary` |
| `lem:test` | `G1AbsStability.robustlyStable_of_cert9`, `G1AbsStability.robustlyStable_of_cert`, `G1AbsStability.dissip_of_strict`, `G1AbsStability.robustlyStable_of_dissip`, `G1AbsStability.loop_split`, `G1AbsStability.dForm`, `G1AbsStability.lmi7`, `G1AbsStability.phiM`, `G1AbsStability.omegaM`, `G1AbsStability.i0M`, `G1AbsStability.dForm_zero_eq_vform`, `G1AbsStability.hS_of_vform`, `G1AbsStability.SlopeRestricted.xmono`, `G1AbsStability.SlopeRestricted.ymono`, `G1AbsStability.inCone_sort`, `G1AbsStability.InCone`, `G1AbsStability.Lmat`, `G1AbsStability.Kmat`, `G1AbsStability.quad_nonneg_of_cert`, `G1AbsStability.partner`, `G1AbsStability.inCone_partner_iff`, `G1AbsStability.nonneg_of_pairs`, `KalmanPeriodThree.g1_energy_le` |
| `lem:cubic` | `G1AbsExact.Family.eta0`, `G1AbsExact.Family.ePhiQ`, `G1AbsExact.Family.eOmQ`, `G1AbsExact.Family.phiS`, `G1AbsExact.Family.omegaS`, `G1AbsExact.Family.rowX_split`, `G1AbsExact.Family.omegaM_split`, `G1AbsExact.Family.phiM_split`, `G1AbsExact.Family.expand3`, `G1AbsExact.Family.coefL`, `G1AbsExact.Family.lmi7_family` |
| `lem:psd0` | `G1AbsStability.ExactPsd.psdCheck`, `G1AbsStability.ExactPsd.schur`, `G1AbsStability.ExactPsd.symF`, `G1AbsStability.ExactPsd.quad_split`, `G1AbsStability.ExactPsd.psdCheck_sound`, `G1AbsStability.ExactPsd.vform_nonneg_of_check`, `G1AbsExact.Family.psdCheck0`, `G1AbsExact.Family.drop0`, `G1AbsExact.Family.psdCheck0_sound`, `G1AbsExact.Family.vform_nonneg_of_check0`, `G1AbsExact.Family.quad_symF`, `G1AbsExact.Family.quad_nonneg0`, `G1AbsExact.Family.psdCheck0_guard` |
| `prop:point` | `G1AbsExact.CertK0.robustlyStable_2147_1000`, `G1AbsExact.CertK0.kappaQ`, `G1AbsExact.CertK0.epsQ`, `G1AbsExact.CertK0.piN`, `G1AbsExact.CertK0.xN`, `G1AbsExact.CertK0.allCones`, `G1AbsExact.CertK0.sigmaCover`, `G1AbsExact.CertK0.lmiOK`, `G1AbsExact.CertK0.xOK`, `G1AbsExact.CertK0.coneOK`, `G1AbsExact.CertK0.lmiOK_true`, `G1AbsExact.CertK0.xOK_true`, `G1AbsExact.CertK0.allCones_ok`, `G1AbsExact.CertK0.cover_ok`, `G1AbsExact.CertK0.S5`, `G1AbsExact.CertK0.kQ_perm`, `G1AbsExact.CertK0.hS_cert`, `G1AbsExact.CertK0.hX_cert`, `G1AbsExact.CertK0.hcert5`, `G1AbsExact.CertK0.hSpair5` |
| `prop:family` | `G1AbsExact.Family.cP`, `G1AbsExact.Family.cQ`, `G1AbsExact.Family.pi0L`, `G1AbsExact.Family.pi1L`, `G1AbsExact.Family.x0L`, `G1AbsExact.Family.x1L`, `G1AbsExact.Family.a0L`, `G1AbsExact.Family.a1L`, `G1AbsExact.Family.fallCones`, `G1AbsExact.Family.nnP`, `G1AbsExact.Family.coefF`, `G1AbsExact.Family.coefF_eq`, `G1AbsExact.Family.lukEntry`, `G1AbsExact.Family.lukOK`, `G1AbsExact.Family.fconeOK`, `G1AbsExact.Family.lukOK_true`, `G1AbsExact.Family.a0OK_true`, `G1AbsExact.Family.a1OK_true`, `G1AbsExact.Family.x0OK_true`, `G1AbsExact.Family.xeOK_true`, `G1AbsExact.Family.cOK_true`, `G1AbsExact.Family.fallCones_ok`, `G1AbsExact.Family.fsigma_eq` |
| `lem:form` | `G1AbsExact.Family.hS_family`, `G1AbsExact.Family.hX_family`, `G1AbsExact.Family.hcert_family`, `G1AbsExact.Family.hSpairF`, `G1AbsExact.Family.FS`, `G1AbsExact.Family.quad22`, `G1AbsExact.Family.luk_entry`, `G1AbsExact.Family.pcP_eq`, `G1AbsExact.Family.nnQP_nonneg` |
| `thm:family` | `G1AbsExact.Family.robustlyStable_family` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| plant, class, loop, `P_N`, total, causal, robust stability, `κ_abs`, free oscillation | `G1AbsStability.G1Out`, `G1AbsStability.SlopeRestricted`, `G1AbsStability.Loop`, `G1AbsStability.cutNorm`, `G1AbsStability.Total`, `G1AbsStability.Causal`, `G1AbsStability.RobustlyStable`, `G1AbsStability.kappaAbs`, `G1AbsStability.HasFreeOscillation` |

## Modules

* `G1AbsExact/Statement.lean`: `Statement` (definitions only).
* `G1AbsExact/Sanity.lean`: witnesses of the hypotheses inside `RobustlyStable`, linear members, both sides at `κ = 0` and `κ = 73/34`, the copied direction.
* `G1AbsExact/Main.lean`: `main : Statement`.
* `G1AbsExact/CertK0/*.lean`: the certificate at window length 5 and `κ = 2147/1000` (data, 360 cones, the pair cover) and `RobustlyStable (2147/1000)`; the proof text follows the certificate modules of our note on the interval.
* `G1AbsExact/Family/Psd0.lean`: the exact checker that admits a zero pivot with a zero row.
* `G1AbsExact/Family/Algebra.lean`: the law `1/κ = 34/73 + (12/7811) s` and the cubic in `s`.
* `G1AbsExact/Family/Data.lean`, `Defs.lean`, `Checks.lean`, `Cones0..5.lean`, `All.lean`: the family certificate and its kernel checks.
* `G1AbsExact/Family/Form.lean`, `Lower.lean`: the strict inequality, `X(s) ⪰ 0`, condition (9) along the family, and robust stability on `[107/50, 73/34)`.
* `G1AbsStability/*.lean`, `G1AbsStability/K73/*.lean`: copies from the project of our note on the interval `107/50 ≤ κ_abs(G1) ≤ 73/34` (the loop, the class, robust stability, `κ_abs`, the free oscillation at `κ ≥ 73/34`, the window test for `G1`, the checker `psdCheck`); the modules `K73/*` (namespace `KalmanPeriodThree`) come from the project of our note on a period-three orbit at the slope 73/34. The copied modules are byte-identical to their sources.

## Outside the Lean project

### Cited from the literature

* The definition of `k_AS` and the open question to provide necessary and sufficient conditions to compute it
  (Section I, p. 1), negative feedback: P. Seiler and J. Carrasco, arXiv:2009.02468v1.
* The interconnection (1) and the uniform notion of robust stability (Section 2.2, p. 2); the plant `G1`, "The Nyquist
  value is given by κ = 2.17" and instability "for κ > 2.15" (Section 4, pp. 5-6): A. Kharitenko and C. W. Scherer,
  arXiv:2210.14992v1 (IEEE TAC 69 (2024)).
* Corollary 1 with conditions (8) and (9) (p. 7), Theorem 2 there (p. 5, copositivity of every `K_σᵀ Π K_σ`),
  Theorem 3 there (pp. 6-7, cited there from its references [36, 37]), Lemma 4 there (p. 7, "the following, trivial
  lemma"), Example 2 (pp. 7-8): the Zames-Falb value 1.8408, instability "for
  κ ≥ 2.1471" by the criterion of Seiler and Carrasco, and the table of a floating-point bisection with condition (9)
  (0.3317, 1.2304, 2.0784, 2.1466, 2.1466 for `N = 2, ..., 6`): A. Kharitenko, arXiv:2607.23599v1.
