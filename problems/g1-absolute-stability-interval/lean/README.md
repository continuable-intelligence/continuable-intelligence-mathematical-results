# Earlier bounds on the absolute-stability margin of G₁

This project of 11 December 2026 proves the earlier bounds `107/50 ≤ κ_abs(G₁) ≤ 73/34`, including a rational certificate at `107/50`. The [companion paper](../../g1-stability-and-zames-falb/) of 23 December 2026 proves uniform robust stability exactly for `κ < 73/34`. The margin is `73/34` and stability fails at equality. See [`G1AbsExact.Statement`](../../g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Statement.lean#L33) and [`G1AbsExact.main`](../../g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Main.lean#L29).

Both projects use the same definition. For each fixed `κ` the gain is uniform over the slope class, while the additive constant may depend on `φ`.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `G1AbsStability.lean`. The main theorem is `G1AbsStability.main`, of type
`G1AbsStability.Statement`; the definitions and the statement are in `G1AbsStability/Statement.lean`. The six
modules `G1AbsStability/CertN5/Cones0.lean` .. `Cones5.lean` are checked by the kernel on the certificate data; each
takes about two minutes and about 8 GB of memory in an incremental build; a fresh build of the whole project with
`leanchecker` took about 15 minutes and up to 30 GB of memory (measured on 2026-12-10).

## Formal scope

`G1AbsStability.main` proves `Statement`: for the plant `G1(z) = (1.1 z + 0.6)/(z^2 + 1.8 z + 0.9)` with zero
initial conditions (`G1Out`), in the loop `e₂ - u₂ = G1 e₁`, `e₁ = u₁ + φ(e₂)` (`Loop`, the interconnection (1) of
[arXiv:2210.14992v1](https://arxiv.org/abs/2210.14992v1)) and the class of functions `φ` with `φ(0) = 0` and every difference quotient in `[0, κ]`
(`SlopeRestricted κ`):

* for every `κ ≤ 107/50`, `RobustlyStable κ`: the loop of every member is total and causal, and one gain `γ` bounds
  `‖P_N e‖ ≤ γ ‖P_N u‖ + β` for every member, the offset `β` depending on the member (the uniform notion of
  [arXiv:2210.14992v1](https://arxiv.org/abs/2210.14992v1), Section 2.2);
* for every `κ ≥ 73/34`, `HasFreeOscillation κ` (a member with a total and causal loop, an input vanishing from
  time 2 on, a response 3-periodic from time 2 on with `e₁(2) ≠ 0`) and `¬ RobustlyStable κ`;
* `107/50 ≤ kappaAbs ≤ 73/34`, where `kappaAbs = sSup {κ | 0 < κ ∧ RobustlyStable κ}` is `k_AS` of
  [arXiv:2009.02468v1](https://arxiv.org/abs/2009.02468v1), Section I, for this plant, with the loop and the stability notion of [arXiv:2210.14992v1](https://arxiv.org/abs/2210.14992v1).

The statement is ours: no read source asks for `k_AS` of this plant ([arXiv:2009.02468v1](https://arxiv.org/abs/2009.02468v1) asks for conditions that compute
`k_AS` in general). Kharitenko ([arXiv:2607.23599v1](https://arxiv.org/abs/2607.23599v1), Example 2) states without proof, from a floating-point bisection
with the test of his Corollary 1 and condition (9), that the test reaches about 2.1466 at `N = 5` and `N = 6`, and
prints rational certificates only for `N = 4`, `κ = 2`; `Statement` proves robust stability for every
`κ ≤ 107/50` and the interval `[107/50, 73/34]`.

The certificate at `N = 5`, `κ = 107/50` (data in `CertN5/Data.lean` and `CertN5/Cones0..5.lean`) was found
numerically: a log-barrier path-following method in 200-bit ball arithmetic (python-flint `arb`), every stage
centred, warm-started from a double-precision path, rounded to multiples of `10^-12`. The computation is not part of
the proof: the kernel checks every inequality of the rounded data by `decide +kernel` on the exact checker
`ExactPsd.psdCheck` (no `native_decide`, no compiled code).

The directions of Theorem 2, Theorem 3 and Lemma 4 of [arXiv:2607.23599v1](https://arxiv.org/abs/2607.23599v1) that the lower end uses are proved here for
the plant G1 (rows `lem:order`, `lem:cone`, `lem:pairs`, `thm:dissip`); the source cites Theorem 3 from Seiler and from
Scherer and Veenman and calls Lemma 4 trivial without printing a proof.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `G1AbsStability.main`, `G1AbsStability.Statement`, `G1AbsStability.statement_of_lower`, `G1AbsStability.CertN5.robustlyStable_107_50` |
| `prop:sanity` | `G1AbsStability.total`, `G1AbsStability.causal`, `G1AbsStability.loop_prefix`, `G1AbsStability.slopeRestricted_zero_eq`, `G1AbsStability.slopeRestricted_linear`, `G1AbsStability.robustlyStable_zero`, `G1AbsStability.not_slopeRestricted_of_neg`, `G1AbsStability.robustlyStable_of_neg`, `G1AbsStability.SlopeRestricted.mono`, `G1AbsStability.RobustlyStable.mono`, `G1AbsStability.slopeRestricted_of_relation`, `G1AbsStability.relation_of_slopeRestricted` |
| `prop:upper` | `KalmanPeriodThree.phiStar`, `KalmanPeriodThree.slopeRestricted_phiStar`, `KalmanPeriodThree.inputStar`, `KalmanPeriodThree.respE₁`, `KalmanPeriodThree.respE₂`, `KalmanPeriodThree.resp_loop`, `KalmanPeriodThree.resp_periodic`, `KalmanPeriodThree.respE₁_two`, `KalmanPeriodThree.orbitX_vals`, `KalmanPeriodThree.orbitY_vals`, `KalmanPeriodThree.energy_resp`, `KalmanPeriodThree.energy_input`, `KalmanPeriodThree.not_bounded_phiStar`, `G1AbsStability.hasFreeOscillation`, `G1AbsStability.not_robustlyStable`, `G1AbsStability.lt_of_robustlyStable`, `G1AbsStability.kappaAbs_le`, `G1AbsStability.le_kappaAbs` |
| `lem:order` | `G1AbsStability.SlopeRestricted.xmono`, `G1AbsStability.SlopeRestricted.ymono`, `G1AbsStability.inCone_sort`, `G1AbsStability.exists_inCone`, `G1AbsStability.InCone` |
| `lem:cone` | `G1AbsStability.Lmat`, `G1AbsStability.Kmat`, `G1AbsStability.gap`, `G1AbsStability.gap_nonneg`, `G1AbsStability.mulVec_gap`, `G1AbsStability.window`, `G1AbsStability.window_eq`, `G1AbsStability.quad_nonneg_of_cert` |
| `lem:pairs` | `G1AbsStability.partner`, `G1AbsStability.partner_partner`, `G1AbsStability.partner_ne`, `G1AbsStability.inCone_partner_iff`, `G1AbsStability.nonneg_partner`, `G1AbsStability.nonneg_of_pairs` |
| `thm:dissip` | `G1AbsStability.dForm`, `G1AbsStability.loop_split`, `G1AbsStability.step_eq`, `G1AbsStability.window_nonneg`, `G1AbsStability.sum_le_of_step`, `G1AbsStability.energy_add_le`, `KalmanPeriodThree.g1_energy_le`, `G1AbsStability.loop_energy_le`, `G1AbsStability.robustlyStable_of_dissip`, `G1AbsStability.norm_step_le`, `G1AbsStability.mul_dot_le`, `G1AbsStability.dissip_of_strict`, `G1AbsStability.robustlyStable_of_cert`, `G1AbsStability.robustlyStable_of_cert9` |
| `lem:checker` | `G1AbsStability.lmi7`, `G1AbsStability.dForm_zero_eq_vform`, `G1AbsStability.hS_of_vform`, `G1AbsStability.ExactPsd.psdCheck`, `G1AbsStability.ExactPsd.quad_split`, `G1AbsStability.ExactPsd.psdCheck_sound`, `G1AbsStability.ExactPsd.vform_nonneg_of_check` |
| `prop:cert` | `G1AbsStability.CertN5.piN`, `G1AbsStability.CertN5.xN`, `G1AbsStability.CertN5.allCones`, `G1AbsStability.CertN5.S5`, `G1AbsStability.CertN5.lmiOK_true`, `G1AbsStability.CertN5.xOK_true`, `G1AbsStability.CertN5.allCones_ok`, `G1AbsStability.CertN5.cover_ok`, `G1AbsStability.CertN5.hS_cert`, `G1AbsStability.CertN5.hX_cert`, `G1AbsStability.CertN5.hcert5`, `G1AbsStability.CertN5.hSpair5` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| plant, class, loop, `P_N`, total, causal, robust stability, `κ_abs`, free oscillation | `G1AbsStability.G1Out`, `G1AbsStability.SlopeRestricted`, `G1AbsStability.Loop`, `G1AbsStability.cutNorm`, `G1AbsStability.Total`, `G1AbsStability.Causal`, `G1AbsStability.RobustlyStable`, `G1AbsStability.kappaAbs`, `G1AbsStability.HasFreeOscillation` |
| satisfiability of the hypotheses of `main` | `G1AbsStability.statement_witness` |

The seven modules `G1AbsStability/K73/*.lean` (namespace `KalmanPeriodThree`) come from the [period-three project](../../kalman-discrete-period-three/), with changes only to import paths. Its period-three argument supplies the upper bound here.
`G1AbsStability.g1Out_iff`, `G1AbsStability.slopeRestricted_iff` and `G1AbsStability.loop_iff` show that the
definitions agree with those of that project.

**Shared Lean code.** The [exact-margin project](../../g1-stability-and-zames-falb/) reuses 18 Lean files, including [`G1AbsStability.robustlyStable_of_cert9`](G1AbsStability/StrictLMI.lean#L207) in [both trees](../../g1-stability-and-zames-falb/lean/G1Window/G1AbsStability/StrictLMI.lean#L207). The later proof adds a [family of certificates](../../g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Lower.lean#L98) for `107/50 ≤ κ < 73/34`.

## Outside the Lean project

### Cited from the literature
* The definition of `k_AS` and the open question to provide necessary and sufficient conditions to compute it
  (Section I, p. 1), and Proposition 1 (pp. 3-4), periodic solutions for slope-restricted nonlinearities: Seiler and
  Carrasco, [arXiv:2009.02468v1](https://arxiv.org/abs/2009.02468v1).
* The interconnection (1), well-posedness and the uniform notion of robust stability (Section 2.2, p. 2), the plant,
  the Nyquist value 2.17 and instability for `κ > 2.15` (Section 4, pp. 5-6): Kharitenko and Scherer,
  [arXiv:2210.14992v1](https://arxiv.org/abs/2210.14992v1) (IEEE TAC 69 (2024)).
* The cones `C_σ` and the matrices `L_σ`, `K_σ` of (3) and Theorem 2 (pp. 5-6), Theorem 3 (p. 6, cited there from
  Seiler and from Scherer and Veenman, whose papers are cited, not read), Lemma 4 ("trivial lemma", p. 7, no proof
  printed), Corollary 1 and condition
  (9) (p. 7), the bisection table of Example 2 (2.0784 at `N = 4`, 2.1466 at `N = 5` and `N = 6`, numerical), the
  instability value 2.1471 attributed to Seiler and Carrasco, the rational certificates at `N = 4`, `κ = 2`
  (Appendix A), and the terminal-cost test of Remark 5 (p. 8): Kharitenko, [arXiv:2607.23599v1](https://arxiv.org/abs/2607.23599v1).
