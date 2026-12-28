# Exact stability margins and Zames–Falb multipliers for G₁

How steep can a static nonlinearity be before a feedback loop loses stability? [Seiler and Carrasco, Section I](https://arxiv.org/abs/2009.02468v1) ask how to compute the maximal stability interval. We formulate and answer three questions about the stability margin, finite window tests and odd nonlinearities for the discrete-time plant $`G_1(z)=(1.1z+0.6)/(z^2+1.8z+0.9)`$ with the positive feedback convention and uniform gain of [Kharitenko and Scherer, Sections 2.2 and 4](https://arxiv.org/abs/2210.14992v1). [Kharitenko, Example 2](https://arxiv.org/abs/2607.23599v1) reports a numerical value of $`2.1466`$ at window lengths five and six and instability from $`2.1471`$ onward. The exact threshold is $`73/34`$. Requiring odd symmetry raises it by $`1/34`$.

## Our contribution

- **Exact absolute-stability margin** (`G1AbsExact.main`). A family of certificates with rational coefficients proves stability for every slope bound in $`[107/50,73/34)`$. This closes the gap in the [earlier bounds](../g1-absolute-stability-interval/) and meets the [period-three obstruction](../kalman-discrete-period-three/).
- **Exact window suprema** (`G1Window.main`). Kharitenko's test with condition (9) has supremum $`73/34`$ at every length $`N\ge5`$. We prove that extending a window preserves feasibility (`G1Window.windowTest_mono`). The strict test fails at the supremum.
- **Exact odd stability margin** (`G1OddZamesFalb.main`). For positive slope bounds the odd O’Shea–Zames–Falb test and robust stability over odd nonlinearities are equivalent for this plant. Both thresholds equal the linear margin $`37/17`$. One explicit multiplier works throughout the stable range.

## Result

In the loop $`e_2=G_1e_1+u_2`$, $`e_1=u_1+\varphi(e_2)`$ with zero initial state, assume $`\varphi(0)=0`$ and $`0\le\varphi(b)-\varphi(a)\le\kappa(b-a)`$ whenever $`a\lt b`$. Robust stability requires totality and causality and, at fixed $`\kappa`$, one gain $`\gamma`$ for the entire class. Each member may have its own offset $`\beta`$. On every finite prefix $`P_n`$ of every solution we require $`\|P_n e\|_2\le\gamma\|P_n u\|_2+\beta`$.

For $`\kappa\gt0`$, robust stability holds exactly when $`\kappa\lt73/34`$. If we also require $`\varphi(-x)=-\varphi(x)`$, it holds exactly when $`\kappa\lt37/17`$. Thus the classes differ on the entire interval $`[73/34,37/17)`$. For the odd class we obtain a uniform gain with zero offset.

Let $`\kappa_N`$ be the supremum of positive slope bounds certified by [Kharitenko, Corollary 1](https://arxiv.org/abs/2607.23599v1), with each cone matrix split into a positive semidefinite matrix and an entrywise nonnegative matrix. Then $`\kappa_N=73/34`$ for $`N\ge5`$, and $`\sup_N\kappa_N=73/34`$. Five is a sufficient length. The theorem leaves the shorter windows undecided.

## How the proof works

1. **An interval from a rational certificate.** Set $`1/\kappa=34/73+(12/7811)s`$ with $`0\lt s\le1`$. For a window of length five the storage and window matrices are affine in $`s`$. A cubic matrix identity and rational positive semidefinite checks give a strict dissipation margin proportional to $`s`$. Reversal pairs the $`720`$ orderings, leaving $`360`$ representatives. Class inclusion covers smaller slopes. At $`73/34`$ a clipped ramp sustains a three-cycle after a finite input.
2. **Longer windows.** Delete the oldest lag to transfer the cone conditions. Add $`\tau I_2`$ to the storage on the new coordinates, with $`\tau=\varepsilon/(2(7+2/\kappa^2))`$ for the old margin $`\varepsilon`$. The enlarged test retains a positive margin. Every feasible slope bound gives actual robust stability, so no window can cross the period-three bound.
3. **Odd symmetry.** The [odd multiplier class of Zhang, Carrasco and Heath](https://arxiv.org/abs/2008.11975v2) permits signed coefficients. With $`a=217965/259786`$, the multiplier $`M(e^{i\omega})=1+ae^{-i\omega}`$ gives $`\mathrm{Re}\{M(G_1-1/\kappa)\}\lt0`$ for all frequencies when $`0\lt\kappa\lt37/17`$. An independent time-domain argument combines a finite-window inequality with an exact sum-of-squares identity. At and above $`37/17`$ frequency zero rules out the test, and linear feedback rules out robust stability.

## Formal verification

SOTA PROJECT · [Guide](GUIDE.pdf) · [Research note](g1-stability-and-zames-falb.pdf) · [Lean projects](lean/) · [Formalization notes](lean/README.md)

Lean proves all 29 numbered statements. Each row links to a principal declaration. The rational matrix checks use exact arithmetic in the Lean kernel.

**Shared Lean code.** The [earlier two-sided bound](../g1-absolute-stability-interval/) and `G1Window` share 18 identical Lean files. The certificate theorem `G1AbsStability.robustlyStable_of_cert9` used at 107/50 there also applies to the family of certificates here. This family proves stability up to, but excluding, 73/34.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Theorem 1 | Uniform robust stability holds precisely below 73/34 and the absolute-stability margin equals 73/34. | [`G1AbsExact.main`](lean/G1Window/G1AbsExact/Main.lean#L29) |
| Proposition 2 | Every input admits a response for every static nonlinearity. | [`G1AbsStability.total`](lean/G1Window/G1AbsStability/Bridge.lean#L27) |
| Proposition 3 | A period-three orbit rules out uniform robust stability from 73/34 onward. | [`G1AbsStability.not_robustlyStable`](lean/G1Window/G1AbsStability/Upper.lean#L57) |
| Lemma 4 | A strict quadratic dissipation bound and the cone decompositions imply robust stability. | [`G1AbsStability.robustlyStable_of_cert9`](lean/G1Window/G1AbsStability/StrictLMI.lean#L207) |
| Lemma 5 | The dissipation matrix along the affine family is cubic in the parameter. | [`G1AbsExact.Family.lmi7_family`](lean/G1Window/G1AbsExact/Family/Algebra.lean#L132) |
| Lemma 6 | The rational pivot test certifies positive semidefiniteness even with zero pivots. | [`G1AbsExact.Family.psdCheck0_sound`](lean/G1Window/G1AbsExact/Family/Psd0.lean#L35) |
| Proposition 7 | A rational certificate proves robust stability at slope bound 2147/1000. | [`G1AbsExact.CertK0.robustlyStable_2147_1000`](lean/G1Window/G1AbsExact/CertK0/Lower.lean#L293) |
| Proposition 8 | The two rational block matrices satisfy the coefficient identities. | [`G1AbsExact.Family.lukOK_true`](lean/G1Window/G1AbsExact/Family/Checks.lean#L16) |
| Lemma 9 | The dissipation inequality holds along the entire parameter interval with the specified margin. | [`G1AbsExact.Family.hS_family`](lean/G1Window/G1AbsExact/Family/Form.lean#L152) |
| Theorem 10 | The family gives robust stability from 107/50 up to, but excluding, 73/34. | [`G1AbsExact.Family.robustlyStable_family`](lean/G1Window/G1AbsExact/Family/Lower.lean#L98) |
| Theorem 11 | At every window length of at least five, the certified supremum equals the absolute-stability margin. | [`G1Window.main`](lean/G1Window/G1Window/Main.lean#L43) |
| Lemma 12 | Feasibility at any window length and positive slope bound implies robust stability. | [`G1Window.robustlyStable_of_windowTest`](lean/G1Window/G1Window/Sound.lean#L21) |
| Proposition 13 | The certified supremum at each length is at most 73/34. | [`G1Window.kappaWin_le_all`](lean/G1Window/G1Window/Witness.lean#L26) |
| Lemma 14 | Rescaling gives a certificate with storage of trace one. | [`G1Window.windowTest_of_pre`](lean/G1Window/G1Window/Basic.lean#L220) |
| Lemma 15 | Symmetrization and reversal give all the conditions before normalization. | [`G1Window.pre_of_forms`](lean/G1Window/G1Window/Partner.lean#L94) |
| Lemma 16 | A feasible test stays feasible when the window grows. | [`G1Window.windowTest_mono`](lean/G1Window/G1Window/Mono.lean#L351) |
| Proposition 17 | The length-five test holds throughout the interval from 107/50 up to, but excluding, 73/34. | [`G1Window.windowTest_five`](lean/G1Window/G1Window/Five.lean#L24) |
| Proposition 18 | The test fails at 73/34 for every window length. | [`G1Window.not_windowTest_boundary`](lean/G1Window/G1Window/Witness.lean#L23) |
| Theorem 19 | For positive slope bounds, odd robust stability and the odd multiplier test both hold precisely below 37/17. | [`G1OddZamesFalb.main`](lean/G1Odd/G1OddZamesFalb/Main.lean#L27) |
| Proposition 20 | Scaled saturation is an odd member of the slope class. | [`G1OddZamesFalb.oddMember_sat`](lean/G1Odd/G1OddZamesFalb/Sanity.lean#L46) |
| Lemma 21 | Frequency zero excludes every odd multiplier from 37/17 onward. | [`G1OddZamesFalb.not_oddOZFTest_G1`](lean/G1Odd/G1OddZamesFalb/Dc.lean#L49) |
| Lemma 22 | A nonpositive discriminant gives the strict frequency inequality below 37/17 for positive slope bounds. | [`G1OddZamesFalb.oneTap_test`](lean/G1Odd/G1OddZamesFalb/Test/OneTap.lean#L69) |
| Proposition 23 | The odd multiplier test has the exact threshold 37/17. | [`G1OddZamesFalb.oddOZFTest_threshold`](lean/G1Odd/G1OddZamesFalb/Test/OneTap.lean#L137) |
| Proposition 24 | Linear feedback rules out odd robust stability from 37/17 onward. | [`G1OddZamesFalb.not_oddRobustlyStable`](lean/G1Odd/G1OddZamesFalb/Stability/Linear.lean#L98) |
| Lemma 25 | The finite-window inequality holds for the odd slope class with signed coefficients. | [`G1OddZamesFalb.odd_zames_falb_window_slope`](lean/G1Odd/G1OddZamesFalb/Stability/Rearrangement.lean#L319) |
| Lemma 26 | The storage difference plus supply is a negative sum of squares. | [`G1OddZamesFalb.kyp_eq`](lean/G1Odd/G1OddZamesFalb/Stability/Kyp.lean#L57) |
| Proposition 27 | A single finite-horizon energy bound holds for every odd member at each positive slope bound below 37/17. | [`G1OddZamesFalb.odd_loop_energy`](lean/G1Odd/G1OddZamesFalb/Stability/Lower.lean#L189) |
| Corollary 28 | Odd robust stability holds while unrestricted robust stability fails from 73/34 up to, but excluding, 37/17. | [`G1OddZamesFalb.a2_prime`](lean/G1Odd/G1OddZamesFalb/Stability/Threshold.lean#L41) |
| Proposition 29 | The odd and linear stability margins coincide. | [`G1OddZamesFalb.kappaAbsOdd_eq_kappaLin`](lean/G1Odd/G1OddZamesFalb/Extras.lean#L87) |

## Build

Install [elan](https://github.com/leanprover/elan). Starting in this directory, run the two projects independently. Each has its own pinned Lean 4.33.1 toolchain and mathlib manifest.

```sh
cd lean
(cd G1Window && lake exe cache get && lake build)
(cd G1Odd && lake exe cache get && lake build)
```
