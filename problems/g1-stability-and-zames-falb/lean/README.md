# Exact stability margins and Zames–Falb multipliers for G₁ in Lean

SOTA PROJECT · [Research note](../g1-stability-and-zames-falb.pdf) · [Guide](../GUIDE.pdf)

The two projects each include the common plant and loop definitions. They build in separate directories. `G1Window` contains the entire proof of the absolute-stability margin as well as the proof for the window tests. `G1Odd` contains the odd multiplier, the exact time-domain stability proof and the comparison with the linear class.

**Shared Lean code.** The `G1Window` project reuses 18 files of the [earlier stability proof](../../g1-absolute-stability-interval/) unchanged. Its `G1AbsStability/StrictLMI.lean` contains the same `G1AbsStability.robustlyStable_of_cert9`. Here `G1AbsExact/Family/Lower.lean` applies it throughout `107/50 ≤ κ < 73/34`. Eleven of the 18 files also occur in `G1Odd`, which has its own proof for odd nonlinearities.

- [Absolute stability](G1Window/G1AbsExact/Statement.lean) quantifies over all real slope bounds. At zero the only nonlinearity is zero. For a negative bound the class is empty.
- [Window tests](G1Window/G1Window/Statement.lean) use a strict dissipation inequality, positive semidefinite storage of trace one and a decomposition on each ordering cone. A window has positive length. The supremum of an empty feasible set is zero.
- [Odd feedback](G1Odd/G1OddZamesFalb/Statement.lean) requires a positive slope bound. The multiplier has coefficients of absolute sum at most one and zero coefficient at lag zero in the subtracted sequence.

## Proof map

The table gives one entry point for each numbered statement. Supporting results in the same projects include the witnesses for the boundary cases, exact rational certificate data and the checks of the cone decompositions. The floating-point search used to find the rational data plays no role in verification. The interpretations of the cited literature and the comparison with reported numerical bounds are editorial.

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `G1AbsExact.main` |
| Proposition 2 | `G1AbsStability.total` |
| Proposition 3 | `G1AbsStability.not_robustlyStable` |
| Lemma 4 | `G1AbsStability.robustlyStable_of_cert9` |
| Lemma 5 | `G1AbsExact.Family.lmi7_family` |
| Lemma 6 | `G1AbsExact.Family.psdCheck0_sound` |
| Proposition 7 | `G1AbsExact.CertK0.robustlyStable_2147_1000` |
| Proposition 8 | `G1AbsExact.Family.lukOK_true` |
| Lemma 9 | `G1AbsExact.Family.hS_family` |
| Theorem 10 | `G1AbsExact.Family.robustlyStable_family` |
| Theorem 11 | `G1Window.main` |
| Lemma 12 | `G1Window.robustlyStable_of_windowTest` |
| Proposition 13 | `G1Window.kappaWin_le_all` |
| Lemma 14 | `G1Window.windowTest_of_pre` |
| Lemma 15 | `G1Window.pre_of_forms` |
| Lemma 16 | `G1Window.windowTest_mono` |
| Proposition 17 | `G1Window.windowTest_five` |
| Proposition 18 | `G1Window.not_windowTest_boundary` |
| Theorem 19 | `G1OddZamesFalb.main` |
| Proposition 20 | `G1OddZamesFalb.oddMember_sat` |
| Lemma 21 | `G1OddZamesFalb.not_oddOZFTest_G1` |
| Lemma 22 | `G1OddZamesFalb.oneTap_test` |
| Proposition 23 | `G1OddZamesFalb.oddOZFTest_threshold` |
| Proposition 24 | `G1OddZamesFalb.not_oddRobustlyStable` |
| Lemma 25 | `G1OddZamesFalb.odd_zames_falb_window_slope` |
| Lemma 26 | `G1OddZamesFalb.kyp_eq` |
| Proposition 27 | `G1OddZamesFalb.odd_loop_energy` |
| Corollary 28 | `G1OddZamesFalb.a2_prime` |
| Proposition 29 | `G1OddZamesFalb.kappaAbsOdd_eq_kappaLin` |

## Build

Install [elan](https://github.com/leanprover/elan). Starting in this directory, run the two projects independently. Each has its own pinned Lean 4.33.1 toolchain and mathlib manifest.

```sh
(cd G1Window && lake exe cache get && lake build)
(cd G1Odd && lake exe cache get && lake build)
```
