# The exact worst-case error of state estimation with bounded noise and corrupted sensors

This Lean project accompanies the note "The exact worst-case error of state estimation with bounded noise and corrupted sensors" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in `lean-toolchain` and the
dependencies in `lake-manifest.json`.

The entry point is `AdversarialRadius.lean`. The main theorem is `AdversarialRadius.main`, of type `AdversarialRadius.Statement`; the
definitions and the statement are in `AdversarialRadius/Statement.lean`.

## Formal scope

`V k` is `EuclideanSpace ℝ (Fin k)`. `compatible H G δ l y` is the set of `x` with `y = H x + G w + a`, `‖w‖ ≤ δ` and at most `l` nonzero
entries of `a`. `chebRadius S = ⨅ c, ⨆ x ∈ S, edist x c` is the Chebyshev radius and `Metric.ediam S` the diameter, both in `[0, ∞]`.
`Statement` says that for all `m n l`, all `H`, `G` and every `δ ≥ 0` the supremum over `y` of `chebRadius (compatible H G δ l y)` equals
half the supremum over `y` of `Metric.ediam (compatible H G δ l y)`. `gain H G δ l` is the number `γ` of the note.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `AdversarialRadius.main`, `AdversarialRadius.Statement` |
| `lem:radius` | `AdversarialRadius.exists_center`, `AdversarialRadius.exists_center_finite`, `AdversarialRadius.sum_sum_norm_sub_sq` |
| `lem:half` | `AdversarialRadius.ediam_div_two_le_chebRadius` |
| `lem:two` | `AdversarialRadius.two_mul_le_ediam`, `AdversarialRadius.gain_le` |
| `lem:witness` | `AdversarialRadius.ofReal_mul_le_gain`, `AdversarialRadius.norm_sub_le` |
| `prop:ball` | `AdversarialRadius.chebRadius_le` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the number `γ` | `AdversarialRadius.gain` |
| Section 1, `δ = 0` and `l = 0` | `AdversarialRadius.compatible_zero` |
| Section 1, `r(∅) = 0` | `AdversarialRadius.chebRadius_empty` |
| Section 1, Theorem 2 of Mo and Murray (their theorem, proved here): `sup_y d(X(y)) = 2δ max_{\|K\| = m - 2l} √σ(P_K)` for `G` of full rank and every `H_K` with `\|K\| = m - 2l` of full column rank, with `P_K` = `AdversarialRadius.PK` and `σ(P) = (spectralRadius ℝ P).toReal` | `AdversarialRadius.moMurray_diameter`, `AdversarialRadius.iSup_ediam_eq_two_mul_gain`, `AdversarialRadius.gain_eq`, `AdversarialRadius.gain_eq_iSup_gainK`, `AdversarialRadius.gainK_eq`, `AdversarialRadius.eq_of_minNorm`, `AdversarialRadius.spectralRadius_eq_eigenvalue` |
| Section 1, the closed form `e* = δ max_{\|K\| = m - 2l} √σ(P_K)` under the hypotheses of Mo and Murray, from Theorem 1 and their Theorem 2 | `AdversarialRadius.worstCase_closedForm` |

## Outside the Lean project

### Cited from the literature
* For the dynamical setting with bounded noise and a fixed set of compromised sensors, see Pajic, Weimer, Bezzo, Tabuada, Sokolsky, Lee and Pappas,
  [Robustness of attack-resilient state estimators](https://doi.org/10.1109/ICCPS.2014.6843720), ICCPS, April 2014. Mo and Murray cite this paper as [19] in
  [Multi-dimensional state estimation in adversarial environment](https://doi.org/10.1109/ChiCC.2015.7260376), CCC, July 2015, where they study the static minimax problem with a Euclidean noise ball.
* For subsequent bounds for dynamical estimators based on ℓ₀ and ℓ₁ minimization, see Pajic, Tabuada, Lee and Pappas,
  [Attack-resilient state estimation in the presence of noise](https://doi.org/10.1109/CDC.2015.7403135), CDC, December 2015.
* Theorem 2 of Mo and Murray (the largest diameter through the matrices `P_K`), their bound (3), Jung's theorem `r ≤ d/√2` (cited, not read; as used by Mo and Murray), and the
  equilateral triangle with `r = 1/√3`, quoted in the remark of Section 1 and after Theorem 1. Their formula for the diameter is
  proved in Lean as `AdversarialRadius.moMurray_diameter`.
* The Kirszbraun-Valentine theorem, named in the remark of Section 1 (the papers are cited, not read, as the remark says).

### Argued in the note
* The remark of Section 1 that Lemma 2 can also be obtained from the Kirszbraun-Valentine theorem: the map `u_i ↦ x_i` is
  `L`-Lipschitz on `{u_i}`, it extends to an `L`-Lipschitz map on the ball of radius `ρ` of `W`, and the image of `0` is a centre.
  Lemma 2 itself is proved in Lean by the variance argument.

### Reading of the source
* The reading of the proof of Theorem 2 of Mo and Murray in the remark of Section 1: its equality step assumes an extremal pair, which
  the minimum-norm solution of `H_K z = G_K v` supplies; and the record that Theorem 1 and the closed form were not found in the literature.

### Scope
* Noise bounded per sensor (a cube in place of the Euclidean ball) is the next question, stated in "Further questions".
* A closed form for the radius `r(X(y))` at a single output `y` is the next question, stated in "Further questions".
