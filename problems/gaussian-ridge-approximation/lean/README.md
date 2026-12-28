# Sums of ridge functions and radial functions under the Gaussian measure

This Lean project accompanies the note "Sums of ridge functions and radial functions under the Gaussian
measure" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `GaussianRidge.lean`. The main theorems are `GaussianRidge.main`, of type
`GaussianRidge.Statement`, `GaussianRidge.chaos_main`, of type `GaussianRidge.ChaosStatement`,
`GaussianRidge.width_main`, of type `GaussianRidge.WidthStatement`, and `GaussianRidge.sine_main`, of type
`GaussianRidge.SineStatement`; the definitions and the statements are in `GaussianRidge/Statement.lean`.

## Formal scope

`gauss d` is the standard Gaussian measure of `EuclideanSpace ℝ (Fin d)`. `sphereMoment d m` is the number `K_{2m}`
of the note, defined by the product; that it is the mean of `⟨v, ·⟩^(2m)` over the unit sphere is
`sphMean_inner_pow`. `polyDist F n` is the infimum of the squared `L²` distance from `F` to the polynomials of total
degree less than `n`. A radial function is `x ↦ φ ‖x‖` with any `φ : ℝ → ℝ` such that this function is square
integrable; ridge functions are `x ↦ g ⟨w, x⟩` with any `w` (also `0`) and any `g : ℝ → ℝ` such that this function is
square integrable. The error is the Bochner integral of the square, whose integrand is integrable
(`integrable_error`).

`Statement`, `ChaosStatement`, `WidthStatement`: Theorems 1 and 2 and Corollary 3 of the note, for all `d ≥ 1`
and all `r` (and all `m`). `SineStatement`: Theorem 4; the constants `c` and `d₀` do not depend on `d`, `r`,
`w`, `g`. The second part of `WidthStatement` has the number `2 ^ d / 4` in `ℝ`.

| Note | Lean declarations |
| --- | --- |
| `thm:ridge` | `GaussianRidge.main` |
| `thm:chaos` | `GaussianRidge.chaos_main`, `GaussianRidge.chaos_sum_le`, `GaussianRidge.exists_unit_ridge` |
| `cor:width` | `GaussianRidge.width_main` |
| `thm:sine` | `GaussianRidge.sine_main`, `GaussianRidge.ridge_bound_of_energy` |
| `cor:network` | `GaussianRidge.sine_network` |
| `lem:moment` | `GaussianRidge.sphereMoment_pos`, `GaussianRidge.sphereMoment_antitone`, `GaussianRidge.sphereMoment_half_le`, `GaussianRidge.sphereMoment_add_two`, `GaussianRidge.sphMean_inner_pow`, `GaussianRidge.integral_radial_inner_pow` |
| `lem:hermite` | `GaussianRidge.integral_her_mul`, `GaussianRidge.integral_her_mul_of_lt`, `GaussianRidge.integral_her_sq`, `GaussianRidge.stein` |
| `lem:cond` | `GaussianRidge.cond_ridge`, `GaussianRidge.cond_radial`, `GaussianRidge.Cond.eq_her`, `GaussianRidge.indep_split` |
| `lem:pair` | `GaussianRidge.integral_ridge_her`, `GaussianRidge.integral_radial_her`, `GaussianRidge.integral_poly_rad`, `GaussianRidge.integral_ridge_rad`, `GaussianRidge.integral_rad_sq` |
| `lem:rank` | `GaussianRidge.sq_sum_le_of_posSemidef` |
| `lem:part` | `GaussianRidge.exists_orthogonal_part` |
| `lem:energy` | `GaussianRidge.energy_le`, `GaussianRidge.bessel` |
| `lem:distance` | `GaussianRidge.polyDist_le_radial`, `GaussianRidge.le_polyDist_iff`, `GaussianRidge.polyDist_eq_even`, `GaussianRidge.polyDist_sub_le`, `GaussianRidge.exists_polyDist_lt` |
| `lem:chi` | `GaussianRidge.exists_chi`, `GaussianRidge.le_mode`, `GaussianRidge.wgt_le`, `GaussianRidge.le_wgt` |
| `lem:oscillation` | `GaussianRidge.oscillation_bound` |
| `lem:sine` | `GaussianRidge.sine_energy` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the measure, `K_{2m}`, `Π_n`, `D_n` | `GaussianRidge.gauss`, `GaussianRidge.sphereMoment`, `GaussianRidge.polyLT`, `GaussianRidge.polyDist` |
| Section 1, radial functions | `GaussianRidge.radial_iff` |
| Section 1, models of the hypotheses | `GaussianRidge.statement_witness`, `GaussianRidge.chaos_witness`, `GaussianRidge.width_witness`, `GaussianRidge.sine_model` |
| Section 2, density, polar coordinates (1), moments of the norm | `GaussianRidge.gauss_eq_withDensity`, `GaussianRidge.integral_radial_mul`, `GaussianRidge.integral_norm_pow_succ`, `GaussianRidge.integral_inner_pow_succ` |
| Section 2, `H_n`, `E[· ∣ v]`, the law of `⟨v, x⟩`, `G_m` | `GaussianRidge.her`, `GaussianRidge.Cond`, `GaussianRidge.map_inner`, `GaussianRidge.rad`, `GaussianRidge.coeff_rad` |
| Section 3, `f_m` | `GaussianRidge.coef` |
| Section 4, replacing a polynomial by a radial one | `GaussianRidge.exists_radial_mean`, `GaussianRidge.exists_radial_le`, `GaussianRidge.exists_poly_of_radial` |
| Section 4, `D_n` does not increase with `n` | `GaussianRidge.polyDist_antitone` |
| Section 4, Borel profiles, exponential moments, density | `GaussianRidge.exists_measurable_profile`, `GaussianRidge.exp_moments`, `GaussianRidge.ext_of_moments`, `GaussianRidge.exists_polynomial_near` |
| Section 1, comparison of the bounds `1/(2K)` and `A/(4M√K)` | `GaussianRidge.bound_le_bound_iff` |
| Section 1, the bound `(c/4M) 2^(d/4)` for `M ≥ 2c 2^(-3d/4)` | `GaussianRidge.sine_threshold_iff`, `GaussianRidge.sine_source_form` |
| Section 1, `K_d = 2^(1-d)` and `1/√K_d = 2^((d-1)/2)` for even `d` | `GaussianRidge.sphereMoment_half_eq`, `GaussianRidge.one_div_sqrt_sphereMoment` |
| Section 5, the target and neurons are square integrable | `GaussianRidge.memLp_sine`, `GaussianRidge.memLp_neuron` |
| Section 5, zeros of the polynomial | `GaussianRidge.exists_roots` |

**Shared Lean code.** The shared code with the [depth-separation study](../../ridge-depth-separation/) uses the namespaces `GaussianRidge` and `RidgeDepthSeparation`. `Energy` includes the argument of `Oscillation`, starting with `integral_sin_sq_half`. `Density` includes `exists_measurable_profile` from `Profile`. Both longer modules continue with additional results.

## Outside the Lean project

### Cited from the literature
* Theorems 1.1 and 1.3 of Bortolotto, Ganacim and Oliveira ([arXiv:2610.28800v1](https://arxiv.org/abs/2610.28800v1)), quoted in Section 1, and
  their bound `K_d ≤ 2^(-d/2)` for even `d` (remark "comparison").
* Corollary 2 of Vybíral; Theorem 4 of Konovalov, Leviatan and Maiorov on the ball; the Gaussian measure in the
  plane in Donoho and Johnstone (remark "earlier work").

### Reading of the source
* That `lem:rank` is Corollary 2 of Vybíral (remark "earlier work").
* That part (ii) of Theorem 1.3 is a depth-three network of polynomial width, that the source contains no
  open question and no source read asks for bounds without `M` (Section 1).
* The parts of the sources read: of the source the TeX of Section 1, Proposition 3.4, Section 4 from
  Corollary 4.2 on, Section 5 up to the proof of Lemma 5.3 and the first declaration of Section 6, not its
  Lean repository; Vybíral with its proof; of Konovalov, Leviatan and Maiorov the introduction, the
  statements and a part of Section 6; of Donoho and Johnstone the abstract (remarks "comparison" and
  "earlier work").

### Scope
* The upper bound of the source, a network of depth three, is the next step.
* Targets that are not radial, other measures, sums whose terms are not all square integrable, and
  sharpness in `r` are further questions.

### Argued in the note
* The Hermite projections `P_n` and the identity of `polyDist F n` with the squared norm of a projection, so
  that `A² = D_{n₀}(F)` in Theorem 1.1 of the source (remark "comparison" after `cor:network`).
* The comparison with the source drawn from it (remark "comparison"): which of the bounds is larger in each
  range of `M`, and that the passage from `2^(d/4)` to `2^(d-3)` comes from the moment `K_d = 2^(1-d)` and
  from `lem:rank`.
