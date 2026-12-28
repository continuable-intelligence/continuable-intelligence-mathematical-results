import Mathlib
import LiebThirringSum.LocalizedBathtub
import LiebThirringSum.BesselTrace

set_option autoImplicit false

/-!
# The window of a torus state is dominated by the identity

Let `u_j` be continuous and orthonormal in `L²(0, n)`, with occupations `0 ≤ ν_j ≤ 1`, and let
`c` be a continuous window with `0 ≤ c ≤ 1` and `c = 0` off `[0, n]`. The real and imaginary
parts of `c u_j`, each with weight `ν_j`, form a family dominated by the identity: for every
continuous `g` with `g²` integrable,
`∑_j ν_j ((∫ g c Re u_j)² + (∫ g c Im u_j)²) = ∑_j ν_j |∫₀ⁿ g c u_j|² ≤ ∫₀ⁿ g² c² ≤ ∫ g²`
by Bessel's inequality `bessel_interval` at the test `g c`. The members need not be
orthonormal, and the test `g` need not be differentiable, so the bound passes to smoothed
copies of the window through the test `η̌ ⋆ ψ`.

* `integral_eq_intervalIntegral_of_compl`: `∫ F = ∫₀ⁿ F` for `F = 0` off `[0, n]`;
* `sq_norm_intervalIntegral_ofReal_mul`: `|∫₀ⁿ r v|² = (∫₀ⁿ r Re v)² + (∫₀ⁿ r Im v)²` for real `r`;
* `sum_window_parts_sq_le`: the domination for every continuous `g` with `g²` integrable;
* `windowPart`, `sum_windowPart_sq`, `sum_windowPart_sq_integral_le`: the family on
  `Fin m × Bool`, its density `c² ∑_j ν_j |u_j|²` and the same domination;
* `windowPart_bessel`: the hypothesis `hB` of `three_sq_integral_density_sq_le_of_bessel`.
-/

open MeasureTheory Set

namespace LiebThirringSum

/-- A function vanishing off `[0, n]` has its integral over the line on `[0, n]`. -/
theorem integral_eq_intervalIntegral_of_compl {n : ℝ} (hn : 0 ≤ n) {F : ℝ → ℝ}
    (h : ∀ x, x ∉ Icc 0 n → F x = 0) : ∫ x, F x = ∫ x in (0 : ℝ)..n, F x := by
  rw [intervalIntegral.integral_of_le hn, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

/-- For a real `r`, `|∫₀ⁿ r v|² = (∫₀ⁿ r Re v)² + (∫₀ⁿ r Im v)²`. -/
theorem sq_norm_intervalIntegral_ofReal_mul {n : ℝ} {r : ℝ → ℝ} {v : ℝ → ℂ} (hr : Continuous r)
    (hv : Continuous v) :
    ‖∫ x in (0 : ℝ)..n, starRingEnd ℂ ((r x : ℂ)) * v x‖ ^ 2
      = (∫ x in (0 : ℝ)..n, r x * (v x).re) ^ 2 + (∫ x in (0 : ℝ)..n, r x * (v x).im) ^ 2 := by
  have e : ∀ x, starRingEnd ℂ ((r x : ℂ)) * v x
      = ((r x * (v x).re : ℝ) : ℂ) + ((r x * (v x).im : ℝ) : ℂ) * Complex.I := by
    intro x
    apply Complex.ext <;> simp
  have h1 : Continuous fun x ↦ ((r x * (v x).re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hr.mul (Complex.continuous_re.comp hv))
  have h2 : Continuous fun x ↦ ((r x * (v x).im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hr.mul (Complex.continuous_im.comp hv))
  rw [intervalIntegral.integral_congr fun x _ ↦ e x,
    intervalIntegral.integral_add (h1.intervalIntegrable 0 n)
      (Continuous.intervalIntegrable (u := fun x ↦ ((r x * (v x).im : ℝ) : ℂ) * Complex.I)
        (h2.mul continuous_const) 0 n),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The window of a torus state is dominated by the identity: for `u_j` continuous and
orthonormal in `L²(0, n)`, `0 ≤ ν_j ≤ 1`, `c` continuous with `0 ≤ c ≤ 1` and `c = 0` off
`[0, n]`, and every continuous `g` with `g²` integrable,
`∑_j ν_j ((∫ g c Re u_j)² + (∫ g c Im u_j)²) ≤ ∫ g²`. -/
theorem sum_window_parts_sq_le {n : ℝ} (hn : 0 < n) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) (hν1 : ∀ j, ν j ≤ 1) {c : ℝ → ℝ} (hc : Continuous c)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hsupp : ∀ x, x ∉ Icc 0 n → c x = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg2 : Integrable fun x ↦ g x ^ 2) :
    ∑ j, ν j * ((∫ x, g x * (c x * (u j x).re)) ^ 2 + (∫ x, g x * (c x * (u j x).im)) ^ 2)
      ≤ ∫ x, g x ^ 2 := by
  have hgc : Continuous fun x ↦ g x * c x := hg.mul hc
  have hb := bessel_interval hn u hu horth (g := fun x ↦ ((g x * c x : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hgc)
  have e : ∀ j, (∫ x, g x * (c x * (u j x).re)) ^ 2 + (∫ x, g x * (c x * (u j x).im)) ^ 2
      = ‖∫ x in (0 : ℝ)..n, starRingEnd ℂ (((g x * c x : ℝ) : ℂ)) * u j x‖ ^ 2 := by
    intro j
    rw [sq_norm_intervalIntegral_ofReal_mul hgc (hu j),
      integral_eq_intervalIntegral_of_compl hn.le fun x hx ↦ by rw [hsupp x hx]; ring,
      integral_eq_intervalIntegral_of_compl hn.le fun x hx ↦ by rw [hsupp x hx]; ring]
    simp only [mul_assoc]
  have h1 : ∑ j, ν j * ((∫ x, g x * (c x * (u j x).re)) ^ 2
        + (∫ x, g x * (c x * (u j x).im)) ^ 2)
      ≤ ∑ j, ‖∫ x in (0 : ℝ)..n, starRingEnd ℂ (((g x * c x : ℝ) : ℂ)) * u j x‖ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [e j]
      exact mul_le_of_le_one_left (sq_nonneg _) (hν1 j)
  have h2 : ∫ x in (0 : ℝ)..n, ‖((g x * c x : ℝ) : ℂ)‖ ^ 2 ≤ ∫ x in (0 : ℝ)..n, g x ^ 2 := by
    refine intervalIntegral.integral_mono_on hn.le
      (((Complex.continuous_ofReal.comp hgc).norm.pow 2).intervalIntegrable 0 n)
      ((hg.pow 2).intervalIntegrable 0 n) fun x _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    have hcx : c x ^ 2 ≤ 1 := by nlinarith [hc0 x, hc1 x]
    exact mul_le_of_le_one_right (sq_nonneg _) hcx
  have h3 : ∫ x in (0 : ℝ)..n, g x ^ 2 ≤ ∫ x, g x ^ 2 := by
    rw [intervalIntegral.integral_of_le hn.le]
    exact setIntegral_le_integral hg2 (Filter.Eventually.of_forall fun x ↦ sq_nonneg (g x))
  linarith

/-- The real (`false`) and imaginary (`true`) parts of the window `c u_j`. -/
noncomputable def windowPart (c : ℝ → ℝ) {m : ℕ} (u : Fin m → ℝ → ℂ) (p : Fin m × Bool)
    (x : ℝ) : ℝ :=
  c x * if p.2 then (u p.1 x).im else (u p.1 x).re

/-- The density of the window family: `∑_p ν_p windowPart_p² = c² ∑_j ν_j |u_j|²`. -/
theorem sum_windowPart_sq (c : ℝ → ℝ) {m : ℕ} (u : Fin m → ℝ → ℂ) (ν : Fin m → ℝ) (x : ℝ) :
    ∑ p : Fin m × Bool, ν p.1 * windowPart c u p x ^ 2
      = c x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
  simp only [windowPart, if_true, Bool.false_eq_true, if_false]
  ring

/-- The domination of the window family on `Fin m × Bool`, for every continuous `g` with `g²`
integrable. -/
theorem sum_windowPart_sq_integral_le {n : ℝ} (hn : 0 < n) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) (hν1 : ∀ j, ν j ≤ 1) {c : ℝ → ℝ} (hc : Continuous c)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hsupp : ∀ x, x ∉ Icc 0 n → c x = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg2 : Integrable fun x ↦ g x ^ 2) :
    ∑ p : Fin m × Bool, ν p.1 * (∫ x, g x * windowPart c u p x) ^ 2 ≤ ∫ x, g x ^ 2 := by
  refine le_of_eq_of_le ?_ (sum_window_parts_sq_le hn u hu horth ν hν1 hc hc0 hc1 hsupp hg hg2)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [windowPart, if_true, Bool.false_eq_true, if_false]
  ring

/-- The window family meets the hypothesis `hB` of `three_sq_integral_density_sq_le_of_bessel`. -/
theorem windowPart_bessel {n : ℝ} (hn : 0 < n) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) (hν1 : ∀ j, ν j ≤ 1) {c : ℝ → ℝ} (hc : Continuous c)
    (hc0 : ∀ x, 0 ≤ c x) (hc1 : ∀ x, c x ≤ 1) (hsupp : ∀ x, x ∉ Icc 0 n → c x = 0) :
    ∀ ψ dψ, IsDecaying ψ dψ →
      ∑ p ∈ (Finset.univ : Finset (Fin m × Bool)),
        ν p.1 * (∫ x, ψ x * windowPart c u p x) ^ 2 ≤ ∫ x, ψ x ^ 2 :=
  fun _ _ hψ ↦ sum_windowPart_sq_integral_le hn u hu horth ν hν1 hc hc0 hc1 hsupp hψ.continuous
    (hψ.2.2.1.sq.integrable (hψ.continuous.pow 2))

end LiebThirringSum
