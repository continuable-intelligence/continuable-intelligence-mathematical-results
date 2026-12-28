import Mathlib
import LiebThirringSum.FlatModeGain

/-!
# The response kernel of the uniform one-dimensional Fermi gas

For the self-consistency map `ρ ↦ (1/π) ∫₀^{k_F} ψ_k² dk` with potential `-W ρ^(2/3)`,
linearised at the uniform density `ρ_b = k_F/π` with `v² = W ρ_b^(2/3)` and `k_F² = (3/5) v²`,
the derivative is the convolution with `(5 k_F/9)(π/2 - Si(2 k_F |r|))` and has the symbol
`flatModeGain (2 k_F/q)`.

* `sin_ge_taylor_seven`: `x - x³/6 + x⁵/120 - x⁷/5040 ≤ sin x` for `x ≥ 0`;
* `pi_div_two_lt_integral_sinc`: `π/2 < ∫₀^π sinc`;
* `bulkResponseKernel_neg`: the kernel is negative at `r = π/(2 k_F)`, while
  `bulkResponseKernel_zero_pos` gives a positive value at `r = 0`;
* `bulkCoupling_eq`: `(2/3) W ρ_b^(-1/3)/(2π) = 5 k_F/9`;
* `one_lt_flatModeGain`: `1 < flatModeGain (40/39)`.
-/

open Set Real

namespace LiebThirringSum

/-- A function vanishing at `0` whose derivative is nonnegative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_hasDerivAt_of_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun y _ ↦ (hf y).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hf y).deriv]
      exact hd y (le_of_lt hy)
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rw [h0] at hle
  exact hle

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for `x ≥ 0`. -/
theorem cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_of_nonneg
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ -t + t ^ 3 / 6 + Real.sin t) ?_ ?_ ?_ hx
  · linarith
  · intro t
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    refine ((((hasDerivAt_const t (1 : ℝ)).sub (h2.div_const 2)).add (h4.div_const 24)).sub
      (Real.hasDerivAt_cos t)).congr_deriv ?_
    ring
  · norm_num
  · intro t ht
    have := Real.sin_ge_sub_cube ht
    linarith

/-- `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0`. -/
theorem sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_of_nonneg
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) ?_ ?_ ?_ hx
  · linarith
  · intro t
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    have h5 : HasDerivAt (fun y : ℝ ↦ y ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
    refine ((((hasDerivAt_id' t).sub (h3.div_const 6)).add (h5.div_const 120)).sub
      (Real.hasDerivAt_sin t)).congr_deriv ?_
    ring
  · norm_num
  · intro t ht
    have := cos_le_taylor_four ht
    linarith

/-- `1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x` for `x ≥ 0`. -/
theorem cos_ge_taylor_six {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_of_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) ?_ ?_ ?_ hx
  · linarith
  · intro t
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
    have h6 : HasDerivAt (fun y : ℝ ↦ y ^ 6) (6 * t ^ 5) t := by simpa using hasDerivAt_pow 6 t
    refine ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub (h2.div_const 2)).add
      (h4.div_const 24)).sub (h6.div_const 720))).congr_deriv ?_
    ring
  · norm_num
  · intro t ht
    have := sin_le_taylor_five ht
    linarith

/-- `x - x³/6 + x⁵/120 - x⁷/5040 ≤ sin x` for `x ≥ 0`. -/
theorem sin_ge_taylor_seven {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_of_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) ?_ ?_ ?_ hx
  · linarith
  · intro t
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    have h5 : HasDerivAt (fun y : ℝ ↦ y ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
    have h7 : HasDerivAt (fun y : ℝ ↦ y ^ 7) (7 * t ^ 6) t := by simpa using hasDerivAt_pow 7 t
    refine ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id' t).sub (h3.div_const 6)).add
      (h5.div_const 120)).sub (h7.div_const 5040))).congr_deriv ?_
    ring
  · norm_num
  · intro t ht
    have := cos_ge_taylor_six ht
    linarith

/-- `1 - x²/6 + x⁴/120 - x⁶/5040 ≤ sinc x` for `x ≥ 0`. -/
theorem sinc_ge_taylor_six {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 ≤ Real.sinc x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.sinc_zero]
    norm_num
  · rw [Real.sinc_of_ne_zero h.ne', le_div_iff₀ h]
    calc (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) * x
        = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by ring
      _ ≤ Real.sin x := sin_ge_taylor_seven h.le

/-- The sine integral at `π` exceeds `π/2`: `π/2 < ∫₀^π sinc`. -/
theorem pi_div_two_lt_integral_sinc : π / 2 < ∫ t in (0 : ℝ)..π, Real.sinc t := by
  have hpoly : ∫ t in (0 : ℝ)..π, (1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040)
      = π - π ^ 3 / 18 + π ^ 5 / 600 - π ^ 7 / 35280 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) π, HasDerivAt
        (fun y : ℝ ↦ y - y ^ 3 / 18 + y ^ 5 / 600 - y ^ 7 / 35280)
        (1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040) t := by
      intro t _
      have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      have h5 : HasDerivAt (fun y : ℝ ↦ y ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
      have h7 : HasDerivAt (fun y : ℝ ↦ y ^ 7) (7 * t ^ 6) t := by simpa using hasDerivAt_pow 7 t
      refine ((((hasDerivAt_id' t).sub (h3.div_const 18)).add (h5.div_const 600)).sub
        (h7.div_const 35280)).congr_deriv ?_
      ring
    have hcont : Continuous (fun t : ℝ ↦ 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 π)]
    ring
  have hmono : ∫ t in (0 : ℝ)..π, (1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040)
      ≤ ∫ t in (0 : ℝ)..π, Real.sinc t := by
    have hcont : Continuous (fun t : ℝ ↦ 1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040) := by
      fun_prop
    exact intervalIntegral.integral_mono_on Real.pi_pos.le (hcont.intervalIntegrable 0 π)
      (Real.continuous_sinc.intervalIntegrable 0 π) (fun t ht ↦ sinc_ge_taylor_six ht.1)
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hp : (0 : ℝ) ≤ π := Real.pi_pos.le
  have a3 : π ^ 3 < (3.15 : ℝ) ^ 3 := by gcongr
  have a5 : (3.14 : ℝ) ^ 5 < π ^ 5 := by gcongr
  have a7 : π ^ 7 < (3.15 : ℝ) ^ 7 := by gcongr
  norm_num at a3 a5 a7
  linarith

/-- The kernel `(5 k_F/9)(π/2 - ∫₀^{2 k_F |r|} sinc)` of the derivative of the self-consistency
map at the uniform density `k_F/π`. -/
noncomputable def bulkResponseKernel (kF r : ℝ) : ℝ :=
  5 * kF / 9 * (π / 2 - ∫ t in (0 : ℝ)..(2 * kF * |r|), Real.sinc t)

/-- The kernel is positive at `r = 0`. -/
theorem bulkResponseKernel_zero_pos {kF : ℝ} (hk : 0 < kF) : 0 < bulkResponseKernel kF 0 := by
  unfold bulkResponseKernel
  simp only [abs_zero, mul_zero, intervalIntegral.integral_same, sub_zero]
  positivity

/-- The kernel is negative at `r = π/(2 k_F)`. -/
theorem bulkResponseKernel_neg {kF : ℝ} (hk : 0 < kF) :
    bulkResponseKernel kF (π / (2 * kF)) < 0 := by
  unfold bulkResponseKernel
  have harg : 2 * kF * |π / (2 * kF)| = π := by
    rw [abs_of_pos (by positivity)]
    field_simp
  rw [harg]
  have h := pi_div_two_lt_integral_sinc
  have hc : 0 < 5 * kF / 9 := by positivity
  exact mul_neg_of_pos_of_neg hc (by linarith)

/-- From `ρ_b = k_F/π`, `v² = W ρ_b^(2/3)` and `k_F² = (3/5) v²`:
`(2/3) W ρ_b^(-1/3)/(2π) = 5 k_F/9`. -/
theorem bulkCoupling_eq {kF W v ρb : ℝ} (hk : 0 < kF) (hρ : ρb = kF / π)
    (hv : v ^ 2 = W * ρb ^ (2 / 3 : ℝ)) (hF : kF ^ 2 = 3 / 5 * v ^ 2) :
    2 / 3 * W * ρb ^ (-(1 / 3) : ℝ) / (2 * π) = 5 * kF / 9 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hk0 : kF ≠ 0 := hk.ne'
  have hρpos : 0 < ρb := by
    rw [hρ]
    positivity
  have hsplit : ρb ^ (2 / 3 : ℝ) = ρb ^ (-(1 / 3) : ℝ) * ρb := by
    rw [← Real.rpow_add_one hρpos.ne']
    norm_num
  have h1 : W * ρb ^ (-(1 / 3) : ℝ) * (kF / π) = 5 / 3 * kF ^ 2 := by
    rw [← hρ, mul_assoc, ← hsplit, ← hv]
    linarith
  have hA : W * ρb ^ (-(1 / 3) : ℝ) = 5 / 3 * π * kF := by
    calc W * ρb ^ (-(1 / 3) : ℝ) = W * ρb ^ (-(1 / 3) : ℝ) * (kF / π) * (π / kF) := by
          field_simp
      _ = 5 / 3 * kF ^ 2 * (π / kF) := by rw [h1]
      _ = 5 / 3 * π * kF := by
          field_simp
  rw [show 2 / 3 * W * ρb ^ (-(1 / 3) : ℝ) = 2 / 3 * (W * ρb ^ (-(1 / 3) : ℝ)) by ring, hA]
  field_simp
  ring

/-- The gain of the flat density exceeds `1` at `x = 40/39`: `(100/351) log 79 > 1`. -/
theorem one_lt_flatModeGain : 1 < flatModeGain (40 / 39) := by
  unfold flatModeGain
  rw [show ((40 : ℝ) / 39 + 1) / (40 / 39 - 1) = 79 by norm_num]
  have hlog : 4 < Real.log 79 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [Real.exp_one_pow]
      norm_num
    rw [he]
    have h := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
      _ < 79 := by norm_num
  rw [show (5 : ℝ) * (40 / 39) / 18 = 100 / 351 by norm_num]
  linarith

end LiebThirringSum
