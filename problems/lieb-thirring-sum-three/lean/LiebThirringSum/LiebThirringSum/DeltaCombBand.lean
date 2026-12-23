import Mathlib

set_option autoImplicit false

/-!
# Band edges of the attractive delta comb and the one-band window

For `h = -d²/dx² - α Σₙ δ(x - n)` (period `1`, `α > 0`) the discriminant is
`Δ(E) = cosh κ - (α / (2κ)) sinh κ` at `E = -κ²` and `Δ(E) = cos q - (α / (2q)) sin q` at
`E = q²`; the band edges are the solutions of `Δ = ±1`. With `κ = 2t`, `q = 2u`, and the
equations multiplied by `2κ` and `2q`:

* `edge_bottom_iff`: `Δ(-4t²) = 1` iff `4 t sinh t = α cosh t`;
* `edge_top_iff`: `Δ(-4t²) = -1` iff `4 t cosh t = α sinh t`;
* `four_lt_of_edge_top`: a top edge of the first band below `0` forces `4 < α`;
* `no_edge_below_pi`, `edge_at_pi`: for `4 < α` and `0 < u < π/2`, `Δ(4u²) ≠ -1`, while
  `Δ(π²) = -1`; so the second band starts at `π²`;
* `ten_ninths_lt`: `cosh t < t sinh t` forces `10/9 < t`;
* `one_band_window_empty`: if the first band lies below `0` and starts at `-4t²`, then
  `π² < 2 · 4t²`: the second band starts below `2 |E_b|`;
* `fourier_coeff_le_mean`, `first_order_window_empty`: for `v ≥ 0` the first Fourier coefficient
  is at most the mean, so the first-order edges `-A`, `π² - A ∓ B` never open the window.
-/

namespace LiebThirringSum

open Real

theorem edge_bottom_iff {α t : ℝ} (ht : 0 < t) :
    4 * t * cosh (2 * t) - α * sinh (2 * t) = 4 * t ↔ 4 * t * sinh t = α * cosh t := by
  have hc := cosh_sq t
  have hs : 0 < sinh t := sinh_pos_iff.2 ht
  have key : 4 * t * cosh (2 * t) - α * sinh (2 * t) - 4 * t =
      2 * sinh t * (4 * t * sinh t - α * cosh t) := by
    rw [cosh_two_mul, sinh_two_mul]
    linear_combination (4 * t) * hc
  constructor
  · intro h
    have h0 : 2 * sinh t * (4 * t * sinh t - α * cosh t) = 0 := by rw [← key]; linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · linarith
  · intro h
    have h0 : 2 * sinh t * (4 * t * sinh t - α * cosh t) = 0 := by
      rw [show 4 * t * sinh t - α * cosh t = 0 by linarith, mul_zero]
    linarith

theorem edge_top_iff {α t : ℝ} :
    4 * t * cosh (2 * t) - α * sinh (2 * t) = -(4 * t) ↔ 4 * t * cosh t = α * sinh t := by
  have hc := cosh_sq t
  have hp : 0 < cosh t := cosh_pos t
  have key : 4 * t * cosh (2 * t) - α * sinh (2 * t) + 4 * t =
      2 * cosh t * (4 * t * cosh t - α * sinh t) := by
    rw [cosh_two_mul, sinh_two_mul]
    linear_combination (-4 * t) * hc
  constructor
  · intro h
    have h0 : 2 * cosh t * (4 * t * cosh t - α * sinh t) = 0 := by rw [← key]; linarith
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · linarith
  · intro h
    have h0 : 2 * cosh t * (4 * t * cosh t - α * sinh t) = 0 := by
      rw [show 4 * t * cosh t - α * sinh t = 0 by linarith, mul_zero]
    linarith

/-- `tanh t < t` for `t > 0`. -/
theorem sinh_lt_mul_cosh {t : ℝ} (ht : 0 < t) : sinh t < t * cosh t := by
  have hmono : StrictMonoOn (fun x ↦ x * cosh x - sinh x) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact ((continuous_id.mul continuous_cosh).sub continuous_sinh).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun x ↦ x * cosh x - sinh x) (1 * cosh x + x * sinh x - cosh x) x :=
        ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
      rw [hd.deriv]
      have : 0 < x * sinh x := mul_pos hx (sinh_pos_iff.2 hx)
      linarith
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht
  dsimp only at h
  rw [zero_mul, sinh_zero, sub_zero] at h
  linarith

theorem four_lt_of_edge_top {α t : ℝ} (ht : 0 < t) (h : 4 * t * cosh t = α * sinh t) : 4 < α := by
  have hs : 0 < sinh t := sinh_pos_iff.2 ht
  have hl := sinh_lt_mul_cosh ht
  by_contra hα
  have : α * sinh t ≤ 4 * sinh t := mul_le_mul_of_nonneg_right (not_lt.1 hα) hs.le
  linarith

theorem no_edge_below_pi {α u : ℝ} (hα : 4 < α) (hu : 0 < u) (hu2 : u < π / 2) :
    4 * u * cos (2 * u) - α * sin (2 * u) ≠ -(4 * u) := by
  have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu2⟩
  have ht : u < tan u := lt_tan hu hu2
  have hsin : u * cos u < sin u := by
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    exact ht
  have key : 4 * u * cos (2 * u) - α * sin (2 * u) + 4 * u =
      2 * cos u * (4 * u * cos u - α * sin u) := by
    rw [cos_two_mul, sin_two_mul]
    ring
  have h1 : α * (u * cos u) < α * sin u := mul_lt_mul_of_pos_left hsin (by linarith)
  have h2 : 4 * (u * cos u) < α * (u * cos u) := mul_lt_mul_of_pos_right hα (mul_pos hu hc)
  have hneg : 4 * u * cos u - α * sin u < 0 := by linarith
  have : 2 * cos u * (4 * u * cos u - α * sin u) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hneg
  intro h
  linarith

theorem edge_at_pi (α : ℝ) :
    4 * (π / 2) * cos (2 * (π / 2)) - α * sin (2 * (π / 2)) = -(4 * (π / 2)) := by
  rw [show 2 * (π / 2) = π by ring, cos_pi, sin_pi]
  ring

theorem ten_ninths_lt {t : ℝ} (ht : 0 < t) (h : cosh t < t * sinh t) : 10 / 9 < t := by
  by_contra hle'
  have hle := not_lt.1 hle'
  rcases le_or_gt t 1 with h1 | h1
  · have hs : 0 < sinh t := sinh_pos_iff.2 ht
    have : t * sinh t ≤ sinh t := by nlinarith
    have := sinh_lt_cosh t
    linarith
  · have hp := exp_pos t
    have hpm : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have hpm' : t * (exp t * exp (-t)) = t := by rw [hpm, mul_one]
    rw [cosh_eq, sinh_eq] at h
    have h2 : t + 1 < exp t ^ 2 * (t - 1) := by
      nlinarith [mul_lt_mul_of_pos_right h hp]
    have he : exp t ^ 2 ≤ exp (20 / 9) := by
      rw [← exp_nat_mul]
      exact exp_le_exp.2 (by push_cast; linarith)
    have e1 := exp_one_lt_d9
    have e0 := exp_pos 1
    have h29 : exp (2 / 9) < 2 := by
      by_contra hc'
      have hc := not_lt.1 hc'
      have h4 : exp (2 / 9) ^ 4 = exp (8 / 9) := by rw [← exp_nat_mul]; norm_num
      have h89 : exp (8 / 9) < exp 1 := exp_lt_exp.2 (by norm_num)
      have : (2 : ℝ) ^ 4 ≤ exp (2 / 9) ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have h209 : exp (20 / 9) = exp 1 * exp 1 * exp (2 / 9) := by
      rw [← exp_add, ← exp_add]
      norm_num
    have hee : exp 1 * exp 1 < 7.4 := by nlinarith
    have hlt : exp (20 / 9) < 15 := by
      rw [h209]
      have := mul_lt_mul_of_pos_right hee (exp_pos (2 / 9))
      linarith
    have h3 : exp t ^ 2 * (t - 1) ≤ 15 * (t - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem one_band_window_empty {α tt tb : ℝ} (htt : 0 < tt)
    (htop : 4 * tt * cosh tt = α * sinh tt) (htb : 0 < tb)
    (hbot : 4 * tb * sinh tb = α * cosh tb) : π ^ 2 < 2 * (4 * tb ^ 2) := by
  have hα := four_lt_of_edge_top htt htop
  have hc : 0 < cosh tb := cosh_pos tb
  have h1 : cosh tb < tb * sinh tb := by
    have : 4 * cosh tb < α * cosh tb := mul_lt_mul_of_pos_right hα hc
    linarith
  have h2 := ten_ninths_lt htb h1
  have hp2 : π ^ 2 < 3.1416 ^ 2 := pow_lt_pow_left₀ pi_lt_d4 pi_pos.le (by norm_num)
  have ht2 : (10 / 9 : ℝ) ^ 2 < tb ^ 2 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
  norm_num at hp2 ht2
  linarith

theorem fourier_coeff_le_mean (v : ℝ → ℝ) (hv : ∀ x, 0 ≤ v x) :
    ‖∫ x in (0 : ℝ)..1, (v x : ℂ) * Complex.exp (2 * π * x * Complex.I)‖ ≤
      ∫ x in (0 : ℝ)..1, v x := by
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have he : ‖Complex.exp (2 * π * x * Complex.I)‖ = 1 := by
    rw [show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (hv x)]

theorem first_order_window_empty {A B k : ℝ} (hB : B ≤ A) (htop : k < A + B)
    (hgap : 3 * A ≤ k + B) : False := by
  linarith

end LiebThirringSum
