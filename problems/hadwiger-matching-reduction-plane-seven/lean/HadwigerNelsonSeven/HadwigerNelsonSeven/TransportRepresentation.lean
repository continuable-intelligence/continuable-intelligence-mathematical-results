import Mathlib
import HadwigerNelsonSeven.PaletteTransport

set_option autoImplicit false

/-!
# The representation of the direction map at y (Lemma 5.5, branch of the two circles)

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.3, proof of
Lemma 5.5:

> Define real lifts `Θd(t) = t + Im log(1 + d e^{−it})`, `α±(t) = Θd(t) ± arccos(|d + e^{it}|/2)`
> [...] These formulas give the exact representation `y + e^{it} = x + e^{iα+(t)} + e^{iα−(t)}`.

With `x = 0`, `y = d`, the second direction at `x` is `transportH d` evaluated at the first one
`alphaMinus d t`. The two points of the unit circle about `y` at distance 1 from
`q = e^{is}` are told apart by the side of the line through `y` and `q`; both
`x + e^{is} + e^{iH s}` (by the explicit formula behind `transport_identity`) and `y + e^{it}`
(by the explicit formula of `alphaMinus`) lie on the positive side, so they coincide
(`unit_two_circle_unique`). No identity of angles modulo `2π` is used.

Used by: the hypotheses `htr1`, `htr2` of `palette_transport_tau_false` are Lemma 5.2 (3) of the
source at the triple `(s, H s, τ s)`, which is a unit-distance configuration by
`transportTau_representation`.
-/

namespace HadwigerNelsonSeven

open Real

/-- Two points at distance 1 from the origin and from `v ≠ 0`, on the same (positive) side of
the line `ℝ v`, coincide. -/
theorem unit_two_circle_unique {v1 v2 a1 b1 a2 b2 : ℝ} (hv : 0 < v1 ^ 2 + v2 ^ 2)
    (h1 : a1 ^ 2 + b1 ^ 2 = 1) (h2 : a2 ^ 2 + b2 ^ 2 = 1)
    (h1' : (a1 - v1) ^ 2 + (b1 - v2) ^ 2 = 1) (h2' : (a2 - v1) ^ 2 + (b2 - v2) ^ 2 = 1)
    (hc1 : 0 < v1 * b1 - v2 * a1) (hc2 : 0 < v1 * b2 - v2 * a2) : a1 = a2 ∧ b1 = b2 := by
  have hd1 : a1 * v1 + b1 * v2 = (v1 ^ 2 + v2 ^ 2) / 2 := by linear_combination (h1 - h1') / 2
  have hd2 : a2 * v1 + b2 * v2 = (v1 ^ 2 + v2 ^ 2) / 2 := by linear_combination (h2 - h2') / 2
  have hl1 : (v1 * b1 - v2 * a1) ^ 2 = (v1 ^ 2 + v2 ^ 2) - (v1 ^ 2 + v2 ^ 2) ^ 2 / 4 := by
    linear_combination (v1 ^ 2 + v2 ^ 2) * h1 - (a1 * v1 + b1 * v2 + (v1 ^ 2 + v2 ^ 2) / 2) * hd1
  have hl2 : (v1 * b2 - v2 * a2) ^ 2 = (v1 ^ 2 + v2 ^ 2) - (v1 ^ 2 + v2 ^ 2) ^ 2 / 4 := by
    linear_combination (v1 ^ 2 + v2 ^ 2) * h2 - (a2 * v1 + b2 * v2 + (v1 ^ 2 + v2 ^ 2) / 2) * hd2
  have hc : v1 * b1 - v2 * a1 = v1 * b2 - v2 * a2 :=
    (pow_left_inj₀ hc1.le hc2.le two_ne_zero).mp (hl1.trans hl2.symm)
  have ha : (v1 ^ 2 + v2 ^ 2) * (a1 - a2) = 0 := by linear_combination v1 * (hd1 - hd2) - v2 * hc
  have hb : (v1 ^ 2 + v2 ^ 2) * (b1 - b2) = 0 := by linear_combination v2 * (hd1 - hd2) + v1 * hc
  have ha' := (mul_eq_zero.mp ha).resolve_left hv.ne'
  have hb' := (mul_eq_zero.mp hb).resolve_left hv.ne'
  exact ⟨by linarith, by linarith⟩

/-- The point `x + e^{is} + e^{iH s} − y` in closed form: `v / 2 + k J v` with `v = e^{is} − d`,
`J` the rotation by a right angle and `k > 0` (the computation of `transport_identity`). -/
theorem transportH_point {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (s : ℝ) :
    ∃ k : ℝ, 0 < k ∧
      Real.cos s + Real.cos (transportH d s) - d = (Real.cos s - d) / 2 - Real.sin s * k ∧
      Real.sin s + Real.sin (transportH d s) = Real.sin s / 2 + (Real.cos s - d) * k := by
  have hP := transportP_ge d s hd0 hd
  have hP' := transportP_le d s hd0 hd
  have hc := Real.cos_le_one s
  have hsc := Real.sin_sq_add_cos_sq s
  have hDn : 0 < 1 - d * Real.cos s := by nlinarith [mul_le_mul_of_nonneg_left hc hd0]
  set ρ := √(transportP d s) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ1 : ρ ≤ 21 / 20 := sqrt_le_of_le_sq_aux (by norm_num) (by linarith)
  set x := d * Real.sin s / (1 - d * Real.cos s) with hx
  have hPx : transportP d s = (1 + x ^ 2) * (1 - d * Real.cos s) ^ 2 := by
    rw [transportP_eq, hx]
    field_simp
  have hsq1 : √(1 + x ^ 2) * (1 - d * Real.cos s) = ρ := by
    rw [hρ, hPx, Real.sqrt_mul (by positivity), Real.sqrt_sq hDn.le]
  have h1x : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcφ : Real.cos (Real.arctan x) = (1 - d * Real.cos s) / ρ := by
    rw [Real.cos_arctan, ← hsq1]
    field_simp
  have hsφ : Real.sin (Real.arctan x) = d * Real.sin s / ρ := by
    rw [Real.sin_arctan, ← hsq1, hx]
    field_simp
  have hcψ : Real.cos (Real.arccos (ρ / 2)) = ρ / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  set σ := √(1 - (ρ / 2) ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by nlinarith)
  have hsψ : Real.sin (Real.arccos (ρ / 2)) = σ := Real.sin_arccos _
  have hcs : Real.cos (s + Real.arctan x) = (Real.cos s - d) / ρ := by
    rw [Real.cos_add, hcφ, hsφ]
    field_simp
    linear_combination (-d) * hsc
  have hss : Real.sin (s + Real.arctan x) = Real.sin s / ρ := by
    rw [Real.sin_add, hcφ, hsφ]
    field_simp
    ring
  have hH : transportH d s = (s + Real.arctan x - Real.arccos (ρ / 2)) + π := by
    unfold transportH transportF
    rw [← hx, ← hρ]
    ring
  refine ⟨σ / ρ, div_pos hσ0 hρ0, ?_, ?_⟩
  · rw [hH, Real.cos_add_pi, Real.cos_sub, hcs, hss, hcψ, hsψ]
    field_simp
    ring
  · rw [hH, Real.sin_add_pi, Real.sin_sub, hcs, hss, hcψ, hsψ]
    field_simp
    ring

/-- The first direction at `x` in closed form from the direction `t` at `y`:
`e^{iα−(t)} = w (ρ/2 − iσ)` with `ρ w = d + e^{it}`, written as
`e^{iα−(t)} = (d + e^{it}) / 2 − i k (d + e^{it})`, `k = σ / ρ > 1/2`. -/
theorem alphaMinus_cos_sin {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (t : ℝ) :
    ∃ k : ℝ, 1 / 2 < k ∧
      k ^ 2 * ((Real.cos t + d) ^ 2 + Real.sin t ^ 2) =
        1 - ((Real.cos t + d) ^ 2 + Real.sin t ^ 2) / 4 ∧
      Real.cos (alphaMinus d t) = (Real.cos t + d) / 2 + k * Real.sin t ∧
      Real.sin (alphaMinus d t) = Real.sin t / 2 - k * (Real.cos t + d) := by
  have hc := Real.cos_le_one t
  have hc' := Real.neg_one_le_cos t
  have hsc := Real.sin_sq_add_cos_sq t
  have hD : 0 < 1 + d * Real.cos t := by nlinarith [mul_le_mul_of_nonneg_left hc' hd0]
  have hP2 : 1 + 2 * d * Real.cos t + d ^ 2 = (1 + d * Real.cos t) ^ 2 + (d * Real.sin t) ^ 2 := by
    linear_combination (-d ^ 2) * hsc
  have hPc : 1 + 2 * d * Real.cos t + d ^ 2 = (Real.cos t + d) ^ 2 + Real.sin t ^ 2 := by
    linear_combination (-1 : ℝ) * hsc
  have hPge : 19 / 20 ≤ 1 + 2 * d * Real.cos t + d ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc' hd0]
  have hPle : 1 + 2 * d * Real.cos t + d ^ 2 ≤ 11 / 10 := by
    nlinarith [mul_le_mul_of_nonneg_left hc hd0]
  set ρ := √(1 + 2 * d * Real.cos t + d ^ 2) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρsq : ρ ^ 2 = 1 + 2 * d * Real.cos t + d ^ 2 := by
    rw [hρ, Real.sq_sqrt (by linarith)]
  have hρ1 : ρ ≤ 21 / 20 := sqrt_le_of_le_sq_aux (by norm_num) (by linarith)
  set x := -(d * Real.sin t) / (1 + d * Real.cos t) with hx
  have hPx : 1 + 2 * d * Real.cos t + d ^ 2 = (1 + x ^ 2) * (1 + d * Real.cos t) ^ 2 := by
    rw [hP2, hx]
    field_simp
  have hsq1 : √(1 + x ^ 2) * (1 + d * Real.cos t) = ρ := by
    rw [hρ, hPx, Real.sqrt_mul (by positivity), Real.sqrt_sq hD.le]
  have h1x : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcφ : Real.cos (Real.arctan x) = (1 + d * Real.cos t) / ρ := by
    rw [Real.cos_arctan, ← hsq1]
    field_simp
  have hsφ : Real.sin (Real.arctan x) = -(d * Real.sin t) / ρ := by
    rw [Real.sin_arctan, ← hsq1, hx]
    field_simp
  have hcψ : Real.cos (Real.arccos (ρ / 2)) = ρ / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  set σ := √(1 - (ρ / 2) ^ 2) with hσ
  have hσsq : σ ^ 2 = 1 - ρ ^ 2 / 4 := by
    rw [hσ, Real.sq_sqrt (by nlinarith)]
    ring
  have hσρ : ρ / 2 < σ := by
    rw [hσ]
    exact (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
  have hsψ : Real.sin (Real.arccos (ρ / 2)) = σ := Real.sin_arccos _
  have hct : Real.cos (t + Real.arctan x) = (Real.cos t + d) / ρ := by
    rw [Real.cos_add, hcφ, hsφ]
    field_simp
    linear_combination d * hsc
  have hst : Real.sin (t + Real.arctan x) = Real.sin t / ρ := by
    rw [Real.sin_add, hcφ, hsφ]
    field_simp
    ring
  have hα : alphaMinus d t = t + Real.arctan x - Real.arccos (ρ / 2) := by
    rw [alphaMinus_eq, ← hx, ← hρ]
  refine ⟨σ / ρ, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hρ0]
    linarith
  · rw [← hPc, ← hρsq]
    field_simp
    linear_combination 4 * hσsq
  · rw [hα, Real.cos_sub, hct, hst, hcψ, hsψ]
    field_simp
  · rw [hα, Real.sin_sub, hct, hst, hcψ, hsψ]
    field_simp

/-- For `0 ≤ d ≤ 1/40` and every direction `t` at `y = d`:
`y + e^{it} = x + e^{iα−(t)} + e^{iH(α−(t))}` with `x = 0` (the source's exact representation, with
`H ∘ α− = α+` modulo `2π`), in coordinates. -/
theorem alphaMinus_representation {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (t : ℝ) :
    Real.cos (alphaMinus d t) + Real.cos (transportH d (alphaMinus d t)) = d + Real.cos t ∧
      Real.sin (alphaMinus d t) + Real.sin (transportH d (alphaMinus d t)) = Real.sin t := by
  set s := alphaMinus d t with hs
  obtain ⟨k, hk, hX, hY⟩ := transportH_point hd0 hd s
  obtain ⟨k', hk', hk2, hcs, hss⟩ := alphaMinus_cos_sin hd0 hd t
  rw [← hs] at hcs hss
  have hsc := Real.sin_sq_add_cos_sq s
  have hsct := Real.sin_sq_add_cos_sq t
  have hcsl := Real.cos_le_one s
  have hcsl' := Real.neg_one_le_cos s
  have hcl := Real.cos_le_one t
  have hcl' := Real.neg_one_le_cos t
  have hsl := Real.sin_le_one t
  have hsl' := Real.neg_one_le_sin t
  have hv : 0 < (Real.cos s - d) ^ 2 + Real.sin s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcsl hd0]
  have h1 : (Real.cos s + Real.cos (transportH d s) - d) ^ 2 +
      (Real.sin s + Real.sin (transportH d s)) ^ 2 = 1 := transport_identity d s hd0 hd
  have h1' : (Real.cos s + Real.cos (transportH d s) - d - (Real.cos s - d)) ^ 2 +
      (Real.sin s + Real.sin (transportH d s) - Real.sin s) ^ 2 = 1 := by
    rw [show Real.cos s + Real.cos (transportH d s) - d - (Real.cos s - d) =
      Real.cos (transportH d s) by ring,
      show Real.sin s + Real.sin (transportH d s) - Real.sin s = Real.sin (transportH d s) by ring]
    exact Real.cos_sq_add_sin_sq _
  have h2 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have h2' : (Real.cos t - (Real.cos s - d)) ^ 2 + (Real.sin t - Real.sin s) ^ 2 = 1 := by
    rw [hcs, hss]
    linear_combination hk2
  have hc1 : 0 < (Real.cos s - d) * (Real.sin s + Real.sin (transportH d s)) -
      Real.sin s * (Real.cos s + Real.cos (transportH d s) - d) := by
    rw [hX, hY]
    have : (Real.cos s - d) * (Real.sin s / 2 + (Real.cos s - d) * k) -
        Real.sin s * ((Real.cos s - d) / 2 - Real.sin s * k) =
        k * ((Real.cos s - d) ^ 2 + Real.sin s ^ 2) := by ring
    rw [this]
    exact mul_pos hk hv
  have hc2 : 0 < (Real.cos s - d) * Real.sin t - Real.sin s * Real.cos t := by
    have : (Real.cos s - d) * Real.sin t - Real.sin s * Real.cos t =
        k' * (1 + d * Real.cos t) - d * Real.sin t / 2 := by
      rw [hcs, hss]
      linear_combination k' * hsct
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hsl hd0, mul_le_mul_of_nonneg_left hcl' hd0,
      mul_nonneg (sub_nonneg.mpr hk'.le) (by nlinarith [mul_le_mul_of_nonneg_left hcl' hd0] :
        (0 : ℝ) ≤ 1 + d * Real.cos t)]
  obtain ⟨ha, hb⟩ := unit_two_circle_unique hv h1 h2 h1' h2' hc1 hc2
  exact ⟨by linarith, by linarith⟩

/-- For every direction `s` at `x`: `y + e^{iτ s} = x + e^{is} + e^{iH s}`, so
`(x + e^{is}, x + e^{iH s}, y + e^{iτ s})` is the unit-distance configuration of Lemma 5.2 (3) of
the source. -/
theorem transportTau_representation {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (s : ℝ) :
    Real.cos s + Real.cos (transportH d s) = d + Real.cos (transportTau d s) ∧
      Real.sin s + Real.sin (transportH d s) = Real.sin (transportTau d s) := by
  have h := alphaMinus_representation hd0 hd (transportTau d s)
  rwa [alphaMinus_transportTau hd0 hd] at h

end HadwigerNelsonSeven
