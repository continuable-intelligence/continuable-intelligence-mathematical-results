import DriftMinTime.Moving
import DriftMinTime.Sanity

set_option autoImplicit false

/-!
# Part 2: the moving-target identity fails for the drift `A = (8 / √11) i + j`

For `A = (8 / √11) i + j`: `A_k = (8 / √11) i`, `A_p = j`, `‖A‖² = 75 / 11`, `ρ² = 108 / 11`, so
`‖A‖ / ρ = 5 / 6`. At `t = π / ρ` the target is `exp (t V⋆) = -1`, with minimum time `t` (part 1).
If `-1 = Y exp (t A)` or `-1 = exp (t A) Y` then `Y = -exp (-t A) = √3 / 2 + A / (2 ‖A‖)`, for which
`ψ = 8 / 17` and `θ ≤ 1 / 5`; the bound `abs_psi_end_le` excludes it from `R_U(t)`:
`log cos (1/5) - 2 log cos ((t + 1/5) / 2) < 8 / 17`.
-/

namespace DriftMinTime

open Set Real InnerProductGeometry NormedSpace
open scoped Quaternion

/-- The drift `(8 / √11) i + j`. -/
noncomputable def qA : ℍ := ⟨0, 8 / √11, 1, 0⟩

theorem qA_D_sq : (8 / √11 : ℝ) ^ 2 = 64 / 11 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem qA_D_pos : (0 : ℝ) < 8 / √11 := by positivity

theorem pPart_qA : pPart qA = qj := rfl

theorem pPart_qA_ne_zero : pPart qA ≠ 0 := by rw [pPart_qA]; exact pPart_qj_ne_zero

theorem kPart_qA_ne_zero : kPart qA ≠ 0 := by
  intro h
  exact qA_D_pos.ne' (congrArg QuaternionAlgebra.imI h)

theorem norm_pPart_qA : ‖pPart qA‖ = 1 := by
  have := norm_pPart_sq qA
  rw [show qA.imJ = 1 from rfl, show qA.imK = 0 from rfl] at this
  nlinarith [norm_nonneg (pPart qA)]

theorem topSpeed_qA_sq : topSpeed qA ^ 2 = 108 / 11 := by
  rw [topSpeed_sq rfl pPart_qA_ne_zero, norm_pPart_qA, show qA.imI = 8 / √11 from rfl, qA_D_sq]
  norm_num

theorem norm_qA_sq : ‖qA‖ ^ 2 = 75 / 11 := by
  rw [norm_sq_eq, show qA.re = 0 from rfl, show qA.imI = 8 / √11 from rfl,
    show qA.imJ = 1 from rfl, show qA.imK = 0 from rfl, qA_D_sq]
  norm_num

theorem six_norm_qA : 6 * ‖qA‖ = 5 * topSpeed qA := by
  have h1 := topSpeed_qA_sq
  have h2 := norm_qA_sq
  have h0 : 0 ≤ topSpeed qA := norm_nonneg _
  have := norm_nonneg qA
  nlinarith [sq_nonneg (6 * ‖qA‖ - 5 * topSpeed qA), sq_nonneg (6 * ‖qA‖ + 5 * topSpeed qA)]

theorem topSpeed_qA_bounds : 3.13 ≤ topSpeed qA ∧ topSpeed qA ≤ 3.14 := by
  have h1 := topSpeed_qA_sq
  have h0 : 0 ≤ topSpeed qA := norm_nonneg _
  constructor <;> nlinarith

/-- The coordinates `re`, `imI` of the exponential of an imaginary quaternion. -/
theorem exp_re_imI {q : ℍ} (hq : q.re = 0) :
    (exp q).re = Real.cos ‖q‖ ∧ (exp q).imI = Real.sin ‖q‖ / ‖q‖ * q.imI := by
  rw [Quaternion.exp_of_re_eq_zero q hq]
  constructor <;> simp [hq]

theorem cos_one_fifth_le : Real.cos (1 / 5) ≤ 0.9800834 := by
  have h := Real.cos_bound (x := 1 / 5) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at h
  have := (abs_le.1 h).2
  norm_num at this ⊢
  linarith

theorem t_bounds : 1 ≤ π / topSpeed qA ∧ π / topSpeed qA ≤ 1.004 := by
  obtain ⟨hρl, hρu⟩ := topSpeed_qA_bounds
  have hρ0 : 0 < topSpeed qA := by linarith
  have hpil := Real.pi_gt_d4
  have hpiu := Real.pi_lt_d4
  constructor
  · rw [le_div_iff₀ hρ0]; linarith
  · rw [div_le_iff₀ hρ0]; nlinarith

/-- The end point `-exp (-t A)`: `ψ = 8 / 17` and `θ ≤ 1 / 5`. -/
theorem witness_point :
    psi (-exp (-((π / topSpeed qA) • qA))) = 8 / 17 ∧
      theta (-exp (-((π / topSpeed qA) • qA))) ≤ 1 / 5 := by
  set ρ := topSpeed qA with hρ_def
  set t := π / ρ with ht_def
  have hρ0 : 0 < ρ := by linarith [topSpeed_qA_bounds.1]
  set s := ‖qA‖ with hs_def
  have hs6 : 6 * s = 5 * ρ := six_norm_qA
  set q := -(t • qA) with hq_def
  have hq0 : q.re = 0 := by simp [hq_def, show qA.re = 0 from rfl]
  have hnq : ‖q‖ = 5 * π / 6 := by
    rw [hq_def, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), ← hs_def, ht_def]
    field_simp
    linarith
  obtain ⟨hre, himI⟩ := exp_re_imI hq0
  rw [hnq] at hre himI
  have hcos : Real.cos (5 * π / 6) = -(√3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hsin : Real.sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hqI : q.imI = -(t * (8 / √11)) := by simp [hq_def, show qA.imI = 8 / √11 from rfl]
  set Yf := -exp q with hYf_def
  have hYre : Yf.re = √3 / 2 := by simp [hYf_def, hre, hcos]
  have hYimI : Yf.imI = 3 / (5 * π) * (t * (8 / √11)) := by
    simp only [hYf_def, Quaternion.imI_neg, himI, hsin, hqI]
    field_simp
    ring
  have hYimI_sq : Yf.imI ^ 2 = 16 / 75 := by
    rw [hYimI, mul_pow, mul_pow, qA_D_sq, ht_def, div_pow, div_pow]
    have : ρ ^ 2 = 108 / 11 := topSpeed_qA_sq
    rw [this]
    field_simp
    norm_num
  have hYimI_pos : 0 < Yf.imI := by rw [hYimI]; have := qA_D_pos; positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz2 : zAbs Yf ^ 2 = 289 / 300 := by
    rw [zAbs_sq, hYre, hYimI_sq, div_pow, h3]; norm_num
  have hzpos : 0 < zAbs Yf := by
    rcases (zAbs_nonneg Yf).eq_or_lt with h | h
    · rw [← h] at hz2; norm_num at hz2
    · exact h
  refine ⟨?_, ?_⟩
  · have hp0 : 0 ≤ psi Yf := div_nonneg hYimI_pos.le hzpos.le
    have hp2 : psi Yf ^ 2 = (8 / 17) ^ 2 := by
      rw [psi, div_pow, hYimI_sq, hz2]; norm_num
    exact (pow_left_inj₀ hp0 (by norm_num) two_ne_zero).1 hp2
  · have hc5 := cos_one_fifth_le
    have hc5pos : 0 < Real.cos (1 / 5) := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_gt_three]⟩
    have hle : Real.cos (1 / 5) ≤ zAbs Yf := by
      have : Real.cos (1 / 5) ^ 2 ≤ zAbs Yf ^ 2 := by rw [hz2]; nlinarith
      exact (pow_le_pow_iff_left₀ hc5pos.le hzpos.le two_ne_zero).1 this
    calc theta Yf = arccos (zAbs Yf) := rfl
      _ ≤ arccos (Real.cos (1 / 5)) := arccos_le_arccos hle
      _ = 1 / 5 := Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])

/-- The numerical inequality of the certificate. -/
theorem certificate_lt {t : ℝ} (htl : 1 ≤ t) (htu : t ≤ 1.004) :
    Real.log (Real.cos (1 / 5)) - 2 * Real.log (Real.cos ((t + 1 / 5) / 2)) < 8 / 17 := by
  set M := (t + 1 / 5) / 2 with hM_def
  have hM0 : 0 ≤ M := by rw [hM_def]; linarith
  have hMu : M ≤ 0.602 := by rw [hM_def]; linarith
  have hM2 : M ^ 2 ≤ 0.602 ^ 2 := pow_le_pow_left₀ hM0 hMu 2
  have hcM : 1 - M ^ 2 / 2 ≤ Real.cos M := Real.one_sub_sq_div_two_le_cos
  have hcMl : 0.8187 ≤ Real.cos M := by norm_num at hM2 ⊢; linarith
  have hcM2 : 0.67 ≤ Real.cos M ^ 2 := by nlinarith
  have hcMpos : 0 < Real.cos M := by linarith
  have hc5 := cos_one_fifth_le
  have hc5pos : 0 < Real.cos (1 / 5) := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_gt_three]⟩
  have hlog : Real.log (Real.cos (1 / 5)) - 2 * Real.log (Real.cos M) =
      Real.log (Real.cos (1 / 5) / Real.cos M ^ 2) := by
    rw [Real.log_div hc5pos.ne' (by positivity), Real.log_pow]; push_cast; ring
  rw [hlog]
  have hle := Real.log_le_sub_one_of_pos (x := Real.cos (1 / 5) / Real.cos M ^ 2) (by positivity)
  have hfrac : Real.cos (1 / 5) / Real.cos M ^ 2 < 1 + 8 / 17 := by
    rw [div_lt_iff₀ (by positivity)]
    norm_num at hc5 hcM2 ⊢
    linarith
  linarith

/-- The point `-exp (-t A)` is not reachable without drift at `t = π / ρ`. -/
theorem not_reachable_witness :
    ¬ Reachable 0 (π / topSpeed qA) (-exp (-((π / topSpeed qA) • qA))) := by
  rintro ⟨_, u, X, htraj, hXT⟩
  obtain ⟨htl, htu⟩ := t_bounds
  obtain ⟨hpsi, hθ⟩ := witness_point
  have hM : (π / topSpeed qA + 1 / 5) / 2 < π / 2 := by linarith [Real.pi_gt_three]
  have hbound := abs_psi_end_le htraj (θf := 1 / 5) (by norm_num) (by linarith)
    (by rw [hXT]; exact hθ) hM
  rw [hXT, hpsi, abs_of_pos (by norm_num)] at hbound
  linarith [certificate_lt htl htu]

/-- Part 2. -/
theorem movingTargetFails : MovingTargetFails := by
  have hp := pPart_qA_ne_zero
  have hρ1 := one_le_topSpeed (A := qA) rfl hp
  have hρ0 : 0 < topSpeed qA := by linarith
  set t := π / topSpeed qA with ht_def
  have ht0 : 0 < t := by positivity
  refine ⟨qA, rfl, kPart_qA_ne_zero, hp, t, ht0,
    rayMinimumTime qA rfl hp t ht0.le le_rfl, ?_⟩
  have hV : (fastDirection qA).re = 0 := (add_smul_pPart_coords qA _).1
  have hexp : exp (t • fastDirection qA) = -1 := by
    have hq0 : (t • fastDirection qA).re = 0 := by simp [hV]
    have hn : ‖t • fastDirection qA‖ = π := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, show ‖fastDirection qA‖ = topSpeed qA from rfl,
        ht_def, div_mul_cancel₀ _ hρ0.ne']
    rw [Quaternion.exp_of_re_eq_zero _ hq0, hn, Real.cos_pi, Real.sin_pi, zero_div, zero_smul,
      add_zero]
    simp
  have hc : Commute (t • qA) (-(t • qA)) := (Commute.refl _).neg_right
  let _ : NormedAlgebra ℚ ℍ := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  have hinv : exp (t • qA) * exp (-(t • qA)) = 1 := by
    rw [← exp_add_of_commute hc, add_neg_cancel, NormedSpace.exp_zero]
  have hinv' : exp (-(t • qA)) * exp (t • qA) = 1 := by
    rw [← exp_add_of_commute hc.symm, neg_add_cancel, NormedSpace.exp_zero]
  intro Y hY
  rw [hexp]
  have key : Y ≠ -exp (-(t • qA)) := by
    rintro rfl
    exact not_reachable_witness hY
  constructor
  · intro h
    apply key
    calc Y = Y * (exp (t • qA) * exp (-(t • qA))) := by rw [hinv, mul_one]
      _ = (Y * exp (t • qA)) * exp (-(t • qA)) := by rw [mul_assoc]
      _ = -exp (-(t • qA)) := by rw [h, neg_one_mul]
  · intro h
    apply key
    calc Y = (exp (-(t • qA)) * exp (t • qA)) * Y := by rw [hinv', one_mul]
      _ = exp (-(t • qA)) * (exp (t • qA) * Y) := by rw [mul_assoc]
      _ = -exp (-(t • qA)) := by rw [h, mul_neg_one]

end DriftMinTime
