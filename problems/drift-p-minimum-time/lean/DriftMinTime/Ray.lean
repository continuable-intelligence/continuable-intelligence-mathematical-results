import DriftMinTime.Trajectory

set_option autoImplicit false

/-!
# Part 1: the minimum time on the ray of `V⋆`

Every admissible velocity `A + u` has norm at most `ρ = ‖V⋆‖`; the constant control
`u = A_p / ‖A_p‖` moves along the great circle `exp (t V⋆)`, whose angle from `1` is `t ρ` up to
`t ρ = π`. The length bound of `Arc.lean` closes the argument.
-/

namespace DriftMinTime

open Set Real InnerProductGeometry NormedSpace
open scoped Quaternion

theorem norm_pPart_sq (A : ℍ) : ‖pPart A‖ ^ 2 = A.imJ ^ 2 + A.imK ^ 2 := by
  rw [norm_sq_eq]; simp [pPart]

theorem norm_kPart_sq (A : ℍ) : ‖kPart A‖ ^ 2 = A.imI ^ 2 := by
  rw [norm_sq_eq]; simp [kPart]

/-- Coordinates of `A + c A_p`. -/
theorem add_smul_pPart_coords (A : ℍ) (c : ℝ) :
    (A + c • pPart A).re = A.re ∧ (A + c • pPart A).imI = A.imI ∧
      (A + c • pPart A).imJ = A.imJ * (1 + c) ∧ (A + c • pPart A).imK = A.imK * (1 + c) := by
  have e₁ : (c • pPart A).re = c * 0 := rfl
  have e₂ : (c • pPart A).imI = c * 0 := rfl
  have e₃ : (c • pPart A).imJ = c * A.imJ := rfl
  have e₄ : (c • pPart A).imK = c * A.imK := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      e₁, e₂, e₃, e₄] <;> ring

theorem topSpeed_sq {A : ℍ} (hA : A.re = 0) (hp : pPart A ≠ 0) :
    topSpeed A ^ 2 = A.imI ^ 2 + (‖pPart A‖ + 1) ^ 2 := by
  have hn : 0 < ‖pPart A‖ := norm_pos_iff.2 hp
  have h2 := norm_pPart_sq A
  obtain ⟨h₁, h₂, h₃, h₄⟩ := add_smul_pPart_coords A ‖pPart A‖⁻¹
  rw [topSpeed, fastDirection, norm_sq_eq, h₁, h₂, h₃, h₄, hA]
  field_simp
  linear_combination -(‖pPart A‖ + 1) ^ 2 * h2

theorem one_le_topSpeed {A : ℍ} (hA : A.re = 0) (hp : pPart A ≠ 0) : 1 ≤ topSpeed A := by
  have h := topSpeed_sq hA hp
  have hn := norm_nonneg (pPart A)
  have h0 : 0 ≤ topSpeed A := norm_nonneg _
  nlinarith [sq_nonneg A.imI]

/-- Every admissible velocity has norm at most `ρ`. -/
theorem norm_add_le_topSpeed {A u : ℍ} (hA : A.re = 0) (hp : pPart A ≠ 0) (hu : u ∈ pSpace)
    (hu1 : ‖u‖ ≤ 1) : ‖A + u‖ ≤ topSpeed A := by
  have hT := topSpeed_sq hA hp
  have h2 := norm_pPart_sq A
  have hn := norm_nonneg (pPart A)
  have hu2 := norm_sq_eq u
  rw [hu.1, hu.2] at hu2
  have hu2' : u.imJ ^ 2 + u.imK ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hdot : A.imJ * u.imJ + A.imK * u.imK ≤ ‖pPart A‖ := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (A.imJ * u.imK - A.imK * u.imJ)]
  have hsq : ‖A + u‖ ^ 2 ≤ topSpeed A ^ 2 := by
    rw [norm_sq_eq, hT]
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      hA, hu.1, hu.2, add_zero]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- The real part of `exp (t V)` for imaginary `V` and `t ≥ 0`. -/
theorem re_exp_smul {V : ℍ} (hV : V.re = 0) {t : ℝ} (ht : 0 ≤ t) :
    (exp (t • V)).re = Real.cos (t * ‖V‖) := by
  have h0 : (t • V).re = 0 := by simp [hV]
  rw [Quaternion.exp_of_re_eq_zero _ h0]
  simp [hV, norm_smul, abs_of_nonneg ht]

/-- The constant control `A_p / ‖A_p‖` reaches `exp (t V⋆)` at time `t`. -/
theorem reachable_ray {A : ℍ} (hp : pPart A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Reachable A t (exp (t • fastDirection A)) := by
  have hn : 0 < ‖pPart A‖ := norm_pos_iff.2 hp
  refine ⟨ht, fun _ => ‖pPart A‖⁻¹ • pPart A, fun s => exp (s • fastDirection A),
    ⟨continuousOn_const, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro s _
    exact ⟨show ‖pPart A‖⁻¹ * 0 = 0 by ring, show ‖pPart A‖⁻¹ * 0 = 0 by ring⟩
  · intro s _
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · simp
  · intro s _
    exact (hasDerivAt_exp_smul_const (fastDirection A) s).hasDerivWithinAt

/-- Part 1. -/
theorem rayMinimumTime : RayMinimumTime := by
  intro A hA hp t ht htπ
  have hρ1 := one_le_topSpeed hA hp
  have hρ0 : 0 < topSpeed A := by linarith
  have htρ : t * topSpeed A ≤ π := by rwa [le_div_iff₀ hρ0] at htπ
  have hV : (fastDirection A).re = 0 := (add_smul_pPart_coords A _).1.trans hA
  refine ⟨reachable_ray hp ht, ?_⟩
  rintro T ⟨hT, u, X, htraj, hXT⟩
  have hspeed : ∀ s ∈ Icc 0 T, ‖A + u s‖ ≤ topSpeed A := fun s hs =>
    norm_add_le_topSpeed hA hp (htraj.control_mem s hs) (htraj.control_norm s hs)
  have hang := htraj.angle_le hA hspeed le_rfl hT le_rfl
  have hunit : ‖X T‖ = 1 := htraj.norm_eq_one hA T ⟨hT, le_rfl⟩
  rw [htraj.start, angle_one_eq_arccos hunit, hXT, re_exp_smul hV ht] at hang
  rw [show ‖fastDirection A‖ = topSpeed A from rfl,
    Real.arccos_cos (by positivity) htρ] at hang
  nlinarith

end DriftMinTime
