import NuclearBiasDimension.GradLimit

set_option autoImplicit false

/-!
# Symmetric matrices of size two
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

/-- The vector turned by a right angle. -/
def perp (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![-z 1, z 0]

/-- The quadratic form. -/
def qf (B : Mat 2) (z : Fin 2 → ℝ) : ℝ := z ⬝ᵥ (B *ᵥ z)

theorem qf_eq (B : Mat 2) (z : Fin 2 → ℝ) :
    qf B z = B 0 0 * z 0 ^ 2 + (B 0 1 + B 1 0) * (z 0 * z 1) + B 1 1 * z 1 ^ 2 := by
  simp [qf, dotProduct, mulVec, Fin.sum_univ_two]; ring

theorem dot_eq (z w : Fin 2 → ℝ) : z ⬝ᵥ w = z 0 * w 0 + z 1 * w 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem perp_zero (z : Fin 2 → ℝ) : perp z 0 = -z 1 := rfl

theorem perp_one (z : Fin 2 → ℝ) : perp z 1 = z 0 := rfl

theorem perp_ne_zero {z : Fin 2 → ℝ} (hz : z ≠ 0) : perp z ≠ 0 := by
  intro h
  apply hz
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [perp_zero, Pi.zero_apply] at h0
  rw [perp_one, Pi.zero_apply] at h1
  ext i
  fin_cases i
  · exact h1
  · simpa using h0

theorem dot_self_pos {z : Fin 2 → ℝ} (hz : z ≠ 0) : 0 < z 0 ^ 2 + z 1 ^ 2 := by
  have h : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (by ext i; fin_cases i; exacts [hcon.1, hcon.2])
  rcases h with h | h <;> positivity

theorem symm_entry {B : Mat 2} (hB : B.IsSymm) : B 1 0 = B 0 1 := hB.apply 0 1

/-- A symmetric matrix that kills a nonzero vector is a multiple of a projection. -/
theorem eq_smul_of_mulVec {B : Mat 2} (hB : B.IsSymm) {z : Fin 2 → ℝ} (hz : z ≠ 0)
    (h : B *ᵥ z = 0) : ∃ ν : ℝ, B = ν • vecMulVec (perp z) (perp z) := by
  have hz2 := dot_self_pos hz
  have e0 : B 0 0 * z 0 + B 0 1 * z 1 = 0 := by
    have := congrFun h 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have e1 : B 0 1 * z 0 + B 1 1 * z 1 = 0 := by
    have := congrFun h 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two, symm_entry hB] using this
  refine ⟨(B 0 0 + B 1 1) / (z 0 ^ 2 + z 1 ^ 2), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMulVec_apply, perp_zero, perp_one, symm_entry hB] <;> field_simp
  · linear_combination z 0 * e0 - z 1 * e1
  · linear_combination z 1 * e0 + z 0 * e1
  · linear_combination z 1 * e0 + z 0 * e1
  · linear_combination z 1 * e1 - z 0 * e0

theorem eq_smul_perp {B : Mat 2} (hB : B.IsSymm) {z : Fin 2 → ℝ} (hz : z ≠ 0)
    (h : B *ᵥ perp z = 0) : ∃ ν : ℝ, B = ν • vecMulVec z z := by
  obtain ⟨ν, hν⟩ := eq_smul_of_mulVec hB (perp_ne_zero hz) h
  refine ⟨ν, ?_⟩
  rw [hν]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, perp_zero, perp_one]

theorem qf_vecMulVec (z w : Fin 2 → ℝ) : qf (vecMulVec z z) w = (z ⬝ᵥ w) ^ 2 := by
  rw [qf_eq, dot_eq]
  simp [vecMulVec_apply]; ring

theorem qf_add_smul (B D : Mat 2) (τ : ℝ) (w : Fin 2 → ℝ) :
    qf (B + τ • D) w = qf B w + τ * qf D w := by
  simp only [qf_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem qf_smul (B : Mat 2) (τ : ℝ) (w : Fin 2 → ℝ) : qf (τ • B) w = τ * qf B w := by
  simp only [qf_eq, Matrix.smul_apply, smul_eq_mul]; ring

theorem dot_perp (z : Fin 2 → ℝ) : z ⬝ᵥ perp z = 0 := by
  rw [dot_eq, perp_zero, perp_one]; ring

theorem posSemidef_qf {B : Mat 2} (hB : B.PosSemidef) (w : Fin 2 → ℝ) : 0 ≤ qf B w := by
  simpa [qf] using hB.dotProduct_mulVec_nonneg w

theorem posSemidef_kernel {B : Mat 2} (hB : B.PosSemidef) {w : Fin 2 → ℝ} (h : qf B w = 0) :
    B *ᵥ w = 0 :=
  (hB.dotProduct_mulVec_zero_iff w).1 (by simpa [qf] using h)

theorem posSemidef_symm {n : ℕ} {B : Mat n} (hB : B.PosSemidef) : B.IsSymm := by
  have := hB.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem posSemidef_of_qf {B : Mat 2} (hB : B.IsSymm) (h : ∀ w, 0 ≤ qf B w) : B.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => by simpa [qf] using h w
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hB.eq]

/-! ## Orthogonal eigenvectors -/

/-- A symmetric matrix of size two has a unit eigenvector for its largest eigenvalue. -/
theorem exists_eig {B : Mat 2} (hB : B.IsSymm) : ∃ (e : Fin 2 → ℝ) (μ₁ μ₂ : ℝ),
    e ⬝ᵥ e = 1 ∧ μ₂ ≤ μ₁ ∧ B = μ₁ • vecMulVec e e + μ₂ • vecMulVec (perp e) (perp e) := by
  set a := B 0 0 with ha
  set b := B 0 1 with hb
  set c := B 1 1 with hc
  set D := √((a - c) ^ 2 / 4 + b ^ 2) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = (a - c) ^ 2 / 4 + b ^ 2 := Real.sq_sqrt (by positivity)
  set μ₁ := (a + c) / 2 + D with hμ1
  set μ₂ := (a + c) / 2 - D with hμ2
  have hdet : (B - μ₁ • (1 : Mat 2)).det = 0 := by
    rw [det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Ne,
      Fin.zero_eq_one_iff,
      OfNat.ofNat_ne_one, not_false_eq_true, one_apply_ne, Fin.one_eq_zero_iff, mul_zero, sub_zero,
      symm_entry hB]
    rw [← ha, ← hb, ← hc, hμ1]
    nlinarith
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hw2 := dot_self_pos hw0
  set ℓ := √(w 0 ^ 2 + w 1 ^ 2) with hℓ
  have hℓ0 : 0 < ℓ := Real.sqrt_pos.2 hw2
  have hℓ2 : ℓ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt hw2.le
  have f0 : (a - μ₁) * w 0 + b * w 1 = 0 := by
    have := congrFun hw 0
    simpa [mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply] using this
  have f1 : b * w 0 + (c - μ₁) * w 1 = 0 := by
    have := congrFun hw 1
    simpa [mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, symm_entry hB] using this
  refine ⟨![w 0 / ℓ, w 1 / ℓ], μ₁, μ₂, ?_, by linarith, ?_⟩
  · rw [dot_eq]
    simp only [cons_val_zero, cons_val_one]
    field_simp
    rw [hℓ2]
  · have g0 : a * (w 0 ^ 2 + w 1 ^ 2) = μ₁ * w 0 ^ 2 + μ₂ * w 1 ^ 2 := by
      have : μ₂ = a + c - μ₁ := by rw [hμ1, hμ2]; ring
      rw [this]
      linear_combination w 0 * f0 - w 1 * f1
    have g1 : b * (w 0 ^ 2 + w 1 ^ 2) = (μ₁ - μ₂) * (w 0 * w 1) := by
      have : μ₂ = a + c - μ₁ := by rw [hμ1, hμ2]; ring
      rw [this]
      linear_combination w 1 * f0 + w 0 * f1
    have g2 : c * (w 0 ^ 2 + w 1 ^ 2) = μ₁ * w 1 ^ 2 + μ₂ * w 0 ^ 2 := by
      have : μ₂ = a + c - μ₁ := by rw [hμ1, hμ2]; ring
      rw [this]
      linear_combination w 1 * f1 - w 0 * f0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vecMulVec_apply, perp_zero, perp_one, symm_entry hB] <;>
      simp only [← ha, ← hb, ← hc] <;> field_simp <;> rw [hℓ2]
    · linarith
    · linarith
    · linarith
    · linarith

end NuclearBiasDimension
