import Mathlib

set_option autoImplicit false

/-!
# Quadratic forms behind the formula of Mo and Murray

For `A : Matrix k n ℝ` and `B : Matrix k p ℝ` with `B Bᵀ` invertible put
`M = Aᵀ (B Bᵀ)⁻¹ A`. A pair with `A z = B v` satisfies `zᵀ M z ≤ vᵀ v`, because
`Bᵀ (B Bᵀ)⁻¹ B` is an orthogonal projection; the minimum-norm solution
`v = Bᵀ (B Bᵀ)⁻¹ A z` of `B v = A z` attains `vᵀ v = zᵀ M z`.

For a positive definite `P` with eigenvalues `μ j`, `zᵀ z ≤ c · zᵀ P⁻¹ z` whenever every `μ j ≤ c`,
and the spectral radius of `P` is its largest eigenvalue.
-/

namespace AdversarialRadius

open Matrix
open scoped ENNReal

section Projection

variable {k n p : Type*} [Fintype k] [DecidableEq k] [Fintype n] [Fintype p]

theorem dotProduct_self_nonneg' (x : p → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- The projection inequality: `(B v)ᵀ (B Bᵀ)⁻¹ (B v) ≤ vᵀ v`. -/
theorem proj_le (B : Matrix k p ℝ) (hF : IsUnit (B * Bᵀ).det) (v : p → ℝ) :
    (B *ᵥ v) ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ v)) ≤ v ⬝ᵥ v := by
  set w := (B * Bᵀ)⁻¹ *ᵥ (B *ᵥ v)
  set q := Bᵀ *ᵥ w
  have h1 : (B *ᵥ v) ⬝ᵥ w = v ⬝ᵥ q := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have h2 : q ⬝ᵥ q = v ⬝ᵥ q := by
    have hFw : (B * Bᵀ) *ᵥ w = B *ᵥ v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hF, one_mulVec]
    rw [← h1]
    calc q ⬝ᵥ q = w ⬝ᵥ ((B * Bᵀ) *ᵥ w) := by
          rw [← mulVec_mulVec, dotProduct_mulVec w B, ← mulVec_transpose]
      _ = (B *ᵥ v) ⬝ᵥ w := by rw [hFw, dotProduct_comm]
  have h3 := dotProduct_self_nonneg' (v - q)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm q v] at h3
  rw [h1]
  linarith

variable (A : Matrix k n ℝ) (B : Matrix k p ℝ)

/-- A pair with `A z = B v` bounds the quadratic form of `Aᵀ (B Bᵀ)⁻¹ A` by `vᵀ v`. -/
theorem quad_le_of_eq (hF : IsUnit (B * Bᵀ).det) {z : n → ℝ} {v : p → ℝ}
    (h : A *ᵥ z = B *ᵥ v) :
    z ⬝ᵥ ((Aᵀ * (B * Bᵀ)⁻¹ * A) *ᵥ z) ≤ v ⬝ᵥ v := by
  have : z ⬝ᵥ ((Aᵀ * (B * Bᵀ)⁻¹ * A) *ᵥ z) =
      (A *ᵥ z) ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ (A *ᵥ z)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [this, h]
  exact proj_le B hF v

/-- The minimum-norm solution `v = Bᵀ (B Bᵀ)⁻¹ A z` of `B v = A z` has `vᵀ v = zᵀ M z`. -/
theorem eq_of_minNorm (hF : IsUnit (B * Bᵀ).det) (z : n → ℝ) :
    A *ᵥ z = B *ᵥ (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (A *ᵥ z))) ∧
      (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (A *ᵥ z))) ⬝ᵥ (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (A *ᵥ z))) =
        z ⬝ᵥ ((Aᵀ * (B * Bᵀ)⁻¹ * A) *ᵥ z) := by
  constructor
  · rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hF, one_mulVec]
  · set w := (B * Bᵀ)⁻¹ *ᵥ (A *ᵥ z)
    have e1 : (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ (A *ᵥ z) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec]
      simp only [w]
      rw [mulVec_mulVec (M := B * Bᵀ), mul_nonsing_inv _ hF, one_mulVec, dotProduct_comm]
    rw [e1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose,
      dotProduct_comm]

end Projection

section Eigen

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral radius of a symmetric matrix through its eigenvalues. -/
theorem spectralRadius_eq_iSup {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    spectralRadius ℝ P = ⨆ j, (‖hP.eigenvalues j‖₊ : ℝ≥0∞) := by
  rw [spectralRadius, hP.spectrum_real_eq_range_eigenvalues, iSup_range]

/-- The spectral radius of a positive definite matrix is its largest eigenvalue. -/
theorem spectralRadius_eq_eigenvalue {P : Matrix n n ℝ} (hP : P.PosDef) {j₀ : n}
    (hj₀ : ∀ j, hP.1.eigenvalues j ≤ hP.1.eigenvalues j₀) :
    spectralRadius ℝ P = ENNReal.ofReal (hP.1.eigenvalues j₀) := by
  rw [spectralRadius_eq_iSup hP.1]
  have h : ∀ j, (‖hP.1.eigenvalues j‖₊ : ℝ≥0∞) = ENNReal.ofReal (hP.1.eigenvalues j) :=
    fun j => by
      rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_of_nonneg (hP.eigenvalues_pos j).le]
  simp_rw [h]
  exact le_antisymm (iSup_le fun j => ENNReal.ofReal_le_ofReal (hj₀ j))
    (le_iSup_of_le j₀ le_rfl)

/-- Without indices the spectral radius is zero. -/
theorem spectralRadius_of_isEmpty [IsEmpty n] {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    spectralRadius ℝ P = 0 := by
  rw [spectralRadius_eq_iSup hP, iSup_of_empty, bot_eq_zero]

/-- Parseval in an eigenbasis. -/
theorem sum_dotProduct_eigenvectorBasis {P : Matrix n n ℝ} (hP : P.IsHermitian)
    (x y : n → ℝ) :
    ∑ j, (x ⬝ᵥ ⇑(hP.eigenvectorBasis j)) * (⇑(hP.eigenvectorBasis j) ⬝ᵥ y) = x ⬝ᵥ y := by
  have := hP.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this

/-- The eigenvectors of `P` are eigenvectors of `P⁻¹`. -/
theorem inv_mulVec_eigenvectorBasis {P : Matrix n n ℝ} (hP : P.PosDef) (j : n) :
    P⁻¹ *ᵥ ⇑(hP.1.eigenvectorBasis j) =
      (hP.1.eigenvalues j)⁻¹ • ⇑(hP.1.eigenvectorBasis j) := by
  have h := hP.1.mulVec_eigenvectorBasis j
  have hu : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP.isUnit
  have hμ := (hP.eigenvalues_pos j).ne'
  calc P⁻¹ *ᵥ ⇑(hP.1.eigenvectorBasis j)
      = P⁻¹ *ᵥ ((hP.1.eigenvalues j)⁻¹ • (P *ᵥ ⇑(hP.1.eigenvectorBasis j))) := by
        rw [h, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = _ := by rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- `zᵀ z ≤ c · zᵀ P⁻¹ z` when `c` bounds the eigenvalues of the positive definite `P`. -/
theorem dotProduct_le_mul_inv {P : Matrix n n ℝ} (hP : P.PosDef) {c : ℝ}
    (hc : ∀ j, hP.1.eigenvalues j ≤ c) (z : n → ℝ) :
    z ⬝ᵥ z ≤ c * (z ⬝ᵥ (P⁻¹ *ᵥ z)) := by
  set b := hP.1.eigenvectorBasis
  set μ := hP.1.eigenvalues
  have hμ : ∀ j, 0 < μ j := hP.eigenvalues_pos
  have hsymm : (P⁻¹)ᵀ = P⁻¹ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hP.inv.1.eq
  have key : ∀ j, ⇑(b j) ⬝ᵥ (P⁻¹ *ᵥ z) = (μ j)⁻¹ * (z ⬝ᵥ ⇑(b j)) := by
    intro j
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, inv_mulVec_eigenvectorBasis hP j,
      smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have e1 := sum_dotProduct_eigenvectorBasis hP.1 z z
  have e2 := sum_dotProduct_eigenvectorBasis hP.1 z (P⁻¹ *ᵥ z)
  rw [← e1, ← e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [key j, dotProduct_comm (⇑(b j)) z]
  have h0 : 0 ≤ (μ j)⁻¹ * (z ⬝ᵥ ⇑(b j) * (z ⬝ᵥ ⇑(b j))) :=
    mul_nonneg (inv_nonneg.2 (hμ j).le) (mul_self_nonneg _)
  calc z ⬝ᵥ ⇑(b j) * (z ⬝ᵥ ⇑(b j))
      = μ j * ((μ j)⁻¹ * (z ⬝ᵥ ⇑(b j) * (z ⬝ᵥ ⇑(b j)))) := by
        rw [← mul_assoc, mul_inv_cancel₀ (hμ j).ne', one_mul]
    _ ≤ c * ((μ j)⁻¹ * (z ⬝ᵥ ⇑(b j) * (z ⬝ᵥ ⇑(b j)))) :=
        mul_le_mul_of_nonneg_right (hc j) h0
    _ = c * (z ⬝ᵥ ⇑(b j) * ((μ j)⁻¹ * (z ⬝ᵥ ⇑(b j)))) := by ring

/-- The eigenvectors have norm one. -/
theorem eigenvectorBasis_dotProduct_self {P : Matrix n n ℝ} (hP : P.IsHermitian) (j : n) :
    ⇑(hP.eigenvectorBasis j) ⬝ᵥ ⇑(hP.eigenvectorBasis j) = 1 := by
  have h := hP.eigenvectorBasis.orthonormal.1 j
  have h2 : inner ℝ (hP.eigenvectorBasis j) (hP.eigenvectorBasis j) = 1 := by
    rw [real_inner_self_eq_norm_sq, h, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h2
  exact h2

end Eigen

end AdversarialRadius
