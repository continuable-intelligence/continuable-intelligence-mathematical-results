import SectorialProduct.Sector

set_option autoImplicit false

/-!
# Simultaneous triangularization by congruence

For sectorial `A` and `B` there is an invertible `X` such that `X * A * Xᴴ` and `X⁻ᴴ * B * X⁻¹` are
both upper triangular. The products `A * B` and `Re A * Re B` are then replaced by similar matrices.
-/

namespace SectorialProduct

open Matrix Real
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {α β : ℝ}

lemma form_congr (A X : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (X * A * Xᴴ) *ᵥ x = star (Xᴴ *ᵥ x) ⬝ᵥ A *ᵥ (Xᴴ *ᵥ x) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

lemma Sector.congr {A X Y : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A) (h : X * Y = 1) :
    Sector α (X * A * Xᴴ) := by
  intro x hx
  rw [form_congr]
  refine hA _ fun h0 => hx ?_
  have h1 : Yᴴ * Xᴴ = 1 := by rw [← conjTranspose_mul, h, conjTranspose_one]
  rw [← one_mulVec x, ← h1, ← mulVec_mulVec, h0, mulVec_zero]

lemma hermitianPart_congr (A X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPart (X * A * Xᴴ) = X * hermitianPart A * Xᴴ := by
  rw [hermitianPart, hermitianPart, mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc X Aᴴ]

lemma Sector.diag_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A) (i : Fin n) :
    0 < (A i i).re := by
  have h := hA (Pi.single i 1) (by
    intro h
    have := congrFun h i
    simp at this)
  simpa using h.1

/-- The elementary matrix with first row `(1, r)`. -/
def rowMatrix (r : Fin n → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  of fun i j => Fin.cases (Fin.cases 1 r j)
    (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i

lemma rowMatrix_mul (r : Fin n → ℂ) : rowMatrix r * rowMatrix (fun i => -r i) = 1 := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [rowMatrix]
  · simp [rowMatrix, one_apply, (Fin.succ_ne_zero j').symm]
  · simp [rowMatrix, one_apply]
  · simp [rowMatrix, one_apply]

lemma border_mul (V W : Matrix (Fin n) (Fin n) ℂ) : border V * border W = border (V * W) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [border]
  · simp [border]
  · simp [border]
  · simp [border, mul_apply]

lemma border_conjTranspose (V : Matrix (Fin n) (Fin n) ℂ) : (border V)ᴴ = border Vᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [border]
  · simp [border]
  · simp [border]
  · simp [border]

lemma border_one : border (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [border]
  · simp [border, one_apply, (Fin.succ_ne_zero j').symm]
  · simp [border, one_apply]
  · simp [border, one_apply]

/-- One step: the first columns of both matrices vanish below the diagonal. -/
lemma exists_congr_column {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hB : Sector β B) :
    ∃ X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, X * Y = 1 ∧
      (∀ i : Fin n, (X * A * Xᴴ) i.succ 0 = 0) ∧ ∀ i : Fin n, (Yᴴ * B * Y) i.succ 0 = 0 := by
  obtain ⟨U, hU, hM⟩ := exists_unitary_column (A * B)
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  set A' := Uᴴ * A * U
  set B' := Uᴴ * B * U
  have hAB : A' * B' = Uᴴ * (A * B) * U := by
    rw [show A' * B' = Uᴴ * A * (U * Uᴴ) * B * U by simp only [A', B', Matrix.mul_assoc], hU',
      Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hB' : Sector β B' := by
    have := hB.congr (X := Uᴴ) (Y := U) hU
    rwa [conjTranspose_conjTranspose] at this
  have hb : B' 0 0 ≠ 0 := by
    intro h
    have := hB'.diag_pos 0
    rw [h] at this
    simp at this
  set r : Fin n → ℂ := fun j => star (B' j.succ 0 / B' 0 0)
  have hE : ∀ i, (rowMatrix r)ᴴ i 0 = B' i 0 / B' 0 0 := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [rowMatrix, div_self hb]
    · simp [rowMatrix, r]
  have hE2 : ∀ i, rowMatrix (fun i => -r i) i 0 = if i = 0 then 1 else 0 := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [rowMatrix]
    · simp [rowMatrix]
  refine ⟨rowMatrix r * Uᴴ, U * rowMatrix (fun i => -r i), ?_, fun i => ?_, fun i => ?_⟩
  · rw [show rowMatrix r * Uᴴ * (U * rowMatrix fun i => -r i) =
      rowMatrix r * (Uᴴ * U) * rowMatrix fun i => -r i by simp only [Matrix.mul_assoc], hU,
      Matrix.mul_one, rowMatrix_mul]
  · have h1 : rowMatrix r * Uᴴ * A * (rowMatrix r * Uᴴ)ᴴ =
        rowMatrix r * (A' * (rowMatrix r)ᴴ) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [A', Matrix.mul_assoc]
    have h2 : ∀ k : Fin n, (A' * (rowMatrix r)ᴴ) k.succ 0 = 0 := by
      intro k
      have h3 := hM k
      rw [← hAB, mul_apply] at h3
      rw [mul_apply]
      simp only [hE]
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      rw [h3, zero_mul]
    have e1 : rowMatrix r i.succ 0 = 0 := rfl
    have e2 : ∀ k : Fin n, rowMatrix r i.succ k.succ = if i = k then 1 else 0 := fun _ => rfl
    rw [h1, mul_apply, Fin.sum_univ_succ, e1]
    simp [e2, h2]
  · have h1 : (U * rowMatrix fun i => -r i)ᴴ * B * (U * rowMatrix fun i => -r i) =
        (rowMatrix fun i => -r i)ᴴ * (B' * rowMatrix fun i => -r i) := by
      rw [conjTranspose_mul]
      simp only [B', Matrix.mul_assoc]
    have h2 : ∀ k, (B' * rowMatrix fun i => -r i) k 0 = B' k 0 := by
      intro k
      rw [mul_apply]
      simp [hE2]
    rw [h1, mul_apply, Fin.sum_univ_succ]
    simp only [h2]
    simp [rowMatrix, r, div_mul_cancel₀ _ hb]

lemma sector_submatrix_succ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : Sector α A) :
    Sector α (A.submatrix Fin.succ Fin.succ) := by
  intro x hx
  have h := hA (Fin.cons 0 x) (by
    intro h0
    refine hx (funext fun i => ?_)
    simpa using congrFun h0 i.succ)
  have e : star (Fin.cons 0 x : Fin (n + 1) → ℂ) ⬝ᵥ A *ᵥ (Fin.cons 0 x : Fin (n + 1) → ℂ) =
      star x ⬝ᵥ A.submatrix Fin.succ Fin.succ *ᵥ x := by
    simp [dotProduct, mulVec, Fin.sum_univ_succ]
  rwa [e] at h

lemma border_congr_column {N V : Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : ∀ i : Fin n, A i.succ 0 = 0)
    (h : ∀ i j, j < i → (N * A.submatrix Fin.succ Fin.succ * V) i j = 0) :
    ∀ i j, j < i → (border N * A * border V) i j = 0 := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · intro h
    exact absurd h (Fin.not_lt_zero j)
  · refine Fin.cases (fun _ => ?_) (fun j' hj => ?_) j
    · rw [mul_apply, Fin.sum_univ_succ]
      simp [border, mul_apply, Fin.sum_univ_succ, hA]
    · have h := h i' j' (Fin.succ_lt_succ_iff.mp hj)
      rw [mul_apply] at h
      simp only [mul_apply, submatrix_apply] at h
      rw [mul_apply, Fin.sum_univ_succ]
      simpa [border, mul_apply, Fin.sum_univ_succ] using h

/-- Two sectorial matrices become upper triangular under `A ↦ X * A * Xᴴ` and
`B ↦ X⁻ᴴ * B * X⁻¹`. -/
theorem exists_congr_upperTriangular (n : ℕ) {A B : Matrix (Fin n) (Fin n) ℂ} (hA : Sector α A)
    (hB : Sector β B) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, X * Y = 1 ∧ (∀ i j, j < i → (X * A * Xᴴ) i j = 0) ∧
      ∀ i j, j < i → (Yᴴ * B * Y) i j = 0 := by
  induction n with
  | zero => exact ⟨1, 1, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨X, Y, hXY, hA0, hB0⟩ := exists_congr_column (A := A) hB
    have hYX : Yᴴ * Xᴴ = 1 := by rw [← conjTranspose_mul, hXY, conjTranspose_one]
    have hA1 := hA.congr hXY
    have hB1 := hB.congr (X := Yᴴ) hYX
    rw [conjTranspose_conjTranspose] at hB1
    obtain ⟨V, W, hVW, hA2, hB2⟩ := ih (sector_submatrix_succ hA1) (sector_submatrix_succ hB1)
    refine ⟨border V * X, Y * border W, ?_, ?_, ?_⟩
    · rw [show border V * X * (Y * border W) = border V * (X * Y) * border W by
        simp only [Matrix.mul_assoc], hXY, Matrix.mul_one, border_mul, hVW, border_one]
    · rw [show border V * X * A * (border V * X)ᴴ = border V * (X * A * Xᴴ) * border Vᴴ by
        rw [conjTranspose_mul, border_conjTranspose]
        simp only [Matrix.mul_assoc]]
      exact border_congr_column hA0 hA2
    · rw [show (Y * border W)ᴴ * B * (Y * border W) = border Wᴴ * (Yᴴ * B * Y) * border W by
        rw [conjTranspose_mul, border_conjTranspose]
        simp only [Matrix.mul_assoc]]
      exact border_congr_column hB0 hB2

end SectorialProduct
