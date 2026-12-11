import TriangularLimit.Statement

set_option autoImplicit false

/-!
# The number `β₂`
-/

namespace TriangularLimit

open Matrix
open scoped Matrix.Norms.L2Operator

section Compress

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The norm of the principal submatrix is the norm of `P_S A P_S`, where `P_S` is the diagonal
projection with range the coordinates in `S`. -/
theorem norm_compress (A : Matrix ι ι ℂ) (S : Finset ι) :
    ‖compress A S‖ = ‖diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) * A *
      diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)‖ := by
  set D : Matrix ι ι ℂ := diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) with hD
  set V : Matrix ι S ℂ := (1 : Matrix ι ι ℂ).submatrix id (fun i : S => (i : ι)) with hV
  have hVV : Vᴴ * V = 1 := by
    have h1 : Vᴴ = (1 : Matrix ι ι ℂ).submatrix (fun i : S => (i : ι)) id := by
      rw [hV, conjTranspose_submatrix, conjTranspose_one]
    have h2 : Vᴴ * V = (1 * 1 : Matrix ι ι ℂ).submatrix (fun i : S => (i : ι))
        fun i : S => (i : ι) := by
      rw [h1]
      rfl
    rw [h2, mul_one, submatrix_one _ Subtype.val_injective]
  have hVD : V * Vᴴ = D := by
    ext i j
    rw [mul_apply, hD, diagonal_apply]
    simp only [hV, conjTranspose_apply, submatrix_apply, id, one_apply, RCLike.star_def]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : S)]
      · by_cases hij : i = j
        · simp [hij, hij ▸ hi]
        · simp [hij, Ne.symm hij]
      · intro b _ hb
        have : i ≠ b := fun h => hb (Subtype.ext h.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro b _
        have : i ≠ b := fun h => hi (h ▸ b.2)
        simp [this]
  have hc : compress A S = Vᴴ * A * V := by
    ext i j
    simp [hV, compress, mul_apply, one_apply]
  have hV1 : ‖V‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self V
    rw [hVV] at h1
    have h2 : ‖(1 : Matrix S S ℂ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp
    nlinarith [norm_nonneg V]
  have hV1' : ‖Vᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hbound : ∀ {κ μ : Type _} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      (X : Matrix κ μ ℂ) (Y : Matrix μ μ ℂ) (Z : Matrix μ κ ℂ), ‖X‖ ≤ 1 → ‖Z‖ ≤ 1 →
      ‖X * Y * Z‖ ≤ ‖Y‖ := by
    intro κ μ _ _ _ _ X Y Z hX hZ
    calc ‖X * Y * Z‖ ≤ ‖X * Y‖ * ‖Z‖ := l2_opNorm_mul _ _
      _ ≤ ‖X * Y‖ * 1 := by gcongr
      _ ≤ ‖X‖ * ‖Y‖ := by rw [mul_one]; exact l2_opNorm_mul _ _
      _ ≤ 1 * ‖Y‖ := by gcongr
      _ = ‖Y‖ := one_mul _
  apply le_antisymm
  · have h1 : compress A S = Vᴴ * (D * A * D) * V := by
      rw [hc, ← hVD]
      have : Vᴴ * (V * Vᴴ * A * (V * Vᴴ)) * V = (Vᴴ * V) * (Vᴴ * A * V) * (Vᴴ * V) := by
        simp only [Matrix.mul_assoc]
      rw [this, hVV, one_mul, mul_one]
    rw [h1]
    exact hbound _ _ _ hV1' hV1
  · have h1 : D * A * D = V * compress A S * Vᴴ := by
      rw [hc, ← hVD]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact hbound _ _ _ hV1 hV1'

/-- Compressions do not increase the norm. -/
theorem norm_compress_le (A : Matrix ι ι ℂ) (S : Finset ι) : ‖compress A S‖ ≤ ‖A‖ := by
  rw [norm_compress]
  set D : Matrix ι ι ℂ := diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)
  have hD1 : ‖D‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    split_ifs <;> simp
  calc ‖D * A * D‖ ≤ ‖D * A‖ * ‖D‖ := l2_opNorm_mul _ _
    _ ≤ ‖D * A‖ * 1 := by gcongr
    _ ≤ ‖D‖ * ‖A‖ := by rw [mul_one]; exact l2_opNorm_mul _ _
    _ ≤ 1 * ‖A‖ := by gcongr
    _ = ‖A‖ := one_mul _

/-- The compression to all the coordinates has the norm of the matrix. -/
theorem norm_compress_univ (A : Matrix ι ι ℂ) : ‖compress A Finset.univ‖ = ‖A‖ := by
  rw [norm_compress]
  simp

end Compress

variable {n : ℕ}

/-- The minimum in the definition of `β₂` is attained. -/
theorem exists_beta₂_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ S : Finset (Fin n), beta₂ A = max ‖compress A S‖ ‖compress A Sᶜ‖ / ‖A‖ := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun S : Finset (Fin n) => max ‖compress A S‖ ‖compress A Sᶜ‖)
  exact ⟨S, by rw [beta₂, hS]⟩

/-- `β₂` is a lower bound for all the partitions. -/
theorem beta₂_le (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    beta₂ A ≤ max ‖compress A S‖ ‖compress A Sᶜ‖ / ‖A‖ := by
  unfold beta₂
  gcongr
  exact Finset.inf'_le _ (Finset.mem_univ S)

theorem beta₂_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ beta₂ A := by
  obtain ⟨S, hS⟩ := exists_beta₂_eq A
  rw [hS]
  positivity

theorem beta₂_le_one (A : Matrix (Fin n) (Fin n) ℂ) : beta₂ A ≤ 1 := by
  refine (beta₂_le A Finset.univ).trans (div_le_one_of_le₀ ?_ (norm_nonneg A))
  exact max_le (norm_compress_le _ _) (norm_compress_le _ _)

end TriangularLimit
