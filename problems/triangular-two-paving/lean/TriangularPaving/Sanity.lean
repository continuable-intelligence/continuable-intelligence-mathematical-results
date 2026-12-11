import TriangularPaving.Main

set_option autoImplicit false

/-!
# Checks of the definitions

* `norm_compress`, `norm_compress_le`: the compressions.
* `exists_beta₂_eq`, `beta₂_le`, `beta₂_nonneg`, `beta₂_le_one`: the number `β₂`.
* `sSup_beta₂_lt_one`: the form with the supremum over the class.
* `beta₂_cyclicShift`: for the cyclic shift of order three, a zero-diagonal matrix which is not
  triangular, `β₂ = 1`.
* `exists_paving_acyclic`: the form for matrices whose entries follow the order of a height.
* `exists_triangular`, `statement_witness`: the class is inhabited.
-/

namespace TriangularPaving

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

/-- The trivial partitions, with an empty block, are never better than the others: whether they are
allowed does not matter for the class of the question. -/
theorem nontrivial_of_paving {A : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}
    (h : ‖compress A S‖ < ‖A‖ ∧ ‖compress A Sᶜ‖ < ‖A‖) : S.Nonempty ∧ Sᶜ.Nonempty := by
  constructor
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := h.2
    rw [Finset.compl_empty, norm_compress_univ] at this
    exact lt_irrefl _ this
  · rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [Finset.compl_eq_empty_iff] at h0
    have := h.1
    rw [h0, norm_compress_univ] at this
    exact lt_irrefl _ this

/-- The supremum of `β₂` over the nonzero matrices of the class is below one. -/
theorem sSup_beta₂_lt_one (n : ℕ) :
    sSup {b : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℂ, IsZeroDiagTriangular A ∧ A ≠ 0 ∧ beta₂ A = b} <
      1 := by
  obtain ⟨c, hc, hmax⟩ := exists_bound n
  refine (Real.sSup_le (a := max c 0) ?_ (le_max_right _ _)).trans_lt (max_lt hc one_pos)
  rintro _ ⟨A, hA, h0, rfl⟩
  exact (hmax A hA h0).trans (le_max_left _ _)

/-! ## Objects and degenerate cases -/

/-- The strictly lower triangular matrix units are in the class. -/
theorem exists_triangular (hn : 2 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, IsZeroDiagTriangular A ∧ A ≠ 0 := by
  refine ⟨Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1, Or.inr fun i j hij => ?_, fun h => ?_⟩
  · rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hij (by simp [Fin.le_def])
  · have := congrFun (congrFun h ⟨1, by omega⟩) ⟨0, by omega⟩
    simp at this

/-- For orders below two the class has only the zero matrix. -/
theorem eq_zero_of_order_lt_two (hn : n < 2) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsZeroDiagTriangular A) : A = 0 := by
  ext i j
  have : i = j := Fin.ext (by omega)
  subst this
  rcases hA with h | h <;> exact h i i le_rfl

/-- The hypotheses of the statement are satisfiable. -/
theorem statement_witness :
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (_ : IsZeroDiagTriangular A) (_ : A ≠ 0), True) ∧
    ∃ _ : ℕ, True := by
  obtain ⟨A, hA, h0⟩ := exists_triangular (n := 2) le_rfl
  exact ⟨⟨2, A, hA, h0, trivial⟩, 2, trivial⟩

/-- The cyclic shift of order three. -/
def cyclicShift : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem norm_cyclicShift : ‖cyclicShift‖ = 1 := by
  have h1 : cyclicShiftᴴ * cyclicShift = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicShift, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three]
  have h2 := l2_opNorm_conjTranspose_mul_self cyclicShift
  rw [h1] at h2
  have h3 : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  rw [h3] at h2
  nlinarith [norm_nonneg cyclicShift]

/-- An entry of a compression is at most its norm. -/
theorem norm_entry_le {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℂ) (i j : κ) :
    ‖B i j‖ ≤ ‖B‖ := by
  have h1 := (toEuclideanCLM (𝕜 := ℂ) B).le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one, l2_opNorm_toEuclideanCLM] at h1
  refine le_trans ?_ ((PiLp.norm_apply_le (toEuclideanCLM (𝕜 := ℂ) B
    (EuclideanSpace.single j 1)) i).trans h1)
  rw [toCLM_apply]
  simp

/-- Two of the three indices are in the same block: the condition that the matrix is triangular
cannot be replaced by a zero diagonal. -/
theorem beta₂_cyclicShift : (∀ i, cyclicShift i i = 0) ∧ beta₂ cyclicShift = 1 := by
  refine ⟨fun i => by fin_cases i <;> simp [cyclicShift], le_antisymm (beta₂_le_one _) ?_⟩
  obtain ⟨S, hS⟩ := exists_beta₂_eq cyclicShift
  rw [hS, norm_cyclicShift, div_one]
  have key : ∀ (T : Finset (Fin 3)) (i j : Fin 3), i ∈ T → j ∈ T → cyclicShift i j = 1 →
      1 ≤ ‖compress cyclicShift T‖ := fun T i j hi hj hij => by
    have := norm_entry_le (compress cyclicShift T) ⟨i, hi⟩ ⟨j, hj⟩
    rwa [compress, submatrix_apply, hij, norm_one] at this
  have e1 : cyclicShift 1 0 = 1 := by simp [cyclicShift]
  have e2 : cyclicShift 2 1 = 1 := by simp [cyclicShift]
  have e3 : cyclicShift 0 2 = 1 := by simp [cyclicShift]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
  · exact le_max_of_le_left (key S 1 0 h1 h0 e1)
  · exact le_max_of_le_left (key S 1 0 h1 h0 e1)
  · exact le_max_of_le_left (key S 0 2 h0 h2 e3)
  · exact le_max_of_le_right (key Sᶜ 2 1 (by simpa using h2) (by simpa using h1) e2)
  · exact le_max_of_le_left (key S 2 1 h2 h1 e2)
  · exact le_max_of_le_right (key Sᶜ 0 2 (by simpa using h0) (by simpa using h2) e3)
  · exact le_max_of_le_right (key Sᶜ 1 0 (by simpa using h1) (by simpa using h0) e1)
  · exact le_max_of_le_right (key Sᶜ 1 0 (by simpa using h1) (by simpa using h0) e1)

/-- The form for a matrix whose nonzero entries lead from lower to higher indices of some height. -/
theorem exists_paving_acyclic {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (h : ι → ℕ)
    (hA : ∀ i j, A i j ≠ 0 → h j < h i) (h0 : A ≠ 0) :
    ∃ S : Finset ι, ‖compress A S‖ < ‖A‖ ∧ ‖compress A Sᶜ‖ < ‖A‖ := by
  let e := Fintype.equivFin ι
  let g : ι → ℕ ×ₗ Fin (Fintype.card ι) := fun i => toLex (h i, e i)
  have hg : Function.Injective g := fun i j hij => by
    have : (h i, e i) = (h j, e j) := toLex.injective hij
    exact e.injective (Prod.mk.inj this).2
  let o : LinearOrder ι := LinearOrder.lift' g hg
  have hlow : ∀ i j, o.le i j → A i j = 0 := fun i j hij => by
    by_contra hne
    have hlt := hA i j hne
    have hij' : g i ≤ g j := hij
    rw [Prod.Lex.le_iff] at hij'
    rcases hij' with h1 | h1
    · exact absurd h1 (not_lt.2 hlt.le)
    · exact absurd h1.1 (ne_of_gt hlt)
  obtain rfl : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  exact @exists_paving_lower ι _ o A hlow h0

end TriangularPaving
