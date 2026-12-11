import SeidelVolumeSampling.Mean

/-!
# Equal errors for `n - 2` columns and balanced matrices
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

variable {n : ℕ}

theorem schur_eq_inverse_block {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (K : Matrix (p ⊕ q) (p ⊕ q) ℝ) (hK : K.PosDef) :
    K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ = (K⁻¹.toBlocks₂₂)⁻¹ := by
  let A := K.toBlocks₁₁
  let B := K.toBlocks₁₂
  let C := K.toBlocks₂₁
  let D := K.toBlocks₂₂
  have hA : A.PosDef := hK.submatrix Sum.inl_injective
  let : Invertible A := hA.isUnit.invertible
  have hB : (fromBlocks A B C D).PosDef := by
    simpa only [A, B, C, D, Matrix.fromBlocks_toBlocks] using hK
  let : Invertible (fromBlocks A B C D) := hB.isUnit.invertible
  let : Invertible (D - C * ⅟A * B) := Matrix.invertibleOfFromBlocks₁₁Invertible A B C D
  have hS := Matrix.invOf_fromBlocks₁₁_eq A B C D
  simp only [Matrix.invOf_eq_nonsing_inv] at hS
  have hb := congrArg Matrix.toBlocks₂₂ hS
  simp only [A, B, C, D, Matrix.fromBlocks_toBlocks, Matrix.toBlocks_fromBlocks₂₂] at hb
  have hdet : IsUnit (D - C * A⁻¹ * B).det := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      (Matrix.isUnit_iff_isUnit_det (D - C * ⅟A * B)).mp
        (isUnit_of_invertible (D - C * ⅟A * B))
  rw [hb]
  exact (Matrix.nonsing_inv_nonsing_inv _ hdet).symm

theorem det_toBlocks₁₁_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (K : Matrix (p ⊕ q) (p ⊕ q) ℝ) (hK : K.PosDef) :
    K.toBlocks₁₁.det = K.det * (K⁻¹.toBlocks₂₂).det := by
  have hA : (K.toBlocks₁₁).PosDef := hK.submatrix Sum.inl_injective
  let : Invertible K.toBlocks₁₁ := hA.isUnit.invertible
  have h : K.det = K.toBlocks₁₁.det *
      (K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂).det := by
    simpa only [Matrix.fromBlocks_toBlocks, Matrix.invOf_eq_nonsing_inv] using
      Matrix.det_fromBlocks₁₁ K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂
  rw [schur_eq_inverse_block K hK, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at h
  have hJ : (K⁻¹.toBlocks₂₂).PosDef := hK.inv.submatrix Sum.inr_injective
  exact (eq_mul_inv_iff_mul_eq₀ hJ.det_pos.ne').mp h |>.symm

/-- Jacobi's identity for complementary principal minors. -/
theorem det_block_compl {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (J : Finset (Fin n)) :
    (block K Jᶜ).det = K.det * (block K⁻¹ J).det := by
  let f : ((Jᶜ : Finset (Fin n)) ⊕ J) ≃ Fin n :=
    (Equiv.sumComm _ _).trans (((Equiv.refl J).sumCongr
      (Equiv.subtypeEquivRight fun i => mem_compl)).trans (Equiv.sumCompl (· ∈ J)))
  have hl : ∀ i : (Jᶜ : Finset (Fin n)), f (Sum.inl i) = i := fun i => rfl
  have hr : ∀ i : J, f (Sum.inr i) = i := fun i => rfl
  have h := det_toBlocks₁₁_eq (K.submatrix f f) (hK.submatrix f.injective)
  rw [det_submatrix_equiv_self, inv_submatrix_equiv] at h
  exact h

theorem det_block_singleton (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (block L {i}).det = L i i := by
  have : Unique ({i} : Finset (Fin n)) := Finset.instUniqueSubtypeMemSingleton i
  rw [det_unique]
  have hd : ((default : ({i} : Finset (Fin n))) : Fin n) = i :=
    mem_singleton.mp (default : ({i} : Finset (Fin n))).2
  simp only [block, submatrix_apply, hd]

theorem det_block_pair (L : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    (block L {i, j}).det = L i i * L j j - L i j * L j i := by
  let g : Fin 2 → ({i, j} : Finset (Fin n)) := ![⟨i, by simp⟩, ⟨j, by simp⟩]
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [g]
    · rintro ⟨k, hk⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨0, rfl⟩
      · obtain rfl := mem_singleton.mp hk
        exact ⟨1, rfl⟩
  rw [← det_submatrix_equiv_self (Equiv.ofBijective g hg), det_fin_two]
  rfl

theorem error_compl_pair {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) {i j : Fin n}
    (hij : i ≠ j) :
    (K⁻¹ i i * K⁻¹ j j - K⁻¹ i j * K⁻¹ j i) * error K {i, j}ᶜ = K⁻¹ i i + K⁻¹ j j := by
  have h := det_mul_error (det_block_pos hK {i, j}ᶜ).ne'
  have hi : insert i ({i, j}ᶜ : Finset (Fin n)) = {j}ᶜ := by
    ext k; simp only [mem_insert, mem_compl, mem_singleton]
    constructor
    · rintro (rfl | hk)
      · exact hij
      · tauto
    · tauto
  have hj : insert j ({i, j}ᶜ : Finset (Fin n)) = {i}ᶜ := by
    ext k; simp only [mem_insert, mem_compl, mem_singleton]
    constructor
    · rintro (rfl | hk)
      · exact hij.symm
      · tauto
    · tauto
  rw [compl_compl, sum_pair hij, hi, hj, det_block_compl hK, det_block_compl hK,
    det_block_compl hK, det_block_singleton, det_block_singleton, det_block_pair _ hij] at h
  refine mul_left_cancel₀ hK.det_pos.ne' ?_
  linear_combination h

theorem equalErrors : EqualErrors := by
  intro n K hK c
  have hd : ∀ i j : Fin n, i ≠ j → K⁻¹ i i * K⁻¹ j j - K⁻¹ i j * K⁻¹ j i ≠ 0 := by
    intro i j hij
    rw [← det_block_pair _ hij]
    exact (det_block_pos hK.inv _).ne'
  constructor
  · intro h i j hij
    have hc : ({i, j}ᶜ : Finset (Fin n)).card + 2 = n := by
      have := card_compl_add_card ({i, j} : Finset (Fin n))
      rwa [card_pair hij, Fintype.card_fin] at this
    have := error_compl_pair hK hij
    rw [h _ hc] at this
    linarith
  · intro h I hI
    have hc : Iᶜ.card = 2 := by
      have := card_compl_add_card I
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨i, j, hij, he⟩ := card_eq_two.mp hc
    rw [← compl_compl I, he]
    refine mul_left_cancel₀ (hd i j hij) ?_
    rw [error_compl_pair hK hij, h i j hij]
    ring

theorem equalityCase : EqualityCase := by
  intro n hn lam h
  rw [x_eq_y_iff (by omega) h]
  refine exists_congr fun V => and_congr_right fun hV => exists_congr fun c => ?_
  rw [← equalErrors n _ (posDef_conj hV h) c]
  exact forall_congr' fun I => by
    rw [show I.card = n - 2 ↔ I.card + 2 = n by omega]

theorem sq_sub_sq_pos {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hS : IsSeidel S) (h : (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S).PosDef) :
    0 < a ^ 2 - b ^ 2 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hp := det_block_pos h {i, j}
  rw [det_block_pair _ hij] at hp
  have hs : S j i = S i j := hS.1.apply i j
  have hq : S i j * S i j = 1 := by
    rcases hS.2.2 i j hij with hh | hh <;> rw [hh] <;> norm_num
  simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, one_apply_ne hij,
    one_apply_ne hij.symm, hS.2.1, hs, smul_eq_mul] at hp
  linear_combination hp - b ^ 2 * hq

theorem conj_pos_of_posDef {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (h : (conj V lam).PosDef) : ∀ i, 0 < lam i := by
  have hD : V * conj V lam * Vᵀ = diagonal lam := by
    have ho := mul_transpose_of_mem hV
    rw [conj, Matrix.mul_assoc Vᵀ, ← Matrix.mul_assoc V, ho, Matrix.one_mul, Matrix.mul_assoc, ho,
      Matrix.mul_one]
  have hv : Function.Injective (Vᵀ *ᵥ ·) := by
    intro u w huw
    have hh := congrArg (V *ᵥ ·) huw
    rwa [mulVec_mulVec, mulVec_mulVec, mul_transpose_of_mem hV, one_mulVec, one_mulVec] at hh
  have := h.conjTranspose_mul_mul_same hv
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hD] at this
  exact posDef_diagonal_iff.mp this

theorem seidelCase : SeidelCase := by
  intro n hn S a b hS hL
  have hb := isBalanced_seidel hS (sq_sub_sq_pos hn hS hL).ne'
  have hu : IsUnit (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S).det :=
    isUnit_iff_ne_zero.mpr hL.det_pos.ne'
  refine ⟨(equalErrors n _ hL.inv _).mpr ?_, fun V hV lam he => ?_⟩
  · rwa [nonsing_inv_nonsing_inv _ hu]
  · have hp : ∀ i, 0 < lam i := conj_pos_of_posDef hV (he ▸ hL.inv)
    refine (equalityCase n hn lam hp).mpr ⟨V, hV, 2 * a / (a ^ 2 - b ^ 2), ?_⟩
    rw [he, nonsing_inv_nonsing_inv _ hu]
    exact hb

end SeidelVolumeSampling
