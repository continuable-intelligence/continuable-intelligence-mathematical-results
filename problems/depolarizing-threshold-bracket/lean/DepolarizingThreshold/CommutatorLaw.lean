import DepolarizingThreshold.BlockLaw

/-! The commutator law for the Schwarz test.

For any Kraus family `N` with Heisenberg map `Φ` and Hermitian `H`, `K`, the Schwarz form
`Ω(X) = Φ(X Xᴴ + Xᴴ X) - 2 Φ(X) Φ(X)ᴴ` of `L = H + iK` splits as
`Ω(H + iK) = Ω(H) + Ω(K) + 2i (Φ(H) Φ(K) - Φ(K) Φ(H))` (`schwarzForm_hermitian_split`): the
commutator of the inputs cancels, only the commutator of the outputs stays. For a trace-preserving
`N` the form of every normal `L` is positive by Kadison-Schwarz
(`schwarzForm_normal_posSemidef`), so the test is exactly the domination of the output
commutator by the two Kadison-Schwarz defects (`schwarzTest_iff_commutator`), and a violation
needs Hermitian parts with non-commuting images (`schwarzForm_posSemidef_of_commute`). -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace DepolarizingThreshold

section CommutatorLaw

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

theorem I_smul_I_smul {γ : Type*} (X : Matrix γ γ ℂ) : Complex.I • (Complex.I • X) = -X := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Every normal `L` passes the test of a trace-preserving family, by Kadison-Schwarz. -/
theorem schwarzForm_normal_posSemidef [DecidableEq α] {N : κ → Matrix β α ℂ}
    (hN : IsTracePreserving N) {L : Matrix β β ℂ} (hL : L * Lᴴ = Lᴴ * L) :
    (schwarzForm N L).PosSemidef := by
  have h : schwarzForm N L =
      (adjointMap N (L * Lᴴ) - adjointMap N L * (adjointMap N L)ᴴ) +
        (adjointMap N (L * Lᴴ) - adjointMap N L * (adjointMap N L)ᴴ) := by
    unfold schwarzForm
    rw [← hL, adjointMap_add, two_smul]
    abel
  rw [h]
  exact (kadisonSchwarz hN L).add (kadisonSchwarz hN L)

/-- The Hermitian split: `Ω(H + iK) = Ω(H) + Ω(K) + 2i [Φ H, Φ K]`. -/
theorem schwarzForm_hermitian_split (N : κ → Matrix β α ℂ) {H K : Matrix β β ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) :
    schwarzForm N (H + Complex.I • K) =
      schwarzForm N H + schwarzForm N K +
        (2 * Complex.I) • (adjointMap N H * adjointMap N K - adjointMap N K * adjointMap N H) := by
  have hH' : (adjointMap N H)ᴴ = adjointMap N H := by
    rw [← adjointMap_conjTranspose, hH.eq]
  have hK' : (adjointMap N K)ᴴ = adjointMap N K := by
    rw [← adjointMap_conjTranspose, hK.eq]
  have hc : (H + Complex.I • K)ᴴ = H - Complex.I • K := by
    rw [conjTranspose_add, conjTranspose_smul, hH.eq, hK.eq, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have hin : (H + Complex.I • K) * (H - Complex.I • K) + (H - Complex.I • K) * (H + Complex.I • K) =
      (H * H + H * H) + (K * K + K * K) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_sub, I_smul_I_smul]
    abel
  have hout : adjointMap N (H + Complex.I • K) * (adjointMap N (H + Complex.I • K))ᴴ =
      adjointMap N H * adjointMap N H + adjointMap N K * adjointMap N K +
        Complex.I • (adjointMap N K * adjointMap N H - adjointMap N H * adjointMap N K) := by
    rw [adjointMap_add, adjointMap_smul, conjTranspose_add, conjTranspose_smul, hH', hK',
      Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg, smul_sub]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      I_smul_I_smul]
    abel
  unfold schwarzForm
  rw [hc, hin, hout, hH', hK', hH.eq, hK.eq, adjointMap_add, adjointMap_add, adjointMap_add]
  simp only [smul_add, smul_sub, smul_smul]
  abel

/-- If the images of the Hermitian parts commute, the form is positive. -/
theorem schwarzForm_posSemidef_of_commute [DecidableEq α] {N : κ → Matrix β α ℂ}
    (hN : IsTracePreserving N) {H K : Matrix β β ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hcomm : adjointMap N H * adjointMap N K = adjointMap N K * adjointMap N H) :
    (schwarzForm N (H + Complex.I • K)).PosSemidef := by
  rw [schwarzForm_hermitian_split N hH hK, hcomm, sub_self, smul_zero, add_zero]
  exact (schwarzForm_normal_posSemidef hN (by rw [hH.eq])).add
    (schwarzForm_normal_posSemidef hN (by rw [hK.eq]))

omit [Fintype α] [Fintype β] [Fintype κ] in
theorem hermitian_parts (L : Matrix β β ℂ) :
    ((2⁻¹ : ℂ) • (L + Lᴴ)).IsHermitian ∧ ((-(2⁻¹ * Complex.I)) • (L - Lᴴ)).IsHermitian ∧
      (2⁻¹ : ℂ) • (L + Lᴴ) + Complex.I • ((-(2⁻¹ * Complex.I)) • (L - Lᴴ)) = L := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [conjTranspose_apply]
    ring
  · ext i j
    simp [conjTranspose_apply]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * (L i j - Lᴴ i j)) * Complex.I_sq

/-- The test is the domination of the output commutator by the two Kadison-Schwarz defects. -/
theorem schwarzTest_iff_commutator (N : κ → Matrix β α ℂ) :
    SchwarzTest N ↔ ∀ H K : Matrix β β ℂ, H.IsHermitian → K.IsHermitian →
      (schwarzForm N H + schwarzForm N K +
        (2 * Complex.I) • (adjointMap N H * adjointMap N K -
          adjointMap N K * adjointMap N H)).PosSemidef := by
  constructor
  · intro hS H K hH hK
    rw [← schwarzForm_hermitian_split N hH hK]
    exact hS _
  · intro h L
    obtain ⟨hH, hK, hL⟩ := hermitian_parts L
    have := h _ _ hH hK
    rw [← schwarzForm_hermitian_split N hH hK, hL] at this
    exact this

end CommutatorLaw

/-- Satisfiability witness of `hN`, `hL`, `hH`, `hK`:
`D_{1/4}` is trace preserving, and the identity is normal and Hermitian. -/
theorem schwarzForm_commutator_witness :
    IsTracePreserving (depolarizing (1 / 4)) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian :=
  ⟨depolarizing_isTracePreserving (by norm_num) (by norm_num), by simp, isHermitian_one⟩

end DepolarizingThreshold
