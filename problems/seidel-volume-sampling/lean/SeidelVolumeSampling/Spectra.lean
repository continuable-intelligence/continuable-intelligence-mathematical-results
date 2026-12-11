import SeidelVolumeSampling.Equality
import SeidelVolumeSampling.Chain

/-!
# Simple spectra with equality
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

variable {n : ℕ}

theorem transpose_mul_of_mem {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    Vᵀ * V = 1 := mul_eq_one_comm.mp (mul_transpose_of_mem hV)

/-- The spectral theorem in the form of the orbit. -/
theorem exists_conj {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    ∃ V ∈ orthogonalGroup (Fin n) ℝ, ∃ mu : Fin n → ℝ, conj V mu = S := by
  have hH : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hS
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (mem_orthogonalGroup_iff (Fin n) ℝ).mp hH.eigenvectorUnitary.2
  have hSU : S * U = U * diagonal hH.eigenvalues := by
    ext i j
    have hj := congrFun (hH.mulVec_eigenvectorBasis j) i
    rw [mul_diagonal]
    have h1 : (S * U) i j = (S *ᵥ ⇑(hH.eigenvectorBasis j)) i := rfl
    rw [h1, hj]
    exact mul_comm _ _
  refine ⟨Uᵀ, ?_, hH.eigenvalues, ?_⟩
  · refine (mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_
    have : star Uᵀ = U := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    exact mul_eq_one_comm.mp hU
  · rw [conj, transpose_transpose, ← hSU, Matrix.mul_assoc, hU, Matrix.mul_one]

theorem conj_mulVec_row {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (mu : Fin n → ℝ) (i : Fin n) : conj V mu *ᵥ V i = mu i • V i := by
  have h : conj V mu * Vᵀ = Vᵀ * diagonal mu := by
    rw [conj, Matrix.mul_assoc, mul_transpose_of_mem hV, Matrix.mul_one]
  ext j
  have hj := congrFun (congrFun h j) i
  rw [mul_diagonal] at hj
  exact hj.trans (mul_comm _ _)

theorem row_dotProduct {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (i j : Fin n) : V i ⬝ᵥ V j = (1 : Matrix (Fin n) (Fin n) ℝ) i j :=
  congrFun (congrFun (mul_transpose_of_mem hV) i) j

theorem row_ne_zero {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (i : Fin n) : V i ≠ 0 := by
  intro h
  have := row_dotProduct hV i i
  rw [h, zero_dotProduct, one_apply_eq] at this
  exact zero_ne_one this

/-- If every eigenvector is determined by one coordinate, the spectrum is simple. -/
theorem injective_of_coordinate {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) {mu : Fin n → ℝ}
    (h : ∀ θ : ℝ, ∃ r, ∀ v : Fin n → ℝ, conj V mu *ᵥ v = θ • v → v r = 0 → v = 0) :
    Function.Injective mu := by
  intro i j hij
  by_contra hne
  obtain ⟨r, hr⟩ := h (mu i)
  have h0 := hr (V j r • V i - V i r • V j) (by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, conj_mulVec_row hV, conj_mulVec_row hV, ← hij,
      smul_sub, smul_comm (mu i), smul_comm (mu i)])
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have h1 := congrArg (· ⬝ᵥ V j) h0
  simp only [sub_dotProduct, smul_dotProduct, row_dotProduct hV, one_apply_eq, one_apply_ne hne,
    smul_eq_mul, mul_zero, mul_one, zero_dotProduct, zero_sub, neg_eq_zero] at h1
  exact row_ne_zero hV i (hr (V i) (conj_mulVec_row hV mu i) h1)

theorem smul_one_add_conj {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (mu : Fin n → ℝ) (a b : ℝ) :
    a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • conj V mu = conj V fun i => a + b * mu i := by
  have hd : diagonal (fun i => a + b * mu i) =
      a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • diagonal mu := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [conj, conj, hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, transpose_mul_of_mem hV, Matrix.mul_smul, Matrix.smul_mul]

theorem conj_inv {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    {mu : Fin n → ℝ} (h : ∀ i, mu i ≠ 0) : (conj V mu)⁻¹ = conj V fun i => (mu i)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  have hd : diagonal (fun i => (mu i)⁻¹) * diagonal mu = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    exact inv_mul_cancel₀ (h i)
  calc conj V (fun i => (mu i)⁻¹) * conj V mu
      = Vᵀ * diagonal (fun i => (mu i)⁻¹) * (V * Vᵀ) * diagonal mu * V := by
        simp only [conj, Matrix.mul_assoc]
    _ = 1 := by
        rw [mul_transpose_of_mem hV, Matrix.mul_one, Matrix.mul_assoc Vᵀ, hd, Matrix.mul_one,
          transpose_mul_of_mem hV]

/-- The alternating threshold Seidel matrix. -/
def threshold (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => entry i j

theorem threshold_apply (i j : Fin n) : threshold n i j = entry i j := rfl

theorem entry_comm (i j : ℕ) : entry i j = entry j i := by
  unfold entry
  rw [max_comm]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem entry_self (i : ℕ) : entry i i = 0 := if_pos rfl

theorem isSeidel_threshold (n : ℕ) : IsSeidel (threshold n) := by
  refine ⟨?_, fun i => entry_self _, fun i j hij => ?_⟩
  · ext i j
    exact entry_comm _ _
  · rw [threshold_apply, entry, if_neg fun h => hij (Fin.ext h)]
    exact sgn_cases _

/-- A vector as a sequence. -/
def extend (v : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then v ⟨j, h⟩ else 0

theorem extend_apply (v : Fin n → ℝ) (j : Fin n) : extend v j = v j := dif_pos j.2

theorem threshold_mulVec (v : Fin n → ℝ) (i : Fin n) :
    (threshold n *ᵥ v) i = ∑ j ∈ range n, entry i j * extend v j := by
  rw [Finset.sum_range]
  change ∑ j, threshold n i j * v j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extend_apply, threshold_apply]

theorem threshold_coordinate {p : ℕ} (θ : ℝ) :
    ∃ r : Fin (2 * p + 2), ∀ v : Fin (2 * p + 2) → ℝ,
      threshold (2 * p + 2) *ᵥ v = θ • v → v r = 0 → v = 0 := by
  have key : ∀ v : Fin (2 * p + 2) → ℝ, threshold (2 * p + 2) *ᵥ v = θ • v →
      (θ ≠ -1 → extend v 0 = 0) → (θ = -1 → extend v (2 * p + 1) = 0) → v = 0 := by
    intro v hv h0 h1
    ext j
    rw [← extend_apply v j]
    refine chain (p := p) (θ := θ) (fun i hi => ?_) h0 h1 j j.2
    rw [← threshold_mulVec v ⟨i, hi⟩, hv, Pi.smul_apply, smul_eq_mul, ← extend_apply v ⟨i, hi⟩]
  by_cases hm : θ = -1
  · refine ⟨⟨2 * p + 1, by omega⟩, fun v hv hr => key v hv (fun h => absurd hm h) fun _ => ?_⟩
    rw [← hr, ← extend_apply v ⟨2 * p + 1, by omega⟩]
  · refine ⟨⟨0, by omega⟩, fun v hv hr => key v hv (fun _ => ?_) fun h => absurd h hm⟩
    rw [← hr, ← extend_apply v ⟨0, by omega⟩]

theorem threshold_spectrum (p : ℕ) : ∃ V ∈ orthogonalGroup (Fin (2 * p + 2)) ℝ,
    ∃ mu : Fin (2 * p + 2) → ℝ, conj V mu = threshold (2 * p + 2) ∧ Function.Injective mu := by
  obtain ⟨V, hV, mu, h⟩ := exists_conj (isSeidel_threshold (2 * p + 2)).1
  exact ⟨V, hV, mu, h, injective_of_coordinate hV (h ▸ threshold_coordinate)⟩

theorem seidelSimpleSpectra : SeidelSimpleSpectra := by
  intro n hn he
  obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p + 2 := by
    obtain ⟨q, rfl⟩ := he
    exact ⟨q - 1, by omega⟩
  obtain ⟨V, hV, mu, h, hi⟩ := threshold_spectrum p
  let a : ℝ := 1 + ∑ i, |mu i|
  have ha : ∀ i, 0 < a + 1 * mu i := by
    intro i
    have := Finset.single_le_sum (f := fun i => |mu i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have := neg_abs_le (mu i)
    simp only [a]
    linarith
  have hL : a • (1 : Matrix (Fin (2 * p + 2)) (Fin (2 * p + 2)) ℝ) +
      (1 : ℝ) • threshold (2 * p + 2) = conj V fun i => a + 1 * mu i := by
    rw [← h, smul_one_add_conj hV]
  refine ⟨threshold (2 * p + 2), a, 1, V, fun i => (a + 1 * mu i)⁻¹, isSeidel_threshold _, ?_, hV,
    ?_, ?_⟩
  · rw [hL]
    exact posDef_conj hV ha
  · rw [hL, conj_inv hV fun i => (ha i).ne']
  · intro i j hij
    have := inv_injective hij
    exact hi (by linarith)

end SeidelVolumeSampling
