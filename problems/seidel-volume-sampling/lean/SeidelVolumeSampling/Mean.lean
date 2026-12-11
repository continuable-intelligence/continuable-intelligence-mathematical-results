import SeidelVolumeSampling.Sanity

/-!
# The mean over volume sampling depends on the spectrum only, and `x ≤ y`
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

variable {n : ℕ}

/-- The diagonal entry of `K - K_{:,I} K_{I,I}⁻¹ K_{I,:}`. -/
noncomputable def residual (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) (j : Fin n) : ℝ :=
  (K - K.submatrix id (Subtype.val : I → Fin n) * (block K I)⁻¹ *
    K.submatrix (Subtype.val : I → Fin n) id) j j

theorem error_eq_sum_residual (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) :
    error K I = ∑ j, residual K I j := rfl

theorem residual_of_mem {K : Matrix (Fin n) (Fin n) ℝ} {I : Finset (Fin n)}
    (hI : (block K I).det ≠ 0) {j : Fin n} (hj : j ∈ I) : residual K I j = 0 := by
  have h : (K.submatrix id (Subtype.val : I → Fin n) * (block K I)⁻¹ *
      K.submatrix (Subtype.val : I → Fin n) id) j j =
      (block K I * (block K I)⁻¹ * K.submatrix (Subtype.val : I → Fin n) id) ⟨j, hj⟩ j := rfl
  rw [residual, Matrix.sub_apply, h, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hI), Matrix.one_mul]
  exact sub_self _

theorem det_insert {K : Matrix (Fin n) (Fin n) ℝ} {I : Finset (Fin n)}
    (hI : (block K I).det ≠ 0) {j : Fin n} (hj : j ∉ I) :
    (block K (insert j I)).det = (block K I).det * residual K I j := by
  let f : (I ⊕ Unit) ≃ (insert j I : Finset (Fin n)) :=
    (Equiv.optionEquivSumPUnit.{0} I).symm.trans (Finset.subtypeInsertEquivOption hj).symm
  have hl : ∀ i : I, ((f (Sum.inl i) : (insert j I : Finset (Fin n))) : Fin n) = i :=
    fun i => rfl
  have hr : ∀ u : Unit, ((f (Sum.inr u) : (insert j I : Finset (Fin n))) : Fin n) = j :=
    fun u => rfl
  rw [← det_submatrix_equiv_self f]
  have hb : (block K (insert j I)).submatrix f f = fromBlocks (block K I)
      (K.submatrix (Subtype.val : I → Fin n) fun _ : Unit => j)
      (K.submatrix (fun _ : Unit => j) (Subtype.val : I → Fin n))
      (K.submatrix (fun _ : Unit => j) fun _ : Unit => j) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [block, hl, hr]
  have : Invertible (block K I) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hI)
  rw [hb, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (n := Unit)]
  rfl

theorem det_mul_error {K : Matrix (Fin n) (Fin n) ℝ} {I : Finset (Fin n)}
    (hI : (block K I).det ≠ 0) :
    (block K I).det * error K I = ∑ j ∈ Iᶜ, (block K (insert j I)).det := by
  rw [error_eq_sum_residual, ← Finset.sum_add_sum_compl I,
    Finset.sum_eq_zero fun j hj => residual_of_mem hI hj, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => (det_insert hI (mem_compl.mp hj)).symm

theorem sum_sum_insert (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ I ∈ powersetCard k univ, ∑ j ∈ Iᶜ, f (insert j I) =
      (k + 1) * ∑ J ∈ powersetCard (k + 1) univ, f J := by
  have hr : ((k : ℝ) + 1) * ∑ J ∈ powersetCard (k + 1) (univ : Finset (Fin n)), f J =
      ∑ J ∈ powersetCard (k + 1) (univ : Finset (Fin n)), ∑ _j ∈ J, f J := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.sum_const, (mem_powersetCard.mp hJ).2, nsmul_eq_mul]
    push_cast
    rfl
  rw [hr, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, j⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at hp ⊢
    exact ⟨by rw [card_insert_of_notMem hp.2, hp.1], mem_insert_self _ _⟩
  · rintro ⟨J, j⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_compl] at hp ⊢
    exact ⟨by rw [card_erase_of_mem hp.2, hp.1]; rfl, notMem_erase _ _⟩
  · rintro ⟨I, j⟩ hp
    simp only [mem_sigma, mem_compl] at hp
    simp [erase_insert hp.2]
  · rintro ⟨J, j⟩ hp
    simp only [mem_sigma] at hp
    simp [insert_erase hp.2]
  · rintro ⟨I, j⟩ hp
    rfl

theorem charpoly_conj {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) : (conj V lam).charpoly = (diagonal lam).charpoly := by
  rw [conj, charpoly_mul_comm, ← Matrix.mul_assoc, mul_transpose_of_mem hV, one_mul]

/-- The sum of the principal minors of order `k` is `e_k` of the spectrum. -/
theorem sum_minors {k : ℕ} (hk : k ≤ n) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) :
    ∑ I ∈ powersetCard k univ, (block (conj V lam) I).det = e k lam := by
  have h1 := charpoly_coeff_eq_sum_minors (conj V lam) k (by simpa using hk)
  have h2 := charpoly_coeff_eq_sum_minors (diagonal lam) k (by simpa using hk)
  rw [charpoly_conj hV, h2] at h1
  have h3 := mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) h1
  rw [e, ← Finset.sum_congr rfl fun I _ => det_block_diagonal lam I]
  exact h3.symm

theorem det_block_pos {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (I : Finset (Fin n)) :
    0 < (block K I).det :=
  (hK.submatrix (e := (Subtype.val : I → Fin n)) Subtype.val_injective).det_pos

theorem sum_det_pos {k : ℕ} (hk : k ≤ n) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    0 < ∑ I ∈ powersetCard k univ, (block K I).det :=
  Finset.sum_pos (fun I _ => det_block_pos hK I) (powersetCard_nonempty.mpr (by simpa using hk))

/-- Volume sampling has the same mean at every matrix with the spectrum `lam`. -/
theorem samplingMean_conj {k : ℕ} (hk : k < n) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) :
    samplingMean k (conj V lam) = y k lam := by
  rw [y_eq k h, samplingMean, sum_minors hk.le hV]
  simp_rw [det_mul_error (det_block_pos (posDef_conj hV h) _).ne']
  rw [sum_sum_insert k fun J => (block (conj V lam) J).det, sum_minors hk hV]

theorem bestError_le_samplingMean {k : ℕ} (hk : k ≤ n) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) : bestError k K ≤ samplingMean k K := by
  rw [samplingMean, le_div_iff₀ (sum_det_pos hk hK), Finset.mul_sum]
  refine Finset.sum_le_sum fun I hI => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((isLeast_bestError hk K).2 ⟨I, (mem_powersetCard.mp hI).2, rfl⟩) (det_block_pos hK I).le

/-- `x_k ≤ y_k`. -/
theorem x_le_y {k : ℕ} (hk : k < n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) :
    x k lam ≤ y k lam := by
  refine csSup_le (bestErrors_nonempty k lam) ?_
  rintro r ⟨V, hV, rfl⟩
  rw [← samplingMean_conj hk hV h]
  exact bestError_le_samplingMean hk.le (posDef_conj hV h)

/-- The least error equals the mean only if all errors are equal. -/
theorem error_eq_of_bestError_eq {k : ℕ} (hk : k ≤ n) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (h : bestError k K = samplingMean k K) {I : Finset (Fin n)}
    (hI : I.card = k) : error K I = bestError k K := by
  have hle : ∀ J ∈ powersetCard k (univ : Finset (Fin n)),
      (block K J).det * bestError k K ≤ (block K J).det * error K J := fun J hJ =>
    mul_le_mul_of_nonneg_left
      ((isLeast_bestError hk K).2 ⟨J, (mem_powersetCard.mp hJ).2, rfl⟩) (det_block_pos hK J).le
  have hs : ∑ J ∈ powersetCard k univ, (block K J).det * bestError k K =
      ∑ J ∈ powersetCard k univ, (block K J).det * error K J := by
    rw [← Finset.sum_mul, h, samplingMean, mul_div_cancel₀ _ (sum_det_pos hk hK).ne']
  have := (Finset.sum_eq_sum_iff_of_le hle).mp hs I (by simp [mem_powersetCard, hI])
  exact (mul_left_cancel₀ (det_block_pos hK I).ne' this).symm

theorem samplingMean_of_const {k : ℕ} (hk : k ≤ n) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) {c : ℝ} (h : ∀ I : Finset (Fin n), I.card = k → error K I = c) :
    samplingMean k K = c := by
  rw [samplingMean, div_eq_iff (sum_det_pos hk hK).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [h I (mem_powersetCard.mp hI).2, mul_comm]

/-- Equality holds exactly for the spectra of the matrices with equal errors. -/
theorem x_eq_y_iff {k : ℕ} (hk : k < n) {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) :
    x k lam = y k lam ↔ ∃ V ∈ orthogonalGroup (Fin n) ℝ, ∃ c : ℝ,
      ∀ I : Finset (Fin n), I.card = k → error (conj V lam) I = c := by
  constructor
  · intro hxy
    obtain ⟨V, hV, hb⟩ := (isGreatest_x hk.le h).1
    refine ⟨V, hV, bestError k (conj V lam), fun I hI => ?_⟩
    exact error_eq_of_bestError_eq hk.le (posDef_conj hV h)
      (by rw [hb, hxy, samplingMean_conj hk hV h]) hI
  · rintro ⟨V, hV, c, hc⟩
    refine le_antisymm (x_le_y hk h) ?_
    rw [← samplingMean_conj hk hV h, samplingMean_of_const hk.le (posDef_conj hV h) hc]
    obtain ⟨I, hI, hr⟩ := (isLeast_bestError hk.le (conj V lam)).1
    rw [← hc I hI, hr]
    exact (isGreatest_x hk.le h).2 ⟨V, hV, rfl⟩

end SeidelVolumeSampling
