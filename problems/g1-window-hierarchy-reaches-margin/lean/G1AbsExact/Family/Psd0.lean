import G1AbsStability.ExactPsd

set_option autoImplicit false

/-!
# An exact semidefiniteness checker that admits exact zero pivots

`psdCheck0` is the symmetric Gaussian elimination of `ExactPsd.psdCheck` without pivoting, except
that a pivot equal to `0` is admitted when the rest of its row is exactly `0`; the row and the
column are then dropped. For a rational positive semidefinite matrix this elimination never fails
(a zero diagonal entry of a positive semidefinite matrix has a zero row), so the check decides
semidefiniteness of singular certificate blocks exactly, without a kernel-vector argument.

`psdCheck0_sound`: a symmetric `A` with `psdCheck0 n A = true` has `uᵀ A u ≥ 0` for every real `u`;
`vform_nonneg_of_check0` is the interface for a reindexed rational matrix, as
`ExactPsd.vform_nonneg_of_check`.
-/

namespace G1AbsExact.Family

open Matrix G1AbsStability G1AbsStability.ExactPsd

/-- The submatrix without the first row and column. -/
def drop0 {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℚ) : Fin n → Fin n → ℚ :=
  fun i j => A i.succ j.succ

/-- Elimination with positive pivots, or a zero pivot with a zero row. -/
def psdCheck0 : (n : ℕ) → (Fin n → Fin n → ℚ) → Bool
  | 0, _ => true
  | n + 1, A =>
    if decide (0 < A 0 0) then psdCheck0 n (memo2 (schur A))
    else (decide (A 0 0 = 0) && (List.finRange n).all fun j => decide (A 0 j.succ = 0)) &&
      psdCheck0 n (memo2 (drop0 A))

theorem psdCheck0_sound : ∀ (n : ℕ) (A : Fin n → Fin n → ℚ), (∀ i j, A i j = A j i) →
    psdCheck0 n A = true → ∀ u : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, u i * (A i j : ℝ) * u j
  | 0, A, _, _, u => by simp
  | n + 1, A, hs, h, u => by
    by_cases hp : 0 < A 0 0
    · rw [psdCheck0, if_pos (decide_eq_true hp), memo2_eq] at h
      have hsS : ∀ i j, schur A i j = schur A j i := by
        intro i j
        simp only [schur]
        rw [hs i.succ j.succ, hs i.succ 0, hs 0 j.succ]
        ring
      have ih := psdCheck0_sound n (schur A) hsS h (fun i => u i.succ)
      have h0' : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast hp
      have hq := quad_split (fun i j => (A i j : ℝ)) (fun i j => by rw [hs]) h0'.ne' u
      rw [hq]
      have e : ∑ i : Fin n, ∑ j : Fin n, u i.succ *
          ((A i.succ j.succ : ℝ) - (A i.succ 0 : ℝ) * (A 0 j.succ : ℝ) / (A 0 0 : ℝ)) * u j.succ =
            ∑ i : Fin n, ∑ j : Fin n, u i.succ * (schur A i j : ℝ) * u j.succ := by
        simp [schur]
      rw [e]
      have := mul_nonneg h0'.le
        (sq_nonneg (u 0 + (∑ j : Fin n, (A 0 j.succ : ℝ) * u j.succ) / (A 0 0 : ℝ)))
      linarith
    · rw [psdCheck0, if_neg (by simpa using hp), memo2_eq, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_iff, List.all_eq_true] at h
      obtain ⟨⟨h00, hrow⟩, hD⟩ := h
      have hrow' : ∀ j : Fin n, A 0 j.succ = 0 := fun j =>
        of_decide_eq_true (hrow j (List.mem_finRange j))
      have hcol : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by rw [hs, hrow' i]
      have hsD : ∀ i j, drop0 A i j = drop0 A j i := fun i j => hs _ _
      have ih := psdCheck0_sound n (drop0 A) hsD hD (fun i => u i.succ)
      have e : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * (A i j : ℝ) * u j =
          ∑ i : Fin n, ∑ j : Fin n, u i.succ * (drop0 A i j : ℝ) * u j.succ := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.sum_univ_succ, h00, hrow', hcol, drop0, Rat.cast_zero, mul_zero, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero]
      rw [e]
      exact ih

/-- **Interface.** A computed `psdCheck0` of the symmetric part of a reindexed rational matrix
gives `vᵀ A v ≥ 0` for every real `v`. -/
theorem vform_nonneg_of_check0 {ι : Type*} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι)
    (A : Matrix ι ι ℚ) (B : Fin n → Fin n → ℚ) (hB : ∀ i j, B i j = A (e i) (e j))
    (h : psdCheck0 n (symF B) = true) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ v := by
  have hs : ∀ i j, symF B i j = symF B j i := fun i j => by simp only [symF]; ring
  have key := psdCheck0_sound n (symF B) hs h (fun i => v (e i))
  have e1 : v ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ)) *ᵥ v =
      ∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, hB]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc : ∑ i, ∑ j, v (e i) * (B j i : ℝ) * v (e j) =
      ∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, v (e i) * (symF B i j : ℝ) * v (e j) =
      ∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) := by
    calc ∑ i, ∑ j, v (e i) * (symF B i j : ℝ) * v (e j)
        = (∑ i, ∑ j, v (e i) * (B i j : ℝ) * v (e j) +
            ∑ i, ∑ j, v (e i) * (B j i : ℝ) * v (e j)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [symF]
          push_cast
          ring
      _ = _ := by rw [hc]; ring
  rw [e1, ← e2]
  exact key

/-- Regression guard (a fixed exact instance): the singular matrix `[[1, 1], [1, 1]]` passes, with
one exact zero pivot after the first step. -/
theorem psdCheck0_guard : psdCheck0 2 (fun i j => if i = j then 1 else 1) = true := by
  decide +kernel

end G1AbsExact.Family
