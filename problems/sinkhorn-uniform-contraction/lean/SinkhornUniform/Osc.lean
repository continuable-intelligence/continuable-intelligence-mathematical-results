import SinkhornUniform.Statement

set_option autoImplicit false

/-!
# The oscillation and the ergodic coefficient
-/

namespace SinkhornUniform

variable {n : ℕ}

theorem sub_le_osc (v : Fin n → ℝ) (i j : Fin n) : v i - v j ≤ osc v := by
  have h1 := le_ciSup (Set.finite_range v).bddAbove i
  have h2 := ciInf_le (Set.finite_range v).bddBelow j
  rw [osc]
  linarith

theorem osc_le [NeZero n] {v : Fin n → ℝ} {c : ℝ} (h : ∀ i j, v i - v j ≤ c) : osc v ≤ c := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := v)
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := v)
  rw [osc, ← hi, ← hj]
  exact h i j

theorem osc_nonneg [NeZero n] (v : Fin n → ℝ) : 0 ≤ osc v := by
  have := sub_le_osc v 0 0
  linarith

theorem osc_smul_le [NeZero n] (c : ℝ) (v : Fin n → ℝ) :
    c * osc v ≤ osc fun i => c * v i := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := v)
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := v)
  have h := sub_le_osc (fun i => c * v i) i j
  rw [osc, ← hi, ← hj, mul_sub]
  exact h

/-- The ergodic coefficient is at most `t`. -/
def Contr (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Prop :=
  ∀ (i j : Fin n) (S : Finset (Fin n)), ∑ k ∈ S, (P i k - P j k) ≤ t

/-- The contraction of the oscillation. -/
theorem Contr.mulVec_sub_le [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hP : Contr P t)
    (hrow : ∀ i, ∑ j, P i j = 1) (v : Fin n → ℝ) (i j : Fin n) :
    P.mulVec v i - P.mulVec v j ≤ t * osc v := by
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := v)
  have hmin : ∀ k, v a ≤ v k := fun k => by
    rw [ha]
    exact ciInf_le (Set.finite_range v).bddBelow k
  have h1 : P.mulVec v i - P.mulVec v j = ∑ k, (P i k - P j k) * (v k - v a) := by
    have h2 : ∀ r, ∑ k, P r k * (v k - v a) = P.mulVec v r - v a := fun r => by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul, Matrix.mulVec,
        dotProduct]
    simp only [sub_mul, Finset.sum_sub_distrib, h2]
    ring
  classical
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 ≤ P i k - P j k)]
  have h3 : ∑ k ∈ Finset.univ.filter (fun k => 0 ≤ P i k - P j k), (P i k - P j k) * (v k - v a) ≤
      ∑ k ∈ Finset.univ.filter (fun k => 0 ≤ P i k - P j k), (P i k - P j k) * osc v :=
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (sub_le_osc v k a) (Finset.mem_filter.1 hk).2
  have h4 : ∑ k ∈ Finset.univ.filter (fun k => ¬ 0 ≤ P i k - P j k),
      (P i k - P j k) * (v k - v a) ≤ 0 :=
    Finset.sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg
      (not_le.1 (Finset.mem_filter.1 hk).2).le (sub_nonneg.2 (hmin k))
  rw [← Finset.sum_mul] at h3
  have h5 := mul_le_mul_of_nonneg_right
    (hP i j (Finset.univ.filter fun k => 0 ≤ P i k - P j k)) (osc_nonneg v)
  linarith

theorem Contr.nonneg {P : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} [NeZero n] (hP : Contr P t) :
    0 ≤ t := by simpa using hP 0 0 ∅

/-- The bound for the ergodic coefficient in the class of kernels. -/
theorem Kernel.transpose {κ : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : Kernel n κ P) :
    Kernel n κ P.transpose where
  pos i j := hP.pos j i
  row i := hP.col i
  col j := hP.row j
  cross i j k l := by
    have := hP.cross k l i j
    simp only [Matrix.transpose_apply]
    linarith

end SinkhornUniform
