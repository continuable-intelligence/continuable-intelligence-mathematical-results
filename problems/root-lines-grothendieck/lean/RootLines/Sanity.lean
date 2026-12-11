import RootLines.Main

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace RootLines

/-- The entries of the matrix: `1 - t` on the diagonal. -/
theorem F_diag (k : ℕ) (t : ℝ) (l : Line k) : F k t l l = 1 - t := by
  rw [F, Matrix.of_apply, inner_line_self, if_pos rfl]

/-- The two lines of a pair are orthogonal. -/
theorem F_pair (k : ℕ) (t : ℝ) (q : {q : Fin k × Fin k // q.1 < q.2}) :
    F k t (q, true) (q, false) = 0 := by
  have hne : q.1.1 ≠ q.1.2 := q.2.ne
  rw [F, Matrix.of_apply, if_neg (by simp), sub_zero, inner_eq,
    ← Finset.sum_subset (Finset.subset_univ {q.1.1, q.1.2})]
  · rw [Finset.sum_pair hne, line_true, line_true, line_false, line_false, if_pos rfl, if_neg hne,
      if_neg hne.symm, if_pos rfl]
    ring
  · intro c _ hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rw [line_true, if_neg hc.1, if_neg hc.2]
    ring

/-- For `k = 3` (six lines, the diagonals of the cuboctahedron) the classical bound is `6`, the
vector value `8`, and the ratio `4/3`. -/
theorem three : vectorValue 3 (F 3 (2 / 3)) / classical (F 3 (2 / 3)) = 4 / 3 := by
  have h := (main 3 le_rfl).2.2.2.2.2
  rw [h]
  norm_num

/-- For `k = 8` the ratio `19/13` is not the largest one among the matrices `P - t I`. -/
theorem eight : ∃ t : ℝ, 2 / 3 < t ∧ 19 / 13 < vectorValue 8 (F 8 t) / classical (F 8 t) := by
  obtain ⟨t, ht, h⟩ := main_parameter 8 le_rfl
  refine ⟨t, ht, lt_of_eq_of_lt ?_ h⟩
  norm_num

/-- The hypotheses of `main` hold for some data. -/
theorem statement_witness : ∃ k : ℕ, ∃ _ : 3 ≤ k,
    (∃ (a b : Line k → ℝ) (_ : ∀ l, a l = 1 ∨ a l = -1) (_ : ∀ l, b l = 1 ∨ b l = -1), True) ∧
      (∃ (d : ℕ) (x y : Line k → EuclideanSpace ℝ (Fin d)) (_ : ∀ l, ‖x l‖ = 1)
        (_ : ∀ l, ‖y l‖ = 1), True) ∧ ∃ _ : Line k, True :=
  ⟨3, le_rfl, ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, trivial⟩,
    ⟨3, line, line, norm_line, norm_line, trivial⟩,
    (⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, true), trivial⟩

/-- The hypothesis of `main_parameter` holds for some data. -/
theorem parameter_witness : ∃ k : ℕ, ∃ _ : 8 ≤ k, True := ⟨8, le_rfl, trivial⟩

end RootLines
