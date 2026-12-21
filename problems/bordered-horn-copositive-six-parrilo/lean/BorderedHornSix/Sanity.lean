import BorderedHornSix.Vertex

/-!
# Sanity of `Statement`

* `borderedHorn_diag`, `borderedHorn_castSucc`, `borderedHorn_last`: the family is the
  unit-diagonal matrices `[[H, b], [bᵀ, 1]]` of Question 5.1 with leading block the Horn matrix.
* `main_witness`, `statement_witness`: the hypothesis holds (at `b = 0`, i.e. `diag(H, 1)`), and
  there the conclusion holds with `r = 1` (`borderedHorn_zero_mem`).
* `vtx_copositive`: the hypothesis allows borders with negative entries: `b = (-1, 1, 1, 1, -1)`
  (the border `vtx`, `borderedHorn_vtx_mem`).
* `not_copositive_neg_two`: the hypothesis is not implied by the shape of the family: the border
  `b = (-2, 0, 0, 0, 0)` gives a non-copositive member (`x = e₀ + e₅`).
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

theorem borderedHorn_diag (b : Fin 5 → ℝ) (i : Fin 6) : borderedHorn b i i = 1 := by
  fin_cases i <;> simp [borderedHorn]

theorem borderedHorn_castSucc (b : Fin 5 → ℝ) (i j : Fin 5) :
    borderedHorn b (Fin.castSucc i) (Fin.castSucc j) = horn i j := by
  fin_cases i <;> fin_cases j <;> simp [borderedHorn, horn]

theorem borderedHorn_last (b : Fin 5 → ℝ) (i : Fin 5) :
    borderedHorn b (Fin.castSucc i) 5 = b i ∧ borderedHorn b 5 (Fin.castSucc i) = b i := by
  fin_cases i <;> simp [borderedHorn]

/-- The hypothesis of `Statement` is satisfiable: `diag(H, 1)` is copositive. -/
theorem main_witness : ∃ b : Fin 5 → ℝ, borderedHorn b ∈ copositive 6 :=
  ⟨0, parrilo_subset_copositive 6 1 borderedHorn_zero_mem⟩

/-- At the witness the conclusion holds, with an all-ones diagonal. -/
theorem statement_witness :
    borderedHorn 0 ∈ copositive 6 ∧ (∀ i, borderedHorn 0 i i = 1) ∧
      ∃ r : ℕ, borderedHorn 0 ∈ parrilo 6 r :=
  ⟨parrilo_subset_copositive 6 1 borderedHorn_zero_mem, borderedHorn_diag 0,
    1, borderedHorn_zero_mem⟩

/-- A copositive member with negative border entries. -/
theorem vtx_copositive : borderedHorn vtx ∈ copositive 6 :=
  parrilo_subset_copositive 6 1 borderedHorn_vtx_mem

/-- Negative witness: a member of the family outside `COP_6`. -/
theorem not_copositive_neg_two : borderedHorn ![-2, 0, 0, 0, 0] ∉ copositive 6 := by
  rintro ⟨-, h⟩
  have := h ![1, 0, 0, 0, 0, 1] (by intro i; fin_cases i <;> simp)
  simp [borderedHorn, dotProduct, mulVec, Fin.sum_univ_six] at this
  norm_num at this

end BorderedHornSix
