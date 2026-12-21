import BorderedHornSix.Polyhedron

/-!
# `main : Statement`

Every copositive bordered Horn matrix `[[H, b], [bᵀ, 1]]` lies in `K_6^{(1)}` (`main_explicit`).
Take an index `i` where `b` is least (`Finset.exists_min_image`), rotate the border so that this
entry sits at `0` (`borderedHorn_rot_mem_copositive`), apply NEC and DEC there, and rotate back
(`borderedHorn_rot_mem_parrilo`). `main` is the existential form with `r = 1`.
-/

set_option autoImplicit false

namespace BorderedHornSix

/-- Level one for the whole family: every copositive `[[H, b], [bᵀ, 1]]` lies in `K_6^{(1)}`. -/
theorem main_explicit (b : Fin 5 → ℝ) (h : borderedHorn b ∈ copositive 6) :
    borderedHorn b ∈ parrilo 6 1 := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
  have hrot : borderedHorn (fun j => b (j + i)) ∈ parrilo 6 1 := by
    refine dec_min_zero (fun j => (nec h (j + i)).1) (fun j => ?_) (fun j => ?_)
    · rw [add_right_comm]; exact (nec h (j + i)).2
    · rw [zero_add]; exact hi _ (Finset.mem_univ _)
  have := borderedHorn_rot_mem_parrilo (-i) hrot
  simpa using this

/-- The hypothesis of `main` holds (at `b = 0`, i.e. `diag(H, 1)`), in the telescope form the gate
reads; the same object as `main_witness`. -/
theorem main_telescope_witness : ∃ b : Fin 5 → ℝ, ∃ (_ : borderedHorn b ∈ copositive 6), True :=
  ⟨0, parrilo_subset_copositive 6 1 borderedHorn_zero_mem, trivial⟩

/-- Question 5.1 of arXiv:2205.05381v1 for the bordered Horn matrices, with `r = 1`. -/
theorem main : Statement := fun b h => ⟨1, main_explicit b h⟩

end BorderedHornSix
