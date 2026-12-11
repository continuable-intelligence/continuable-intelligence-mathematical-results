import PartitionDiameter.Diameter

/-!
# Instances
-/

set_option autoImplicit false

namespace PartitionPolytope.Sanity

open Finset

theorem main_diameter_witness : ∃ ε : ℝ, ∃ _ : 0 < ε, True := ⟨1, one_pos, trivial⟩

theorem main_asymptotic_witness : ∃ ε : ℝ, ∃ _ : 0 < ε, True := ⟨1, one_pos, trivial⟩

/-- The polytope of two clusters of size one is not a point. -/
theorem two_vertices : ∃ x ∈ (partitionPolytope (Fin 2) (fun _ : Fin 2 => 1)).extremePoints ℝ,
    ∃ y ∈ (partitionPolytope (Fin 2) (fun _ : Fin 2 => 1)).extremePoints ℝ, x ≠ y := by
  have h : shape (id : Fin 2 → Fin 2) = fun _ => 1 := by
    funext v; fin_cases v <;> rfl
  have h' : shape (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) = fun _ => 1 := by
    funext v; fin_cases v <;> rfl
  rw [← h, extremePoints_partitionPolytope]
  refine ⟨_, ⟨id, rfl, rfl⟩, _, ⟨Equiv.swap (0 : Fin 2) 1, h'.trans h.symm, rfl⟩, ?_⟩
  refine incidence_ne fun he => ?_
  have := congrFun he 0
  simp at this

/-- Two different partitions of the same shape: the side conditions of `StatementAsymptotic`. -/
theorem two_partitions : ∃ ε : ℝ, 0 < ε ∧ ∃ p p' : Fin 2 → Fin 2,
    shape p = shape p' ∧ p ≠ p' ∧ maxOutDegree p p' = 1 := by
  refine ⟨1, one_pos, id, fun j => j + 1, ?_, ?_, ?_⟩
  · funext v; fin_cases v <;> rfl
  · exact fun h => absurd (congrFun h 0) (by decide)
  · rfl

end PartitionPolytope.Sanity
