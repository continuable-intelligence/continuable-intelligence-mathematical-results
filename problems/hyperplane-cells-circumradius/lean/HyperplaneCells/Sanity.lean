import HyperplaneCells.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace HyperplaneCells

open scoped RealInnerProductSpace

/-- The hypotheses on the dimension and on the number of measurements are satisfiable. -/
theorem main_witness : ∃ (n : ℕ) (_ : 2 ≤ n) (m : ℕ) (_ : m < n), True :=
  ⟨2, le_rfl, 1, by norm_num, trivial⟩

/-- Two measurements in the plane: the value `√(1 / 2)` is attained and is the smallest. -/
theorem isLeast_two : IsLeast (errors 2 2) √(1 / 2) := by
  have := (main 2 le_rfl).1
  norm_num at this ⊢
  exact this

/-- In dimension one a single measurement achieves the error `1 / 2`, so the hypothesis `2 ≤ n` is
needed. -/
theorem half_mem_errors_one : (1 / 2 : ℝ) ∈ errors 1 1 := by
  refine ⟨fun _ => EuclideanSpace.single 0 1, fun _ => 0,
    fun ε => EuclideanSpace.single 0 (if ε 0 then 1 / 2 else -(1 / 2)), fun x hx => ?_⟩
  have hx0 : x = EuclideanSpace.single 0 (x 0) := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  have h2 : |x 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x 0).trans hx
  have h3 := abs_le.1 h2
  set ε := bits (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ => 0) x with hε
  have h1 : ε 0 = decide (0 ≤ x 0) := by
    simp [hε, bits, EuclideanSpace.inner_single_left]
  have h4 : ‖x - EuclideanSpace.single 0 (if ε 0 then 1 / 2 else -(1 / 2))‖ =
      |x 0 - if ε 0 then 1 / 2 else -(1 / 2)| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [h4, abs_le]
  cases hε0 : ε 0
  · rw [hε0, eq_comm, decide_eq_false_iff_not, not_le] at h1
    simp only [Bool.false_eq_true, if_false]
    constructor <;> linarith [h3.1]
  · rw [hε0, eq_comm, decide_eq_true_eq] at h1
    simp only [if_true]
    constructor <;> linarith [h3.2]

end HyperplaneCells
