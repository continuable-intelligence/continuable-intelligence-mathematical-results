import TernaryCones.Example

set_option autoImplicit false

/-!
# Checks of the definitions

* `cone_nonneg`: the forms of a cone are nonnegative on `ℝ³`.
* `cone_empty`: without conditions on the coordinates the cone consists of the sums of squares.
* `realPoints_univ`: the values of the monomials at a real point are a real point of the variety.
* `cone_isHomogeneous`: the cones consist of forms of degree `2 d`.
* `statement_witness`: an order and monomials that satisfy the hypotheses of the statement.
* `example_witness`: indices that satisfy the hypotheses of the statement of the example.
-/

namespace TernaryCones

open scoped MonomialOrder

variable {d : ℕ}

theorem cone_nonneg {M : Set (Exponent d)} {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ cone M)
    (x : Fin 3 → ℝ) : 0 ≤ MvPolynomial.eval x f := by
  obtain ⟨A, -, rfl, hq⟩ := hf
  rw [eval_gram]
  exact hq _ (realParam_subset M (value_mem_realParam M x))

theorem cone_empty : cone (∅ : Set (Exponent d)) = sumsOfSquares d :=
  cone_eq_sumsOfSquares fun _ h => absurd h (Set.notMem_empty _)

theorem realPoints_univ (x : Fin 3 → ℝ) :
    (fun α : Exponent d => value x α.1) ∈ realPoints (Set.univ : Set (Exponent d)) :=
  realParam_subset _ (value_mem_realParam _ x)

theorem cone_isHomogeneous {M : Set (Exponent d)} {f : MvPolynomial (Fin 3) ℝ} (hf : f ∈ cone M) :
    f.IsHomogeneous (2 * d) := by
  obtain ⟨A, -, rfl, -⟩ := hf
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun β _ => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [map_add, degree_exponent, degree_exponent, two_mul]

/-- The hypotheses of the statement and its three cases are satisfiable. -/
theorem statement_witness : ∃ m : MonomialOrder.{0, 0} (Fin 3),
    ∃ (_ : mon 0 0 1 ≺[m] mon 0 1 0) (_ : mon 0 1 0 ≺[m] mon 1 0 0), ∃ d, ∃ (_ : 3 ≤ d),
      (∃ α : Exponent d, ∃ (_ : mon (d - 2) 0 2 ≺[m] α.1), True) ∧
      (∃ α : Exponent d, ∃ (_ : α.1 ≺[m] mon (d - 2) 0 2), True) ∧
      ∃ α : Exponent d, ∃ (_ : α.1 = mon (d - 2) 0 2) (_ : mon 1 0 2 ≺[m] mon 0 3 0), True :=
  ⟨exampleOrder, example_order_one, example_order_zero, 5, by norm_num,
    ⟨ex 5 0 0 (by norm_num), key_lt (by norm_num), trivial⟩,
    ⟨ex 5 0 5 (by norm_num), key_lt (by norm_num), trivial⟩,
    ⟨ex 5 0 2 (by norm_num), rfl, example_order_cube, trivial⟩⟩

/-- The hypotheses on the indices of the example are satisfiable. -/
theorem example_witness : (∃ i : ℕ, ∃ (_ : i ≤ 8), True) ∧
    ∃ i : ℕ, ∃ (_ : 8 ≤ i) (_ : i < 18), True :=
  ⟨⟨8, le_rfl, trivial⟩, 8, le_rfl, by norm_num, trivial⟩

end TernaryCones
