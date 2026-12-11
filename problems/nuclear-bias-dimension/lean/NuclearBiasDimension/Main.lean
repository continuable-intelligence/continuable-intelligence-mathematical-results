import NuclearBiasDimension.PlaneTwo
import NuclearBiasDimension.CounterAll

set_option autoImplicit false

/-!
# The main theorem
-/

namespace NuclearBiasDimension

/-- The nuclear norm conjecture holds exactly for the sizes `0`, `1` and `2`. -/
theorem main : Statement := by
  intro n
  constructor
  · intro h
    by_contra hcon
    exact not_conjecture_of_ge (by omega) h
  · intro hn
    interval_cases n
    · exact conjecture_zero
    · exact conjecture_one
    · exact conjecture_two

/-- The least size in which the conjecture fails is three. -/
theorem main_isLeast : IsLeast {n : ℕ | ¬ NuclearConjecture n} 3 := isLeast_of_statement main

end NuclearBiasDimension
