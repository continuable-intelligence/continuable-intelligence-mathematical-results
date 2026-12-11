import NuclearBiasDimension.Counter3
import NuclearBiasDimension.Embed

set_option autoImplicit false

/-!
# The conjecture fails in every dimension at least three
-/

namespace NuclearBiasDimension

/-- **The conjecture fails for every size at least three.** -/
theorem not_conjecture_of_ge {n : ℕ} (hn : 3 ≤ n) : ¬ NuclearConjecture n := by
  induction n, hn using Nat.le_induction with
  | base => exact Example3.not_conjecture
  | succ n _ ih => exact fun h => ih (conjecture_of_succ h)

end NuclearBiasDimension
