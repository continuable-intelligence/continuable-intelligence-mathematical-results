import Kippenhahn7.Repeated
import Kippenhahn7.Irreducible
import Kippenhahn7.Sanity

/-!
# Main theorem: Kippenhahn's conjecture in the form of Stessin and Yang fails at size `7`

The witness `W7 = (wA₁, wA₂)`: both Hermitian (`wA₁_isHermitian`, `wA₂_isHermitian`),
`charPoly wA₁ wA₂ = z₀ ^ 2 * G7` (`charPoly_W7`), and no common invariant subspace other
than `0` and `ℂ⁷` (`not_isReducible_W7`).
-/

set_option autoImplicit false

namespace Kippenhahn7

/-- An irreducible pair of Hermitian `7 × 7` matrices whose characteristic polynomial
`det(z₀ I + z₁ A₁ + z₂ A₂)` has the repeated factor `z₀`. -/
theorem main : Statement :=
  ⟨wA₁, wA₂, wA₁_isHermitian, wA₂_isHermitian, hasRepeatedFactor_W7, not_isReducible_W7⟩

/-- Equivalently, Kippenhahn's conjecture (`[SY]` Conjecture 9.1) is false at size `7`. -/
theorem not_kippenhahnAt_seven : ¬ KippenhahnAt 7 :=
  statement_iff_not_kippenhahnAt.mp main

end Kippenhahn7
