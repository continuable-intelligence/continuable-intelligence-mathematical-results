import RotaBinary.BridgeForward
import RotaBinary.BridgeBackward

/-!
# The bridge

Rota's basis conjecture for all binary matroids, in the grid form of Chow's Conjecture 1, is
equivalent to Rota's basis conjecture for `𝔽₂ⁿ` in every dimension.
-/

set_option autoImplicit false

namespace RotaBinary

universe u

/-- **Bridge.** `Statement ↔ VectorStatement`. -/
theorem main_bridge : BridgeStatement.{u} :=
  ⟨vectorStatement_of_statement, statement_of_vectorStatement⟩

end RotaBinary
