import BlockJacobi.Line
import BlockJacobi.Sharp

set_option autoImplicit false

/-!
# The main theorem
-/

namespace BlockJacobi

/-- The sharp Hundertmark-Simon eigenvalue inequality for block Jacobi matrices. -/
theorem main : Statement :=
  ⟨finiteBound, oneSidedBound, lineBound, fun _ _ h =>
    ⟨one_le_of_lineBound h, four_le_of_lineBound h⟩⟩

end BlockJacobi
