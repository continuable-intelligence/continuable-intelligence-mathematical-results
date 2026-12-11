import Mathlib

set_option autoImplicit false

/-!
# Four points: the sides of the Ptolemy triangle

Copied from the Lean project of the note on the Fuglede inequality for four eigenvalues
(definitions `side` and `ptolemyConstant`, verbatim); only the namespace differs.
-/

namespace FivePointFuglede.FourPoint

/-- The sides of the Ptolemy triangle of four points, as complex numbers. -/
def side (a : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![(a 0 - a 1) * (a 2 - a 3), (a 0 - a 2) * (a 3 - a 1), (a 0 - a 3) * (a 1 - a 2)]

/-- The sum of the sines of the half-angles of the Ptolemy triangle; the angle between two
consecutive sides `u`, `v` of a triangle is the angle between the vectors `u` and `-v`. -/
noncomputable def ptolemyConstant (a : Fin 4 → ℂ) : ℝ :=
  Real.sin (InnerProductGeometry.angle (side a 0) (-side a 1) / 2) +
    Real.sin (InnerProductGeometry.angle (side a 1) (-side a 2) / 2) +
      Real.sin (InnerProductGeometry.angle (side a 2) (-side a 0) / 2)

end FivePointFuglede.FourPoint
