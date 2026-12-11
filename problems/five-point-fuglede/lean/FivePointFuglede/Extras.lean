import FivePointFuglede.Statement

set_option autoImplicit false

/-!
# Extras

A fact used in the text of the note: for `c > 0` the bordering value is below `c + 1`.
-/

namespace FivePointFuglede

/-- For `c > 0`, `(c + √(c² + 4)) / 2 < c + 1`. -/
theorem bordering_lt_add_one {c : ℝ} (hc : 0 < c) : bordering c < c + 1 := by
  have h : √(c ^ 2 + 4) < c + 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  unfold bordering
  linarith

end FivePointFuglede
