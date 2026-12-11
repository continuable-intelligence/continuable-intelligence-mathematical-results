import DivisibleIntrinsicTime.Time
import DivisibleIntrinsicTime.Cone

/-!
# The main theorem
-/

set_option autoImplicit false

namespace DivisibleIntrinsicTime

/-- Both parts: the intrinsic time and the GKSL cone. -/
theorem main : Statement := ⟨intrinsicTime, gkslCone⟩

end DivisibleIntrinsicTime
