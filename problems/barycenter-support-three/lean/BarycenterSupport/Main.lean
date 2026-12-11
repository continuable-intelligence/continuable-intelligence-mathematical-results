import BarycenterSupport.Lower

set_option autoImplicit false

/-!
# `s(3, 3) = 7`

The first conjunct is `first_conjunct`: the measure of an optimal plan of at most seven cells on
the means is a barycenter. The second is `lower`: the configuration of `Points` has no barycenter
carried by six points.
-/

namespace BarycenterSupport

/-- `s(3, 3) = 7`. -/
theorem main : Statement := ⟨first_conjunct, lower⟩

end BarycenterSupport
