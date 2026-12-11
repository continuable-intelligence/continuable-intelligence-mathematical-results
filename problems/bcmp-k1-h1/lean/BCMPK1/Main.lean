import BCMPK1.Upper
import BCMPK1.Lower

/-!
# `m(H_1) = 2`

The three winning sets of `H_1` are Borel (`h1_isBorel`), Eve wins with two memory states
(`h1_upper`), and with no memory set of at most one element (`h1_lower`).
-/

set_option autoImplicit false

namespace BCMPK1

theorem main : Statement :=
  ⟨h1_isBorel, h1_upper, fun M _ hM => h1_lower M hM⟩

end BCMPK1
