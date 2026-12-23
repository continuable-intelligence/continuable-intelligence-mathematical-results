import BorceaDegreeFour.TrackerCert
import BorceaDegreeFour.Split

set_option autoImplicit false

/-!
# With K4t proved, `Statement` reduces to the convex case K4c

`statement_of_k4c`: `K4c → Statement` (`statement_iff_k4ct`, Proposition 9 of the note, and `k4t`,
Theorem 13). A reduction step, not a hypothesis of `main`.
-/

namespace BorceaDegreeFour

/-- With K4t a theorem, the convex case K4c alone gives `Statement` (reduction step). -/
theorem statement_of_k4c (h : K4c) : Statement := statement_iff_k4ct.mpr ⟨h, k4t⟩

end BorceaDegreeFour
