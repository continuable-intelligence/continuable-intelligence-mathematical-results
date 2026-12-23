import G1AbsExact.Family.Defs

set_option autoImplicit false

/-!
# Kernel checks of the family certificate other than the cones

`decide +kernel` evaluates fixed computations on the fixed certificate of `Family/Data.lean`
(not a family growing with a size parameter): the Lukács coefficient identities, the
semidefiniteness of `A₀` (three exact zero pivots, the orbit directions), `A₁`, `X₀`, `X₀ + X₁`,
and `c > 0`.
-/

namespace G1AbsExact.Family

theorem lukOK_true : lukOK = true := by decide +kernel

theorem a0OK_true : a0OK = true := by decide +kernel

theorem a1OK_true : a1OK = true := by decide +kernel

theorem x0OK_true : x0OK = true := by decide +kernel

theorem xeOK_true : xeOK = true := by decide +kernel

theorem cOK_true : cOK = true := by decide +kernel

end G1AbsExact.Family
