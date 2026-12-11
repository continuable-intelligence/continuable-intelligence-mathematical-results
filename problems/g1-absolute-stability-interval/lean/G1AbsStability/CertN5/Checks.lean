import G1AbsStability.CertN5.Defs

set_option autoImplicit false

/-!
# Kernel checks of the strict LMI (7) and of `X ⪰ 0` for the certificate N = 5, κ = 107/50
-/

namespace G1AbsStability.CertN5

theorem lmiOK_true : lmiOK = true := by decide +kernel

theorem xOK_true : xOK = true := by decide +kernel

end G1AbsStability.CertN5
