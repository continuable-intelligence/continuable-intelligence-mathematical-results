import HarmonicRegion.Checker

set_option autoImplicit false

namespace HarmonicRegion

theorem cert_holds : cert 420 (4 * (10 ^ 1000 * 10)) 2000 = true := by
  decide +kernel

end HarmonicRegion
