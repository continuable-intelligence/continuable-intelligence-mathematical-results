import FivePointFuglede.Five
import FivePointFuglede.Mobius
import FivePointFuglede.Polygon

set_option autoImplicit false

/-!
# The main theorem
-/

namespace FivePointFuglede

theorem main : Statement :=
  ⟨⟨two_mem, exists_least⟩, fun _ hc => bipyramid_le hc,
    fun _ _ _ _ hc0 hc => bordering_mem hc0 hc, fun _ _ _ _ _ _ hΔ hS => mobius_eq hΔ hS,
    conj_eq, fun _ hn => polygon_least hn⟩

end FivePointFuglede
