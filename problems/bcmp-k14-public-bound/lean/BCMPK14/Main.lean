import BCMPK14.Upper
import BCMPK14.Instance
import BCMPK14.Borel
import BCMPK14.Lower

/-!
# The main theorem

`main : Statement`: the class theorem (`upper`, the strategy `pubSigma` with two memory states wins
every game of the class), and the theorem on `H_s^pub`: two states (`card_pState`), Borel sets
(`isBorel`), membership in the class (`isPublicBound`), the upper bound as an instance of
`upper`, and the lower bound (`lower`: no memory set of at most one element wins).
-/

set_option autoImplicit false

namespace BCMPK14

/-- **Theorem** (ours): `PublicBoundTwo` for the class and `HsPubMemory` for `H_s^pub`. -/
theorem main : Statement :=
  ⟨upper, fun s hs =>
    ⟨card_pState, isBorel s hs, isPublicBound s hs,
      upper s PState (HsPub s hs) .p (pubBound s hs) (isPublicBound s hs), lower s hs⟩⟩

end BCMPK14
