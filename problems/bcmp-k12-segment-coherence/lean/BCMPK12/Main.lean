import BCMPK12.Composition

/-!
# The theorem

`main : Statement`. Memory to coherence is `forward`. Coherence to memory: `sigmaStar τ` is
winning (`sigmaStar_winning`), its residual index is at most the coherence of `τ`
(`residualIndex_sigmaStar_le`), and the backward direction of the residual-index theorem
(`BCMPK8.backward`) gives a strategy with at most `c` memory states.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

/-- **Memory as coherence of segment strategies.** -/
theorem main : Statement := by
  intro D Q _ _ _ _ G hW0 hW1 rep hrep c
  refine ⟨forward G hW1 rep hrep c, ?_⟩
  rintro ⟨σ, hσ, τ, hseg, hcoh⟩
  exact backward G.toGame .eve c (sigmaStar τ) (sigmaStar_winning G hW0 rep hrep σ hσ τ hseg)
    fun u => (residualIndex_sigmaStar_le τ u).trans (hcoh u)

end BCMPK12
