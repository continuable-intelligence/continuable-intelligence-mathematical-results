import CrossRank.Upper
import CrossRank.Lower

/-! # The least total rank -/

set_option autoImplicit false

namespace CrossRank

theorem main : Statement := by
  intro q k S₀ a b hM hX hY
  obtain ⟨col, hcol⟩ := exists_gram hM
  obtain ⟨N, hN, hle⟩ := exists_small_rank hM hX hY
  refine ⟨?_, fun N' hN' => totalRank_ge hcol hN'⟩
  rw [le_antisymm (totalRank_ge hcol hN) hle]
  exact hN

end CrossRank
