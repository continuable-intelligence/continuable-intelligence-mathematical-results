import CrossMoments.RankUpper
import CrossMoments.RankLower

/-! # The least total rank -/

set_option autoImplicit false

namespace CrossMoments

theorem main_rank : StatementRank := by
  intro q k S₀ a b hM
  obtain ⟨N, hN, hle⟩ := exists_small_rank hM
  have hge := totalRank_ge hM hN
  refine ⟨?_, fun N' hN' => totalRank_ge hM hN'⟩
  rw [le_antisymm hge hle]
  exact hN

end CrossMoments
