import ZarembaTwoSeven.Pairs

set_option autoImplicit false

namespace ZarembaTwoSeven

open Mat

/-- The pair with the denominator `32`: `7 / 32 = [0; 4, 1, 1, 3]` and
`23 / 32 = [0; 1, 2, 1, 1, 3, 1]`. One fixed certificate; its continuant matrices are multiplied by
`norm_num`. -/
theorem pair_32 : Pair 32 := by
  refine ⟨[4, 1, 1], [1, 2, 1, 1], [4, 1, 1, 3], [1, 2, 1, 1, 3, 1],
    ⟨4, _, by omega, by omega, rfl⟩, ⟨2, _, by omega, by omega, rfl⟩,
    by simp [Letters], by simp [Letters], ?_, ?_, ?_, ?_, ?_,
    .inl ⟨⟨2, by omega, by omega, rfl⟩, ⟨3, by omega, by omega, rfl⟩, ?_⟩⟩ <;>
  norm_num [mat, det]

end ZarembaTwoSeven
