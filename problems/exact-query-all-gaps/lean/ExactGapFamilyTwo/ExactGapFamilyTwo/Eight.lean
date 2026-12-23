import ExactGapFamilyTwo.BaseFour
import ExactGapFamilyTwo.ReductionToBaseG

/-!
# `Statement` at `n = 8`, and `Statement` from `G*` alone

* `upper_eight`: the upper half at `n = 8` (gap `d = 4`): `U(8, 5)` by `U_top_of_B2` from the base
  `R(8, 0, 4)` = `Four.R_eight` (the base on eight variables at the gap `4`, through the adapter
  `Four.isUnb_four_iff`).
* `main_eight`: `Statement` at `n = 8`, both halves.
* `statement_of_Gstar`: `Statement` from `G* := ∀ d ≥ 5, G(d)` (`statement_of_G` with
  `upper_eight`).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- **The upper half of `Statement` at `n = 8`.** -/
theorem upper_eight : ComputesExactly (exactFn 8 2 (8 - 2)) (8 - 3) := by
  have hf : IsUnb (bitSign (n := 8)) (exactFn 8 2 (8 - 2)) 4 :=
    isUnb_exactFn (n := 8) (by norm_num)
  have hR : R (bitSign (n := 8)) (exactFn 8 2 (8 - 2)) (4 + 4) 0 4 :=
    Four.R_eight (isSign_bitSign 8) (Four.isUnb_four_iff.1 hf)
  have hU := U_top_of_B2 (isSign_bitSign 8) (d := 4) (by norm_num) (by decide) hf zero_le_one hR
  exact computesExactly_of_U hU

/-- **`Statement` at `n = 8`** (both halves). -/
theorem main_eight : IsLeast {T | ComputesExactly (exactFn 8 2 (8 - 2)) T} (8 - 3) :=
  ⟨upper_eight, lower_half 8 (by norm_num)⟩

/-- **`Statement` from `G* := ∀ d ≥ 5, G(d)`.** -/
theorem statement_of_Gstar (hG : ∀ d, 5 ≤ d → BaseGAll d) : Statement :=
  statement_of_G hG upper_eight

end ExactGapFamilyTwo
