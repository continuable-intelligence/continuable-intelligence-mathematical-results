import ExactGapFamilyTwo.BaseESD28
import ExactGapFamilyTwo.RowOdd

/-!
# `Statement` from the rows `ESD_2(d)` and `ESD_1(d - 2)` at the weight `a = 1`

With `ESD_0` at the weight `a = 1` in the kernel (`RowOdd.esd0_one`), the third of the three
degree-two rows of `statement_of_ESD_ge_nine` holds at `a = 1` for every `d ≥ 9` (`d - 4 ≥ 5`),
so `Statement` follows from the two remaining rows
`∀ d ≥ 9, BaseESDAll 2 d 1 ∧ BaseESDAll 1 (d - 2) 1` (`statement_of_ESD_weight_one`).
No `decide`, no `fin_cases`; `omega` once, in `statement_of_ESD_weight_one`
(`3 ≤ d - 4` from `9 ≤ d`).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- **`Statement` from the rows `ESD_2(d)`, `ESD_1(d - 2)` at the weight `1`** (`ESD_0` at the
weight `1` supplied by `RowOdd.esd0_one`). -/
theorem statement_of_ESD_weight_one
    (h : ∀ d, 9 ≤ d → BaseESDAll 2 d 1 ∧ BaseESDAll 1 (d - 2) 1) :
    Statement :=
  statement_of_ESD_ge_nine fun d hd =>
    ⟨1, zero_le_one, (h d hd).1, (h d hd).2, RowOdd.esd0_one (d - 4) (by omega)⟩

/-- Satisfiability witness of the body of the hypothesis of `statement_of_ESD_weight_one` (a
regression guard on one fixed instance, not evidence): `d = 8`, both rows in the kernel. -/
theorem esd_weight_one_hyp_witness : BaseESDAll 2 8 1 ∧ BaseESDAll 1 (8 - 2) 1 :=
  ⟨baseESDAll_two_eight, baseESDAll_one_six⟩

end ExactGapFamilyTwo
