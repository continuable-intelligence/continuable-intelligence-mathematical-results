import PairMortalityThree.Transfer
import PairMortalityThree.Factor

/-!
# `main : Statement`
-/

set_option autoImplicit false

namespace PairMortalityThree

theorem main : Statement :=
  ⟨fun B hB => exists_factor (n := 2) B hB,
    fun A C L => ⟨mortal_pair_iff A C L, fun k => recurrence A C L k⟩⟩

end PairMortalityThree
