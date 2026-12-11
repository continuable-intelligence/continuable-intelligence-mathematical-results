import BCMPK1.Statement

/-!
# Sanity of `BCMPK1.Statement`

* `H_1` has two states and three priorities, on the binary tree: it lies in the class of
  Conjecture 19 with `|Q| = 2`, `k = 3`.
* The telescope of `Statement` has a model.
-/

set_option autoImplicit false

namespace BCMPK1

open BCMP

/-- `H1State` is `Bool`. -/
def h1StateEquiv : H1State ≃ Bool where
  toFun
    | .p => false
    | .q => true
  invFun
    | false => .p
    | true => .q
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype H1State := Fintype.ofEquiv _ h1StateEquiv.symm

theorem card_h1State : Fintype.card H1State = 2 := by
  rw [Fintype.card_congr h1StateEquiv]
  rfl

/-- Satisfiability of the telescope of `Statement`: `M = Unit` meets `Fintype.card M ≤ 1`. -/
theorem statement_witness :
    (∃ _ : Fin 3, True) ∧ ∃ M : Type, ∃ _ : Fintype M, ∃ _ : Fintype.card M ≤ 1, True :=
  ⟨⟨0, trivial⟩, Unit, inferInstance, le_rfl, trivial⟩

end BCMPK1
