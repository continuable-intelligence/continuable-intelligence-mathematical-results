import DepolarizingThreshold.ErasureThreeSlots
import DepolarizingThreshold.ErasureTwoSlots

/-! The valued recursion at `p = 10/41` over the five generators.

Every `ValuedRecursionCertificate` at `p < 1/4` has a generator whose slot `T2` is negative at
`L = 1` (`exists_evOne_neg_of_certificate`), while `evOne e₂ = 1`. So a certificate at
`p = 10/41` whose generators have their three slots among the five generators (`closureOne`,
`closureTwo`, `closureThree`: the half-erasure tables and the four generators of
`separableStep`) has a generator with the slots of one of the four generators of
`separableStep`, and each of the four is excluded
(`ValuedRecursionCertificate.not_slots_stepSlot_zero`, `_one`, `_two`, `_three`). Hence no such
certificate exists (`ValuedRecursionCertificate.not_closures`,
`isEmpty_valuedRecursionCertificate_closures`).

Tactic marks: `decide`: none; `fin_cases`: 1 site (`ValuedRecursionCertificate.not_closures`,
the four generators of `separableStep`); `omega`: none.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-- No valued recursion certificate at `p = 10/41` has all its generators among the five
generators with their three slots. -/
theorem ValuedRecursionCertificate.not_closures
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3)) :
    ¬ ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₂ i = closureTwo l ∧ C.E₃ i = closureThree l := by
  intro hgen
  have hgen' : ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₃ i = closureThree l := fun i => by
    obtain ⟨l, h1, -, h3⟩ := hgen i
    exact ⟨l, h1, h3⟩
  obtain ⟨i, hi⟩ := exists_evOne_neg_of_certificate (p := 10 / 41) (by norm_num) C
  obtain ⟨l, h1, h2, h3⟩ := hgen i
  induction l using Fin.cases with
  | zero =>
    rw [h2] at hi
    simp only [closureTwo, Matrix.cons_val_zero, evOne_eTwo] at hi
    norm_num at hi
  | succ g =>
    simp only [closureOne, closureTwo, closureThree, Matrix.cons_val_succ] at h1 h2 h3
    fin_cases g
    · exact ValuedRecursionCertificate.not_slots_stepSlot_zero C hgen' i ⟨h1, h3⟩
    · exact ValuedRecursionCertificate.not_slots_stepSlot_one C hgen' i ⟨h1, h3⟩
    · exact ValuedRecursionCertificate.not_slots_stepSlot_two C hgen i ⟨h1, h2, h3⟩
    · exact ValuedRecursionCertificate.not_slots_stepSlot_three C hgen i ⟨h1, h2, h3⟩

/-- The valued recursion certificates at `p = 10/41` whose generators have their three slots
among the five generators form an empty type. -/
theorem isEmpty_valuedRecursionCertificate_closures :
    IsEmpty {C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree
      (1 - 4 * (10 / 41) / 3) //
      ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₂ i = closureTwo l ∧ C.E₃ i = closureThree l} :=
  ⟨fun C => ValuedRecursionCertificate.not_closures C.1 C.2⟩

end

end HalfErasure

end DepolarizingThreshold
