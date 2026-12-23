import RotaBinary.ChowWitness

/-!
# Ranks at most two

`VectorStatementAt n` holds for `n ≤ 2`: rank `0` is empty, rank `1` is property `R2` at dimension
one (`r2_zero`), rank `2` is Chow's descent from the witness `chowAt_two_two`. Hence the target of
the project is the statement for ranks `n ≥ 3` (`vectorStatement_iff_three_le`); with
`not_chowAt_two_three`, the width `n - 1` of Chow's descent is available only from rank `4` on, and
rank `3` needs its own certificate.
-/

set_option autoImplicit false

namespace RotaBinary

theorem vectorStatementAt_zero : VectorStatementAt 0 :=
  fun _ _ => ⟨fun i => i.elim0, fun j => j.elim0⟩

theorem vectorStatementAt_one : VectorStatementAt 1 :=
  vectorStatementAt_of_r2 r2_zero

theorem vectorStatementAt_two : VectorStatementAt 2 :=
  vectorStatementAt_of_chowAt le_rfl le_rfl chowAt_two_two

theorem vectorStatementAt_of_le_two {n : ℕ} (hn : n ≤ 2) : VectorStatementAt n := by
  interval_cases n
  · exact vectorStatementAt_zero
  · exact vectorStatementAt_one
  · exact vectorStatementAt_two

/-- The target reduces to ranks at least three. -/
theorem vectorStatement_iff_three_le :
    VectorStatement ↔ ∀ n, 3 ≤ n → VectorStatementAt n := by
  rw [vectorStatement_iff_forall_at]
  refine ⟨fun h n _ => h n, fun h n => ?_⟩
  rcases le_or_gt n 2 with hn | hn
  · exact vectorStatementAt_of_le_two hn
  · exact h n hn

end RotaBinary
