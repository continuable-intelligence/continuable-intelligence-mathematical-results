import RotaBinary.BlockTriangularArrangement
import RotaBinary.BridgeMain

/-!
# The gluing of `R2'` and the topic statement

`RaiseStatement` is the gluing asked of the block-triangular route: `R2'` at `a` and at `b` gives
`R2'` at `a + b + 1`. At `a = 0` it is the step `R2' b → R2' (b + 1)`, and `R2' 0` holds, so the
gluing is equivalent to `R2'` in every dimension (`raiseStatement_iff`), and it gives Rota's basis
conjecture for every binary matroid (`statement_of_raise`).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

universe u

/-- `R2'` in dimension one. -/
theorem r2'_zero : R2' 0 := r2'_of_r2 r2_zero

/-- The gluing of `R2'`: `R2' a` and `R2' b` give `R2' (a + b + 1)`. -/
def RaiseStatement : Prop :=
  ∀ a b : ℕ, R2' a → R2' b → R2' (a + b + 1)

/-- The gluing gives `R2'` in every dimension through its instances at `a = 0`. -/
theorem r2'_of_raise (h : RaiseStatement) : ∀ n, R2' n
  | 0 => r2'_zero
  | n + 1 => by simpa using h 0 n r2'_zero (r2'_of_raise h n)

/-- **The gluing is `R2'` itself.** -/
theorem raiseStatement_iff : RaiseStatement ↔ ∀ n, R2' n :=
  ⟨r2'_of_raise, fun h _ _ _ _ => h _⟩

/-- `R2'` in every dimension gives Rota's basis conjecture for `𝔽₂ⁿ` in every dimension. -/
theorem vectorStatement_of_forall_r2' (h : ∀ n, R2' n) : VectorStatement := by
  rw [vectorStatement_iff_forall_at]
  intro N
  cases N with
  | zero => exact vectorStatementAt_of_le_two (by norm_num)
  | succ n => exact vectorStatementAt_of_r2' (h n)

/-- **The gluing gives the topic statement**: Rota's basis conjecture for every binary matroid. -/
theorem statement_of_raise (h : RaiseStatement) : Statement.{u} :=
  statement_of_vectorStatement (vectorStatement_of_forall_r2' (r2'_of_raise h))

end RotaBinary
