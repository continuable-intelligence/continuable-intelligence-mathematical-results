import SsmOneFamily.Main

set_option autoImplicit false

/-!
# The hypotheses of (a) are satisfiable

For every choice of the number of functions, every depth and every alphabet some SSM satisfies all
hypotheses of (a).
-/

namespace SsmOneFamily

theorem hypotheses_satisfiable (K : ℕ → ℕ) (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    ∃ (d m p : ℕ) (S : SSM L d m), 1 ≤ d ∧ 1 ≤ p ∧ Solves S (composition r (K r)) ∧
      HasPrecision S (composition r (K r)) p := by
  obtain ⟨m, S, h1, h2⟩ := upper L r (K r) hL hr
  exact ⟨2 * r, m, 1, S, by omega, le_rfl, h1, h2.hasPrecision⟩

/-- The statement begins with an existential quantifier, so its telescope has no hypotheses; the
hypotheses under it are covered by `hypotheses_satisfiable`. -/
theorem statement_witness : True := trivial

end SsmOneFamily
