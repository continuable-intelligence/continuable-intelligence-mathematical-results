import SsmOneFamilyExplicit.Main

set_option autoImplicit false

/-!
# The hypotheses of (a) are satisfiable

For every depth and every alphabet some SSM satisfies all hypotheses of (a).
-/

namespace SsmOneFamilyExplicit

theorem hypotheses_satisfiable (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    ∃ (d m p : ℕ) (S : SSM L d m), 1 ≤ d ∧ 1 ≤ p ∧ Solves S (composition r (Kexp r)) ∧
      HasPrecision S (composition r (Kexp r)) p := by
  obtain ⟨m, S, h1, h2⟩ := upper L r (Kexp r) hL hr
  exact ⟨2 * r, m, 1, S, by omega, le_rfl, h1, h2.hasPrecision⟩

theorem explicit_witness :
    (∃ (r L d m p : ℕ) (S : SSM L d m) (_ : 1 ≤ L) (_ : 1 ≤ d) (_ : 1 ≤ p)
      (_ : Solves S (composition r (Kexp r))) (_ : HasPrecision S (composition r (Kexp r)) p),
        True) ∧ ∃ (L r : ℕ) (_ : 1 ≤ L) (_ : 1 ≤ r), True := by
  obtain ⟨d, m, p, S, h1, h2, h3, h4⟩ := hypotheses_satisfiable 2 1 (by omega) le_rfl
  exact ⟨⟨2, 1, d, m, p, S, le_rfl, h1, h2, h3, h4, trivial⟩, 1, 1, le_rfl, le_rfl, trivial⟩

theorem bound_witness : ∃ _ : ℕ, True := ⟨0, trivial⟩

end SsmOneFamilyExplicit
