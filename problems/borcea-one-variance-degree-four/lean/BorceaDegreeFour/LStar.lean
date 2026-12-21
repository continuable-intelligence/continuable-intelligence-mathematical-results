import BorceaDegreeFour.Cauchy

set_option autoImplicit false

/-!
# Reduction of `Statement` to the inequality `L*`

`LStar`: for four pairwise distinct zeros, if `ζ` is a critical point nearest to `a` and every
critical point is strictly nearer to some zero than `δ = ‖a - ζ‖`, then `δ ‖r_k‖ ≤ 3/2` at the
three other zeros (`r_k = rsum`, the `F''/(2F')` value).

`statement_of_lstar : LStar → Statement`: dispatch `exists_critical_or_distinct`; with `ζ` from
`exists_critical_mul_rsum_le` (nearest critical point, `δ ‖r_a‖ ≤ 3/2`), either some critical point
is at distance `≥ δ` from all zeros (`exists_critical_of_far`) or `LStar` gives the three other
bounds and `le_pVariance_of_rsum` closes. Every counterexample to `Statement` would satisfy the
hypotheses of `LStar` (nearest-zero bound), so `LStar` is the whole remaining content.
-/

namespace BorceaDegreeFour

open Polynomial

/-- The missing inequality `L*` (see the module docstring). -/
def LStar : Prop :=
  ∀ F : ℂ[X], F.natDegree = 4 → ∀ a x y z : ℂ, F.roots = a ::ₘ x ::ₘ y ::ₘ {z} →
    a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y ≠ z →
    ∀ ζ ∈ (derivative F).roots, (∀ w ∈ (derivative F).roots, ‖a - ζ‖ ≤ ‖a - w‖) →
    (∀ w ∈ (derivative F).roots, ∃ v ∈ F.roots, ‖v - w‖ < ‖a - ζ‖) →
    ‖a - ζ‖ * ‖rsum x a y z‖ ≤ 3 / 2 ∧ ‖a - ζ‖ * ‖rsum y a x z‖ ≤ 3 / 2 ∧
      ‖a - ζ‖ * ‖rsum z a x y‖ ≤ 3 / 2

/-- Reduction: `Statement` follows from `LStar`. -/
theorem statement_of_lstar (h : LStar) : Statement := by
  intro F hF a ha
  rcases exists_critical_or_distinct F hF a ha with h1 | ⟨x, y, z, hr, hax, hay, haz, hxy, hxz, hyz⟩
  · exact h1
  obtain ⟨ζ, hζ, hall⟩ := exists_critical_mul_rsum_le F hF a x y z hr hax hay haz
  have hmin : ∀ w ∈ (derivative F).roots, ‖a - ζ‖ ≤ ‖a - w‖ := fun w hw => (hall w hw).1
  have hra : ‖a - ζ‖ * ‖rsum a x y z‖ ≤ 3 / 2 := (hall ζ hζ).2
  by_cases hres : ∀ w ∈ (derivative F).roots, ∃ v ∈ F.roots, ‖v - w‖ < ‖a - ζ‖
  · obtain ⟨hx, hy, hz⟩ := h F hF a x y z hr hax hay haz hxy hxz hyz ζ hζ hmin hres
    exact ⟨ζ, hζ, le_pVariance_of_rsum F hF a x y z hr hax hay haz hxy hxz hyz _
      (norm_nonneg _) hra hx hy hz⟩
  · push Not at hres
    obtain ⟨w, hw, hfar⟩ := hres
    exact exists_critical_of_far F (by omega) a ζ w hζ hw hfar

end BorceaDegreeFour
