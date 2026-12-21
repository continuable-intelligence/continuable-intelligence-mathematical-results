import G1OddZamesFalb.Stability.Threshold
import G1OddZamesFalb.Sanity

set_option autoImplicit false

/-!
# The main theorem

`main` assembles three proved facts:

* `oddRobustlyStable_iff` (Stability/Threshold.lean): for `κ > 0`, robust stability over the odd
  members of `Δ₁(0, κ)` holds exactly when `κ < 37/17` (sufficiency through the odd window
  inequality and an exact dissipation certificate, `oddRobustlyStable`; necessity through the
  linear member, `not_oddRobustlyStable`);
* `oddOZFTest_threshold` (Test/OneTap.lean): the odd test certifies `G₁` for every
  `0 < κ < 37/17` (one-tap multiplier at the vertex `a*` of the discriminant) and for no
  `κ ≥ 37/17` (the frequency `ω = 0`).

The comparison with the general slope-restricted class, `κ_abs^odd(G₁) = 37/17 > 73/34 ≥
κ_abs(G₁)`, is the separate theorem `a2_prime` (Stability/Threshold.lean).
-/

namespace G1OddZamesFalb

/-- For every slope bound `κ > 0`: robust stability of the loop of `G₁` over the odd members of
`Δ₁(0, κ)` ⇔ `κ < 37/17` ⇔ the odd O'Shea-Zames-Falb test certifies `G₁` at `κ`. -/
theorem main : Statement := fun κ hκ0 =>
  ⟨oddRobustlyStable_iff hκ0,
    ⟨oddOZFTest_threshold.1 κ hκ0,
      fun h => lt_of_not_ge fun hk => oddOZFTest_threshold.2 κ hk h⟩⟩

end G1OddZamesFalb
