import HadwigerAndPlane.CapCliqueGreedy

set_option autoImplicit false

/-!
# Caps in dimension thirteen up to 797 elements

Dimension `n = 13`. The greedy energy law (`CapGreedy.lean`) covers `|S| ≤ 512`; the clique start
`le_cm_of_cap_of_bounds` (`CapCliqueGreedy.lean`) with `β = 160`, `|L| ≤ 42` and the chord
`|S| ^ 2 + 408861 ≤ 1310 |S|` of `513 ≤ |S| ≤ 797` covers the rest. A cap in a space of
`2 ^ 13` elements with `8 cm + 4 < 2 ^ 13` therefore has at least `798` elements.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Every cap with at most `797` elements in a space of `2 ^ 13` elements has
`2 ^ 13 ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_thirteen_of_card_le [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 13) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hs : S.card ≤ 797) :
    2 ^ 13 ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hV' : Fintype.card V = 8192 := by rw [hV]; norm_num
  by_cases hA : S.card ≤ 512
  · refine two_pow_le_eight_mul_cm_of_sq_le hV (by norm_num) (by omega) ?_
    have := Nat.mul_le_mul hA hA
    norm_num
    omega
  · have hchord : S.card * S.card + 408861 ≤ 1310 * S.card := by nlinarith
    have hc : Nat.choose 42 2 = 861 := by rw [Nat.choose_two_right]
    have hcm := le_cm_of_cap_of_bounds (t := 1024) (β := 160) (l := 42)
      (b := (S.card * S.card - S.card) / 161) hcap (by omega) (by omega) ?_ ?_ ?_ ?_
    · norm_num
      omega
    · rw [hV']
      generalize S.card * S.card = q at hchord ⊢
      omega
    · generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hchord ⊢
      omega
    · rw [hV', hc]
      generalize S.card * S.card = q at hchord ⊢
      omega

/-- A cap in a space of `2 ^ 13` elements with `8 cm + 4 < 2 ^ 13` has at least `798`
elements. -/
theorem lt_card_of_eight_mul_cm_add_four_lt_of_thirteen [Fintype V] {S : Finset V}
    (hV : Fintype.card V = 2 ^ 13) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ 13) : 797 < S.card := by
  by_contra h
  have := two_pow_le_eight_mul_cm_of_thirteen_of_card_le hV hcap (by omega)
  omega

end HadwigerAndPlane
