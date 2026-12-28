import HadwigerAndPlane.CapZeroFibre

set_option autoImplicit false

/-!
# Sections of unions of shifted graphs

For a ZMod 2-module `V` and `S : Finset V`, `capGraph S` joins distinct `x, y` with `x + y ∉ S`.
A union of shifted graphs is `S = {(x, F x + c) | x ∈ X, c ∈ C}` in `W × U`.

* `cap_of_shift_union_of_additive`: if `F x + F y = F (x + y)` whenever `x, y, x + y ∈ X` and
  `C` is a cap, then `S` is a cap.
* `card_mul_card_le_two_mul_cm_of_shift_section` (section law on the base): a subgroup `A` of
  `W`, `a ∈ A \ X`, `a ≠ 0` and `b` with `b + F x + F (x + a) ∈ C` for every `x ∈ X ∩ A` with
  `x + a ∈ X` give `|A| |U| ≤ 2 cm`; the section law `card_le_two_mul_cm_of_section` at
  `H = A × U`, `d = (a, b)`.
* `card_mul_card_le_two_mul_cm_of_shift_pair`, `card_le_eight_mul_cm_of_shift_pair`: at most one
  pair `{x, x + a}` in `X ∩ A` gives such `b`; at index at most `4`, `|W × U| ≤ 8 cm`.
* `card_mul_card_le_two_mul_cm_of_shift_proper`: `X ∩ A` inside a subgroup `L` missing a point
  `a` of `A` gives `|A| |U| ≤ 2 cm`.
-/

namespace HadwigerAndPlane

open Finset

section ShiftSection

variable {W U : Type} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup U] [Module (ZMod 2) U]

omit [Module (ZMod 2) W] [Module (ZMod 2) U] in
/-- A union of shifted graphs `{(x, F x + c) | x ∈ X, c ∈ C}` is a cap when `C` is a cap and
`F x + F y = F (x + y)` whenever `x, y, x + y ∈ X`. -/
theorem cap_of_shift_union_of_additive {S : Finset (W × U)} {X : Finset W} {C : Finset U}
    {F : W → U} (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C)
    (hF : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X → F x + F y = F (x + y)) :
    ∀ p ∈ S, ∀ q ∈ S, p + q ∉ S := by
  intro p hp q hq hpq
  rw [hS] at hp hq hpq
  rw [Prod.fst_add, Prod.snd_add] at hpq
  have e : p.2 + q.2 + F (p.1 + q.1) = (p.2 + F p.1) + (q.2 + F q.1) := by
    rw [← hF p.1 hp.1 q.1 hq.1 hpq.1]
    abel
  refine hC _ hp.2 _ hq.2 ?_
  rw [← e]
  exact hpq.2

/-- Section law on the base of a union of shifted graphs: for a subgroup `A` of `W`, a point
`a ∈ A`, `a ≠ 0`, `a ∉ X`, and `b` with `b + F x + F (x + a) ∈ C` for every `x ∈ X ∩ A` with
`x + a ∈ X`, `|A| |U| ≤ 2 cm (capGraph S)`. -/
theorem card_mul_card_le_two_mul_cm_of_shift_section [Finite W] [Fintype U]
    {S : Finset (W × U)} {X : Finset W} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) {A : Finset W} (hA0 : (0 : W) ∈ A)
    (hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) {a : W} (haA : a ∈ A) (ha0 : a ≠ 0) (haX : a ∉ X)
    {b : U} (hb : ∀ x ∈ X, x ∈ A → x + a ∈ X → b + F x + F (x + a) ∈ C) :
    A.card * Fintype.card U ≤ 2 * connectedMatchingNumber (capGraph S) := by
  classical
  have key := card_le_two_mul_cm_of_section (S := S) (H := A ×ˢ (univ : Finset U))
    (d := (a, b)) (mem_product.2 ⟨hA0, mem_univ _⟩)
    (fun p hp q hq => mem_product.2
      ⟨hAadd _ (mem_product.1 hp).1 _ (mem_product.1 hq).1, mem_univ _⟩)
    (mem_product.2 ⟨haA, mem_univ _⟩) (fun h => ha0 (congrArg Prod.fst h))
    (fun h => haX ((hS _).1 h).1) ?_
  · rwa [card_product, card_univ] at key
  · intro s hs hsH hsd
    rw [hS] at hs hsd
    rw [Prod.fst_add, Prod.snd_add] at hsd
    have hb' := hb s.1 hs.1 (mem_product.1 hsH).1 hsd.1
    refine hC _ hs.2 _ hb' ?_
    have e : s.2 + F s.1 + (b + F s.1 + F (s.1 + a)) =
        s.2 + b + F (s.1 + a) + (F s.1 + F s.1) := by abel
    rw [e, add_self_zmod_two, add_zero]
    exact hsd.2

/-- At most one pair `{x, x + a}` in `X ∩ A`: for a subgroup `A` of `W`, `a ∈ A`, `a ≠ 0`,
`a ∉ X`, `C` a nonempty cap, `|A| |U| ≤ 2 cm (capGraph S)`. -/
theorem card_mul_card_le_two_mul_cm_of_shift_pair [Finite W] [Fintype U]
    {S : Finset (W × U)} {X : Finset W} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty) {A : Finset W}
    (hA0 : (0 : W) ∈ A) (hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) {a : W} (haA : a ∈ A)
    (ha0 : a ≠ 0) (haX : a ∉ X)
    (hpair : ∀ x ∈ X, x ∈ A → x + a ∈ X → ∀ y ∈ X, y ∈ A → y + a ∈ X → y = x ∨ y = x + a) :
    A.card * Fintype.card U ≤ 2 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨c0, hc0⟩ := hCne
  by_cases hex : ∃ x0 ∈ X, x0 ∈ A ∧ x0 + a ∈ X
  · obtain ⟨x0, hx0X, hx0A, hx0a⟩ := hex
    refine card_mul_card_le_two_mul_cm_of_shift_section hS hC hA0 hAadd haA ha0 haX
      (b := c0 + F x0 + F (x0 + a)) ?_
    intro y hyX hyA hya
    have e : c0 + F x0 + F (x0 + a) + F x0 + F (x0 + a) =
        c0 + ((F x0 + F x0) + (F (x0 + a) + F (x0 + a))) := by abel
    have e' : c0 + F x0 + F (x0 + a) + F (x0 + a) + F x0 =
        c0 + ((F x0 + F x0) + (F (x0 + a) + F (x0 + a))) := by abel
    rcases hpair x0 hx0X hx0A hx0a y hyX hyA hya with h | h
    · rw [h, e, add_self_zmod_two, add_self_zmod_two, add_zero, add_zero]
      exact hc0
    · rw [h, add_assoc x0 a a, add_self_zmod_two, add_zero, e', add_self_zmod_two,
        add_self_zmod_two, add_zero, add_zero]
      exact hc0
  · refine card_mul_card_le_two_mul_cm_of_shift_section hS hC hA0 hAadd haA ha0 haX
      (b := c0) ?_
    intro x hxX hxA hxa
    exact absurd ⟨x, hxX, hxA, hxa⟩ hex

/-- Index at most four: at most one pair `{x, x + a}` in `X ∩ A` and `|W| ≤ 4 |A|` give
`|W × U| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_shift_pair [Fintype W] [Fintype U]
    {S : Finset (W × U)} {X : Finset W} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) (hCne : C.Nonempty) {A : Finset W}
    (hA0 : (0 : W) ∈ A) (hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A)
    (hA4 : Fintype.card W ≤ 4 * A.card) {a : W} (haA : a ∈ A) (ha0 : a ≠ 0) (haX : a ∉ X)
    (hpair : ∀ x ∈ X, x ∈ A → x + a ∈ X → ∀ y ∈ X, y ∈ A → y + a ∈ X → y = x ∨ y = x + a) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h := card_mul_card_le_two_mul_cm_of_shift_pair hS hC hCne hA0 hAadd haA ha0 haX hpair
  rw [Fintype.card_prod]
  calc Fintype.card W * Fintype.card U ≤ 4 * A.card * Fintype.card U :=
        Nat.mul_le_mul_right _ hA4
    _ = 4 * (A.card * Fintype.card U) := by ring
    _ ≤ 4 * (2 * connectedMatchingNumber (capGraph S)) := Nat.mul_le_mul_left _ h
    _ = 8 * connectedMatchingNumber (capGraph S) := by ring

/-- The base section inside a smaller subgroup: if `X ∩ A` lies in a subgroup `L` and `a ∈ A`
is not in `L`, then `|A| |U| ≤ 2 cm (capGraph S)` for every cap `C`. -/
theorem card_mul_card_le_two_mul_cm_of_shift_proper [Finite W] [Fintype U]
    {S : Finset (W × U)} {X : Finset W} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x + y ∉ C) {A L : Finset W} (hA0 : (0 : W) ∈ A)
    (hAadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) (hL0 : (0 : W) ∈ L)
    (hLadd : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) (hXL : ∀ x ∈ X, x ∈ A → x ∈ L) {a : W}
    (haA : a ∈ A) (haL : a ∉ L) :
    A.card * Fintype.card U ≤ 2 * connectedMatchingNumber (capGraph S) := by
  have ha0 : a ≠ 0 := fun h => haL (h ▸ hL0)
  have haX : a ∉ X := fun h => haL (hXL a h haA)
  refine card_mul_card_le_two_mul_cm_of_shift_section hS hC hA0 hAadd haA ha0 haX (b := 0) ?_
  intro x hxX hxA hxa
  exfalso
  have hxL := hXL x hxX hxA
  have hxaL := hXL (x + a) hxa (hAadd x hxA a haA)
  refine haL ?_
  have := hLadd x hxL (x + a) hxaL
  rwa [← add_assoc, add_self_zmod_two, zero_add] at this

end ShiftSection

end HadwigerAndPlane
