import HadwigerAndPlane.CapImageDefect
import HadwigerAndPlane.CapZeroFibration

set_option autoImplicit false

/-!
# The image margin and the class of caps with no zero fibration

For a surjective additive `π : V → W` of ZMod 2-modules with kernel count `k` and `S : Finset V`,
the image defect `δ = cm (capGraph S) - k · cm (capGraph (π S))` is nonnegative
(`card_ker_mul_cm_image_le`) and `|V| = k |W|` (`card_eq_card_ker_mul`).

* `card_le_eight_mul_cm_image_iff` (margin form): `|W| ≤ 8 cm (capGraph (π S))` iff
  `|V| + 8 δ ≤ 8 cm (capGraph S)`; the image bound is the bound on `S` with the margin `8 δ`.
* `card_le_eight_mul_cm_of_image`: `|W| ≤ 8 cm (capGraph (π S))` gives `|V| ≤ 8 cm (capGraph S)`.
* `capBound_iff_class`: `CapBound n` for every `n ≥ 3` iff `2 ^ n ≤ 8 cm` on the class of
  `capBound_of_zero_fibre_free` (complete caps with every nonzero vector in `3 S`,
  `64 |S| < 5 · 2 ^ n` and a triple off every submodule `N ≠ 0` of index at least `8`, `n ≥ 18`).
* `capBound_of_image`: if every cap of that class has a submodule `N ≠ 0` with
  `|W ⧸ N| ≤ 8 cm (capGraph (S.image N.mkQ))`, then `CapBound n` for every `n ≥ 3`.

Kernel counting through the fibres of `π` and the reduction of `capBound_of_zero_fibre_free`.
-/

namespace HadwigerAndPlane

open Finset

section Margin

/-- Margin form of the image bound: `|W| ≤ 8 cm (capGraph (π S))` iff
`|V| + 8 (cm (capGraph S) - k cm (capGraph (π S))) ≤ 8 cm (capGraph S)`, `k` the kernel count. -/
theorem card_le_eight_mul_cm_image_iff {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) (S : Finset V) :
    Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (S.image π)) ↔
      Fintype.card V + 8 * (connectedMatchingNumber (capGraph S) -
          ((univ : Finset V).filter fun x => π x = 0).card *
            connectedMatchingNumber (capGraph (S.image π))) ≤
        8 * connectedMatchingNumber (capGraph S) := by
  have hk := card_ker_mul_cm_image_le π hπ S
  have hV := card_eq_card_ker_mul π hπ
  have hk0 : 0 < ((univ : Finset V).filter fun x => π x = 0).card :=
    card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, map_zero π⟩⟩
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hk
  rw [hV, hD, Nat.add_sub_cancel_left]
  constructor
  · intro h
    have h' := Nat.mul_le_mul_left ((univ : Finset V).filter fun x => π x = 0).card h
    nlinarith
  · intro h
    refine Nat.le_of_mul_le_mul_left ?_ hk0
    nlinarith

/-- The image bound gives the bound on `S`: `|W| ≤ 8 cm (capGraph (π S))` implies
`|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_image {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Fintype W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) (S : Finset V)
    (h : Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (S.image π))) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h' := (card_le_eight_mul_cm_image_iff π hπ S).1 h
  omega

end Margin

section Class

/-- `CapBound n` for every `n ≥ 3` is equivalent to the bound `2 ^ n ≤ 8 cm` on the class of
`capBound_of_zero_fibre_free`. -/
theorem capBound_iff_class :
    (∀ n, 3 ≤ n → CapBound n) ↔
      ∀ n, 18 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W],
        Fintype.card W = 2 ^ n → ∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
        (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
        (∀ f : W, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) →
        64 * S.card < 5 * 2 ^ n →
        (∀ N : Submodule (ZMod 2) W, N ≠ ⊥ → 8 * Nat.card N ≤ 2 ^ n →
          ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N) →
        2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  constructor
  · intro h n hn W _ _ _ hW S hcap _ _ _ _
    exact h n (by omega) W hW S hcap
  · exact capBound_of_zero_fibre_free

open scoped Classical in
/-- If every cap of the class of `capBound_of_zero_fibre_free` has a submodule `N ≠ 0` with
`|W ⧸ N| ≤ 8 cm (capGraph (S.image N.mkQ))`, then `CapBound n` for every `n ≥ 3`. -/
theorem capBound_of_image
    (himg : ∀ n, 18 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W],
      Fintype.card W = 2 ^ n → ∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
      (∀ f : W, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) →
      64 * S.card < 5 * 2 ^ n →
      (∀ N : Submodule (ZMod 2) W, N ≠ ⊥ → 8 * Nat.card N ≤ 2 ^ n →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N) →
      ∃ N : Submodule (ZMod 2) W, N ≠ ⊥ ∧
        Nat.card (W ⧸ N) ≤ 8 * connectedMatchingNumber (capGraph (S.image N.mkQ))) :
    ∀ n, 3 ≤ n → CapBound n := by
  refine capBound_of_zero_fibre_free ?_
  intro n hn W _ _ _ hW S hcap hcomp h3 h64 htr
  obtain ⟨N, -, hle⟩ := himg n hn W hW S hcap hcomp h3 h64 htr
  have := Fintype.ofFinite (W ⧸ N)
  rw [Nat.card_eq_fintype_card] at hle
  rw [← hW]
  exact card_le_eight_mul_cm_of_image N.mkQ.toAddMonoidHom N.mkQ_surjective S hle

end Class

end HadwigerAndPlane
