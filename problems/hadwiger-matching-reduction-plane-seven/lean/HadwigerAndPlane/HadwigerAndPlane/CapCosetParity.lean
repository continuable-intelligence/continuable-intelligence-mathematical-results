import HadwigerAndPlane.CapParityBlocking

set_option autoImplicit false

/-!
# Coset parities from equal pair and triple sums

For a finite set `X` in a `ZMod 2`-module, the indicator of the set where three functionals
take the values `a, b, c` is `(1 + a + φ x) (1 + b + ψ x) (1 + c + χ x)`. Its sum over `X` is a
combination of `|X|`, the pair sums and the triple sum, so two sets with the same size parity,
pair sums and triple sums meet every such set in counts of the same parity.

* `card_filter_three_eq_of_sums`: the transfer law for two finite sets.
* `card_filter_three_eq_capSeventeen_of_parity`: a set `B` of even size with zero pair sums and the
  triple sums of `capSeventeen` meets every set `{φ = a, ψ = b, χ = c}` in a count of the parity of
  `capSeventeen ∪ {0}`.
* `odd_card_filter_coset_of_parity`: such a set meets each of the eight cosets of the common
  kernel of the coordinates `3, 4, 5` in an odd number of points; the counts on the fixed
  `18`-point set are checked by `decide` on that one object.
-/

namespace HadwigerAndPlane

open Finset

section CosetParity

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Equal size parity, pair sums and triple sums give equal parities on every set cut out by three
functionals with prescribed values. -/
theorem card_filter_three_eq_of_sums {X Y : Finset W}
    (hcard : (X.card : ZMod 2) = Y.card)
    (hpair : ∀ φ ψ : Module.Dual (ZMod 2) W, ∑ x ∈ X, φ x * ψ x = ∑ x ∈ Y, φ x * ψ x)
    (htriple : ∀ φ ψ χ : Module.Dual (ZMod 2) W,
      ∑ x ∈ X, φ x * ψ x * χ x = ∑ x ∈ Y, φ x * ψ x * χ x)
    (φ ψ χ : Module.Dual (ZMod 2) W) (a b c : ZMod 2) :
    ((X.filter fun x => φ x = a ∧ ψ x = b ∧ χ x = c).card : ZMod 2) =
      (Y.filter fun x => φ x = a ∧ ψ x = b ∧ χ x = c).card := by
  have key : ∀ p q r : ZMod 2, (if p = a ∧ q = b ∧ r = c then (1 : ZMod 2) else 0) =
      (1 + a) * (1 + b) * (1 + c) + (1 + b) * (1 + c) * (p * p) + (1 + a) * (1 + c) * (q * q) +
        (1 + a) * (1 + b) * (r * r) + (1 + c) * (p * q) + (1 + b) * (p * r) +
          (1 + a) * (q * r) + p * q * r := by
    revert a b c
    decide
  have hsum : ∀ Z : Finset W, ((Z.filter fun x => φ x = a ∧ ψ x = b ∧ χ x = c).card : ZMod 2) =
      (1 + a) * (1 + b) * (1 + c) * Z.card + (1 + b) * (1 + c) * ∑ x ∈ Z, φ x * φ x +
        (1 + a) * (1 + c) * ∑ x ∈ Z, ψ x * ψ x + (1 + a) * (1 + b) * ∑ x ∈ Z, χ x * χ x +
          (1 + c) * ∑ x ∈ Z, φ x * ψ x + (1 + b) * ∑ x ∈ Z, φ x * χ x +
            (1 + a) * ∑ x ∈ Z, ψ x * χ x + ∑ x ∈ Z, φ x * ψ x * χ x := by
    intro Z
    rw [natCast_card_filter]
    rw [sum_congr rfl fun x _ => key (φ x) (ψ x) (χ x)]
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  rw [hsum X, hsum Y, hcard, hpair φ φ, hpair ψ ψ, hpair χ χ, hpair φ ψ, hpair φ χ, hpair ψ χ,
    htriple φ ψ χ]

end CosetParity

section CapSeventeenCosets

/-- The origin is not a point of the fixed set, by `decide` on this one object. -/
theorem zero_not_mem_capSeventeen : (0 : Fin 8 → ZMod 2) ∉ capSeventeen := by
  decide

/-- A set of even size with zero pair sums and the triple sums of `capSeventeen` meets every set
cut out by three functionals in a count of the parity of `capSeventeen ∪ {0}`. -/
theorem card_filter_three_eq_capSeventeen_of_parity {B : Finset (Fin 8 → ZMod 2)}
    (heven : (B.card : ZMod 2) = 0)
    (hpair : ∀ φ ψ : Module.Dual (ZMod 2) (Fin 8 → ZMod 2), ∑ x ∈ B, φ x * ψ x = 0)
    (htriple : ∀ φ ψ χ : Module.Dual (ZMod 2) (Fin 8 → ZMod 2),
      ∑ x ∈ B, φ x * ψ x * χ x = ∑ x ∈ capSeventeen, φ x * ψ x * χ x)
    (φ ψ χ : Module.Dual (ZMod 2) (Fin 8 → ZMod 2)) (a b c : ZMod 2) :
    ((B.filter fun x => φ x = a ∧ ψ x = b ∧ χ x = c).card : ZMod 2) =
      ((insert 0 capSeventeen).filter fun x => φ x = a ∧ ψ x = b ∧ χ x = c).card := by
  refine card_filter_three_eq_of_sums ?_ ?_ ?_ φ ψ χ a b c
  · rw [heven, card_insert_of_notMem zero_not_mem_capSeventeen, card_capSeventeen]
    decide
  · intro φ' ψ'
    rw [hpair, sum_insert zero_not_mem_capSeventeen, map_zero, zero_mul, zero_add,
      sum_dual_mul_eq_zero_of_coord capSeventeen_gram]
  · intro φ' ψ' χ'
    rw [htriple, sum_insert zero_not_mem_capSeventeen, map_zero, zero_mul, zero_mul, zero_add]

/-- The counts of `capSeventeen ∪ {0}` on the eight cosets of the common kernel of the coordinates
`3, 4, 5` are odd, by `decide` on this one object. -/
theorem card_filter_coset_capSeventeen_odd : ∀ a b c : ZMod 2,
    (((insert 0 capSeventeen).filter fun x : Fin 8 → ZMod 2 => x 3 = a ∧ x 4 = b ∧ x 5 = c).card :
      ZMod 2) = 1 := by
  decide

/-- A set of even size with zero pair sums and the triple sums of `capSeventeen` meets each coset of
the common kernel of the coordinates `3, 4, 5` in an odd number of points. -/
theorem odd_card_filter_coset_of_parity {B : Finset (Fin 8 → ZMod 2)}
    (heven : (B.card : ZMod 2) = 0)
    (hpair : ∀ φ ψ : Module.Dual (ZMod 2) (Fin 8 → ZMod 2), ∑ x ∈ B, φ x * ψ x = 0)
    (htriple : ∀ φ ψ χ : Module.Dual (ZMod 2) (Fin 8 → ZMod 2),
      ∑ x ∈ B, φ x * ψ x * χ x = ∑ x ∈ capSeventeen, φ x * ψ x * χ x)
    (a b c : ZMod 2) :
    ((B.filter fun x => x 3 = a ∧ x 4 = b ∧ x 5 = c).card : ZMod 2) = 1 := by
  have h := card_filter_three_eq_capSeventeen_of_parity heven hpair htriple
    (LinearMap.proj 3) (LinearMap.proj 4) (LinearMap.proj 5) a b c
  have e : ∀ Z : Finset (Fin 8 → ZMod 2), (Z.filter fun x => x 3 = a ∧ x 4 = b ∧ x 5 = c) =
      Z.filter fun x => (LinearMap.proj 3 : Module.Dual (ZMod 2) (Fin 8 → ZMod 2)) x = a ∧
        (LinearMap.proj 4 : Module.Dual (ZMod 2) (Fin 8 → ZMod 2)) x = b ∧
          (LinearMap.proj 5 : Module.Dual (ZMod 2) (Fin 8 → ZMod 2)) x = c := by
    intro Z
    ext x
    rw [mem_filter, mem_filter]
    simp only [LinearMap.proj_apply]
  rw [e B, h, ← e (insert 0 capSeventeen)]
  exact card_filter_coset_capSeventeen_odd a b c

end CapSeventeenCosets

end HadwigerAndPlane
