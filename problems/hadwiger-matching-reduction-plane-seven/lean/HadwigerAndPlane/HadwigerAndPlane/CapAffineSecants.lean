import HadwigerAndPlane.CapImageDefect

set_option autoImplicit false

/-!
# Secant functionals and the base coset law

For `X ⊆ W` (`W` a finite ZMod 2-module) and `d ≠ 0` off `X`, let `T_d = {x ∈ X | x + d ∈ X}`.
A linear `φ : W → ZMod 2` with `φ = 1` on `T_d` is a secant functional at `d`; when `T_d` is
nonempty it has `φ d = 0`, since `T_d + d = T_d`.

* `card_le_four_mul_cm_of_secant_functional`: a secant functional at `d` gives
  `|W| ≤ 4 cm (capGraph X)`. With `ψ d = 1` (a dual vector), `K = ker φ ∩ ker ψ` is a subgroup
  with `d ∉ K` and `K ∩ T_d = ∅`, so the coset law gives `|K| ≤ cm`; the four fibres of
  `(φ, ψ)` give `|W| ≤ 4 |K|`.
* `card_le_four_mul_cm_of_base_secant`: for `S ⊆ W × U` with first coordinates in `X`,
  `|W × U| ≤ 4 cm (capGraph S)`.
* `not_exists_secant_functional_of_base`: a set `S` over `X` with `8 cm (capGraph S) < |W × U|`
  has no secant functional of `X` at any `d ≠ 0` off `X`.
* `nineSecant`, `four_le_cm_nineImage`, `card_le_four_mul_cm_nineCap`: on the fixed set
  `nineImage` with `d = e₂`, `T_d = {e₁, e₁ + e₂, e₃ + e₄, e₂ + e₃ + e₄}` and
  `φ x = x₁ + x₃` is a secant functional, so `4 ≤ cm (capGraph nineImage)` and
  `|(ZMod 2)⁴ × ZMod 2| ≤ 4 cm (capGraph nineCap)`.

The coset law, the fibre count of an additive map, a dual vector with value one, and `decide`
on the one fixed set `nineImage`.
-/

namespace HadwigerAndPlane

open Finset

section Secant

/-- Secant functional law: a linear `φ` with `φ = 1` on `{x ∈ X | x + d ∈ X}`, for `d ≠ 0` off `X`,
gives `|W| ≤ 4 cm (capGraph X)`. -/
theorem card_le_four_mul_cm_of_secant_functional {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] {X : Finset W} {d : W} (hd0 : d ≠ 0) (hdX : d ∉ X)
    (φ : W →ₗ[ZMod 2] ZMod 2) (hφT : ∀ x ∈ X, x + d ∈ X → φ x = 1) :
    Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph X) := by
  classical
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  obtain ⟨σ, hσ⟩ : ∃ σ : W →+ ZMod 2 × ZMod 2, ∀ y, σ y = (φ y, ψ y) :=
    ⟨φ.toAddMonoidHom.prod ψ.toAddMonoidHom, fun _ => rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Finset W, K = (univ : Finset W).filter fun y => σ y = 0 :=
    ⟨_, rfl⟩
  have hmem : ∀ y, y ∈ K ↔ φ y = 0 ∧ ψ y = 0 := fun y => by
    rw [hKdef, mem_filter, hσ, Prod.mk_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ y, h⟩⟩
  have hK0 : (0 : W) ∈ K := (hmem 0).2 ⟨map_zero φ, map_zero ψ⟩
  have hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := fun x hx y hy => by
    rw [hmem] at hx hy ⊢
    rw [map_add, map_add, hx.1, hy.1, hx.2, hy.2]
    exact ⟨add_zero 0, add_zero 0⟩
  have hdK : d ∉ K := fun h => by
    rw [hmem, hψ] at h
    exact one_ne_zero h.2
  have hT : ∀ k ∈ K, ¬ (k ∈ X ∧ k + d ∈ X) := fun k hk h => by
    rw [hmem, hφT k h.1 h.2] at hk
    exact one_ne_zero hk.1
  have hcm := card_le_cm_of_coset hK0 hKadd hdX hdK hT
  have hfib : ∀ c, ((univ : Finset W).filter fun y => σ y = c).card ≤ K.card := fun c => by
    by_cases hc : ∃ v, σ v = c
    · obtain ⟨v, hv⟩ := hc
      rw [hKdef]
      exact (card_fibre_eq_card_ker σ hv).le
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ hy => hc ⟨y, hy⟩)]
      exact Nat.zero_le _
  have h4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by rw [Fintype.card_prod, ZMod.card]
  have hcov : Fintype.card W ≤ 4 * K.card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := σ) (t := univ) fun _ _ => mem_univ _]
    calc ∑ c ∈ (univ : Finset (ZMod 2 × ZMod 2)), ((univ : Finset W).filter fun y => σ y = c).card
        ≤ ∑ _c ∈ (univ : Finset (ZMod 2 × ZMod 2)), K.card := sum_le_sum fun c _ => hfib c
      _ = 4 * K.card := by rw [sum_const, card_univ, h4, smul_eq_mul]
  omega

/-- Secant functional law over a base: for `S ⊆ W × U` with first coordinates in `X`,
`|W × U| ≤ 4 cm (capGraph S)`. -/
theorem card_le_four_mul_cm_of_base_secant {W U : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)} {X : Finset W} {d : W}
    (hSX : ∀ p ∈ S, p.1 ∈ X) (hd0 : d ≠ 0) (hdX : d ∉ X) (φ : W →ₗ[ZMod 2] ZMod 2)
    (hφT : ∀ x ∈ X, x + d ∈ X → φ x = 1) :
    Fintype.card (W × U) ≤ 4 * connectedMatchingNumber (capGraph S) := by
  have h1 := card_le_four_mul_cm_of_secant_functional hd0 hdX φ hφT
  have h2 := card_mul_cm_base_le (U := U) hSX
  have h3 := Nat.mul_le_mul_right (Fintype.card U) h1
  rw [Fintype.card_prod]
  nlinarith

/-- A set `S` over `X` with `8 cm (capGraph S) < |W × U|` has no secant functional of `X` at any
`d ≠ 0` off `X`. -/
theorem not_exists_secant_functional_of_base {W U : Type} [AddCommGroup W]
    [Module (ZMod 2) W] [AddCommGroup U] [Fintype W] [Fintype U] {S : Finset (W × U)}
    {X : Finset W} {d : W} (hSX : ∀ p ∈ S, p.1 ∈ X)
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card (W × U)) (hd0 : d ≠ 0)
    (hdX : d ∉ X) :
    ¬ ∃ φ : W →ₗ[ZMod 2] ZMod 2, ∀ x ∈ X, x + d ∈ X → φ x = 1 := by
  rintro ⟨φ, hφT⟩
  have h := card_le_four_mul_cm_of_base_secant hSX hd0 hdX φ hφT
  omega

end Secant

section NineSecant

/-- The functional `x ↦ x₁ + x₃` on `(ZMod 2)⁴`. -/
def nineSecant : FourSpace →ₗ[ZMod 2] ZMod 2 where
  toFun x := x.1 + x.2.2.1
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

/-- `x₁ + x₃ = 1` on `{x ∈ nineImage | x + e₂ ∈ nineImage}` (`decide` on the fixed set
`nineImage`). -/
theorem nineSecant_eq_one_of_mem :
    ∀ x ∈ nineImage, x + (0, 1, 0, 0) ∈ nineImage → nineSecant x = 1 := by
  have h : ∀ x ∈ nineImage, x + (0, 1, 0, 0) ∈ nineImage → x.1 + x.2.2.1 = 1 := by
    decide
  exact h

/-- `4 ≤ cm (capGraph nineImage)` from the secant functional `nineSecant` at `d = e₂` (`decide`
on the fixed set `nineImage`). -/
theorem four_le_cm_nineImage : 4 ≤ connectedMatchingNumber (capGraph nineImage) := by
  have h := card_le_four_mul_cm_of_secant_functional (X := nineImage) (d := (0, 1, 0, 0))
    (by decide) (by decide) nineSecant nineSecant_eq_one_of_mem
  rw [card_fourSpace] at h
  omega

/-- `|(ZMod 2)⁴ × ZMod 2| ≤ 4 cm (capGraph nineCap)` through the image `nineImage` and its secant
functional at `e₂` (`decide` on the fixed set `nineImage`). -/
theorem card_le_four_mul_cm_nineCap :
    Fintype.card (FourSpace × ZMod 2) ≤ 4 * connectedMatchingNumber (capGraph nineCap) :=
  card_le_four_mul_cm_of_base_secant fst_mem_nineImage (by decide) (by decide) nineSecant
    nineSecant_eq_one_of_mem

end NineSecant

end HadwigerAndPlane
