import HadwigerAndPlane.CapLayeredDoubling
import HadwigerAndPlane.CapWeight

set_option autoImplicit false

/-!
# Layered doublings miss a coset of index four

For ZMod 2-modules `L`, `U` and a layer map `X : U → Finset L`, the points of
`layeredDoubling X` (`CapLayeredDoubling.lean`) with last coordinate `1` are the points
`(x, 0, 1)`. For `w ≠ 0` in `U` and a functional `ψ` on `U` with `ψ w = 1`, the subgroup
`K = {(x, v, 0) | ψ v = 0}` has index four and its coset `(0, w, 1) + K` misses
`layeredDoubling X`.

* `card_le_four_mul_cm_layeredDoubling`: for `U ≠ 0` every layered doubling has
  `|L × U × ZMod 2| ≤ 4 cm (capGraph (layeredDoubling X))`, by the coset law at `K` in the
  direction `(0, w, 1)`; there is no condition on the layers.
* `not_eight_mul_cm_lt_layeredDoubling`: so `8 cm < |L × U × ZMod 2|` fails on every layered
  doubling over `U ≠ 0`.
* `card_le_four_mul_cm_layeredDoubling_four`: the case `U = (ZMod 2)⁴`.
* `two_pow_eight_le_four_mul_cm_ovoidRedoubling`: the fixed object `ovoidRedoubling` has
  `2⁸ ≤ 4 cm`.

No enumeration: the coset law and two halvings by functionals.
-/

namespace HadwigerAndPlane

open Finset

section LayeredCoset

variable {L : Type} [AddCommGroup L] [Module (ZMod 2) L] [Fintype L] [DecidableEq L]
variable {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] [DecidableEq U]

/-- A layered doubling over `U ≠ 0` has `|L × U × ZMod 2| ≤ 4 cm`: the coset
`{(x, v, 1) | ψ v = 1}` of the index-four subgroup `{(x, v, 0) | ψ v = 0}` misses it. -/
theorem card_le_four_mul_cm_layeredDoubling (X : U → Finset L) {w : U} (hw : w ≠ 0) :
    Fintype.card (L × U × ZMod 2) ≤
      4 * connectedMatchingNumber (capGraph (layeredDoubling X)) := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hw
  let φ₁ : L × U × ZMod 2 →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.snd (ZMod 2) U (ZMod 2)).comp (LinearMap.snd (ZMod 2) L (U × ZMod 2))
  let φ₂ : L × U × ZMod 2 →ₗ[ZMod 2] ZMod 2 :=
    ψ.comp ((LinearMap.fst (ZMod 2) U (ZMod 2)).comp (LinearMap.snd (ZMod 2) L (U × ZMod 2)))
  set K₁ := (univ : Finset (L × U × ZMod 2)).filter fun p => φ₁ p = 0 with hK₁
  set K := K₁.filter fun p => φ₂ p = 0 with hK
  have hmem : ∀ p : L × U × ZMod 2, p ∈ K ↔ p.2.2 = 0 ∧ ψ p.2.1 = 0 := fun p => by
    rw [hK, hK₁, mem_filter, mem_filter, and_iff_right (mem_univ p)]
    exact Iff.rfl
  have hK₁add : ∀ p ∈ K₁, ∀ q ∈ K₁, p + q ∈ K₁ := fun p hp q hq => by
    rw [hK₁, mem_filter] at hp hq ⊢
    exact ⟨mem_univ _, by rw [map_add, hp.2, hq.2, add_zero]⟩
  have hKadd : ∀ p ∈ K, ∀ q ∈ K, p + q ∈ K := fun p hp q hq => by
    rw [hmem] at hp hq ⊢
    refine ⟨?_, ?_⟩
    · change p.2.2 + q.2.2 = 0
      rw [hp.1, hq.1, add_zero]
    · change ψ (p.2.1 + q.2.1) = 0
      rw [map_add, hp.2, hq.2, add_zero]
  have hK0 : (0 : L × U × ZMod 2) ∈ K := (hmem 0).2 ⟨rfl, map_zero ψ⟩
  have hdS : ((0 : L), w, (1 : ZMod 2)) ∉ layeredDoubling X := by
    rw [mem_layeredDoubling]
    rintro (⟨h, -⟩ | ⟨-, h, -⟩)
    · exact hw h
    · exact one_ne_zero h
  have hdK : ((0 : L), w, (1 : ZMod 2)) ∉ K := fun h => one_ne_zero ((hmem _).1 h).1
  have hT : ∀ p ∈ K, ¬ (p ∈ layeredDoubling X ∧
      p + ((0 : L), w, (1 : ZMod 2)) ∈ layeredDoubling X) := by
    rintro ⟨x, v, t⟩ hp ⟨-, h⟩
    obtain ⟨ht, hv⟩ := (hmem (x, v, t)).1 hp
    change t = 0 at ht
    change ψ v = 0 at hv
    subst ht
    rw [Prod.mk_add_mk, Prod.mk_add_mk, mem_layeredDoubling] at h
    rcases h with ⟨h1, -⟩ | ⟨-, h2, -⟩
    · have h3 := congrArg ψ h1
      rw [map_add, hv, hψ, map_zero, zero_add] at h3
      exact one_ne_zero h3
    · rw [zero_add] at h2
      exact one_ne_zero h2
  have hcm := card_le_cm_of_coset hK0 hKadd hdS hdK hT
  have h1 := card_le_two_mul_card_filter (U := (univ : Finset (L × U × ZMod 2)))
    (fun x _ y _ => mem_univ _) φ₁
  have h2 := card_le_two_mul_card_filter hK₁add φ₂
  rw [card_univ, ← hK₁] at h1
  rw [← hK] at h2
  omega

/-- No layered doubling over `U ≠ 0` has `8 cm < |L × U × ZMod 2|`. -/
theorem not_eight_mul_cm_lt_layeredDoubling (X : U → Finset L) {w : U} (hw : w ≠ 0) :
    ¬ 8 * connectedMatchingNumber (capGraph (layeredDoubling X)) <
      Fintype.card (L × U × ZMod 2) := by
  have h := card_le_four_mul_cm_layeredDoubling X hw
  omega

/-- The case `U = (ZMod 2)⁴`: every layered doubling has `|L × U × ZMod 2| ≤ 4 cm`. -/
theorem card_le_four_mul_cm_layeredDoubling_four (X : (Fin 4 → ZMod 2) → Finset L) :
    Fintype.card (L × (Fin 4 → ZMod 2) × ZMod 2) ≤
      4 * connectedMatchingNumber (capGraph (layeredDoubling X)) :=
  card_le_four_mul_cm_layeredDoubling X (w := fun _ => 1) fun h => one_ne_zero (congrFun h 0)

end LayeredCoset

/-- The fixed object `ovoidRedoubling` has `2⁸ ≤ 4 cm`. -/
theorem two_pow_eight_le_four_mul_cm_ovoidRedoubling :
    2 ^ 8 ≤ 4 * connectedMatchingNumber (capGraph ovoidRedoubling) := by
  rw [← card_ovoidRedoubling_space]
  unfold ovoidRedoubling redoubling
  exact card_le_four_mul_cm_layeredDoubling _ (w := ((1 : ZMod 2), (0 : ZMod 2)))
    fun h => one_ne_zero (congrArg Prod.fst h)

end HadwigerAndPlane
