import HadwigerAndPlane.CapTwistedMatching

set_option autoImplicit false

/-!
# Caps read as graphs along one of their points

For a ZMod 2-module `W` and `S : Finset (W × ZMod 2)` through `(0, 1)`:

* `exists_graph_of_cap_of_mem`: a cap through `(0, 1)` is the graph `{(x, F x) | x ∈ X}` of a map
  over its projection, so every cap is a graph with fibre `ZMod 2` along each of its points.
* `exists_additive_iff_affine`: the second coordinate is `G x + 1` on `S` for a linear `G` iff
  `S` lies in an affine hyperplane complement `{φ = 1}`; `card_le_four_mul_cm_of_graph_additive`:
  then `|V| ≤ 4 cm`.
* `not_affine_of_five`: five points of `S` with sum `0` put `S` outside every affine hyperplane
  complement.
* `nineCap`: the nine points `(L × {1}) ∪ (O × {0})` of `(ZMod 2)⁴ × ZMod 2` with `O = ovoidFour`
  and `L = ⟨e₁, e₄⟩`: a complete cap with no nonzero period and every nonzero vector in `3S`, a
  graph along `(0, 1)`, a point that lies in the additive quadruple `L × {1}`, with no linear `G`
  (`not_additive_nineCap`); its point `(e₁ + e₂, 0)` lies in no additive quadruple
  (`nineCap_isolated`).

No enumeration: identities in characteristic two, one certificate of five points, and `decide` on
the one fixed set `nineCap`.
-/

namespace HadwigerAndPlane

open Finset

section PointGraph

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- A cap through `(0, 1)` in `W × ZMod 2` is the graph of `F x = 1` iff `(x, 1) ∈ S` over its
projection `X`. -/
theorem exists_graph_of_cap_of_mem {S : Finset (W × ZMod 2)}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hv : ((0 : W), (1 : ZMod 2)) ∈ S) :
    ∃ (X : Finset W) (F : W → ZMod 2), ∀ p : W × ZMod 2, p ∈ S ↔ p.1 ∈ X ∧ p.2 = F p.1 := by
  classical
  have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := fun u =>
    (zmod_two_cases u).imp id eq_of_add_eq_zero_of_two
  have key : ∀ x : W, (x, (0 : ZMod 2)) ∈ S → (x, (1 : ZMod 2)) ∉ S := fun x h0 h1 => by
    have h := hcap _ h0 _ h1
    rw [Prod.mk_add_mk, add_self_zmod_two, zero_add] at h
    exact h hv
  refine ⟨S.image Prod.fst, fun x => if (x, (1 : ZMod 2)) ∈ S then 1 else 0, ?_⟩
  rintro ⟨x, u⟩
  constructor
  · intro hp
    refine ⟨mem_image.2 ⟨(x, u), hp, rfl⟩, ?_⟩
    change u = if (x, (1 : ZMod 2)) ∈ S then 1 else 0
    rcases h01 u with rfl | rfl
    · rw [if_neg (key x hp)]
    · rw [if_pos hp]
  · rintro ⟨hX, hF⟩
    obtain ⟨⟨y, w⟩, hq, hqy⟩ := mem_image.1 hX
    change y = x at hqy
    subst hqy
    change u = if (y, (1 : ZMod 2)) ∈ S then 1 else 0 at hF
    by_cases h1 : (y, (1 : ZMod 2)) ∈ S
    · rw [if_pos h1] at hF
      rw [hF]
      exact h1
    · rw [if_neg h1] at hF
      rw [hF]
      rcases h01 w with rfl | rfl
      · exact hq
      · exact absurd hq h1

/-- If the second coordinate is `G x + 1` on `S` for a linear `G`, the linear form
`(x, u) ↦ G x + u` is `1` on `S`. -/
theorem eq_one_of_additive {S : Finset (W × ZMod 2)} (G : W →ₗ[ZMod 2] ZMod 2)
    (hG : ∀ p ∈ S, p.2 = G p.1 + 1) (p : W × ZMod 2) (hp : p ∈ S) :
    (G.comp (LinearMap.fst (ZMod 2) W (ZMod 2)) + LinearMap.snd (ZMod 2) W (ZMod 2)) p = 1 := by
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    hG p hp, ← add_assoc, add_self_zmod_two, zero_add]

/-- For `S` through `(0, 1)`: the second coordinate is `G x + 1` on `S` for a linear `G` iff `S`
lies in an affine hyperplane complement `{φ = 1}`. -/
theorem exists_additive_iff_affine {S : Finset (W × ZMod 2)}
    (hv : ((0 : W), (1 : ZMod 2)) ∈ S) :
    (∃ G : W →ₗ[ZMod 2] ZMod 2, ∀ p ∈ S, p.2 = G p.1 + 1) ↔
      ∃ φ : W × ZMod 2 →ₗ[ZMod 2] ZMod 2, ∀ p ∈ S, φ p = 1 := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨_, eq_one_of_additive G hG⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.comp (LinearMap.inl (ZMod 2) W (ZMod 2)), ?_⟩
    rintro ⟨x, u⟩ hp
    have e : ((x, u) : W × ZMod 2) = (x, 0) + u • ((0 : W), (1 : ZMod 2)) := by
      ext <;> simp
    have h1 := hφ _ hp
    rw [e, map_add, map_smul, hφ _ hv, smul_eq_mul, mul_one] at h1
    change u = φ (x, 0) + 1
    calc u = φ (x, 0) + (φ (x, 0) + u) := (add_add_self_left _ _).symm
      _ = φ (x, 0) + 1 := by rw [h1]

/-- A graph `{(x, G x + 1)}` with `G` linear lies in an affine hyperplane complement, so
`|V| ≤ 4 cm (capGraph S)`. -/
theorem card_le_four_mul_cm_of_graph_additive [Fintype W] {S : Finset (W × ZMod 2)}
    (G : W →ₗ[ZMod 2] ZMod 2) (hG : ∀ p ∈ S, p.2 = G p.1 + 1) (hSne : S.Nonempty)
    (h4 : 4 ≤ Fintype.card (W × ZMod 2)) :
    Fintype.card (W × ZMod 2) ≤ 4 * connectedMatchingNumber (capGraph S) :=
  card_le_four_mul_cm_of_affine _ (eq_one_of_additive G hG) hSne h4

end PointGraph

section Five

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Five points of `S` with sum `0` put `S` outside every affine hyperplane complement. -/
theorem not_affine_of_five {S : Finset V} {a b c e f : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (he : e ∈ S) (hf : f ∈ S) (h : a + b + c + e + f = 0) :
    ¬ ∃ φ : V →ₗ[ZMod 2] ZMod 2, ∀ s ∈ S, φ s = 1 := by
  rintro ⟨φ, hφ⟩
  have h1 := congrArg φ h
  rw [map_add, map_add, map_add, map_add, hφ a ha, hφ b hb, hφ c hc, hφ e he, hφ f hf,
    map_zero] at h1
  rw [add_self_zmod_two (1 : ZMod 2), zero_add, add_self_zmod_two (1 : ZMod 2), zero_add] at h1
  exact one_ne_zero h1

end Five

section NineCap

/-- The nine points `(L × {1}) ∪ (O × {0})` of `(ZMod 2)⁴ × ZMod 2` with `O = ovoidFour` and
`L = ⟨e₁, e₄⟩`. -/
def nineCap : Finset (FourSpace × ZMod 2) :=
  {((0, 0, 0, 0), 1), ((1, 0, 0, 0), 1), ((0, 0, 0, 1), 1), ((1, 0, 0, 1), 1),
    ((1, 1, 0, 0), 0), ((0, 0, 1, 0), 0), ((1, 0, 1, 0), 0), ((0, 0, 1, 1), 0),
    ((0, 1, 1, 1), 0)}

/-- `nineCap` is a cap (`decide` on the fixed set `nineCap`). -/
theorem nineCap_cap : ∀ x ∈ nineCap, ∀ y ∈ nineCap, x + y ∉ nineCap := by
  decide

/-- `nineCap` is complete (`decide` on the fixed set `nineCap`). -/
theorem nineCap_complete : ∀ x : FourSpace × ZMod 2, x ≠ 0 →
    x ∈ nineCap ∨ ∃ a ∈ nineCap, ∃ b ∈ nineCap, a + b = x := by
  decide

/-- `nineCap` has no nonzero period (`decide` on the fixed set `nineCap`). -/
theorem nineCap_aperiodic :
    ∀ f : FourSpace × ZMod 2, (∀ s ∈ nineCap, s + f ∈ nineCap) → f = 0 := by
  decide

/-- Every nonzero vector is a sum of three points of `nineCap` (`decide` on the fixed set
`nineCap` for the third point `a + b + f`). -/
theorem nineCap_three : ∀ f : FourSpace × ZMod 2, f ≠ 0 →
    ∃ a ∈ nineCap, ∃ b ∈ nineCap, ∃ c ∈ nineCap, a + b + c = f := by
  have h : ∀ f : FourSpace × ZMod 2, f ≠ 0 →
      ∃ a ∈ nineCap, ∃ b ∈ nineCap, a + b + f ∈ nineCap := by
    decide
  intro f hf
  obtain ⟨a, ha, b, hb, hc⟩ := h f hf
  exact ⟨a, ha, b, hb, a + b + f, hc, add_add_self_left (a + b) f⟩

/-- The point `(0, 1)` of `nineCap` lies in the additive quadruple `L × {1}` (`decide` on fixed
points of `nineCap`). -/
theorem nineCap_quadruple :
    (((0 : FourSpace), (1 : ZMod 2)) ∈ nineCap ∧
      (((1, 0, 0, 0), 1) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((0, 0, 0, 1), 1) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((1, 0, 0, 1), 1) : FourSpace × ZMod 2) ∈ nineCap) ∧
    ((0 : FourSpace), (1 : ZMod 2)) + ((1, 0, 0, 0), 1) + ((0, 0, 0, 1), 1) +
      ((1, 0, 0, 1), 1) = 0 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

/-- Five points of `nineCap` with sum `0` (`decide` on fixed points of `nineCap`). -/
theorem nineCap_five :
    (((1, 0, 0, 0), 1) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((1, 1, 0, 0), 0) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((0, 0, 1, 1), 0) : FourSpace × ZMod 2) ∈ nineCap ∧
      (((0, 1, 1, 1), 0) : FourSpace × ZMod 2) ∈ nineCap ∧
      ((0 : FourSpace), (1 : ZMod 2)) ∈ nineCap ∧
      (((1, 0, 0, 0), 1) : FourSpace × ZMod 2) + ((1, 1, 0, 0), 0) + ((0, 0, 1, 1), 0) +
        ((0, 1, 1, 1), 0) + ((0 : FourSpace), (1 : ZMod 2)) = 0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `nineCap` lies in no affine hyperplane complement. -/
theorem not_affine_nineCap :
    ¬ ∃ φ : FourSpace × ZMod 2 →ₗ[ZMod 2] ZMod 2, ∀ s ∈ nineCap, φ s = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h0⟩ := nineCap_five
  exact not_affine_of_five h1 h2 h3 h4 h5 h0

/-- No linear `G` gives the second coordinate `G x + 1` on `nineCap`. -/
theorem not_additive_nineCap :
    ¬ ∃ G : FourSpace →ₗ[ZMod 2] ZMod 2, ∀ p ∈ nineCap, p.2 = G p.1 + 1 := fun h =>
  not_affine_nineCap ((exists_additive_iff_affine nineCap_quadruple.1.1).1 h)

/-- `nineCap` is a graph along its point `(0, 1)`. -/
theorem nineCap_graph : ∃ (X : Finset FourSpace) (F : FourSpace → ZMod 2),
    ∀ p : FourSpace × ZMod 2, p ∈ nineCap ↔ p.1 ∈ X ∧ p.2 = F p.1 :=
  exists_graph_of_cap_of_mem nineCap_cap nineCap_quadruple.1.1

/-- The point `(e₁ + e₂, 0)` of `nineCap` lies in no additive quadruple: no three points of
`nineCap` other than it sum to `0` or to it (`decide` on the fixed set `nineCap`). -/
theorem nineCap_isolated :
    (((1, 1, 0, 0), 0) : FourSpace × ZMod 2) ∈ nineCap ∧
      ∀ a ∈ nineCap.erase ((1, 1, 0, 0), 0), ∀ b ∈ nineCap.erase ((1, 1, 0, 0), 0),
        ∀ c ∈ nineCap.erase ((1, 1, 0, 0), 0),
          a + b + c ≠ 0 ∧ a + b + c ≠ ((1, 1, 0, 0), 0) :=
  ⟨by decide, by decide⟩

end NineCap

end HadwigerAndPlane
