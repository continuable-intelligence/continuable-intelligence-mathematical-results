import HadwigerAndPlane.CapPointGraph

set_option autoImplicit false

/-!
# The layer doubling of a cap

For ZMod 2-modules `L`, `U` and `X : Finset L`, the layer doubling
`layerDoubling U X = (L × {0} × {1}) ∪ (X × (U \ {0}) × {0})` in `L × U × ZMod 2`: the doubling
`(L' × {1}) ∪ (B × {0})` with `L' = L × {0}` and `B = X × (U \ {0})`, every nontrivial coset of
`L'` holding `|X|` points of `B`.

* `layerDoubling_cap`, `layerDoubling_complete`, `layerDoubling_three`,
  `layerDoubling_aperiodic`: a cap `X` gives a cap; with `X` complete, nonempty and `U` holding
  for every `u` a nonzero `u'` with `u' + u ≠ 0`, the doubling is complete; with
  `X + X + X ⊇ L \ {0}` every nonzero vector lies in `3 S`; an aperiodic `X` gives an aperiodic
  doubling.
* `layerDoubling_quadruple`: two distinct points of `X` put every point in an additive
  quadruple; `layerDoubling_not_affine`: a five-point certificate puts the doubling outside
  every affine hyperplane complement.
* `layerDoubling_plane`: `(o, u, 0)` with `o ∈ X` and `u, u + u₁, u + u₂, u + u₁ + u₂ ≠ 0` lies in
  the plane set of the directions `(0, u₁, 0)`, `(0, u₂, 0)`.
* `ovoidDoubling`: the fixed object `X = ovoidFour`, `U = (ZMod 2)²` in a space of `2⁷` points:
  a complete cap, every nonzero vector in `3 S`, no nonzero period, every point in an additive
  quadruple, outside every affine hyperplane complement.

No enumeration: identities in characteristic two and `decide` on the one fixed set `ovoidFour`
and on `(ZMod 2)²`.
-/

namespace HadwigerAndPlane

open Finset

section LayerDoubling

variable {L : Type} [AddCommGroup L] [Fintype L] [DecidableEq L]

/-- The layer doubling `(L × {0} × {1}) ∪ (X × (U \ {0}) × {0})`. -/
def layerDoubling (U : Type) [AddCommGroup U] [Fintype U] [DecidableEq U] (X : Finset L) :
    Finset (L × U × ZMod 2) :=
  univ.filter fun p => (p.2.1 = 0 ∧ p.2.2 = 1) ∨ (p.1 ∈ X ∧ p.2.1 ≠ 0 ∧ p.2.2 = 0)

variable {U : Type} [AddCommGroup U] [Fintype U] [DecidableEq U]

omit [AddCommGroup L] in
/-- Membership in the layer doubling. -/
theorem mem_layerDoubling {X : Finset L} {x : L} {u : U} {t : ZMod 2} :
    (x, u, t) ∈ layerDoubling U X ↔ (u = 0 ∧ t = 1) ∨ (x ∈ X ∧ u ≠ 0 ∧ t = 0) := by
  rw [layerDoubling, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- A cap `X` gives a cap. -/
theorem layerDoubling_cap {X : Finset L} (hX : ∀ x ∈ X, ∀ y ∈ X, x + y ∉ X) :
    ∀ p ∈ layerDoubling U X, ∀ q ∈ layerDoubling U X, p + q ∉ layerDoubling U X := by
  rintro ⟨x, u, t⟩ hp ⟨y, v, s⟩ hq hpq
  rw [Prod.mk_add_mk, Prod.mk_add_mk, mem_layerDoubling] at hpq
  rw [mem_layerDoubling] at hp hq
  rcases hp with ⟨rfl, rfl⟩ | ⟨hx, hu, rfl⟩ <;> rcases hq with ⟨rfl, rfl⟩ | ⟨hy, hv, rfl⟩
  · rcases hpq with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [add_self_zmod_two] at h
      exact zero_ne_one h
    · exact h (add_zero 0)
  · rcases hpq with ⟨h, -⟩ | ⟨-, -, h⟩
    · rw [zero_add] at h
      exact hv h
    · rw [add_zero] at h
      exact one_ne_zero h
  · rcases hpq with ⟨h, -⟩ | ⟨-, -, h⟩
    · rw [add_zero] at h
      exact hu h
    · rw [zero_add] at h
      exact one_ne_zero h
  · rcases hpq with ⟨-, h⟩ | ⟨h, -, -⟩
    · rw [add_zero] at h
      exact zero_ne_one h
    · exact hX x hx y hy h

/-- A complete nonempty `X` and `U` with a nonzero `u'`, `u' + u ≠ 0` for every `u` give a
complete doubling. -/
theorem layerDoubling_complete [Module (ZMod 2) L] [Module (ZMod 2) U] {X : Finset L}
    (hXc : ∀ x : L, x ≠ 0 → x ∈ X ∨ ∃ a ∈ X, ∃ b ∈ X, a + b = x) (hXne : X.Nonempty)
    (hU : ∀ u : U, ∃ u' : U, u' ≠ 0 ∧ u' + u ≠ 0) :
    ∀ p : L × U × ZMod 2, p ≠ 0 →
      p ∈ layerDoubling U X ∨ ∃ a ∈ layerDoubling U X, ∃ b ∈ layerDoubling U X, a + b = p := by
  rintro ⟨x, u, t⟩ hp
  obtain ⟨o, ho⟩ := hXne
  rcases (zmod_two_cases t).imp id eq_of_add_eq_zero_of_two with rfl | rfl
  · by_cases hu : u = 0
    · subst hu
      have hx : x ≠ 0 := fun hx => hp (by rw [hx]; rfl)
      exact Or.inr ⟨(x, 0, 1), mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (0, 0, 1),
        mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩),
        Prod.ext (add_zero x) (Prod.ext (add_zero (0 : U)) (add_self_zmod_two (1 : ZMod 2)))⟩
    obtain ⟨u', hu'0, hu'u⟩ := hU u
    by_cases hxX : x ∈ X
    · exact Or.inl (mem_layerDoubling.2 (Or.inr ⟨hxX, hu, rfl⟩))
    by_cases hx : x = 0
    · subst hx
      exact Or.inr ⟨(o, u', 0), mem_layerDoubling.2 (Or.inr ⟨ho, hu'0, rfl⟩), (o, u' + u, 0),
        mem_layerDoubling.2 (Or.inr ⟨ho, hu'u, rfl⟩),
        Prod.ext (add_self_zmod_two o) (Prod.ext (add_add_self_left u' u) (add_zero (0 : ZMod 2)))⟩
    rcases hXc x hx with h | ⟨a, ha, b, hb, hab⟩
    · exact absurd h hxX
    exact Or.inr ⟨(a, u', 0), mem_layerDoubling.2 (Or.inr ⟨ha, hu'0, rfl⟩), (b, u' + u, 0),
      mem_layerDoubling.2 (Or.inr ⟨hb, hu'u, rfl⟩),
      Prod.ext hab (Prod.ext (add_add_self_left u' u) (add_zero (0 : ZMod 2)))⟩
  · by_cases hu : u = 0
    · subst hu
      exact Or.inl (mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩))
    have e1 : x + o + o = x := by rw [add_assoc, add_self_zmod_two, add_zero]
    exact Or.inr ⟨(x + o, 0, 1), mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (o, u, 0),
      mem_layerDoubling.2 (Or.inr ⟨ho, hu, rfl⟩),
      Prod.ext e1 (Prod.ext (zero_add u) (add_zero (1 : ZMod 2)))⟩

/-- With `X + X + X ⊇ L \ {0}`, every nonzero vector is a sum of three points of the
doubling. -/
theorem layerDoubling_three [Module (ZMod 2) L] [Module (ZMod 2) U] {X : Finset L}
    (hX3 : ∀ y : L, y ≠ 0 → ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a + b + c = y) (hXne : X.Nonempty)
    (hU : ∀ u : U, ∃ u' : U, u' ≠ 0 ∧ u' + u ≠ 0) :
    ∀ f : L × U × ZMod 2, f ≠ 0 → ∃ a ∈ layerDoubling U X, ∃ b ∈ layerDoubling U X,
      ∃ c ∈ layerDoubling U X, a + b + c = f := by
  rintro ⟨x, u, t⟩ hf
  obtain ⟨o, ho⟩ := hXne
  rcases (zmod_two_cases t).imp id eq_of_add_eq_zero_of_two with rfl | rfl
  · by_cases hu : u = 0
    · subst hu
      have hx : x ≠ 0 := fun hx => hf (by rw [hx]; rfl)
      obtain ⟨a, ha, b, hb, c, hc, habc⟩ := hX3 x hx
      obtain ⟨u', hu'0, -⟩ := hU 0
      obtain ⟨w, hw0, hwu⟩ := hU u'
      refine ⟨(a, u', 0), mem_layerDoubling.2 (Or.inr ⟨ha, hu'0, rfl⟩), (b, w, 0),
        mem_layerDoubling.2 (Or.inr ⟨hb, hw0, rfl⟩), (c, w + u', 0),
        mem_layerDoubling.2 (Or.inr ⟨hc, hwu, rfl⟩), ?_⟩
      have e2 : u' + w + (w + u') = 0 := by rw [add_comm u' w, add_self_zmod_two]
      have e3 : (0 : ZMod 2) + 0 + 0 = 0 := by rw [add_zero, add_zero]
      exact Prod.ext habc (Prod.ext e2 e3)
    have e1 : x + o + 0 + o = x := by rw [add_zero, add_assoc, add_self_zmod_two, add_zero]
    have e2 : (0 : U) + 0 + u = u := by rw [add_zero, zero_add]
    have e3 : (1 : ZMod 2) + 1 + 0 = 0 := by rw [add_zero, add_self_zmod_two]
    exact ⟨(x + o, 0, 1), mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (0, 0, 1),
      mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (o, u, 0),
      mem_layerDoubling.2 (Or.inr ⟨ho, hu, rfl⟩), Prod.ext e1 (Prod.ext e2 e3)⟩
  · by_cases hu : u = 0
    · subst hu
      refine ⟨(x, 0, 1), mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (x, 0, 1),
        mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (x, 0, 1),
        mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rw [add_self_zmod_two, zero_add]
    obtain ⟨u', hu'0, hu'u⟩ := hU u
    have e1 : x + o + o = x := by rw [add_assoc, add_self_zmod_two, add_zero]
    have e2 : (0 : U) + u' + (u' + u) = u := by rw [zero_add, add_add_self_left]
    have e3 : (1 : ZMod 2) + 0 + 0 = 1 := by rw [add_zero, add_zero]
    exact ⟨(x, 0, 1), mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (o, u', 0),
      mem_layerDoubling.2 (Or.inr ⟨ho, hu'0, rfl⟩), (o, u' + u, 0),
      mem_layerDoubling.2 (Or.inr ⟨ho, hu'u, rfl⟩), Prod.ext e1 (Prod.ext e2 e3)⟩

/-- An aperiodic nonempty `X` gives a doubling with no nonzero period. -/
theorem layerDoubling_aperiodic {X : Finset L}
    (hXp : ∀ f : L, (∀ s ∈ X, s + f ∈ X) → f = 0) (hXne : X.Nonempty)
    (hU : ∀ u : U, ∃ u' : U, u' ≠ 0 ∧ u' + u ≠ 0) :
    ∀ f : L × U × ZMod 2, (∀ s ∈ layerDoubling U X, s + f ∈ layerDoubling U X) → f = 0 := by
  rintro ⟨x, u, t⟩ hf
  obtain ⟨o, ho⟩ := hXne
  have h0 := hf (0, 0, 1) (mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩))
  rw [Prod.mk_add_mk, Prod.mk_add_mk, zero_add, zero_add, mem_layerDoubling] at h0
  rcases (zmod_two_cases t).imp id eq_of_add_eq_zero_of_two with rfl | rfl
  · rcases h0 with ⟨rfl, -⟩ | ⟨-, -, h⟩
    · have hx : x = 0 := by
        refine hXp x fun s hs => ?_
        obtain ⟨u', hu'0, -⟩ := hU 0
        have h1 := hf (s, u', 0) (mem_layerDoubling.2 (Or.inr ⟨hs, hu'0, rfl⟩))
        rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, mem_layerDoubling] at h1
        rcases h1 with ⟨h, -⟩ | ⟨h, -, -⟩
        · exact absurd h hu'0
        · exact h
      rw [hx]
      rfl
    · rw [add_zero] at h
      exact absurd h one_ne_zero
  · rcases h0 with ⟨-, h⟩ | ⟨-, hu, -⟩
    · rw [add_self_zmod_two] at h
      exact absurd h zero_ne_one
    obtain ⟨u', hu'0, hu'u⟩ := hU u
    have h1 := hf (o, u', 0) (mem_layerDoubling.2 (Or.inr ⟨ho, hu'0, rfl⟩))
    rw [Prod.mk_add_mk, Prod.mk_add_mk, zero_add, mem_layerDoubling] at h1
    rcases h1 with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd h hu'u
    · exact absurd h one_ne_zero

/-- Two distinct points of `X` and a nonzero `w ∈ U` put every point of the doubling in an
additive quadruple: three other points of the doubling with sum equal to it. -/
theorem layerDoubling_quadruple [Module (ZMod 2) L] [Module (ZMod 2) U] {X : Finset L}
    (hX2 : ∃ o ∈ X, ∃ o' ∈ X, o ≠ o') (hU1 : ∃ w : U, w ≠ 0) :
    ∀ s ∈ layerDoubling U X, ∃ a ∈ layerDoubling U X, ∃ b ∈ layerDoubling U X,
      ∃ c ∈ layerDoubling U X, a ≠ s ∧ b ≠ s ∧ c ≠ s ∧ a + b + c = s := by
  rintro ⟨x, u, t⟩ hs
  obtain ⟨o, ho, o', ho', hoo'⟩ := hX2
  obtain ⟨w, hw⟩ := hU1
  rw [mem_layerDoubling] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨hx, hu, rfl⟩
  · refine ⟨(x + (o + o'), 0, 1), mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (o, w, 0),
      mem_layerDoubling.2 (Or.inr ⟨ho, hw, rfl⟩), (o', w, 0),
      mem_layerDoubling.2 (Or.inr ⟨ho', hw, rfl⟩), fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
    · have h1 : x + (o + o') = x := congrArg Prod.fst h
      have h2 : o + o' = 0 := by
        have h3 : x + (x + (o + o')) = x + x := by rw [h1]
        rwa [add_add_self_left, add_self_zmod_two] at h3
      exact hoo' (eq_of_add_eq_zero_of_two h2)
    · exact zero_ne_one (congrArg (fun p => p.2.2) h)
    · exact zero_ne_one (congrArg (fun p => p.2.2) h)
    · have h3 : x + (o + o') + o + o' = x + (o + o) + (o' + o') := by abel
      have e1 : x + (o + o') + o + o' = x := by
        rw [h3, add_self_zmod_two, add_self_zmod_two, add_zero, add_zero]
      have e2 : (0 : U) + w + w = 0 := by rw [zero_add, add_self_zmod_two]
      have e3 : (1 : ZMod 2) + 0 + 0 = 1 := by rw [add_zero, add_zero]
      exact Prod.ext e1 (Prod.ext e2 e3)
  · obtain ⟨p, hp, hpx⟩ : ∃ p ∈ X, p ≠ x := by
      by_cases h : o = x
      · exact ⟨o', ho', fun h' => hoo' (h.trans h'.symm)⟩
      · exact ⟨o, ho, h⟩
    refine ⟨(0, 0, 1), mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (x + p, 0, 1),
      mem_layerDoubling.2 (Or.inl ⟨rfl, rfl⟩), (p, u, 0),
      mem_layerDoubling.2 (Or.inr ⟨hp, hu, rfl⟩), fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
    · exact one_ne_zero (congrArg (fun q => q.2.2) h)
    · exact one_ne_zero (congrArg (fun q => q.2.2) h)
    · exact hpx (congrArg Prod.fst h)
    · have e1 : (0 : L) + (x + p) + p = x := by
        rw [zero_add, add_assoc, add_self_zmod_two, add_zero]
      have e2 : (0 : U) + 0 + u = u := by rw [add_zero, zero_add]
      have e3 : (1 : ZMod 2) + 1 + 0 = 0 := by rw [add_zero, add_self_zmod_two]
      exact Prod.ext e1 (Prod.ext e2 e3)

/-- A nonempty `X` and `u₁, u₂, u₁ + u₂ ≠ 0` put the doubling outside every affine hyperplane
complement: the five points `(o, u₁, 0)`, `(o, u₂, 0)`, `(o, u₁ + u₂, 0)`, `(o, 0, 1)`,
`(0, 0, 1)` have sum `0`. -/
theorem layerDoubling_not_affine [Module (ZMod 2) L] [Module (ZMod 2) U] {X : Finset L}
    (hXne : X.Nonempty) (hU2 : ∃ u₁ u₂ : U, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₁ + u₂ ≠ 0) :
    ¬ ∃ φ : L × U × ZMod 2 →ₗ[ZMod 2] ZMod 2, ∀ s ∈ layerDoubling U X, φ s = 1 := by
  obtain ⟨o, ho⟩ := hXne
  obtain ⟨u₁, u₂, h1, h2, h12⟩ := hU2
  have e1 : o + o + o + o + 0 = 0 := by
    rw [add_self_zmod_two o, zero_add, add_self_zmod_two o, add_zero]
  have e2 : u₁ + u₂ + (u₁ + u₂) + 0 + 0 = 0 := by
    rw [add_self_zmod_two (u₁ + u₂), add_zero, add_zero]
  have e3 : (0 : ZMod 2) + 0 + 0 + 1 + 1 = 0 := by
    rw [add_zero, add_zero, zero_add, add_self_zmod_two]
  exact not_affine_of_five (mem_layerDoubling.2 (Or.inr ⟨ho, h1, rfl⟩))
    (mem_layerDoubling.2 (Or.inr ⟨ho, h2, rfl⟩)) (mem_layerDoubling.2 (Or.inr ⟨ho, h12, rfl⟩))
    ((mem_layerDoubling (x := o) (u := (0 : U)) (t := 1)).2 (Or.inl ⟨rfl, rfl⟩))
    ((mem_layerDoubling (x := (0 : L)) (u := (0 : U)) (t := 1)).2 (Or.inl ⟨rfl, rfl⟩))
    (Prod.ext e1 (Prod.ext e2 e3))

/-- The plane law of the doubling: `o ∈ X` and `u, u + u₁, u + u₂, u + u₁ + u₂ ≠ 0` put
`(o, u, 0)` in the plane set of the directions `(0, u₁, 0)` and `(0, u₂, 0)`. -/
theorem layerDoubling_plane {X : Finset L} {o : L} {u u₁ u₂ : U} (ho : o ∈ X) (hu : u ≠ 0)
    (h1 : u + u₁ ≠ 0) (h2 : u + u₂ ≠ 0) (h12 : u + u₁ + u₂ ≠ 0) :
    ((o, u, 0) : L × U × ZMod 2) ∈ layerDoubling U X ∧
      (o, u, 0) + (0, u₁, 0) ∈ layerDoubling U X ∧ (o, u, 0) + (0, u₂, 0) ∈ layerDoubling U X ∧
        (o, u, 0) + (0, u₁, 0) + (0, u₂, 0) ∈ layerDoubling U X := by
  simp only [Prod.mk_add_mk, add_zero]
  exact ⟨mem_layerDoubling.2 (Or.inr ⟨ho, hu, rfl⟩), mem_layerDoubling.2 (Or.inr ⟨ho, h1, rfl⟩),
    mem_layerDoubling.2 (Or.inr ⟨ho, h2, rfl⟩), mem_layerDoubling.2 (Or.inr ⟨ho, h12, rfl⟩)⟩

end LayerDoubling

section OvoidDoubling

/-- Every nonzero vector of `(ZMod 2)⁴` is a sum of three points of `ovoidFour` (`decide` on the
fixed set `ovoidFour` for the third point `a + b + y`). -/
theorem ovoidFour_three : ∀ y : FourSpace, y ≠ 0 →
    ∃ a ∈ ovoidFour, ∃ b ∈ ovoidFour, ∃ c ∈ ovoidFour, a + b + c = y := by
  have h : ∀ y : FourSpace, y ≠ 0 → ∃ a ∈ ovoidFour, ∃ b ∈ ovoidFour, a + b + y ∈ ovoidFour := by
    decide
  intro y hy
  obtain ⟨a, ha, b, hb, hc⟩ := h y hy
  exact ⟨a, ha, b, hb, a + b + y, hc, add_add_self_left (a + b) y⟩

/-- For every `u ∈ (ZMod 2)²` a nonzero `u'` has `u' + u ≠ 0` (`decide` on `(ZMod 2)²`). -/
theorem exists_ne_zero_add_ne_zero_two : ∀ u : ZMod 2 × ZMod 2,
    ∃ u' : ZMod 2 × ZMod 2, u' ≠ 0 ∧ u' + u ≠ 0 := by
  decide

/-- The layer doubling of `ovoidFour` with `U = (ZMod 2)²`, in a space of `2⁷` points. -/
def ovoidDoubling : Finset (FourSpace × (ZMod 2 × ZMod 2) × ZMod 2) :=
  layerDoubling (ZMod 2 × ZMod 2) ovoidFour

/-- The ambient space of `ovoidDoubling` has `2⁷` points. -/
theorem card_ovoidDoubling_space :
    Fintype.card (FourSpace × (ZMod 2 × ZMod 2) × ZMod 2) = 2 ^ 7 := by
  rw [Fintype.card_prod, card_fourSpace, Fintype.card_prod, Fintype.card_prod, ZMod.card]
  norm_num

/-- `ovoidFour` is nonempty. -/
theorem ovoidFour_nonempty : ovoidFour.Nonempty := ⟨(1, 1, 0, 0), by decide⟩

/-- `ovoidDoubling` is a cap. -/
theorem ovoidDoubling_cap :
    ∀ x ∈ ovoidDoubling, ∀ y ∈ ovoidDoubling, x + y ∉ ovoidDoubling :=
  layerDoubling_cap ovoidFour_cap

/-- `ovoidDoubling` is complete. -/
theorem ovoidDoubling_complete : ∀ x : FourSpace × (ZMod 2 × ZMod 2) × ZMod 2, x ≠ 0 →
    x ∈ ovoidDoubling ∨ ∃ a ∈ ovoidDoubling, ∃ b ∈ ovoidDoubling, a + b = x :=
  layerDoubling_complete ovoidFour_complete ovoidFour_nonempty exists_ne_zero_add_ne_zero_two

/-- Every nonzero vector is a sum of three points of `ovoidDoubling`. -/
theorem ovoidDoubling_three : ∀ f : FourSpace × (ZMod 2 × ZMod 2) × ZMod 2, f ≠ 0 →
    ∃ a ∈ ovoidDoubling, ∃ b ∈ ovoidDoubling, ∃ c ∈ ovoidDoubling, a + b + c = f :=
  layerDoubling_three ovoidFour_three ovoidFour_nonempty exists_ne_zero_add_ne_zero_two

/-- `ovoidDoubling` has no nonzero period. -/
theorem ovoidDoubling_aperiodic : ∀ f : FourSpace × (ZMod 2 × ZMod 2) × ZMod 2,
    (∀ s ∈ ovoidDoubling, s + f ∈ ovoidDoubling) → f = 0 :=
  layerDoubling_aperiodic ovoidFour_aperiodic ovoidFour_nonempty exists_ne_zero_add_ne_zero_two

/-- Every point of `ovoidDoubling` lies in an additive quadruple. -/
theorem ovoidDoubling_quadruple : ∀ s ∈ ovoidDoubling, ∃ a ∈ ovoidDoubling,
    ∃ b ∈ ovoidDoubling, ∃ c ∈ ovoidDoubling, a ≠ s ∧ b ≠ s ∧ c ≠ s ∧ a + b + c = s :=
  layerDoubling_quadruple ⟨(1, 1, 0, 0), by decide, (0, 0, 1, 0), by decide, by decide⟩
    ⟨(1, 0), by decide⟩

/-- `ovoidDoubling` lies in no affine hyperplane complement. -/
theorem ovoidDoubling_not_affine : ¬ ∃ φ : FourSpace × (ZMod 2 × ZMod 2) × ZMod 2 →ₗ[ZMod 2]
    ZMod 2, ∀ s ∈ ovoidDoubling, φ s = 1 :=
  layerDoubling_not_affine ovoidFour_nonempty ⟨(1, 0), (0, 1), by decide, by decide, by decide⟩

end OvoidDoubling

end HadwigerAndPlane
