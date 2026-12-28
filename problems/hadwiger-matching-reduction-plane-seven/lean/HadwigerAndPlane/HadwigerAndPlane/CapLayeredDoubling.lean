import HadwigerAndPlane.CapLayerDoubling

set_option autoImplicit false

/-!
# The layered doubling: layers of different shapes

For ZMod 2-modules `L`, `U` and a layer map `X : U → Finset L`, the layered doubling
`layeredDoubling X = (L × {0} × {1}) ∪ {(x, u, 0) | u ≠ 0, x ∈ X u}` in `L × U × ZMod 2`; the
layer doubling of `CapLayerDoubling.lean` is the constant map `X u = X`.

* `layeredDoubling_cap`: a cap when `(X u + X v) ∩ X (u + v) = ∅` for distinct nonzero `u, v`.
* `layeredDoubling_complete`: complete when every layer is nonempty and every `x ∉ X u` lies in
  `X v + X (v + u)` for some `v ≠ 0, u`.
* `layeredDoubling_aperiodic`, `layeredDoubling_quadruple`, `layeredDoubling_not_affine`: no
  nonzero period, every point in an additive quadruple, outside every affine hyperplane
  complement, each from a condition on the layers.
* `triLayers A B C` on `U = (ZMod 2)²`: the layers `A, B, C` on `(1, 0), (0, 1), (1, 1)`; the cap
  condition is the one condition `(A + B) ∩ C = ∅` (`triLayers_cap`), the cover three covers
  (`triLayers_cover`).
* `redoubleA O = (L₀ × {0}) ∪ (O × {1})`, `redoubleB O = O × {0}`, `redoubleC O = O × {1}`: the
  sections of the layer doubling of `O` on the three nonzero cosets of a subgroup it misses;
  for a complete aperiodic cap `O` with two points they satisfy every condition above, and
  `|redoubleB O| < |redoubleA O|`, so the layers are not translates of one set.
* `ovoidRedoubling`: the fixed object `O = ovoidFour` in a space of `2⁸` points.

No enumeration: identities in characteristic two; `decide` only on `(ZMod 2)²` and on the fixed
points of `ovoidFour`.
-/

namespace HadwigerAndPlane

open Finset

section LayeredDoubling

variable {L : Type} [AddCommGroup L] [Fintype L] [DecidableEq L]
variable {U : Type} [AddCommGroup U] [Fintype U] [DecidableEq U]

/-- The layered doubling `(L × {0} × {1}) ∪ {(x, u, 0) | u ≠ 0, x ∈ X u}`. -/
def layeredDoubling (X : U → Finset L) : Finset (L × U × ZMod 2) :=
  univ.filter fun p => (p.2.1 = 0 ∧ p.2.2 = 1) ∨ (p.2.1 ≠ 0 ∧ p.2.2 = 0 ∧ p.1 ∈ X p.2.1)

omit [AddCommGroup L] in
/-- Membership in the layered doubling. -/
theorem mem_layeredDoubling {X : U → Finset L} {x : L} {u : U} {t : ZMod 2} :
    (x, u, t) ∈ layeredDoubling X ↔ (u = 0 ∧ t = 1) ∨ (u ≠ 0 ∧ t = 0 ∧ x ∈ X u) := by
  rw [layeredDoubling, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- Layers with `(X u + X v) ∩ X (u + v) = ∅` for distinct nonzero `u, v` give a cap. -/
theorem layeredDoubling_cap [Module (ZMod 2) U] {X : U → Finset L}
    (hX : ∀ u v : U, u ≠ 0 → v ≠ 0 → u ≠ v → ∀ a ∈ X u, ∀ b ∈ X v, a + b ∉ X (u + v)) :
    ∀ p ∈ layeredDoubling X, ∀ q ∈ layeredDoubling X, p + q ∉ layeredDoubling X := by
  rintro ⟨x, u, t⟩ hp ⟨y, v, s⟩ hq hpq
  rw [Prod.mk_add_mk, Prod.mk_add_mk, mem_layeredDoubling] at hpq
  rw [mem_layeredDoubling] at hp hq
  rcases hp with ⟨rfl, rfl⟩ | ⟨hu, rfl, hx⟩ <;> rcases hq with ⟨rfl, rfl⟩ | ⟨hv, rfl, hy⟩
  · rcases hpq with ⟨-, h⟩ | ⟨h, -, -⟩
    · rw [add_self_zmod_two] at h
      exact zero_ne_one h
    · exact h (add_zero 0)
  · rcases hpq with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [zero_add] at h
      exact hv h
    · rw [add_zero] at h
      exact one_ne_zero h
  · rcases hpq with ⟨h, -⟩ | ⟨-, h, -⟩
    · rw [add_zero] at h
      exact hu h
    · rw [zero_add] at h
      exact one_ne_zero h
  · rcases hpq with ⟨-, h⟩ | ⟨huv, -, h⟩
    · rw [add_zero] at h
      exact zero_ne_one h
    · have hne : u ≠ v := fun e => huv (by rw [e, add_self_zmod_two])
      exact hX u v hu hv hne x hx y hy h

/-- Nonempty layers with every `x ∉ X u` in `X v + X (v + u)` for some `v ≠ 0, u` give a complete
doubling. -/
theorem layeredDoubling_complete [Module (ZMod 2) L] [Module (ZMod 2) U] {X : U → Finset L}
    (hne : ∀ u : U, u ≠ 0 → (X u).Nonempty)
    (hcov : ∀ u : U, u ≠ 0 → ∀ x : L, x ∉ X u →
      ∃ v : U, v ≠ 0 ∧ v + u ≠ 0 ∧ ∃ a ∈ X v, ∃ b ∈ X (v + u), a + b = x) :
    ∀ p : L × U × ZMod 2, p ≠ 0 →
      p ∈ layeredDoubling X ∨ ∃ a ∈ layeredDoubling X, ∃ b ∈ layeredDoubling X, a + b = p := by
  rintro ⟨x, u, t⟩ hp
  rcases (zmod_two_cases t).imp id eq_of_add_eq_zero_of_two with rfl | rfl
  · by_cases hu : u = 0
    · subst hu
      have hx : x ≠ 0 := fun hx => hp (by rw [hx]; rfl)
      exact Or.inr ⟨(x, 0, 1), mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩), (0, 0, 1),
        mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩),
        Prod.ext (add_zero x) (Prod.ext (add_zero (0 : U)) (add_self_zmod_two (1 : ZMod 2)))⟩
    by_cases hxX : x ∈ X u
    · exact Or.inl (mem_layeredDoubling.2 (Or.inr ⟨hu, rfl, hxX⟩))
    obtain ⟨v, hv, hvu, a, ha, b, hb, hab⟩ := hcov u hu x hxX
    exact Or.inr ⟨(a, v, 0), mem_layeredDoubling.2 (Or.inr ⟨hv, rfl, ha⟩), (b, v + u, 0),
      mem_layeredDoubling.2 (Or.inr ⟨hvu, rfl, hb⟩),
      Prod.ext hab (Prod.ext (add_add_self_left v u) (add_zero (0 : ZMod 2)))⟩
  · by_cases hu : u = 0
    · subst hu
      exact Or.inl (mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨o, ho⟩ := hne u hu
    have e1 : x + o + o = x := by rw [add_assoc, add_self_zmod_two, add_zero]
    exact Or.inr ⟨(x + o, 0, 1), mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩), (o, u, 0),
      mem_layeredDoubling.2 (Or.inr ⟨hu, rfl, ho⟩),
      Prod.ext e1 (Prod.ext (zero_add u) (add_zero (1 : ZMod 2)))⟩

/-- No layer is the whole of `L` and every nonzero `f ∈ L` moves some point of some layer off
it: the doubling has no nonzero period. -/
theorem layeredDoubling_aperiodic [Module (ZMod 2) L] {X : U → Finset L}
    (hfull : ∀ u : U, u ≠ 0 → ∃ x : L, x ∉ X u)
    (hper : ∀ f : L, f ≠ 0 → ∃ u : U, u ≠ 0 ∧ ∃ x ∈ X u, x + f ∉ X u) :
    ∀ f : L × U × ZMod 2, (∀ s ∈ layeredDoubling X, s + f ∈ layeredDoubling X) → f = 0 := by
  rintro ⟨y, w, t⟩ hf
  have h0 := hf (0, 0, 1) (mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩))
  rw [Prod.mk_add_mk, Prod.mk_add_mk, zero_add, zero_add, mem_layeredDoubling] at h0
  rcases (zmod_two_cases t).imp id eq_of_add_eq_zero_of_two with rfl | rfl
  · have hw : w = 0 := by
      rcases h0 with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h
      · rw [add_zero] at h
        exact absurd h one_ne_zero
    subst hw
    by_contra hne
    have hy : y ≠ 0 := fun hy => hne (by rw [hy]; rfl)
    obtain ⟨u, hu, x, hx, hxy⟩ := hper y hy
    have h1 := hf (x, u, 0) (mem_layeredDoubling.2 (Or.inr ⟨hu, rfl, hx⟩))
    rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, mem_layeredDoubling] at h1
    rcases h1 with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact hu h
    · exact hxy h
  · exfalso
    have hw : w ≠ 0 := by
      rcases h0 with ⟨-, h⟩ | ⟨h, -, -⟩
      · rw [add_self_zmod_two] at h
        exact absurd h zero_ne_one
      · exact h
    obtain ⟨x0, hx0⟩ := hfull w hw
    have h1 := hf (x0 + y, 0, 1) (mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩))
    rw [Prod.mk_add_mk, Prod.mk_add_mk, zero_add, add_self_zmod_two (1 : ZMod 2),
      mem_layeredDoubling] at h1
    rcases h1 with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact hw h
    · rw [add_assoc, add_self_zmod_two, add_zero] at h
      exact hx0 h

/-- Every point of a layer has a second point in its layer, and some layer is nonempty: every
point of the doubling lies in an additive quadruple. -/
theorem layeredDoubling_quadruple [Module (ZMod 2) L] [Module (ZMod 2) U] {X : U → Finset L}
    (h2 : ∀ u : U, u ≠ 0 → ∀ x ∈ X u, ∃ x' ∈ X u, x' ≠ x)
    (hU1 : ∃ w : U, w ≠ 0 ∧ (X w).Nonempty) :
    ∀ s ∈ layeredDoubling X, ∃ a ∈ layeredDoubling X, ∃ b ∈ layeredDoubling X,
      ∃ c ∈ layeredDoubling X, a ≠ s ∧ b ≠ s ∧ c ≠ s ∧ a + b + c = s := by
  rintro ⟨x, u, t⟩ hs
  rw [mem_layeredDoubling] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨hu, rfl, hx⟩
  · obtain ⟨w, hw, o, ho⟩ := hU1
    obtain ⟨o', ho', hoo'⟩ := h2 w hw o ho
    refine ⟨(x + (o + o'), 0, 1), mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩), (o, w, 0),
      mem_layeredDoubling.2 (Or.inr ⟨hw, rfl, ho⟩), (o', w, 0),
      mem_layeredDoubling.2 (Or.inr ⟨hw, rfl, ho'⟩), fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
    · have h1 : x + (o + o') = x := congrArg Prod.fst h
      have h2 : o + o' = 0 := by
        have h3 : x + (x + (o + o')) = x + x := by rw [h1]
        rwa [add_add_self_left, add_self_zmod_two] at h3
      exact hoo' (eq_of_add_eq_zero_of_two h2).symm
    · exact zero_ne_one (congrArg (fun p => p.2.2) h)
    · exact zero_ne_one (congrArg (fun p => p.2.2) h)
    · have h3 : x + (o + o') + o + o' = x + (o + o) + (o' + o') := by abel
      have e1 : x + (o + o') + o + o' = x := by
        rw [h3, add_self_zmod_two, add_self_zmod_two, add_zero, add_zero]
      have e2 : (0 : U) + w + w = 0 := by rw [zero_add, add_self_zmod_two]
      have e3 : (1 : ZMod 2) + 0 + 0 = 1 := by rw [add_zero, add_zero]
      exact Prod.ext e1 (Prod.ext e2 e3)
  · obtain ⟨p, hp, hpx⟩ := h2 u hu x hx
    refine ⟨(0, 0, 1), mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩), (x + p, 0, 1),
      mem_layeredDoubling.2 (Or.inl ⟨rfl, rfl⟩), (p, u, 0),
      mem_layeredDoubling.2 (Or.inr ⟨hu, rfl, hp⟩), fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
    · exact one_ne_zero (congrArg (fun q => q.2.2) h)
    · exact one_ne_zero (congrArg (fun q => q.2.2) h)
    · exact hpx (congrArg Prod.fst h)
    · have e1 : (0 : L) + (x + p) + p = x := by
        rw [zero_add, add_assoc, add_self_zmod_two, add_zero]
      have e2 : (0 : U) + 0 + u = u := by rw [add_zero, zero_add]
      have e3 : (1 : ZMod 2) + 1 + 0 = 0 := by rw [add_zero, add_self_zmod_two]
      exact Prod.ext e1 (Prod.ext e2 e3)

/-- Points `a ∈ X u`, `b ∈ X v`, `c ∈ X (u + v)` for distinct nonzero `u, v` put the doubling
outside every affine hyperplane complement: with `(a + b + c, 0, 1)` and `(0, 0, 1)` they are five
points with sum `0`. -/
theorem layeredDoubling_not_affine [Module (ZMod 2) L] [Module (ZMod 2) U] {X : U → Finset L}
    {u v : U} {a b c : L} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) (ha : a ∈ X u)
    (hb : b ∈ X v) (hc : c ∈ X (u + v)) :
    ¬ ∃ φ : L × U × ZMod 2 →ₗ[ZMod 2] ZMod 2, ∀ s ∈ layeredDoubling X, φ s = 1 := by
  have e1 : a + b + c + (a + b + c) + 0 = 0 := by rw [add_self_zmod_two, add_zero]
  have e2 : u + v + (u + v) + 0 + 0 = 0 := by
    rw [add_self_zmod_two (u + v), add_zero, add_zero]
  have e3 : (0 : ZMod 2) + 0 + 0 + 1 + 1 = 0 := by
    rw [add_zero, add_zero, zero_add, add_self_zmod_two]
  exact not_affine_of_five (mem_layeredDoubling.2 (Or.inr ⟨hu, rfl, ha⟩))
    (mem_layeredDoubling.2 (Or.inr ⟨hv, rfl, hb⟩)) (mem_layeredDoubling.2 (Or.inr ⟨huv, rfl, hc⟩))
    ((mem_layeredDoubling (x := a + b + c) (u := (0 : U)) (t := 1)).2 (Or.inl ⟨rfl, rfl⟩))
    ((mem_layeredDoubling (x := (0 : L)) (u := (0 : U)) (t := 1)).2 (Or.inl ⟨rfl, rfl⟩))
    (Prod.ext e1 (Prod.ext e2 e3))

end LayeredDoubling

section TriLayers

variable {L : Type} [AddCommGroup L] [Module (ZMod 2) L]

/-- The three nonzero vectors of `(ZMod 2)²` (`decide` on `(ZMod 2)²`). -/
theorem eq_of_ne_zero_two :
    ∀ u : ZMod 2 × ZMod 2, u ≠ 0 → u = (1, 0) ∨ u = (0, 1) ∨ u = (1, 1) := by
  decide

/-- The ordered pairs of distinct nonzero vectors of `(ZMod 2)²` (`decide` on fixed pairs of
`(ZMod 2)²`). -/
theorem eq_of_ne_ne_two : ∀ u v : ZMod 2 × ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
    (u = (1, 0) ∧ v = (0, 1)) ∨ (u = (0, 1) ∧ v = (1, 0)) ∨ (u = (1, 0) ∧ v = (1, 1)) ∨
      (u = (1, 1) ∧ v = (1, 0)) ∨ (u = (0, 1) ∧ v = (1, 1)) ∨ (u = (1, 1) ∧ v = (0, 1)) := by
  intro u v hu hv huv
  rcases eq_of_ne_zero_two u hu with rfl | rfl | rfl <;>
    rcases eq_of_ne_zero_two v hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | decide

/-- The layers `A, B, C` on `(1, 0), (0, 1), (1, 1)` and `∅` on `0`. -/
def triLayers (A B C : Finset L) (u : ZMod 2 × ZMod 2) : Finset L :=
  if u = (1, 0) then A else if u = (0, 1) then B else if u = (1, 1) then C else ∅

omit [AddCommGroup L] [Module (ZMod 2) L] in
theorem triLayers_one_zero (A B C : Finset L) : triLayers A B C (1, 0) = A := by
  rw [triLayers, if_pos rfl]

omit [AddCommGroup L] [Module (ZMod 2) L] in
theorem triLayers_zero_one (A B C : Finset L) : triLayers A B C (0, 1) = B := by
  rw [triLayers, if_neg (by decide), if_pos rfl]

omit [AddCommGroup L] [Module (ZMod 2) L] in
theorem triLayers_one_one (A B C : Finset L) : triLayers A B C (1, 1) = C := by
  rw [triLayers, if_neg (by decide), if_neg (by decide), if_pos rfl]

/-- The cap condition of the three layers is the one condition `(A + B) ∩ C = ∅`. -/
theorem triLayers_cap {A B C : Finset L} (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∉ C) :
    ∀ u v : ZMod 2 × ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
      ∀ a ∈ triLayers A B C u, ∀ b ∈ triLayers A B C v, a + b ∉ triLayers A B C (u + v) := by
  have e1 : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
  have e2 : ((0, 1) : ZMod 2 × ZMod 2) + (1, 0) = (1, 1) := by decide
  have e3 : ((1, 0) : ZMod 2 × ZMod 2) + (1, 1) = (0, 1) := by decide
  have e4 : ((1, 1) : ZMod 2 × ZMod 2) + (1, 0) = (0, 1) := by decide
  have e5 : ((0, 1) : ZMod 2 × ZMod 2) + (1, 1) = (1, 0) := by decide
  have e6 : ((1, 1) : ZMod 2 × ZMod 2) + (0, 1) = (1, 0) := by decide
  intro u v hu hv huv
  rcases eq_of_ne_ne_two u v hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e1, triLayers_one_zero, triLayers_zero_one, triLayers_one_one]
    exact h
  · rw [e2, triLayers_one_zero, triLayers_zero_one, triLayers_one_one]
    intro b hb a ha hab
    rw [add_comm] at hab
    exact h a ha b hb hab
  · rw [e3, triLayers_one_zero, triLayers_zero_one, triLayers_one_one]
    intro a ha c hc hac
    refine h a ha (a + c) hac ?_
    rw [add_add_self_left]
    exact hc
  · rw [e4, triLayers_one_zero, triLayers_zero_one, triLayers_one_one]
    intro c hc a ha hca
    refine h a ha (c + a) hca ?_
    rw [add_comm c a, add_add_self_left]
    exact hc
  · rw [e5, triLayers_one_zero, triLayers_zero_one, triLayers_one_one]
    intro b hb c hc hbc
    refine h (b + c) hbc b hb ?_
    rw [add_comm b c, add_assoc, add_self_zmod_two, add_zero]
    exact hc
  · rw [e6, triLayers_one_zero, triLayers_zero_one, triLayers_one_one]
    intro c hc b hb hcb
    refine h (c + b) hcb b hb ?_
    rw [add_assoc, add_self_zmod_two, add_zero]
    exact hc

omit [Module (ZMod 2) L] in
/-- The cover condition of the three layers: three covers. -/
theorem triLayers_cover {A B C : Finset L}
    (hA : ∀ x, x ∉ A → ∃ b ∈ B, ∃ c ∈ C, b + c = x)
    (hB : ∀ x, x ∉ B → ∃ a ∈ A, ∃ c ∈ C, a + c = x)
    (hC : ∀ x, x ∉ C → ∃ a ∈ A, ∃ b ∈ B, a + b = x) :
    ∀ u : ZMod 2 × ZMod 2, u ≠ 0 → ∀ x : L, x ∉ triLayers A B C u →
      ∃ v : ZMod 2 × ZMod 2, v ≠ 0 ∧ v + u ≠ 0 ∧
        ∃ a ∈ triLayers A B C v, ∃ b ∈ triLayers A B C (v + u), a + b = x := by
  have e2 : ((0, 1) : ZMod 2 × ZMod 2) + (1, 0) = (1, 1) := by decide
  have e1 : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
  have e3 : ((1, 0) : ZMod 2 × ZMod 2) + (1, 1) = (0, 1) := by decide
  intro u hu x hx
  rcases eq_of_ne_zero_two u hu with rfl | rfl | rfl
  · rw [triLayers_one_zero] at hx
    obtain ⟨b, hb, c, hc, hbc⟩ := hA x hx
    refine ⟨(0, 1), by decide, by decide, b, ?_, c, ?_, hbc⟩
    · rw [triLayers_zero_one]
      exact hb
    · rw [e2, triLayers_one_one]
      exact hc
  · rw [triLayers_zero_one] at hx
    obtain ⟨a, ha, c, hc, hac⟩ := hB x hx
    refine ⟨(1, 0), by decide, by decide, a, ?_, c, ?_, hac⟩
    · rw [triLayers_one_zero]
      exact ha
    · rw [e1, triLayers_one_one]
      exact hc
  · rw [triLayers_one_one] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hC x hx
    refine ⟨(1, 0), by decide, by decide, a, ?_, b, ?_, hab⟩
    · rw [triLayers_one_zero]
      exact ha
    · rw [e3, triLayers_zero_one]
      exact hb

end TriLayers

section Redouble

variable {L₀ : Type} [AddCommGroup L₀] [Module (ZMod 2) L₀] [Fintype L₀] [DecidableEq L₀]

/-- The layer `(L₀ × {0}) ∪ (O × {1})`. -/
def redoubleA (O : Finset L₀) : Finset (L₀ × ZMod 2) := univ.filter fun y => y.2 = 0 ∨ y.1 ∈ O

/-- The layer `O × {0}`. -/
def redoubleB (O : Finset L₀) : Finset (L₀ × ZMod 2) := univ.filter fun y => y.2 = 0 ∧ y.1 ∈ O

/-- The layer `O × {1}`. -/
def redoubleC (O : Finset L₀) : Finset (L₀ × ZMod 2) := univ.filter fun y => y.2 = 1 ∧ y.1 ∈ O

omit [AddCommGroup L₀] [Module (ZMod 2) L₀] in
theorem mem_redoubleA {O : Finset L₀} {x : L₀} {s : ZMod 2} :
    (x, s) ∈ redoubleA O ↔ s = 0 ∨ x ∈ O := by
  rw [redoubleA, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

omit [AddCommGroup L₀] [Module (ZMod 2) L₀] in
theorem mem_redoubleB {O : Finset L₀} {x : L₀} {s : ZMod 2} :
    (x, s) ∈ redoubleB O ↔ s = 0 ∧ x ∈ O := by
  rw [redoubleB, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

omit [AddCommGroup L₀] [Module (ZMod 2) L₀] in
theorem mem_redoubleC {O : Finset L₀} {x : L₀} {s : ZMod 2} :
    (x, s) ∈ redoubleC O ↔ s = 1 ∧ x ∈ O := by
  rw [redoubleC, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

omit [Fintype L₀] [DecidableEq L₀] in
/-- For a complete nonempty `O`, every point off `O` is a sum of two points of `O`. -/
theorem exists_add_of_not_mem_complete {O : Finset L₀}
    (hcomp : ∀ x : L₀, x ≠ 0 → x ∈ O ∨ ∃ a ∈ O, ∃ b ∈ O, a + b = x) (hne : O.Nonempty)
    {x : L₀} (hx : x ∉ O) : ∃ a ∈ O, ∃ b ∈ O, a + b = x := by
  by_cases h0 : x = 0
  · obtain ⟨o, ho⟩ := hne
    exact ⟨o, ho, o, ho, by rw [add_self_zmod_two, h0]⟩
  · rcases hcomp x h0 with h | h
    · exact absurd h hx
    · exact h

omit [Fintype L₀] [DecidableEq L₀] in
/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 :=
  (zmod_two_cases s).imp id eq_of_add_eq_zero_of_two

omit [Module (ZMod 2) L₀] in
/-- The three layers of a cap `O` satisfy `(A + B) ∩ C = ∅`. -/
theorem redouble_tri {O : Finset L₀} (hcap : ∀ x ∈ O, ∀ y ∈ O, x + y ∉ O) :
    ∀ a ∈ redoubleA O, ∀ b ∈ redoubleB O, a + b ∉ redoubleC O := by
  rintro ⟨x, s⟩ ha ⟨o, r⟩ hb hc
  rw [mem_redoubleA] at ha
  rw [mem_redoubleB] at hb
  rw [Prod.mk_add_mk, mem_redoubleC] at hc
  obtain ⟨rfl, ho⟩ := hb
  rw [add_zero] at hc
  obtain ⟨rfl, hxo⟩ := hc
  rcases ha with h | hx
  · exact one_ne_zero h
  · exact hcap x hx o ho hxo

/-- The three covers of the layers of a complete nonempty `O`. -/
theorem redouble_cover {O : Finset L₀}
    (hcomp : ∀ x : L₀, x ≠ 0 → x ∈ O ∨ ∃ a ∈ O, ∃ b ∈ O, a + b = x) (hne : O.Nonempty) :
    (∀ y, y ∉ redoubleA O → ∃ b ∈ redoubleB O, ∃ c ∈ redoubleC O, b + c = y) ∧
    (∀ y, y ∉ redoubleB O → ∃ a ∈ redoubleA O, ∃ c ∈ redoubleC O, a + c = y) ∧
    (∀ y, y ∉ redoubleC O → ∃ a ∈ redoubleA O, ∃ b ∈ redoubleB O, a + b = y) := by
  obtain ⟨o, ho⟩ := hne
  have e0 : (0 : ZMod 2) + 1 = 1 := zero_add 1
  have e1 : (1 : ZMod 2) + 1 = 0 := add_self_zmod_two 1
  have ex : ∀ x : L₀, x + o + o = x := fun x => by rw [add_assoc, add_self_zmod_two, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, s⟩ hy
    rw [mem_redoubleA, not_or] at hy
    obtain ⟨hs, hx⟩ := hy
    rcases zmod_two_eq_zero_or_one s with rfl | rfl
    · exact absurd rfl hs
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_not_mem_complete hcomp ⟨o, ho⟩ hx
    exact ⟨(a, 0), mem_redoubleB.2 ⟨rfl, ha⟩, (b, 1), mem_redoubleC.2 ⟨rfl, hb⟩,
      Prod.ext hab e0⟩
  · rintro ⟨x, s⟩ hy
    rw [mem_redoubleB] at hy
    rcases zmod_two_eq_zero_or_one s with rfl | rfl
    · have hx : x ∉ O := fun hx => hy ⟨rfl, hx⟩
      obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_not_mem_complete hcomp ⟨o, ho⟩ hx
      exact ⟨(a, 1), mem_redoubleA.2 (Or.inr ha), (b, 1), mem_redoubleC.2 ⟨rfl, hb⟩,
        Prod.ext hab e1⟩
    · exact ⟨(x + o, 0), mem_redoubleA.2 (Or.inl rfl), (o, 1), mem_redoubleC.2 ⟨rfl, ho⟩,
        Prod.ext (ex x) e0⟩
  · rintro ⟨x, s⟩ hy
    rw [mem_redoubleC] at hy
    rcases zmod_two_eq_zero_or_one s with rfl | rfl
    · exact ⟨(x + o, 0), mem_redoubleA.2 (Or.inl rfl), (o, 0), mem_redoubleB.2 ⟨rfl, ho⟩,
        Prod.ext (ex x) (add_zero 0)⟩
    · have hx : x ∉ O := fun hx => hy ⟨rfl, hx⟩
      obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_not_mem_complete hcomp ⟨o, ho⟩ hx
      exact ⟨(a, 1), mem_redoubleA.2 (Or.inr ha), (b, 0), mem_redoubleB.2 ⟨rfl, hb⟩,
        Prod.ext hab (add_zero 1)⟩

/-- The redoubling of `O`: the layered doubling with the layers `redoubleA O`, `redoubleB O`,
`redoubleC O` on `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
def redoubling (O : Finset L₀) : Finset ((L₀ × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2) :=
  layeredDoubling (triLayers (redoubleA O) (redoubleB O) (redoubleC O))

omit [Module (ZMod 2) L₀] [Fintype L₀] [DecidableEq L₀] in
/-- A cap has no point `0`. -/
theorem zero_not_mem_of_cap {O : Finset L₀} (hcap : ∀ x ∈ O, ∀ y ∈ O, x + y ∉ O) :
    (0 : L₀) ∉ O :=
  fun h0 => hcap 0 h0 0 h0 (by rw [add_zero]; exact h0)

omit [Module (ZMod 2) L₀] in
/-- Every layer holds `(o, s)` and `(o', s)` for one `s` and misses one point. -/
theorem redouble_layer_points {O : Finset L₀} (hO0 : (0 : L₀) ∉ O) {o o' : L₀} (ho : o ∈ O)
    (ho' : o' ∈ O) : ∀ u : ZMod 2 × ZMod 2, u ≠ 0 → ∃ s : ZMod 2, ∃ z : L₀ × ZMod 2,
      (o, s) ∈ triLayers (redoubleA O) (redoubleB O) (redoubleC O) u ∧
      (o', s) ∈ triLayers (redoubleA O) (redoubleB O) (redoubleC O) u ∧
      z ∉ triLayers (redoubleA O) (redoubleB O) (redoubleC O) u := by
  intro u hu
  rcases eq_of_ne_zero_two u hu with rfl | rfl | rfl
  · refine ⟨0, (0, 1), ?_, ?_, ?_⟩ <;> rw [triLayers_one_zero]
    · exact mem_redoubleA.2 (Or.inl rfl)
    · exact mem_redoubleA.2 (Or.inl rfl)
    · rw [mem_redoubleA, not_or]
      exact ⟨one_ne_zero, hO0⟩
  · refine ⟨0, (0, 0), ?_, ?_, ?_⟩ <;> rw [triLayers_zero_one]
    · exact mem_redoubleB.2 ⟨rfl, ho⟩
    · exact mem_redoubleB.2 ⟨rfl, ho'⟩
    · rw [mem_redoubleB]
      exact fun h => hO0 h.2
  · refine ⟨1, (0, 1), ?_, ?_, ?_⟩ <;> rw [triLayers_one_one]
    · exact mem_redoubleC.2 ⟨rfl, ho⟩
    · exact mem_redoubleC.2 ⟨rfl, ho'⟩
    · rw [mem_redoubleC]
      exact fun h => hO0 h.2

/-- The redoubling of a cap is a cap. -/
theorem redoubling_cap {O : Finset L₀} (hcap : ∀ x ∈ O, ∀ y ∈ O, x + y ∉ O) :
    ∀ p ∈ redoubling O, ∀ q ∈ redoubling O, p + q ∉ redoubling O :=
  layeredDoubling_cap (triLayers_cap (redouble_tri hcap))

/-- The redoubling of a complete nonempty cap is complete. -/
theorem redoubling_complete {O : Finset L₀} (hcap : ∀ x ∈ O, ∀ y ∈ O, x + y ∉ O)
    (hcomp : ∀ x : L₀, x ≠ 0 → x ∈ O ∨ ∃ a ∈ O, ∃ b ∈ O, a + b = x) (hne : O.Nonempty) :
    ∀ p : (L₀ × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2, p ≠ 0 →
      p ∈ redoubling O ∨ ∃ a ∈ redoubling O, ∃ b ∈ redoubling O, a + b = p := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨hA, hB, hC⟩ := redouble_cover hcomp ⟨o, ho⟩
  refine layeredDoubling_complete (fun u hu => ?_) (triLayers_cover hA hB hC)
  obtain ⟨s, -, h1, -, -⟩ := redouble_layer_points (zero_not_mem_of_cap hcap) ho ho u hu
  exact ⟨_, h1⟩

/-- The redoubling of an aperiodic nonempty cap has no nonzero period. -/
theorem redoubling_aperiodic {O : Finset L₀} (hcap : ∀ x ∈ O, ∀ y ∈ O, x + y ∉ O)
    (hper : ∀ f : L₀, (∀ s ∈ O, s + f ∈ O) → f = 0) (hne : O.Nonempty) :
    ∀ f : (L₀ × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2,
      (∀ s ∈ redoubling O, s + f ∈ redoubling O) → f = 0 := by
  obtain ⟨o, ho⟩ := hne
  refine layeredDoubling_aperiodic (fun u hu => ?_) (fun f hf => ?_)
  · obtain ⟨s, z, -, -, hz⟩ := redouble_layer_points (zero_not_mem_of_cap hcap) ho ho u hu
    exact ⟨z, hz⟩
  · obtain ⟨p, r⟩ := f
    rcases zmod_two_eq_zero_or_one r with rfl | rfl
    · have hp : p ≠ 0 := fun hp => hf (by rw [hp]; rfl)
      obtain ⟨q, hq, hqp⟩ : ∃ q ∈ O, q + p ∉ O := by
        by_contra hall
        apply hp
        apply hper p
        intro q hq
        by_contra hqp
        exact hall ⟨q, hq, hqp⟩
      refine ⟨(0, 1), by decide, (q, 0), ?_, ?_⟩
      · rw [triLayers_zero_one]
        exact mem_redoubleB.2 ⟨rfl, hq⟩
      · rw [triLayers_zero_one, Prod.mk_add_mk, mem_redoubleB]
        exact fun h => hqp h.2
    · refine ⟨(0, 1), by decide, (o, 0), ?_, ?_⟩
      · rw [triLayers_zero_one]
        exact mem_redoubleB.2 ⟨rfl, ho⟩
      · rw [triLayers_zero_one, Prod.mk_add_mk, mem_redoubleB, zero_add]
        exact fun h => one_ne_zero h.1

/-- Two distinct points of a cap `O` put every point of the redoubling in an additive
quadruple. -/
theorem redoubling_quadruple {O : Finset L₀} (hcap : ∀ x ∈ O, ∀ y ∈ O, x + y ∉ O)
    {o o' : L₀} (ho : o ∈ O) (ho' : o' ∈ O) (hoo : o ≠ o') :
    ∀ s ∈ redoubling O, ∃ a ∈ redoubling O, ∃ b ∈ redoubling O, ∃ c ∈ redoubling O,
      a ≠ s ∧ b ≠ s ∧ c ≠ s ∧ a + b + c = s := by
  have hO0 := zero_not_mem_of_cap hcap
  refine layeredDoubling_quadruple (fun u hu y _ => ?_) ⟨(1, 0), by decide, (o, 0), ?_⟩
  · obtain ⟨s, -, h1, h2, -⟩ := redouble_layer_points hO0 ho ho' u hu
    by_cases hyo : y = (o, s)
    · refine ⟨(o', s), h2, fun h => hoo ?_⟩
      rw [hyo] at h
      exact (congrArg Prod.fst h).symm
    · exact ⟨(o, s), h1, fun h => hyo h.symm⟩
  · rw [triLayers_one_zero]
    exact mem_redoubleA.2 (Or.inl rfl)

/-- The redoubling of a nonempty `O` lies outside every affine hyperplane complement. -/
theorem redoubling_not_affine {O : Finset L₀} (hne : O.Nonempty) :
    ¬ ∃ φ : (L₀ × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2 →ₗ[ZMod 2] ZMod 2,
      ∀ s ∈ redoubling O, φ s = 1 := by
  obtain ⟨o, ho⟩ := hne
  have e1 : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
  refine layeredDoubling_not_affine (u := (1, 0)) (v := (0, 1)) (a := (o, 0)) (b := (o, 0))
    (c := (o, 1)) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · rw [triLayers_one_zero]
    exact mem_redoubleA.2 (Or.inl rfl)
  · rw [triLayers_zero_one]
    exact mem_redoubleB.2 ⟨rfl, ho⟩
  · rw [e1, triLayers_one_one]
    exact mem_redoubleC.2 ⟨rfl, ho⟩

omit [AddCommGroup L₀] [Module (ZMod 2) L₀] in
/-- Two shapes: for `0 ∉ O` the layer `O × {0}` is smaller than `(L₀ × {0}) ∪ (O × {1})`, so
no translate of one layer is the other. -/
theorem card_redoubleB_lt {O : Finset L₀} [Zero L₀] (hO0 : (0 : L₀) ∉ O) :
    (redoubleB O).card < (redoubleA O).card := by
  have hB : redoubleB O ⊆ O.image fun x => ((x, 0) : L₀ × ZMod 2) := by
    rintro ⟨x, s⟩ h
    rw [mem_redoubleB] at h
    obtain ⟨rfl, hx⟩ := h
    exact mem_image.2 ⟨x, hx, rfl⟩
  have hA : (univ : Finset L₀).image (fun x => ((x, 0) : L₀ × ZMod 2)) ⊆ redoubleA O := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact mem_redoubleA.2 (Or.inl rfl)
  have hinj : Function.Injective fun x : L₀ => ((x, 0) : L₀ × ZMod 2) :=
    fun x y h => congrArg Prod.fst h
  have h1 := card_le_card hB
  have h2 := card_le_card hA
  rw [card_image_of_injective _ hinj] at h1 h2
  have hO : O ⊆ univ.erase 0 := fun x hx => mem_erase.2 ⟨fun h => hO0 (h ▸ hx), mem_univ _⟩
  have h3 := card_le_card hO
  rw [card_erase_of_mem (mem_univ _)] at h3
  have h4 : 0 < (univ : Finset L₀).card := card_pos.2 ⟨0, mem_univ _⟩
  omega

end Redouble

section OvoidRedoubling

/-- The fixed object: the redoubling of `ovoidFour`, in a space of `2⁸` points. -/
def ovoidRedoubling : Finset ((FourSpace × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2) :=
  redoubling ovoidFour

/-- The ambient space of `ovoidRedoubling` has `2⁸` points. -/
theorem card_ovoidRedoubling_space :
    Fintype.card ((FourSpace × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2) = 2 ^ 8 := by
  norm_num [Fintype.card_prod, ZMod.card]

theorem ovoidRedoubling_cap :
    ∀ p ∈ ovoidRedoubling, ∀ q ∈ ovoidRedoubling, p + q ∉ ovoidRedoubling :=
  redoubling_cap ovoidFour_cap

theorem ovoidRedoubling_complete : ∀ p : (FourSpace × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2, p ≠ 0 →
    p ∈ ovoidRedoubling ∨ ∃ a ∈ ovoidRedoubling, ∃ b ∈ ovoidRedoubling, a + b = p :=
  redoubling_complete ovoidFour_cap ovoidFour_complete ovoidFour_nonempty

theorem ovoidRedoubling_aperiodic : ∀ f : (FourSpace × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2,
    (∀ s ∈ ovoidRedoubling, s + f ∈ ovoidRedoubling) → f = 0 :=
  redoubling_aperiodic ovoidFour_cap ovoidFour_aperiodic ovoidFour_nonempty

/-- Every point of `ovoidRedoubling` lies in an additive quadruple (`decide` on two fixed points
of `ovoidFour`). -/
theorem ovoidRedoubling_quadruple : ∀ s ∈ ovoidRedoubling, ∃ a ∈ ovoidRedoubling,
    ∃ b ∈ ovoidRedoubling, ∃ c ∈ ovoidRedoubling, a ≠ s ∧ b ≠ s ∧ c ≠ s ∧ a + b + c = s :=
  redoubling_quadruple ovoidFour_cap (o := (1, 1, 0, 0)) (o' := (0, 0, 1, 0)) (by decide)
    (by decide) (by decide)

theorem ovoidRedoubling_not_affine : ¬ ∃ φ : (FourSpace × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2
    →ₗ[ZMod 2] ZMod 2, ∀ s ∈ ovoidRedoubling, φ s = 1 :=
  redoubling_not_affine ovoidFour_nonempty

/-- The layer law of `ovoidRedoubling`: `(X u + X v) ∩ X (u + v) = ∅` for distinct nonzero
`u, v`. -/
theorem ovoidRedoubling_layer_cap : ∀ u v : ZMod 2 × ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
    ∀ a ∈ triLayers (redoubleA ovoidFour) (redoubleB ovoidFour) (redoubleC ovoidFour) u,
    ∀ b ∈ triLayers (redoubleA ovoidFour) (redoubleB ovoidFour) (redoubleC ovoidFour) v,
      a + b ∉ triLayers (redoubleA ovoidFour) (redoubleB ovoidFour) (redoubleC ovoidFour) (u + v) :=
  triLayers_cap (redouble_tri ovoidFour_cap)

/-- Two shapes in `ovoidRedoubling`: the layer on `(0, 1)` is smaller than the layer on
`(1, 0)`. -/
theorem ovoidRedoubling_two_shapes :
    (triLayers (redoubleA ovoidFour) (redoubleB ovoidFour) (redoubleC ovoidFour) (0, 1)).card <
      (triLayers (redoubleA ovoidFour) (redoubleB ovoidFour) (redoubleC ovoidFour)
        (1, 0)).card := by
  rw [triLayers_zero_one, triLayers_one_zero]
  exact card_redoubleB_lt (zero_not_mem_of_cap ovoidFour_cap)

end OvoidRedoubling

end HadwigerAndPlane
