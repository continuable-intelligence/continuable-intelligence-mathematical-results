import HadwigerAndPlane.CapThresholdQuadricFree

set_option autoImplicit false

/-!
# Two-layer caps on a quadric

For a ZMod 2-module `W` and `A B : Finset W`, `twoLayer A B = (A × {0}) ∪ (B × {1})` in
`W × ZMod 2`. When `B` lies in `{Q = 0}` for a quadratic function `Q` on `W`, the set lies on the
cubic `t Q x = 0`.

* `cap_twoLayer_iff`, `complete_twoLayer_iff`, `completeCap_twoLayer_iff` (cap, completeness and
  class laws): `twoLayer A B` is a cap iff `A` is a cap and no `b + b'` (`b, b' ∈ B`) lies in `A`;
  it is complete iff every nonzero `w` lies in `A`, `A + A` or `B + B`, and every `w` lies in `B`
  or `A + B`. For a complete cap `A` the two-layer set is a complete cap iff `B` is a maximal
  independent set of `Cay(W, A)`.
* `quadric_plane_sum`, `not_plane_of_polar_eq_one` (plane law):
  `Q b + Q (b + u) + Q (b + v) + Q (b + u + v) = β u v`, so a plane with `β u v = 1` never lies
  in `{Q = 0}`.
* `card_add_card_le_cm_of_layers` (layer law): for `B ⊆ {Q = 0}` and `β u v = 1` the pairs
  `{(x, 0), (x + u, 0)}` and `{(y, 1), (y + v, 1)}` always touch (`touch_pair_cross`), so finsets
  `K₀`, `K₁` closed under addition with `u ∉ K₀`, `v ∉ K₁`, `w ∉ A ∨ w + u ∉ A` on `K₀` and
  `w ∉ A ∨ w + v ∉ A` on `K₁` give `|K₀| + |K₁| ≤ cm`.
* `cm_le_cm_twoLayer` (section law): `cm (capGraph A) ≤ cm (capGraph (twoLayer A B))`;
  `four_mul_cm_add_two_lt_of_twoLayer`: `8 cm + 4 < |W × ZMod 2|` gives
  `4 cm (capGraph A) + 2 < |W|`, so the section of a two-layer witness is a factor-four witness.
* Weight quadric: `card_support_add_add_two_mul`
  (`wt (x + y) + 2 |supp x ∩ supp y| = wt x + wt y`), `weightQuadric_add` (`C(wt x, 2) mod 2` is
  quadratic with polar form `(∑ x) (∑ y) + ∑ x i y i`), `weightPolar_ten_nondegenerate` (the
  polar form is nondegenerate on `(ZMod 2)^10`).
* `exists_twoLayer_member_ten`: at `W = (ZMod 2)^10`, `A = {wt ≥ 7}` and
  `B = {wt ≤ 1} ∪ {wt = 5, x 0 = x 1 = 0}` the two-layer set is a complete cap with no nonzero
  period on no quadric (`twoLayerTen_independent`, `twoLayerTen_dominating`,
  `twoLayerTen_aperiodic`, `twoLayerTen_quadric_free`), `B` lies on the weight quadric, and the
  section law with the top direction law on `A` gives `2^11 ≤ 8 cm`. So the two-layer class on a
  nondegenerate quadric is not empty, and this member is closed.

No enumeration: every statement is proved from the definitions, by weights and one choice of an
index subset of prescribed size. `decide` evaluates only closed facts about fixed constants: the
addition table of `ZMod 2`, the residues mod 2 of `C(0, 2)`, `C(1, 2)`, `C(5, 2)` and `10`, and
the sizes of the fixed index sets `{0, 1}` and `{2, …, 9}` of `Fin 10`.
-/

namespace HadwigerAndPlane

open Finset

/-- The two-layer set `(A × {0}) ∪ (B × {1})` of `W × ZMod 2`. -/
def twoLayer {W : Type} [DecidableEq W] (A B : Finset W) : Finset (W × ZMod 2) :=
  A ×ˢ {0} ∪ B ×ˢ {1}

section TwoLayer

/-- Membership in the two-layer set. -/
theorem mem_twoLayer {W : Type} [DecidableEq W] {A B : Finset W} {p : W × ZMod 2} :
    p ∈ twoLayer A B ↔ (p.1 ∈ A ∧ p.2 = 0) ∨ (p.1 ∈ B ∧ p.2 = 1) := by
  simp only [twoLayer, mem_union, mem_product, mem_singleton]

/-- Membership in the two-layer set, in coordinates. -/
theorem mk_mem_twoLayer {W : Type} [DecidableEq W] {A B : Finset W} {w : W} {t : ZMod 2} :
    (w, t) ∈ twoLayer A B ↔ (w ∈ A ∧ t = 0) ∨ (w ∈ B ∧ t = 1) :=
  mem_twoLayer

/-- A point of the layer `0` lies in the two-layer set iff its first coordinate lies in `A`. -/
theorem mk_mem_twoLayer_zero {W : Type} [DecidableEq W] {A B : Finset W} {w : W} :
    ((w, 0) : W × ZMod 2) ∈ twoLayer A B ↔ w ∈ A := by
  rw [mk_mem_twoLayer]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd h zero_ne_one
  · exact fun h => Or.inl ⟨h, rfl⟩

/-- A point of the layer `1` lies in the two-layer set iff its first coordinate lies in `B`. -/
theorem mk_mem_twoLayer_one {W : Type} [DecidableEq W] {A B : Finset W} {w : W} :
    ((w, 1) : W × ZMod 2) ∈ twoLayer A B ↔ w ∈ B := by
  rw [mk_mem_twoLayer]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h one_ne_zero
    · exact h
  · exact fun h => Or.inr ⟨h, rfl⟩

/-- The two-layer set has `|A| + |B|` points. -/
theorem card_twoLayer {W : Type} [DecidableEq W] (A B : Finset W) :
    (twoLayer A B).card = A.card + B.card := by
  have hdisj : Disjoint (A ×ˢ ({0} : Finset (ZMod 2))) (B ×ˢ ({1} : Finset (ZMod 2))) := by
    refine disjoint_left.2 fun p hp hq => ?_
    rw [mem_product, mem_singleton] at hp hq
    exact zero_ne_one (hp.2.symm.trans hq.2)
  rw [twoLayer, card_union_of_disjoint hdisj, card_product, card_product, card_singleton,
    card_singleton, mul_one, mul_one]

/-- Cap law of the two-layer form: `twoLayer A B` is a cap iff `A` is a cap and no sum of two
points of `B` lies in `A`. -/
theorem cap_twoLayer_iff {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    {A B : Finset W} :
    (∀ x ∈ twoLayer A B, ∀ y ∈ twoLayer A B, x + y ∉ twoLayer A B) ↔
      (∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) ∧ ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A := by
  have c11 : (1 + 1 : ZMod 2) = 0 := rfl
  constructor
  · intro h
    refine ⟨fun a ha a' ha' haa => ?_, fun b hb b' hb' hbb => ?_⟩
    · refine h (a, 0) (mk_mem_twoLayer_zero.2 ha) (a', 0) (mk_mem_twoLayer_zero.2 ha') ?_
      rw [Prod.mk_add_mk, add_zero]
      exact mk_mem_twoLayer_zero.2 haa
    · refine h (b, 1) (mk_mem_twoLayer_one.2 hb) (b', 1) (mk_mem_twoLayer_one.2 hb') ?_
      rw [Prod.mk_add_mk, c11]
      exact mk_mem_twoLayer_zero.2 hbb
  · rintro ⟨hA, hB⟩ ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
    rw [mk_mem_twoLayer] at hx hy
    rw [Prod.mk_add_mk, mk_mem_twoLayer] at hxy
    rcases hx with ⟨hx1, rfl⟩ | ⟨hx1, rfl⟩ <;> rcases hy with ⟨hy1, rfl⟩ | ⟨hy1, rfl⟩ <;>
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hA x1 hx1 y1 hy1 h1
    · rw [add_zero] at h2
      exact zero_ne_one h2
    · rw [zero_add] at h2
      exact one_ne_zero h2
    · refine hB y1 hy1 (x1 + y1) h1 ?_
      rw [add_comm x1 y1, add_add_self_left]
      exact hx1
    · rw [add_zero] at h2
      exact one_ne_zero h2
    · refine hB x1 hx1 (x1 + y1) h1 ?_
      rw [add_add_self_left]
      exact hy1
    · exact hB x1 hx1 y1 hy1 h1
    · rw [c11] at h2
      exact zero_ne_one h2

/-- Completeness law of the two-layer form: every nonzero point of `W × ZMod 2` lies in
`twoLayer A B` or in its sumset iff every nonzero `w` lies in `A`, `A + A` or `B + B`, and
every `w` lies in `B` or `A + B`. -/
theorem complete_twoLayer_iff {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    {A B : Finset W} :
    (∀ x : W × ZMod 2, x ≠ 0 → x ∈ twoLayer A B ∨
        ∃ a ∈ twoLayer A B, ∃ b ∈ twoLayer A B, a + b = x) ↔
      (∀ w : W, w ≠ 0 → w ∈ A ∨ (∃ a ∈ A, ∃ a' ∈ A, a + a' = w) ∨
          ∃ b ∈ B, ∃ b' ∈ B, b + b' = w) ∧
        ∀ w : W, w ∈ B ∨ ∃ a ∈ A, ∃ b ∈ B, a + b = w := by
  have c11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun w => ?_⟩
    · rcases h (w, 0) (fun h0 => hw (congrArg Prod.fst h0)) with
        hS | ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, hpq⟩
      · exact Or.inl (mk_mem_twoLayer_zero.1 hS)
      · rw [mk_mem_twoLayer] at hp hq
        rw [Prod.mk_add_mk, Prod.mk.injEq] at hpq
        obtain ⟨h1, h2⟩ := hpq
        rcases hp with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ <;> rcases hq with ⟨hq1, rfl⟩ | ⟨hq1, rfl⟩
        · exact Or.inr (Or.inl ⟨p1, hp1, q1, hq1, h1⟩)
        · rw [zero_add] at h2
          exact absurd h2 one_ne_zero
        · rw [add_zero] at h2
          exact absurd h2 one_ne_zero
        · exact Or.inr (Or.inr ⟨p1, hp1, q1, hq1, h1⟩)
    · rcases h (w, 1) (fun h0 => one_ne_zero (congrArg Prod.snd h0)) with
        hS | ⟨⟨p1, p2⟩, hp, ⟨q1, q2⟩, hq, hpq⟩
      · exact Or.inl (mk_mem_twoLayer_one.1 hS)
      · rw [mk_mem_twoLayer] at hp hq
        rw [Prod.mk_add_mk, Prod.mk.injEq] at hpq
        obtain ⟨h1, h2⟩ := hpq
        rcases hp with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ <;> rcases hq with ⟨hq1, rfl⟩ | ⟨hq1, rfl⟩
        · rw [add_zero] at h2
          exact absurd h2 zero_ne_one
        · exact Or.inr ⟨p1, hp1, q1, hq1, h1⟩
        · exact Or.inr ⟨q1, hq1, p1, hp1, by rw [add_comm]; exact h1⟩
        · rw [c11] at h2
          exact absurd h2 zero_ne_one
  · rintro ⟨h1, h2⟩ ⟨w, t⟩ hx
    rcases h01 t with rfl | rfl
    · have hw : w ≠ 0 := fun h => hx (by rw [h]; rfl)
      rcases h1 w hw with hA | ⟨a, ha, a', ha', haa⟩ | ⟨b, hb, b', hb', hbb⟩
      · exact Or.inl (mk_mem_twoLayer_zero.2 hA)
      · refine Or.inr ⟨(a, 0), mk_mem_twoLayer_zero.2 ha, (a', 0), mk_mem_twoLayer_zero.2 ha', ?_⟩
        rw [Prod.mk_add_mk, haa, add_zero]
      · refine Or.inr ⟨(b, 1), mk_mem_twoLayer_one.2 hb, (b', 1), mk_mem_twoLayer_one.2 hb', ?_⟩
        rw [Prod.mk_add_mk, hbb, c11]
    · rcases h2 w with hB | ⟨a, ha, b, hb, hab⟩
      · exact Or.inl (mk_mem_twoLayer_one.2 hB)
      · refine Or.inr ⟨(a, 0), mk_mem_twoLayer_zero.2 ha, (b, 1), mk_mem_twoLayer_one.2 hb, ?_⟩
        rw [Prod.mk_add_mk, hab, zero_add]

end TwoLayer

section Plane

/-- For a quadratic function with polar form `β`, the four values on a plane sum to `β u v`. -/
theorem quadric_plane_sum {W : Type} [AddCommGroup W] [Module (ZMod 2) W] (Q : W → ZMod 2)
    (β : LinearMap.BilinForm (ZMod 2) W) (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y)
    (b u v : W) : Q b + Q (b + u) + Q (b + v) + Q (b + u + v) = β u v := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have h2 := hQ b v
  have h3 := hQ (b + u) v
  rw [map_add, LinearMap.add_apply] at h3
  linear_combination h2 + h3 + (Q b + Q (b + u) + Q v + β b v) * c2

/-- Plane law: a plane `b + {0, u, v, u + v}` with `β u v = 1` does not lie in `{Q = 0}`. -/
theorem not_plane_of_polar_eq_one {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (Q : W → ZMod 2) (β : LinearMap.BilinForm (ZMod 2) W)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) {b u v : W} (huv : β u v = 1) :
    ¬ (Q b = 0 ∧ Q (b + u) = 0 ∧ Q (b + v) = 0 ∧ Q (b + u + v) = 0) := by
  rintro ⟨h0, h1, h2, h3⟩
  have h := quadric_plane_sum Q β hQ b u v
  rw [h0, h1, h2, h3, huv, add_zero, add_zero, add_zero] at h
  exact zero_ne_one h

end Plane

section Layers

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

omit [Module (ZMod 2) W] in
/-- Two points of one layer are adjacent iff their first coordinates are adjacent in
`capGraph A`. -/
theorem adj_same_layer {A B : Finset W} {x y : W} (t : ZMod 2) :
    (capGraph (twoLayer A B)).Adj (x, t) (y, t) ↔ (capGraph A).Adj x y := by
  rw [capGraph_adj, capGraph_adj, Prod.mk_add_mk, add_self_zmod_two t, mk_mem_twoLayer_zero, Ne,
    Ne, Prod.mk.injEq]
  simp only [and_true]

omit [Module (ZMod 2) W] in
/-- A point of the layer `0` and a point of the layer `1` are adjacent when the sum of their first
coordinates is outside `B`. -/
theorem adj_across {A B : Finset W} {x y : W} (h : x + y ∉ B) :
    (capGraph (twoLayer A B)).Adj (x, 0) (y, 1) := by
  rw [capGraph_adj, Prod.mk_add_mk, zero_add, mk_mem_twoLayer_one]
  exact ⟨fun h' => zero_ne_one (congrArg Prod.snd h'), h⟩

omit [DecidableEq W] in
/-- A finset closed under addition that contains `x` and misses `d` forces `d ≠ 0`. -/
theorem ne_zero_of_not_mem_closed {K : Finset W} (hK : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) {d x : W}
    (hd : d ∉ K) (hx : x ∈ K) : d ≠ 0 := by
  rintro rfl
  have h := hK x hx x hx
  rw [add_self_zmod_two] at h
  exact hd h

omit [Module (ZMod 2) W] in
/-- The pair `{(x, t), (x + d, t)}` has two points for `d ≠ 0`. -/
theorem card_pair_layer {x d : W} (t : ZMod 2) (hd : d ≠ 0) :
    ({(x, t), (x + d, t)} : Finset (W × ZMod 2)).card = 2 :=
  card_pair fun h => ne_add_of_ne_zero hd x (congrArg Prod.fst h)

/-- The pair `{(x, t), (x + d, t)}` is an edge for `d ≠ 0`, `d ∉ A`. -/
theorem isClique_pair_layer {A B : Finset W} {x d : W} (t : ZMod 2) (hd : d ≠ 0) (hdA : d ∉ A) :
    (capGraph (twoLayer A B)).IsClique
      (({(x, t), (x + d, t)} : Finset (W × ZMod 2)) : Set (W × ZMod 2)) := by
  rw [coe_pair]
  refine SimpleGraph.isClique_pair.2 fun _ => (adj_same_layer t).2 ?_
  exact capGraph_adj.2 ⟨ne_add_of_ne_zero hd x, by rw [add_add_self_left]; exact hdA⟩

/-- In one layer, the pairs of two distinct points of a finset `K` closed under addition with
`d ∉ K` are disjoint. -/
theorem disjoint_pair_layer {K : Finset W} (hK : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) {d : W}
    (hd : d ∉ K) {x y : W} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) (t : ZMod 2) :
    Disjoint ({(x, t), (x + d, t)} : Finset (W × ZMod 2)) {(y, t), (y + d, t)} := by
  have hsum : ∀ a b : W, a = b + d → d = a + b := fun a b h => by
    rw [h, add_comm b d, add_assoc, add_self_zmod_two, add_zero]
  rw [disjoint_left]
  intro p hp hq
  rw [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with h | h <;> rw [Prod.mk.injEq] at h
  · exact hxy h.1
  · exact hd (by rw [hsum x y h.1]; exact hK x hx y hy)
  · exact hd (by rw [hsum y x h.1.symm]; exact hK y hy x hx)
  · exact hxy (add_right_cancel h.1)

omit [Module (ZMod 2) W] in
/-- Pairs in different layers are disjoint. -/
theorem disjoint_pair_of_ne_layer {x y d e : W} {t s : ZMod 2} (hts : t ≠ s) :
    Disjoint ({(x, t), (x + d, t)} : Finset (W × ZMod 2)) {(y, s), (y + e, s)} := by
  rw [disjoint_left]
  intro p hp hq
  rw [mem_insert, mem_singleton] at hp hq
  have h1 : p.2 = t := by rcases hp with rfl | rfl <;> rfl
  have h2 : p.2 = s := by rcases hq with rfl | rfl <;> rfl
  exact hts (h1.symm.trans h2)

/-- In one layer, the pairs of two distinct points `x, y` of `K` touch when `x + y` or
`x + y + d` is outside `A`. -/
theorem touch_pair_layer {A B K : Finset W} (hK : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) {d : W}
    (hd : d ∉ K) (hA : ∀ w ∈ K, w ∉ A ∨ w + d ∉ A) {x y : W} (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ≠ y) (t : ZMod 2) :
    ∃ p ∈ ({(x, t), (x + d, t)} : Finset (W × ZMod 2)),
      ∃ q ∈ ({(y, t), (y + d, t)} : Finset (W × ZMod 2)), (capGraph (twoLayer A B)).Adj p q := by
  rcases hA (x + y) (hK x hx y hy) with h | h
  · exact ⟨(x, t), mem_insert_self _ _, (y, t), mem_insert_self _ _,
      (adj_same_layer t).2 (capGraph_adj.2 ⟨hxy, h⟩)⟩
  · refine ⟨(x, t), mem_insert_self _ _, (y + d, t), mem_insert_of_mem (mem_singleton_self _),
      (adj_same_layer t).2 (capGraph_adj.2 ⟨fun h' => hd ?_, ?_⟩)⟩
    · have hdx : d = x + y := by rw [h', add_comm y d, add_assoc, add_self_zmod_two, add_zero]
      rw [hdx]
      exact hK x hx y hy
    · rw [← add_assoc]
      exact h

/-- Plane law on the two layers: for `B ⊆ {Q = 0}` and `β u v = 1`, some sum of a point of
`{x, x + u}` and a point of `{y, y + v}` lies outside `B`. -/
theorem exists_add_not_mem_of_plane (Q : W → ZMod 2) (β : LinearMap.BilinForm (ZMod 2) W)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) {B : Finset W} (hB : ∀ b ∈ B, Q b = 0)
    {u v : W} (huv : β u v = 1) (x y : W) :
    ∃ a ∈ ({x, x + u} : Finset W), ∃ b ∈ ({y, y + v} : Finset W), a + b ∉ B := by
  by_contra h
  push Not at h
  have m0 : x ∈ ({x, x + u} : Finset W) := mem_insert_self _ _
  have m1 : x + u ∈ ({x, x + u} : Finset W) := mem_insert_of_mem (mem_singleton_self _)
  have n0 : y ∈ ({y, y + v} : Finset W) := mem_insert_self _ _
  have n1 : y + v ∈ ({y, y + v} : Finset W) := mem_insert_of_mem (mem_singleton_self _)
  refine not_plane_of_polar_eq_one Q β hQ (b := x + y) huv ⟨hB _ (h _ m0 _ n0), ?_, ?_, ?_⟩
  · rw [show x + y + u = x + u + y by abel]
    exact hB _ (h _ m1 _ n0)
  · rw [show x + y + v = x + (y + v) by abel]
    exact hB _ (h _ m0 _ n1)
  · rw [show x + y + u + v = x + u + (y + v) by abel]
    exact hB _ (h _ m1 _ n1)

/-- Cross touching: for `B ⊆ {Q = 0}` and `β u v = 1`, the pairs `{(x, 0), (x + u, 0)}` and
`{(y, 1), (y + v, 1)}` touch. -/
theorem touch_pair_cross (Q : W → ZMod 2) (β : LinearMap.BilinForm (ZMod 2) W)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) {A B : Finset W} (hB : ∀ b ∈ B, Q b = 0)
    {u v : W} (huv : β u v = 1) (x y : W) :
    ∃ p ∈ ({(x, 0), (x + u, 0)} : Finset (W × ZMod 2)),
      ∃ q ∈ ({(y, 1), (y + v, 1)} : Finset (W × ZMod 2)), (capGraph (twoLayer A B)).Adj p q := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_not_mem_of_plane Q β hQ hB huv x y
  refine ⟨(a, 0), ?_, (b, 1), ?_, adj_across hab⟩
  · rw [mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [mem_insert, mem_singleton] at hb ⊢
    rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Layer law: for `B ⊆ {Q = 0}` and `β u v = 1` with `u, v ∉ A`, finsets `K₀, K₁` closed
under addition with `u ∉ K₀`, `v ∉ K₁`, `w ∉ A ∨ w + u ∉ A` on `K₀` and `w ∉ A ∨ w + v ∉ A`
on `K₁` give `|K₀| + |K₁| ≤ cm`: the pairs `{(x, 0), (x + u, 0)}` (`x ∈ K₀`) and
`{(y, 1), (y + v, 1)}` (`y ∈ K₁`) form a touching matching. -/
theorem card_add_card_le_cm_of_layers [Finite W] (Q : W → ZMod 2)
    (β : LinearMap.BilinForm (ZMod 2) W) (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y)
    {A B K₀ K₁ : Finset W} (hB : ∀ b ∈ B, Q b = 0) {u v : W} (huv : β u v = 1) (huA : u ∉ A)
    (hvA : v ∉ A) (hK₀ : ∀ a ∈ K₀, ∀ b ∈ K₀, a + b ∈ K₀)
    (hK₁ : ∀ a ∈ K₁, ∀ b ∈ K₁, a + b ∈ K₁) (hu : u ∉ K₀) (hv : v ∉ K₁)
    (hA₀ : ∀ w ∈ K₀, w ∉ A ∨ w + u ∉ A) (hA₁ : ∀ w ∈ K₁, w ∉ A ∨ w + v ∉ A) :
    K₀.card + K₁.card ≤ connectedMatchingNumber (capGraph (twoLayer A B)) := by
  let F : W × ZMod 2 → Finset (W × ZMod 2) := fun p =>
    {p, (p.1 + (if p.2 = 0 then u else v), p.2)}
  have hF0 : ∀ x, F (x, 0) = {(x, 0), (x + u, 0)} := fun x => by simp [F]
  have hF1 : ∀ x, F (x, 1) = {(x, 1), (x + v, 1)} := fun x => by simp [F]
  have hne : ∀ {a b : W}, ((a, (0 : ZMod 2)) : W × ZMod 2) ≠ (b, 0) → a ≠ b :=
    fun h h' => h (by rw [h'])
  have hne1 : ∀ {a b : W}, ((a, (1 : ZMod 2)) : W × ZMod 2) ≠ (b, 1) → a ≠ b :=
    fun h h' => h (by rw [h'])
  rw [← card_twoLayer]
  refine card_le_connectedMatchingNumber_of_family (twoLayer K₀ K₁) F ?_ ?_ ?_ ?_
  · rintro ⟨x, t⟩ hp
    rcases mk_mem_twoLayer.1 hp with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · rw [hF0]
      exact card_pair_layer 0 (ne_zero_of_not_mem_closed hK₀ hu hx)
    · rw [hF1]
      exact card_pair_layer 1 (ne_zero_of_not_mem_closed hK₁ hv hx)
  · rintro ⟨x, t⟩ hp
    rcases mk_mem_twoLayer.1 hp with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · rw [hF0]
      exact isClique_pair_layer 0 (ne_zero_of_not_mem_closed hK₀ hu hx) huA
    · rw [hF1]
      exact isClique_pair_layer 1 (ne_zero_of_not_mem_closed hK₁ hv hx) hvA
  · rintro ⟨x, t⟩ hp ⟨y, s⟩ hq hpq
    rcases mk_mem_twoLayer.1 hp with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;>
      rcases mk_mem_twoLayer.1 hq with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · rw [hF0, hF0]
      exact disjoint_pair_layer hK₀ hu hx hy (hne hpq) 0
    · rw [hF0, hF1]
      exact disjoint_pair_of_ne_layer zero_ne_one
    · rw [hF1, hF0]
      exact disjoint_pair_of_ne_layer one_ne_zero
    · rw [hF1, hF1]
      exact disjoint_pair_layer hK₁ hv hx hy (hne1 hpq) 1
  · rintro ⟨x, t⟩ hp ⟨y, s⟩ hq hpq
    rcases mk_mem_twoLayer.1 hp with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;>
      rcases mk_mem_twoLayer.1 hq with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · rw [hF0, hF0]
      exact touch_pair_layer hK₀ hu hA₀ hx hy (hne hpq) 0
    · rw [hF0, hF1]
      exact touch_pair_cross Q β hQ hB huv x y
    · rw [hF1, hF0]
      obtain ⟨p, hp', q, hq', h⟩ := touch_pair_cross Q β hQ (A := A) hB huv y x
      exact ⟨q, hq', p, hp', h.symm⟩
    · rw [hF1, hF1]
      exact touch_pair_layer hK₁ hv hA₁ hx hy (hne1 hpq) 1

omit [Module (ZMod 2) W] in
/-- Section law: `cm (capGraph A) ≤ cm (capGraph (twoLayer A B))`; a touching matching of
`capGraph A` is carried to the layer `0`. -/
theorem cm_le_cm_twoLayer [Finite W] (A B : Finset W) :
    connectedMatchingNumber (capGraph A) ≤ connectedMatchingNumber (capGraph (twoLayer A B)) := by
  have := Fintype.ofFinite W
  have hmem := Nat.sSup_mem
    (s := {n : ℕ | ∃ M : Finset (Finset W), IsTouchingMatching (capGraph A) M ∧ M.card = n})
    ⟨0, ∅, ⟨by simp, by simp, by simp⟩, rfl⟩
    ⟨Fintype.card (Finset W), fun _ ⟨M', _, hn⟩ => hn ▸ Finset.card_le_univ M'⟩
  obtain ⟨M, hM, hcard⟩ := hmem
  let emb : W ↪ W × ZMod 2 := ⟨fun x => (x, 0), fun x y h => congrArg Prod.fst h⟩
  calc connectedMatchingNumber (capGraph A) = M.card := hcard.symm
    _ ≤ _ := by
      refine card_le_connectedMatchingNumber_of_family M (fun e => e.map emb) ?_ ?_ ?_ ?_
      · intro e he
        rw [card_map]
        exact (hM.1 e he).1
      · intro e he p hp q hq hpq
        rw [mem_coe, mem_map] at hp hq
        obtain ⟨a, ha, rfl⟩ := hp
        obtain ⟨b, hb, rfl⟩ := hq
        exact (adj_same_layer 0).2
          ((hM.1 e he).2 (mem_coe.2 ha) (mem_coe.2 hb) fun h => hpq (by rw [h]))
      · intro e he f hf hef
        rw [disjoint_map]
        exact hM.2.1 e he f hf hef
      · intro e he f hf hef
        obtain ⟨a, ha, b, hb, hab⟩ := hM.2.2 e he f hf hef
        exact ⟨emb a, mem_map_of_mem _ ha, emb b, mem_map_of_mem _ hb, (adj_same_layer 0).2 hab⟩

omit [Module (ZMod 2) W] in
/-- A two-layer witness has a factor-four section: `8 cm + 4 < |W × ZMod 2|` gives
`4 cm (capGraph A) + 2 < |W|`. -/
theorem four_mul_cm_add_two_lt_of_twoLayer [Fintype W] {A B : Finset W}
    (h : 8 * connectedMatchingNumber (capGraph (twoLayer A B)) + 4 < Fintype.card (W × ZMod 2)) :
    4 * connectedMatchingNumber (capGraph A) + 2 < Fintype.card W := by
  have h1 := cm_le_cm_twoLayer A B
  rw [Fintype.card_prod, ZMod.card] at h
  omega

/-- Class law: for a complete cap `A` of `W`, the two-layer set is a complete cap iff `B` is
a maximal independent set of `Cay(W, A)`: no sum of two points of `B` lies in `A`, and every
point outside `B` is `a + b` with `a ∈ A`, `b ∈ B`. -/
theorem completeCap_twoLayer_iff {A B : Finset W} (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A)
    (hAc : ∀ w : W, w ≠ 0 → w ∈ A ∨ ∃ a ∈ A, ∃ a' ∈ A, a + a' = w) :
    ((∀ x ∈ twoLayer A B, ∀ y ∈ twoLayer A B, x + y ∉ twoLayer A B) ∧
      ∀ x : W × ZMod 2, x ≠ 0 → x ∈ twoLayer A B ∨
        ∃ a ∈ twoLayer A B, ∃ b ∈ twoLayer A B, a + b = x) ↔
      (∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A) ∧ ∀ w : W, w ∈ B ∨ ∃ a ∈ A, ∃ b ∈ B, a + b = w := by
  rw [cap_twoLayer_iff, complete_twoLayer_iff]
  constructor
  · rintro ⟨⟨-, h1⟩, -, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hA, h1⟩, fun w hw => ?_, h2⟩
    rcases hAc w hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end Layers

section Weight

variable {n : ℕ}

/-- Support law for sums over `ZMod 2`: `wt (x + y) + 2 |supp x ∩ supp y| = wt x + wt y`. -/
theorem card_support_add_add_two_mul (x y : Fin n → ZMod 2) :
    (univ.filter fun i => (x + y) i ≠ 0).card +
        2 * (univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0).card =
      (univ.filter fun i => x i ≠ 0).card + (univ.filter fun i => y i ≠ 0).card := by
  have tt : ∀ a b : ZMod 2, (a + b ≠ 0 ↔ ((a ≠ 0 ∨ b ≠ 0) ∧ ¬ (a ≠ 0 ∧ b ≠ 0))) := by decide
  have hC : (univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0) =
      (univ.filter fun i => x i ≠ 0) ∩ univ.filter fun i => y i ≠ 0 := by
    ext i
    simp only [mem_filter, mem_inter, mem_univ, true_and]
  have hU : (univ.filter fun i => x i ≠ 0) ∪ (univ.filter fun i => y i ≠ 0) =
      (univ.filter fun i => (x + y) i ≠ 0) ∪ univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0 := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, Pi.add_apply]
    have := tt (x i) (y i)
    tauto
  have hD : Disjoint (univ.filter fun i => (x + y) i ≠ 0)
      (univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0) := by
    rw [disjoint_left]
    intro i hi hj
    rw [mem_filter, Pi.add_apply] at hi
    rw [mem_filter] at hj
    exact ((tt (x i) (y i)).1 hi.2).2 hj.2
  have h1 := card_union_add_card_inter (univ.filter fun i => x i ≠ 0)
    (univ.filter fun i => y i ≠ 0)
  rw [hU, card_union_of_disjoint hD, ← hC] at h1
  omega

/-- Over `ZMod 2` the sum of the coordinates is the weight. -/
theorem sum_eq_card_support (x : Fin n → ZMod 2) :
    ∑ i, x i = ((univ.filter fun i => x i ≠ 0).card : ZMod 2) := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  rw [← sum_filter_ne_zero, sum_congr rfl (g := fun _ => (1 : ZMod 2)), sum_const, nsmul_eq_mul,
    mul_one]
  intro i hi
  have h := (zmod_two_cases (x i)).resolve_left (mem_filter.1 hi).2
  linear_combination h - c2

/-- Over `ZMod 2` the coordinatewise products sum to the size of the common support. -/
theorem sum_mul_eq_card_inter (x y : Fin n → ZMod 2) :
    ∑ i, x i * y i = ((univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0).card : ZMod 2) := by
  have h := sum_eq_card_support (fun i => x i * y i)
  beta_reduce at h
  have hf : (univ.filter fun i => x i * y i ≠ 0) = univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0 :=
    filter_congr fun i _ => by rw [ne_eq, mul_eq_zero, not_or]
  rw [h, hf]

/-- The support of an indicator vector. -/
theorem support_indicator (Y : Finset (Fin n)) (y : Fin n → ZMod 2)
    (hy : ∀ i, y i = if i ∈ Y then 1 else 0) : (univ.filter fun i => y i ≠ 0) = Y := by
  ext i
  rw [mem_filter, hy]
  by_cases h : i ∈ Y
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => ⟨mem_univ i, one_ne_zero⟩⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd rfl h'.2, fun h' => absurd h' h⟩

end Weight

section Quadric

/-- `C(a + b, 2) = C(a, 2) + C(b, 2) + a b`. -/
theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_one_right,
      Nat.choose_one_right, ih]
    ring

/-- Parity of `C(s, 2)` when `s + 2c = a + b`: `C(s, 2) = C(a, 2) + C(b, 2) + a b + c` in
`ZMod 2`. -/
theorem choose_two_cast_of_add {s c a b : ℕ} (h : s + 2 * c = a + b) :
    ((s.choose 2 : ℕ) : ZMod 2) =
      ((a.choose 2 : ℕ) : ZMod 2) + ((b.choose 2 : ℕ) : ZMod 2) + (a : ZMod 2) * b + c := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have e : s + (c + c) = a + b := by omega
  have h1 := choose_two_add a b
  have h2 := choose_two_add s (c + c)
  have h3 := choose_two_add c c
  rw [e] at h2
  have hcc : (c : ZMod 2) * c = c := by
    have := ZMod.pow_card (c : ZMod 2)
    rwa [pow_two] at this
  have k1 := congrArg (Nat.cast : ℕ → ZMod 2) h1
  have k2 := congrArg (Nat.cast : ℕ → ZMod 2) h2
  have k3 := congrArg (Nat.cast : ℕ → ZMod 2) h3
  push_cast at k1 k2 k3
  linear_combination k1 - k2 - k3 - hcc -
    ((s : ZMod 2) * c + ((c.choose 2 : ℕ) : ZMod 2) + c) * c2

/-- The weight quadric `x ↦ C(wt x, 2) mod 2` on `(ZMod 2)ⁿ`. -/
def weightQuadric (n : ℕ) (x : Fin n → ZMod 2) : ZMod 2 :=
  (((univ.filter fun i => x i ≠ 0).card.choose 2 : ℕ) : ZMod 2)

/-- The polar form `(∑ x) (∑ y) + ∑ x i y i` of the weight quadric. -/
def weightPolar (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => (∑ i, x i) * (∑ i, y i) + ∑ i, x i * y i)
    (fun x x' y => by
      simp only [Pi.add_apply, add_mul, sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sum]
      simp only [mul_assoc]
      rw [← mul_sum]
      ring)
    (fun x y y' => by
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sum]
      simp only [mul_left_comm _ c]
      rw [← mul_sum]
      ring)

/-- The value of the polar form of the weight quadric. -/
theorem weightPolar_apply {n : ℕ} (x y : Fin n → ZMod 2) :
    weightPolar n x y = (∑ i, x i) * (∑ i, y i) + ∑ i, x i * y i := rfl

/-- Polarization of the weight quadric. -/
theorem weightQuadric_add {n : ℕ} (x y : Fin n → ZMod 2) :
    weightQuadric n (x + y) = weightQuadric n x + weightQuadric n y + weightPolar n x y := by
  rw [weightPolar_apply, sum_mul_eq_card_inter, sum_eq_card_support x, sum_eq_card_support y]
  unfold weightQuadric
  rw [choose_two_cast_of_add (card_support_add_add_two_mul x y)]
  ring

/-- On `(ZMod 2)^10` the polar form of the weight quadric is nondegenerate (its Gram matrix
`J + I` squares to `I` in even dimension). -/
theorem weightPolar_ten_nondegenerate (x : Fin 10 → ZMod 2)
    (hx : ∀ y, weightPolar 10 x y = 0) : x = 0 := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hk : ∀ k, x k = ∑ i, x i := by
    intro k
    have h := hx (Pi.single k (1 : ZMod 2))
    rw [weightPolar_apply] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte] at h
    linear_combination h - (∑ i, x i) * c2
  have hs : ∑ i, x i = 0 := by
    have h10 : ∑ i, x i = ∑ _i : Fin 10, ∑ j, x j := sum_congr rfl fun i _ => hk i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h10
    have c10 : ((10 : ℕ) : ZMod 2) = 0 := by decide
    rw [c10, zero_mul] at h10
    exact h10
  funext k
  rw [hk k, hs, Pi.zero_apply]

end Quadric

section Ten

variable {A B : Finset (Fin 10 → ZMod 2)}

/-- No sum of two points of `B = {wt ≤ 1} ∪ {wt = 5, x 0 = x 1 = 0}` has weight `≥ 7`: two
`5`-sets inside the `8` coordinates `2, …, 9` meet in at least two points. -/
theorem twoLayerTen_independent
    (hA : ∀ x, x ∈ A ↔ 7 ≤ (univ.filter fun i => x i ≠ 0).card)
    (hB : ∀ x, x ∈ B ↔ ((univ.filter fun i => x i ≠ 0).card ≤ 1 ∨
      ((univ.filter fun i => x i ≠ 0).card = 5 ∧ x 0 = 0 ∧ x 1 = 0))) :
    ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A := by
  intro b hb b' hb' h
  rw [hB] at hb hb'
  rw [hA] at h
  have hw := card_support_add_add_two_mul b b'
  rcases hb with hb | ⟨hb5, hb0, hb1⟩ <;> rcases hb' with hb' | ⟨hb5', hb0', hb1'⟩
  · omega
  · omega
  · omega
  · have hsub : (univ.filter fun i => b i ≠ 0) ∪ (univ.filter fun i => b' i ≠ 0) ⊆
        univ.filter fun i : Fin 10 => i ≠ 0 ∧ i ≠ 1 := by
      intro i hi
      rw [mem_union, mem_filter, mem_filter] at hi
      rw [mem_filter]
      refine ⟨mem_univ i, ?_, ?_⟩
      · rintro rfl
        rcases hi with h' | h'
        · exact h'.2 hb0
        · exact h'.2 hb0'
      · rintro rfl
        rcases hi with h' | h'
        · exact h'.2 hb1
        · exact h'.2 hb1'
    have hU : (univ.filter fun i : Fin 10 => i ≠ 0 ∧ i ≠ 1).card = 8 := by decide
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter (univ.filter fun i => b i ≠ 0)
      (univ.filter fun i => b' i ≠ 0)
    have hC : (univ.filter fun i => b i ≠ 0 ∧ b' i ≠ 0) =
        (univ.filter fun i => b i ≠ 0) ∩ univ.filter fun i => b' i ≠ 0 := by
      ext i
      simp only [mem_filter, mem_inter, mem_univ, true_and]
    rw [← hC] at h2
    omega

/-- Every vector outside `B` is `a + b` with `wt a ≥ 7` and `b ∈ B`: take `b = 0` above weight
`6`, a unit vector off the support at weight `6`, and at weight `2, …, 5` the indicator of a
`5`-subset of `{2, …, 9}` meeting the support in at most one point. -/
theorem twoLayerTen_dominating
    (hA : ∀ x, x ∈ A ↔ 7 ≤ (univ.filter fun i => x i ≠ 0).card)
    (hB : ∀ x, x ∈ B ↔ ((univ.filter fun i => x i ≠ 0).card ≤ 1 ∨
      ((univ.filter fun i => x i ≠ 0).card = 5 ∧ x 0 = 0 ∧ x 1 = 0))) :
    ∀ w : Fin 10 → ZMod 2, w ∈ B ∨ ∃ a ∈ A, ∃ b ∈ B, a + b = w := by
  intro w
  by_cases hwB : w ∈ B
  · exact Or.inl hwB
  right
  have key : ∀ Y : Finset (Fin 10),
      (Y.card ≤ 1 ∨ (Y.card = 5 ∧ (0 : Fin 10) ∉ Y ∧ (1 : Fin 10) ∉ Y)) →
      7 + 2 * ((univ.filter fun i => w i ≠ 0) ∩ Y).card ≤
        (univ.filter fun i => w i ≠ 0).card + Y.card →
      ∃ a ∈ A, ∃ b ∈ B, a + b = w := by
    intro Y hY hw
    set y : Fin 10 → ZMod 2 := fun i => if i ∈ Y then 1 else 0 with hy
    have hsy : (univ.filter fun i => y i ≠ 0) = Y := support_indicator Y y fun i => rfl
    have hC : (univ.filter fun i => w i ≠ 0 ∧ y i ≠ 0) = (univ.filter fun i => w i ≠ 0) ∩ Y := by
      rw [← hsy]
      ext i
      simp only [mem_filter, mem_inter, mem_univ, true_and]
    have h := card_support_add_add_two_mul w y
    rw [hC, hsy] at h
    refine ⟨w + y, (hA _).2 (by omega), y, (hB _).2 ?_, ?_⟩
    · rw [hsy]
      rcases hY with h1 | ⟨h5, h0, h1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h5, ?_, ?_⟩
        · change (if (0 : Fin 10) ∈ Y then (1 : ZMod 2) else 0) = 0
          exact if_neg h0
        · change (if (1 : Fin 10) ∈ Y then (1 : ZMod 2) else 0) = 0
          exact if_neg h1
    · rw [add_assoc, add_self_zmod_two, add_zero]
  have hU : (univ.filter fun i : Fin 10 => i ≠ 0 ∧ i ≠ 1).card = 8 := by decide
  set X := univ.filter fun i => w i ≠ 0 with hX
  by_cases h7 : 7 ≤ X.card
  · refine key ∅ (Or.inl (by simp)) ?_
    rw [inter_empty, card_empty]
    omega
  by_cases h6 : X.card = 6
  · obtain ⟨i, hi⟩ : ∃ i, i ∉ X := by
      by_contra hno
      push Not at hno
      have hXu : X = univ := eq_univ_of_forall hno
      rw [hXu, card_univ, Fintype.card_fin] at h6
      omega
    have hXi : (X ∩ {i}).card = 0 := card_eq_zero.2 (disjoint_iff_inter_eq_empty.1
      (disjoint_right.2 fun j hj => by rw [mem_singleton] at hj; rw [hj]; exact hi))
    refine key {i} (Or.inl (card_singleton i).le) ?_
    rw [hXi, card_singleton]
    omega
  have h2 : 2 ≤ X.card := by
    by_contra hlt
    exact hwB ((hB w).2 (Or.inl (by rw [← hX]; omega)))
  set U := univ.filter fun i : Fin 10 => i ≠ 0 ∧ i ≠ 1 with hUdef
  have h01 : ∀ i ∈ U, i ≠ 0 ∧ i ≠ 1 := fun i hi => (mem_filter.1 hi).2
  set D := U \ X with hD
  have hDj : D.card + (U ∩ X).card = 8 := by rw [hD, card_sdiff_add_card_inter, hU]
  have hjk : (U ∩ X).card ≤ X.card := card_le_card inter_subset_right
  have hj4 : (U ∩ X).card ≤ 4 := by
    by_contra hj
    have hXU : U ∩ X = X := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hw0 : w 0 = 0 := by
      by_contra h0
      have h0X : (0 : Fin 10) ∈ X := mem_filter.2 ⟨mem_univ _, h0⟩
      rw [← hXU] at h0X
      exact (h01 0 (mem_inter.1 h0X).1).1 rfl
    have hw1 : w 1 = 0 := by
      by_contra h1
      have h1X : (1 : Fin 10) ∈ X := mem_filter.2 ⟨mem_univ _, h1⟩
      rw [← hXU] at h1X
      exact (h01 1 (mem_inter.1 h1X).1).2 rfl
    exact hwB ((hB w).2 (Or.inr ⟨by rw [← hX]; omega, hw0, hw1⟩))
  have hDX : ∀ i ∈ D, i ∉ X := fun i hi => (mem_sdiff.1 hi).2
  have hDU : D ⊆ U := sdiff_subset
  by_cases hD5 : 5 ≤ D.card
  · obtain ⟨Y, hYD, hYc⟩ := exists_subset_card_eq hD5
    have hXY : (X ∩ Y).card = 0 := card_eq_zero.2 (disjoint_iff_inter_eq_empty.1
      (disjoint_right.2 fun i hi => hDX i (hYD hi)))
    refine key Y (Or.inr ⟨hYc, fun h0 => (h01 0 (hDU (hYD h0))).1 rfl,
      fun h1 => (h01 1 (hDU (hYD h1))).2 rfl⟩) ?_
    rw [hXY, hYc]
    omega
  · obtain ⟨Y, hDY, hYU, hYc⟩ := exists_subsuperset_card_eq hDU (by omega : D.card ≤ 5)
      (by omega : 5 ≤ U.card)
    have hXY : X ∩ Y ⊆ Y \ D := fun i hi =>
      mem_sdiff.2 ⟨(mem_inter.1 hi).2, fun hiD => hDX i hiD (mem_inter.1 hi).1⟩
    have hYD := card_sdiff_add_card_inter Y D
    rw [inter_eq_right.2 hDY] at hYD
    have hle := card_le_card hXY
    refine key Y (Or.inr ⟨hYc, fun h0 => (h01 0 (hYU h0)).1 rfl,
      fun h1 => (h01 1 (hYU h1)).2 rfl⟩) ?_
    rw [hYc]
    omega

/-- The two-layer set of `A = {wt ≥ 7}` and `B` has no nonzero period: a period `(p, 0)` is a
period of `A`, and a period `(p, 1)` moves the point `1 + δ` of `A` (`δ` the restriction of
`p` to the coordinates `0, 1`) to a point of `B` with both coordinates `0, 1` nonzero. -/
theorem twoLayerTen_aperiodic
    (hA : ∀ x, x ∈ A ↔ 7 ≤ (univ.filter fun i => x i ≠ 0).card)
    (hB : ∀ x, x ∈ B ↔ ((univ.filter fun i => x i ≠ 0).card ≤ 1 ∨
      ((univ.filter fun i => x i ≠ 0).card = 5 ∧ x 0 = 0 ∧ x 1 = 0))) :
    ∀ f : (Fin 10 → ZMod 2) × ZMod 2, (∀ s ∈ twoLayer A B, s + f ∈ twoLayer A B) → f = 0 := by
  rintro ⟨p, t⟩ hf
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h01 t with rfl | rfl
  · have hp : ∀ a ∈ A, a + p ∈ A := fun a ha => by
      have h := hf (a, 0) (mk_mem_twoLayer_zero.2 ha)
      rw [Prod.mk_add_mk, add_zero, mk_mem_twoLayer_zero] at h
      exact h
    rw [aperiodic_of_threshold (by norm_num) (by norm_num) hA p hp]
    rfl
  · exfalso
    set δ : Fin 10 → ZMod 2 := fun i => if i = 0 ∨ i = 1 then p i else 0 with hδ
    have hδw : (univ.filter fun i => δ i ≠ 0).card ≤ 2 := by
      refine le_trans (card_le_card (t := {0, 1}) fun i hi => ?_) card_le_two
      rw [mem_filter] at hi
      rw [mem_insert, mem_singleton]
      by_contra h
      exact hi.2 (if_neg h)
    have haA : 1 + δ ∈ A := by
      rw [hA, weight_one_add]
      omega
    have h := hf (1 + δ, 0) (mk_mem_twoLayer_zero.2 haA)
    rw [Prod.mk_add_mk, zero_add, mk_mem_twoLayer_one, hB] at h
    have hc : ∀ i : Fin 10, (i = 0 ∨ i = 1) → (1 + δ + p) i ≠ 0 := by
      intro i hi
      rw [Pi.add_apply, Pi.add_apply, Pi.one_apply]
      change 1 + (if i = 0 ∨ i = 1 then p i else 0) + p i ≠ 0
      rw [if_pos hi, add_assoc, add_self_zmod_two, add_zero]
      exact one_ne_zero
    rcases h with h | ⟨-, h0, -⟩
    · have hsub : ({0, 1} : Finset (Fin 10)) ⊆ univ.filter fun i => (1 + δ + p) i ≠ 0 := by
        intro i hi
        rw [mem_insert, mem_singleton] at hi
        exact mem_filter.2 ⟨mem_univ i, hc i hi⟩
      have h2 := card_le_card hsub
      rw [card_pair (by decide)] at h2
      omega
    · exact hc 0 (Or.inl rfl) h0

/-- The two-layer set of `A = {wt ≥ 7}` and `B` lies on no quadric: it contains the point
`(1, 0)`, the points `(1 + e i, 0)`, `(1 + e i + e j, 0)`, `(0, 1)` and `(e i, 1)`, which is the
ball of the family `(e i, 0)`, `(1, 1)` around `(1, 0)` (information-set law). -/
theorem twoLayerTen_quadric_free
    (hA : ∀ x, x ∈ A ↔ 7 ≤ (univ.filter fun i => x i ≠ 0).card)
    (hB : ∀ x, x ∈ B ↔ ((univ.filter fun i => x i ≠ 0).card ≤ 1 ∨
      ((univ.filter fun i => x i ≠ 0).card = 5 ∧ x 0 = 0 ∧ x 1 = 0)))
    (Q : (Fin 10 → ZMod 2) × ZMod 2 → ZMod 2)
    (β : LinearMap.BilinForm (ZMod 2) ((Fin 10 → ZMod 2) × ZMod 2))
    (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y) (ε : ZMod 2)
    (hQS : ∀ s ∈ twoLayer A B, Q s = ε) (v : (Fin 10 → ZMod 2) × ZMod 2) : Q v = 0 := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hmemA : ∀ z : Fin 10 → ZMod 2, (univ.filter fun i => z i ≠ 0).card ≤ 2 →
      ((1 + z, 0) : (Fin 10 → ZMod 2) × ZMod 2) ∈ twoLayer A B := by
    intro z hz
    rw [mk_mem_twoLayer_zero, hA, weight_one_add]
    omega
  have hmemB : ∀ z : Fin 10 → ZMod 2, (univ.filter fun i => z i ≠ 0).card ≤ 1 →
      ((z, 1) : (Fin 10 → ZMod 2) × ZMod 2) ∈ twoLayer A B := by
    intro z hz
    rw [mk_mem_twoLayer_one, hB]
    exact Or.inl hz
  have hsingle : ∀ i : Fin 10,
      (univ.filter fun j => (Pi.single i (1 : ZMod 2) : Fin 10 → ZMod 2) j ≠ 0).card ≤ 1 := by
    intro i
    refine le_trans (card_le_card (t := {i}) fun j hj => ?_) (card_singleton i).le
    rw [mem_filter, Pi.single_apply] at hj
    rw [mem_singleton]
    by_contra h
    exact hj.2 (if_neg h)
  have hpair : ∀ i j : Fin 10, (univ.filter fun k =>
      (Pi.single i (1 : ZMod 2) + Pi.single j 1 : Fin 10 → ZMod 2) k ≠ 0).card ≤ 2 := by
    intro i j
    refine le_trans (card_le_card (t := {i, j}) fun k hk => ?_) card_le_two
    rw [mem_filter, Pi.add_apply, Pi.single_apply, Pi.single_apply] at hk
    rw [mem_insert, mem_singleton]
    by_contra h
    push Not at h
    exact hk.2 (by rw [if_neg h.1, if_neg h.2, add_zero])
  have h0 : (univ.filter fun i => (0 : Fin 10 → ZMod 2) i ≠ 0).card = 0 := by simp
  let g : Option (Fin 10) → (Fin 10 → ZMod 2) × ZMod 2 :=
    fun o => o.elim (1, 1) fun i => (Pi.single i 1, 0)
  have hsum : ∀ u : Fin 10 → ZMod 2,
      ∑ o ∈ (univ.filter fun i => u i ≠ 0).map Function.Embedding.some, g o = (u, 0) := by
    intro u
    rw [sum_map]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact sum_single_support u
    · rw [Prod.snd_sum]
      exact sum_const_zero
  have hspan : ∀ v : (Fin 10 → ZMod 2) × ZMod 2,
      ∃ I : Finset (Option (Fin 10)), ∑ o ∈ I, g o = v := by
    rintro ⟨u, t⟩
    rcases h01 t with rfl | rfl
    · exact ⟨_, hsum u⟩
    · refine ⟨insert none ((univ.filter fun i => (u + 1) i ≠ 0).map Function.Embedding.some),
        ?_⟩
      rw [sum_insert (by simp), hsum (u + 1)]
      change ((1 : Fin 10 → ZMod 2), (1 : ZMod 2)) + (u + 1, 0) = (u, 1)
      rw [Prod.mk_add_mk, add_comm (1 : Fin 10 → ZMod 2), add_assoc, add_self_zmod_two,
        add_zero, add_zero]
  have ha : ((1 : Fin 10 → ZMod 2), (0 : ZMod 2)) ∈ twoLayer A B := by
    have h := hmemA 0 (by rw [h0]; omega)
    rwa [add_zero] at h
  refine eq_zero_of_const_of_ball Q β hQ ε hQS (1, 0) g hspan ha (fun o => ?_)
    (fun o o' hoo' => ?_) v
  · cases o with
    | none =>
      have e : ((1 : Fin 10 → ZMod 2), (0 : ZMod 2)) + g none = (0, 1) := by
        change ((1 : Fin 10 → ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1)
        rw [Prod.mk_add_mk, add_self_zmod_two, zero_add]
      rw [e]
      exact hmemB 0 (by rw [h0]; omega)
    | some i =>
      change ((1 : Fin 10 → ZMod 2), (0 : ZMod 2)) + (Pi.single i 1, 0) ∈ twoLayer A B
      rw [Prod.mk_add_mk, add_zero]
      exact hmemA _ (le_trans (hsingle i) (by norm_num))
  · cases o with
    | none =>
      cases o' with
      | none => exact absurd rfl hoo'
      | some j =>
        have e : ((1 : Fin 10 → ZMod 2), (0 : ZMod 2)) + g none + g (some j) =
            (Pi.single j 1, 1) := by
          refine Prod.ext ?_ ?_
          · change (1 : Fin 10 → ZMod 2) + 1 + Pi.single j 1 = Pi.single j 1
            rw [add_self_zmod_two, zero_add]
          · change (0 : ZMod 2) + 1 + 0 = 1
            rw [add_zero, zero_add]
        rw [e]
        exact hmemB _ (hsingle j)
    | some i =>
      cases o' with
      | none =>
        have e : ((1 : Fin 10 → ZMod 2), (0 : ZMod 2)) + g (some i) + g none =
            (Pi.single i 1, 1) := by
          refine Prod.ext ?_ ?_
          · change (1 : Fin 10 → ZMod 2) + Pi.single i 1 + 1 = Pi.single i 1
            rw [add_comm (1 : Fin 10 → ZMod 2) (Pi.single i 1), add_assoc, add_self_zmod_two,
              add_zero]
          · change (0 : ZMod 2) + 0 + 1 = 1
            rw [add_zero, zero_add]
        rw [e]
        exact hmemB _ (hsingle i)
      | some j =>
        have e : ((1 : Fin 10 → ZMod 2), (0 : ZMod 2)) + g (some i) + g (some j) =
            (1 + (Pi.single i 1 + Pi.single j 1), 0) := by
          refine Prod.ext ?_ ?_
          · change (1 : Fin 10 → ZMod 2) + Pi.single i 1 + Pi.single j 1 =
              1 + (Pi.single i 1 + Pi.single j 1)
            rw [add_assoc]
          · change (0 : ZMod 2) + 0 + 0 = 0
            rw [add_zero, add_zero]
        rw [e]
        exact hmemA _ (hpair i j)

/-- The weight quadric vanishes on `B`: `C(0, 2)`, `C(1, 2)` and `C(5, 2) = 10` are even. -/
theorem weightQuadric_eq_zero_of_mem_ten
    (hB : ∀ x, x ∈ B ↔ ((univ.filter fun i => x i ≠ 0).card ≤ 1 ∨
      ((univ.filter fun i => x i ≠ 0).card = 5 ∧ x 0 = 0 ∧ x 1 = 0))) :
    ∀ b ∈ B, weightQuadric 10 b = 0 := by
  intro b hb
  rw [hB] at hb
  unfold weightQuadric
  rcases hb with h | ⟨h5, -, -⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
    · rw [h0]
      decide
    · rw [h1]
      decide
  · rw [h5]
    decide

end Ten

/-- A member of the two-layer class on the cubic `t · C(wt x, 2) = 0` of `(ZMod 2)^10 × ZMod 2`:
`A = {wt ≥ 7}` is a complete cap of `(ZMod 2)^10`, `B = {wt ≤ 1} ∪ {wt = 5, x 0 = x 1 = 0}` lies
on the weight quadric (whose polar form is nondegenerate, `weightPolar_ten_nondegenerate`), and
the two-layer set is a complete cap with no nonzero period on no quadric. The section law and the
top direction law on `A` give `2^11 ≤ 8 cm`: the member is closed. -/
theorem exists_twoLayer_member_ten :
    ∃ A B : Finset (Fin 10 → ZMod 2),
      (∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) ∧
      (∀ w : Fin 10 → ZMod 2, w ≠ 0 → w ∈ A ∨ ∃ a ∈ A, ∃ a' ∈ A, a + a' = w) ∧
      (∀ b ∈ B, weightQuadric 10 b = 0) ∧
      (∀ x ∈ twoLayer A B, ∀ y ∈ twoLayer A B, x + y ∉ twoLayer A B) ∧
      (∀ x : (Fin 10 → ZMod 2) × ZMod 2, x ≠ 0 → x ∈ twoLayer A B ∨
        ∃ a ∈ twoLayer A B, ∃ b ∈ twoLayer A B, a + b = x) ∧
      (∀ f : (Fin 10 → ZMod 2) × ZMod 2, (∀ s ∈ twoLayer A B, s + f ∈ twoLayer A B) → f = 0) ∧
      (∀ (Q : (Fin 10 → ZMod 2) × ZMod 2 → ZMod 2)
        (β : LinearMap.BilinForm (ZMod 2) ((Fin 10 → ZMod 2) × ZMod 2)),
        (∀ x y, Q (x + y) = Q x + Q y + β x y) → ∀ ε : ZMod 2,
          (∀ s ∈ twoLayer A B, Q s = ε) → ∀ v, Q v = 0) ∧
      2 ^ 11 ≤ 8 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  set A := (univ : Finset (Fin 10 → ZMod 2)).filter
    fun x => 7 ≤ (univ.filter fun i => x i ≠ 0).card with hAdef
  set B := (univ : Finset (Fin 10 → ZMod 2)).filter
    fun x => (univ.filter fun i => x i ≠ 0).card ≤ 1 ∨
      ((univ.filter fun i => x i ≠ 0).card = 5 ∧ x 0 = 0 ∧ x 1 = 0) with hBdef
  have hA : ∀ x, x ∈ A ↔ 7 ≤ (univ.filter fun i => x i ≠ 0).card := fun x => by
    rw [hAdef, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩
  have hB : ∀ x, x ∈ B ↔ ((univ.filter fun i => x i ≠ 0).card ≤ 1 ∨
      ((univ.filter fun i => x i ≠ 0).card = 5 ∧ x 0 = 0 ∧ x 1 = 0)) := fun x => by
    rw [hBdef, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩
  have hAcap := cap_of_threshold (by norm_num) hA
  have hAc := complete_of_threshold (by norm_num) hA
  have hS := (completeCap_twoLayer_iff hAcap hAc).2
    ⟨twoLayerTen_independent hA hB, twoLayerTen_dominating hA hB⟩
  refine ⟨A, B, hAcap, hAc, weightQuadric_eq_zero_of_mem_ten hB, hS.1, hS.2,
    twoLayerTen_aperiodic hA hB,
    fun Q β hQ ε hQS v => twoLayerTen_quadric_free hA hB Q β hQ ε hQS v, ?_⟩
  have h1 := cm_le_cm_twoLayer A B
  have h2 := two_pow_le_four_mul_cm_of_weight (t := 6) (S := A)
    (fun s hs => by rw [hA] at hs; omega) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2 ⊢
  omega

end HadwigerAndPlane
