import HadwigerAndPlane.CapLightDirections
import HadwigerAndPlane.CapTwistedMatching
import HadwigerAndPlane.CapTwoDirections

set_option autoImplicit false

/-!
# Layer matchings with polar-dual directions and the cross directions of a two-layer set

For a ZMod 2-module `W`, finsets `A, B ⊆ W` and `S = twoLayer A B = (A × {0}) ∪ (B × {1})`,
each layer of `capGraph S` is a copy of `capGraph A`. Let `Q` be a quadratic function on `W`
with polar form `β`, `B ⊆ {Q = 0}`, and write `T_d = {a ∈ A | a + d ∈ A}`.

* `card_add_card_le_cm_twoLayer_of_dual`: touching matchings `M₀, M₁` of `capGraph A` with
  `β (x + x') (y + y') = 1` for every pair `{x, x'}` of `M₀` and every pair `{y, y'}` of `M₁`
  give `|M₀| + |M₁| ≤ cm (capGraph S)`: carried to the two layers they form one touching
  matching, a pair of each layer touching by the plane law.
* `isTouchingMatching_image_pairs`, `card_add_card_le_cm_twoLayer_of_directions`: the same for
  pair families `{x, x + δ₀ x}` (`x ∈ X₀`) and `{y, y + δ₁ y}` (`y ∈ X₁`) with
  `β (δ₀ x) (δ₁ y) = 1`.
* `card_add_card_le_cm_twoLayer_of_sets`: one direction per layer, `β u v = 1`, and sets `X₀`
  with `x + x' ≠ u` and `x + x' ∉ T_u` for `x ≠ x'` in `X₀` (likewise `X₁` with `v`); the
  subgroups of `card_add_card_le_cm_of_layers` are such sets.
* `card_filter_twoLayer_cross_le`, `card_filter_cross_symm`: in the direction `(d, 1)` the set
  `T_(d, 1)(S)` has at most `2 |{a ∈ A | a + d ∈ B}|` points.
* `two_mul_card_le_eight_mul_cm_twoLayer_of_cross`,
  `two_mul_card_le_four_mul_cm_twoLayer_of_cross`: for a cap `A`, a set `B` with no sum of two
  of its points in `A`, and `d ∉ B`, the bound `|{a ∈ A | a + d ∈ B}| ≤ 8` gives
  `2 |W| ≤ 8 cm (capGraph S)`, and `≤ 4` gives `2 |W| ≤ 4 cm (capGraph S)`.
* `sum_card_filter_cross`, `exists_cross_of_mul_lt`,
  `two_mul_card_le_eight_mul_cm_twoLayer_of_mul_lt`,
  `two_mul_card_le_four_mul_cm_twoLayer_of_mul_lt`: the counts `|{a ∈ A | a + d ∈ B}|` over
  `d ∉ B` sum to `|A| |B|`, so `|A| |B| < 9 (|W| - |B|)` gives `2 |W| ≤ 8 cm (capGraph S)` and
  `|A| |B| < 5 (|W| - |B|)` gives `2 |W| ≤ 4 cm (capGraph S)`.

No enumeration: images of matchings in the layers, the plane law of a quadratic function, a
bijection by translation, and a double count of sums.
-/

namespace HadwigerAndPlane

open Finset

section LayerMatchings

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

/-- Two distinct points of the pair `{x, x + d}` sum to `d`. -/
theorem add_eq_of_mem_pair {x d p p' : W} (hp : p ∈ ({x, x + d} : Finset W))
    (hp' : p' ∈ ({x, x + d} : Finset W)) (hne : p ≠ p') : p + p' = d := by
  rw [mem_insert, mem_singleton] at hp hp'
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
  · exact absurd rfl hne
  · exact add_add_self_left _ _
  · rw [add_comm]
    exact add_add_self_left _ _
  · exact absurd rfl hne

/-- Pairs `{x, x + δ x}` (`x ∈ X`) with `δ x ≠ 0`, `δ x ∉ A`, pairwise disjoint and with no
four cross sums in `A` form a touching matching of `capGraph A` with `|X|` members. -/
theorem isTouchingMatching_image_pairs {A X : Finset W} (δ : W → W)
    (hδ : ∀ x ∈ X, δ x ≠ 0 ∧ δ x ∉ A)
    (hd : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Disjoint ({x, x + δ x} : Finset W) {x', x' + δ x'})
    (ht : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ¬ (x + x' ∈ A ∧ x + x' + δ x ∈ A ∧
      x + x' + δ x' ∈ A ∧ x + x' + δ x + δ x' ∈ A)) :
    IsTouchingMatching (capGraph A) (X.image fun x => ({x, x + δ x} : Finset W)) ∧
      (X.image fun x => ({x, x + δ x} : Finset W)).card = X.card := by
  have hinj : Set.InjOn (fun x => ({x, x + δ x} : Finset W)) X := by
    intro x hx x' hx' h
    by_contra hne
    have hD := hd x hx x' hx' hne
    have h' : ({x, x + δ x} : Finset W) = {x', x' + δ x'} := h
    have hmem : x ∈ ({x', x' + δ x'} : Finset W) := by
      rw [← h']
      exact mem_insert_self _ _
    exact disjoint_left.1 hD (mem_insert_self _ _) hmem
  refine ⟨⟨?_, ?_, ?_⟩, card_image_of_injOn hinj⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    refine ⟨card_pair (ne_add_of_ne_zero (hδ x hx).1 x), ?_⟩
    rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun _ => adj_add_iff.2 (hδ x hx)
  · intro e he f hf hef
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hf
    exact hd x hx x' hx' fun h => hef (by rw [h])
  · intro e he f hf hef
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hf
    have hne : x ≠ x' := fun h => hef (by rw [h])
    have hD := hd x hx x' hx' hne
    have m0 : x ∈ ({x, x + δ x} : Finset W) := mem_insert_self _ _
    have m1 : x + δ x ∈ ({x, x + δ x} : Finset W) := mem_insert_of_mem (mem_singleton_self _)
    have n0 : x' ∈ ({x', x' + δ x'} : Finset W) := mem_insert_self _ _
    have n1 : x' + δ x' ∈ ({x', x' + δ x'} : Finset W) :=
      mem_insert_of_mem (mem_singleton_self _)
    have hne' : ∀ a ∈ ({x, x + δ x} : Finset W), ∀ b ∈ ({x', x' + δ x'} : Finset W), a ≠ b :=
      fun a ha b hb hab => disjoint_left.1 hD ha (by rw [hab]; exact hb)
    exact (touch_pair_iff (hne' _ m0 _ n0) (hne' _ m0 _ n1) (hne' _ m1 _ n0)
      (hne' _ m1 _ n1)).2 (ht x hx x' hx' hne)

/-- Layer law for touching matchings: for `B ⊆ {Q = 0}`, touching matchings `M₀, M₁` of
`capGraph A` with `β (x + x') (y + y') = 1` for every pair `{x, x'}` of `M₀` and every pair
`{y, y'}` of `M₁` give `|M₀| + |M₁| ≤ cm (capGraph (twoLayer A B))`. -/
theorem card_add_card_le_cm_twoLayer_of_dual [Finite W] (Q : W → ZMod 2)
    (β : LinearMap.BilinForm (ZMod 2) W) (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y)
    {A B : Finset W} (hB : ∀ b ∈ B, Q b = 0) {M₀ M₁ : Finset (Finset W)}
    (h₀ : IsTouchingMatching (capGraph A) M₀) (h₁ : IsTouchingMatching (capGraph A) M₁)
    (hdual : ∀ e ∈ M₀, ∀ f ∈ M₁, ∀ x ∈ e, ∀ x' ∈ e, ∀ y ∈ f, ∀ y' ∈ f, x ≠ x' → y ≠ y' →
      β (x + x') (y + y') = 1) :
    M₀.card + M₁.card ≤ connectedMatchingNumber (capGraph (twoLayer A B)) := by
  let ι : ZMod 2 → W ↪ W × ZMod 2 := fun t =>
    ⟨fun x => (x, t), fun x y h => congrArg Prod.fst h⟩
  let F : Finset W × ZMod 2 → Finset (W × ZMod 2) := fun p => p.1.map (ι p.2)
  have hmem : ∀ (e : Finset W) (t : ZMod 2) (x : W) (s : ZMod 2),
      (x, s) ∈ F (e, t) ↔ x ∈ e ∧ s = t := by
    intro e t x s
    change (x, s) ∈ e.map (ι t) ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h1 : y = x := congrArg Prod.fst hyx
      have h2 : t = s := congrArg Prod.snd hyx
      exact ⟨h1 ▸ hy, h2.symm⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hsame : ∀ (e : Finset W) (t : ZMod 2), (capGraph A).IsClique (e : Set W) →
      (capGraph (twoLayer A B)).IsClique (F (e, t) : Set (W × ZMod 2)) := by
    intro e t hcl p hp q hq hpq
    obtain ⟨x, s⟩ := p
    obtain ⟨y, s'⟩ := q
    rw [mem_coe, hmem] at hp hq
    obtain ⟨hx, rfl⟩ := hp
    obtain ⟨hy, rfl⟩ := hq
    exact (adj_same_layer _).2 (hcl (mem_coe.2 hx) (mem_coe.2 hy) fun h => hpq (by rw [h]))
  have cross : ∀ e ∈ M₀, ∀ f ∈ M₁, ∃ a ∈ e, ∃ b ∈ f, a + b ∉ B := by
    intro e he f hf
    obtain ⟨x, x', hxx', rfl⟩ := card_eq_two.1 (h₀.1 e he).1
    obtain ⟨y, y', hyy', rfl⟩ := card_eq_two.1 (h₁.1 f hf).1
    have huv := hdual _ he _ hf x (mem_insert_self _ _) x'
      (mem_insert_of_mem (mem_singleton_self _)) y (mem_insert_self _ _) y'
      (mem_insert_of_mem (mem_singleton_self _)) hxx' hyy'
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_not_mem_of_plane Q β hQ hB huv x y
    rw [add_add_self_left] at ha hb
    exact ⟨a, ha, b, hb, hab⟩
  rw [← card_twoLayer]
  refine card_le_connectedMatchingNumber_of_family (twoLayer M₀ M₁) F ?_ ?_ ?_ ?_
  · rintro ⟨e, t⟩ hp
    change (e.map (ι t)).card = 2
    rw [card_map]
    rcases mk_mem_twoLayer.1 hp with ⟨he, -⟩ | ⟨he, -⟩
    exacts [(h₀.1 e he).1, (h₁.1 e he).1]
  · rintro ⟨e, t⟩ hp
    rcases mk_mem_twoLayer.1 hp with ⟨he, -⟩ | ⟨he, -⟩
    exacts [hsame e t (h₀.1 e he).2, hsame e t (h₁.1 e he).2]
  · rintro ⟨e, t⟩ hp ⟨f, s⟩ hq hne
    rw [disjoint_left]
    rintro ⟨x, r⟩ hx hy
    rw [hmem] at hx hy
    have hts : t = s := hx.2.symm.trans hy.2
    have hef : e ≠ f := fun h => hne (by rw [h, hts])
    rcases mk_mem_twoLayer.1 hp with ⟨he, rfl⟩ | ⟨he, rfl⟩ <;>
      rcases mk_mem_twoLayer.1 hq with ⟨hf, rfl⟩ | ⟨hf, rfl⟩
    · exact disjoint_left.1 (h₀.2.1 e he f hf hef) hx.1 hy.1
    · exact zero_ne_one hts
    · exact one_ne_zero hts
    · exact disjoint_left.1 (h₁.2.1 e he f hf hef) hx.1 hy.1
  · rintro ⟨e, t⟩ hp ⟨f, s⟩ hq hne
    rcases mk_mem_twoLayer.1 hp with ⟨he, rfl⟩ | ⟨he, rfl⟩ <;>
      rcases mk_mem_twoLayer.1 hq with ⟨hf, rfl⟩ | ⟨hf, rfl⟩
    · have hef : e ≠ f := fun h => hne (by rw [h])
      obtain ⟨x, hx, y, hy, hadj⟩ := h₀.2.2 e he f hf hef
      exact ⟨(x, 0), (hmem _ _ _ _).2 ⟨hx, rfl⟩, (y, 0), (hmem _ _ _ _).2 ⟨hy, rfl⟩,
        (adj_same_layer 0).2 hadj⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := cross e he f hf
      exact ⟨(a, 0), (hmem _ _ _ _).2 ⟨ha, rfl⟩, (b, 1), (hmem _ _ _ _).2 ⟨hb, rfl⟩,
        adj_across hab⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := cross f hf e he
      exact ⟨(b, 1), (hmem _ _ _ _).2 ⟨hb, rfl⟩, (a, 0), (hmem _ _ _ _).2 ⟨ha, rfl⟩,
        (adj_across hab).symm⟩
    · have hef : e ≠ f := fun h => hne (by rw [h])
      obtain ⟨x, hx, y, hy, hadj⟩ := h₁.2.2 e he f hf hef
      exact ⟨(x, 1), (hmem _ _ _ _).2 ⟨hx, rfl⟩, (y, 1), (hmem _ _ _ _).2 ⟨hy, rfl⟩,
        (adj_same_layer 1).2 hadj⟩

/-- Layer law for pair families: pairs `{x, x + δ₀ x}` (`x ∈ X₀`) and `{y, y + δ₁ y}`
(`y ∈ X₁`) with outer directions, pairwise disjoint and pairwise touching in `capGraph A` in
each family, and `β (δ₀ x) (δ₁ y) = 1`, give `|X₀| + |X₁| ≤ cm (capGraph (twoLayer A B))`
for `B ⊆ {Q = 0}`. -/
theorem card_add_card_le_cm_twoLayer_of_directions [Finite W] (Q : W → ZMod 2)
    (β : LinearMap.BilinForm (ZMod 2) W) (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y)
    {A B X₀ X₁ : Finset W} (hB : ∀ b ∈ B, Q b = 0) (δ₀ δ₁ : W → W)
    (hδ₀ : ∀ x ∈ X₀, δ₀ x ≠ 0 ∧ δ₀ x ∉ A) (hδ₁ : ∀ y ∈ X₁, δ₁ y ≠ 0 ∧ δ₁ y ∉ A)
    (hd₀ : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' →
      Disjoint ({x, x + δ₀ x} : Finset W) {x', x' + δ₀ x'})
    (hd₁ : ∀ y ∈ X₁, ∀ y' ∈ X₁, y ≠ y' →
      Disjoint ({y, y + δ₁ y} : Finset W) {y', y' + δ₁ y'})
    (ht₀ : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' → ¬ (x + x' ∈ A ∧ x + x' + δ₀ x ∈ A ∧
      x + x' + δ₀ x' ∈ A ∧ x + x' + δ₀ x + δ₀ x' ∈ A))
    (ht₁ : ∀ y ∈ X₁, ∀ y' ∈ X₁, y ≠ y' → ¬ (y + y' ∈ A ∧ y + y' + δ₁ y ∈ A ∧
      y + y' + δ₁ y' ∈ A ∧ y + y' + δ₁ y + δ₁ y' ∈ A))
    (hdual : ∀ x ∈ X₀, ∀ y ∈ X₁, β (δ₀ x) (δ₁ y) = 1) :
    X₀.card + X₁.card ≤ connectedMatchingNumber (capGraph (twoLayer A B)) := by
  obtain ⟨hM₀, hc₀⟩ := isTouchingMatching_image_pairs δ₀ hδ₀ hd₀ ht₀
  obtain ⟨hM₁, hc₁⟩ := isTouchingMatching_image_pairs δ₁ hδ₁ hd₁ ht₁
  rw [← hc₀, ← hc₁]
  refine card_add_card_le_cm_twoLayer_of_dual Q β hQ hB hM₀ hM₁ ?_
  intro e he f hf p hp p' hp' q hq q' hq' hpp hqq
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
  rw [add_eq_of_mem_pair hp hp' hpp, add_eq_of_mem_pair hq hq' hqq]
  exact hdual x hx y hy

/-- Layer law for one direction per layer: for `B ⊆ {Q = 0}`, `β u v = 1`, `u, v ∉ A`, and sets
`X₀, X₁` with `x + x' ≠ u` and `x + x' ∉ A ∨ x + x' + u ∉ A` for `x ≠ x'` in `X₀` (likewise
with `v` on `X₁`), `|X₀| + |X₁| ≤ cm (capGraph (twoLayer A B))`. -/
theorem card_add_card_le_cm_twoLayer_of_sets [Finite W] (Q : W → ZMod 2)
    (β : LinearMap.BilinForm (ZMod 2) W) (hQ : ∀ x y, Q (x + y) = Q x + Q y + β x y)
    {A B X₀ X₁ : Finset W} (hB : ∀ b ∈ B, Q b = 0) {u v : W} (huv : β u v = 1)
    (huA : u ∉ A) (hvA : v ∉ A)
    (hX₀ : ∀ x ∈ X₀, ∀ x' ∈ X₀, x ≠ x' → x + x' ≠ u ∧ (x + x' ∉ A ∨ x + x' + u ∉ A))
    (hX₁ : ∀ y ∈ X₁, ∀ y' ∈ X₁, y ≠ y' → y + y' ≠ v ∧ (y + y' ∉ A ∨ y + y' + v ∉ A)) :
    X₀.card + X₁.card ≤ connectedMatchingNumber (capGraph (twoLayer A B)) := by
  have hu0 : u ≠ 0 := fun h => by
    rw [h, map_zero, LinearMap.zero_apply] at huv
    exact zero_ne_one huv
  have hv0 : v ≠ 0 := fun h => by
    rw [h, map_zero] at huv
    exact zero_ne_one huv
  exact card_add_card_le_cm_twoLayer_of_directions Q β hQ hB (fun _ => u) (fun _ => v)
    (fun _ _ => ⟨hu0, huA⟩) (fun _ _ => ⟨hv0, hvA⟩)
    (fun x hx x' hx' h => disjoint_pair_of_add_ne h (hX₀ x hx x' hx' h).1)
    (fun y hy y' hy' h => disjoint_pair_of_add_ne h (hX₁ y hy y' hy' h).1)
    (fun x hx x' hx' h ⟨h1, h2, _, _⟩ => (hX₀ x hx x' hx' h).2.elim (· h1) (· h2))
    (fun y hy y' hy' h ⟨h1, h2, _, _⟩ => (hX₁ y hy y' hy' h).2.elim (· h1) (· h2))
    (fun _ _ _ _ => huv)

end LayerMatchings

section CrossDirections

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

omit [Module (ZMod 2) W] in
/-- In the direction `(d, 1)` the set `T_(d, 1)(twoLayer A B)` lies over
`{a ∈ A | a + d ∈ B}` in the layer `0` and over `{b ∈ B | b + d ∈ A}` in the layer `1`. -/
theorem card_filter_twoLayer_cross_le {A B : Finset W} (d : W) :
    ((twoLayer A B).filter fun p => p + (d, 1) ∈ twoLayer A B).card ≤
      (A.filter fun a => a + d ∈ B).card + (B.filter fun b => b + d ∈ A).card := by
  have c11 : (1 + 1 : ZMod 2) = 0 := rfl
  let U₀ := (A.filter fun a => a + d ∈ B).image fun a => ((a, 0) : W × ZMod 2)
  let U₁ := (B.filter fun b => b + d ∈ A).image fun b => ((b, 1) : W × ZMod 2)
  have hsub : ((twoLayer A B).filter fun p => p + (d, 1) ∈ twoLayer A B) ⊆ U₀ ∪ U₁ := by
    rintro ⟨x, t⟩ hp
    obtain ⟨hpS, hpd⟩ := mem_filter.1 hp
    rw [Prod.mk_add_mk] at hpd
    rcases mk_mem_twoLayer.1 hpS with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · rw [zero_add, mk_mem_twoLayer_one] at hpd
      exact mem_union_left _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, hpd⟩, rfl⟩)
    · rw [c11, mk_mem_twoLayer_zero] at hpd
      exact mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, hpd⟩, rfl⟩)
  calc _ ≤ (U₀ ∪ U₁).card := card_le_card hsub
    _ ≤ U₀.card + U₁.card := card_union_le _ _
    _ ≤ _ := add_le_add card_image_le card_image_le

/-- Translation by `d` is a bijection between `{b ∈ B | b + d ∈ A}` and `{a ∈ A | a + d ∈ B}`. -/
theorem card_filter_cross_symm {A B : Finset W} (d : W) :
    (B.filter fun b => b + d ∈ A).card = (A.filter fun a => a + d ∈ B).card := by
  have hdd : ∀ x : W, x + d + d = x := fun x => by rw [add_assoc, add_self_zmod_two, add_zero]
  refine card_bij (fun b _ => b + d) (fun b hb => ?_) (fun b₁ _ b₂ _ h => add_right_cancel h)
    (fun a ha => ⟨a + d, ?_, hdd a⟩)
  · obtain ⟨hbB, hbA⟩ := mem_filter.1 hb
    exact mem_filter.2 ⟨hbA, by rw [hdd]; exact hbB⟩
  · obtain ⟨haA, haB⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨haB, by rw [hdd]; exact haA⟩

/-- Cross-direction law, index eight: for a cap `A`, `B` with `b + b' ∉ A` on `B`, and
`d ∉ B` with `|{a ∈ A | a + d ∈ B}| ≤ 8`, the two-layer set has `2 |W| ≤ 8 cm`. -/
theorem two_mul_card_le_eight_mul_cm_twoLayer_of_cross [Fintype W] {A B : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hBA : ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A) {d : W}
    (hdB : d ∉ B) (h8 : (A.filter fun a => a + d ∈ B).card ≤ 8) :
    2 * Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  have hS := cap_twoLayer_iff.2 ⟨hA, hBA⟩
  have he0 : ((d, 1) : W × ZMod 2) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have heS : ((d, 1) : W × ZMod 2) ∉ twoLayer A B := fun h => hdB (mk_mem_twoLayer_one.1 h)
  have h17 : ((twoLayer A B).filter fun p => p + (d, 1) ∈ twoLayer A B).card ≤ 17 := by
    have h1 := card_filter_twoLayer_cross_le (A := A) (B := B) d
    have h2 := card_filter_cross_symm (A := A) (B := B) d
    omega
  obtain ⟨K, hK0, hKadd, heK, hKT, hKcard⟩ := exists_avoid_of_card_le_seventeen hS he0 h17
  have hKcm : K.card ≤ connectedMatchingNumber (capGraph (twoLayer A B)) :=
    card_le_cm_of_coset hK0 hKadd heS heK fun w hw h => (hKT w hw).elim (· h.1) (· h.2)
  have hV : Fintype.card (W × ZMod 2) = 2 * Fintype.card W := by
    rw [Fintype.card_prod, ZMod.card, mul_comm]
  omega

/-- Cross-direction law, index four: for a cap `A`, `B` with `b + b' ∉ A` on `B`, and `d ∉ B`
with `|{a ∈ A | a + d ∈ B}| ≤ 4`, the two-layer set has `2 |W| ≤ 4 cm`. -/
theorem two_mul_card_le_four_mul_cm_twoLayer_of_cross [Fintype W] {A B : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hBA : ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A) {d : W}
    (hdB : d ∉ B) (h4 : (A.filter fun a => a + d ∈ B).card ≤ 4) :
    2 * Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  have hS := cap_twoLayer_iff.2 ⟨hA, hBA⟩
  have he0 : ((d, 1) : W × ZMod 2) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have heS : ((d, 1) : W × ZMod 2) ∉ twoLayer A B := fun h => hdB (mk_mem_twoLayer_one.1 h)
  have h9 : ((twoLayer A B).filter fun p => p + (d, 1) ∈ twoLayer A B).card ≤ 9 := by
    have h1 := card_filter_twoLayer_cross_le (A := A) (B := B) d
    have h2 := card_filter_cross_symm (A := A) (B := B) d
    omega
  have h := card_le_four_mul_cm_of_light hS he0 heS h9
  rw [Fintype.card_prod, ZMod.card] at h
  omega

/-- Over `d ∉ B` the counts `|{a ∈ A | a + d ∈ B}|` sum to `|A| |B|` when no sum of two points
of `B` lies in `A` (the counts vanish on `B`). -/
theorem sum_card_filter_cross [Fintype W] (A B : Finset W)
    (hBA : ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A) :
    ∑ d ∈ univ.filter (fun d => d ∉ B), (A.filter fun a => a + d ∈ B).card =
      A.card * B.card := by
  rw [← sum_card_filter_add_mem_eq A B]
  refine sum_subset (subset_univ _) fun d _ hd => ?_
  have hdB : d ∈ B := by
    by_contra h
    exact hd (mem_filter.2 ⟨mem_univ d, h⟩)
  rw [card_eq_zero, filter_eq_empty_iff]
  intro a ha h
  exact hBA _ h d hdB (by rw [add_assoc, add_self_zmod_two, add_zero]; exact ha)

/-- Count law of the cross directions: `|A| |B| < (t + 1) (|W| - |B|)` gives `d ∉ B` with
`|{a ∈ A | a + d ∈ B}| ≤ t`. -/
theorem exists_cross_of_mul_lt [Fintype W] {A B : Finset W}
    (hBA : ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A) (t : ℕ)
    (h : A.card * B.card < (t + 1) * (Fintype.card W - B.card)) :
    ∃ d, d ∉ B ∧ (A.filter fun a => a + d ∈ B).card ≤ t := by
  by_contra hno
  push Not at hno
  have hc : (univ.filter fun d => d ∉ B).card = Fintype.card W - B.card := by
    have hcomp : (univ.filter fun d => d ∉ B) = Bᶜ := by
      ext d
      simp
    rw [hcomp, card_compl]
  have hlow : (univ.filter fun d => d ∉ B).card * (t + 1) ≤
      ∑ d ∈ univ.filter (fun d => d ∉ B), (A.filter fun a => a + d ∈ B).card := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun d hd => hno d (mem_filter.1 hd).2
  rw [sum_card_filter_cross A B hBA, hc, mul_comm] at hlow
  exact absurd h (not_lt.2 hlow)

/-- `|A| |B| < 9 (|W| - |B|)` gives `2 |W| ≤ 8 cm (capGraph (twoLayer A B))`. -/
theorem two_mul_card_le_eight_mul_cm_twoLayer_of_mul_lt [Fintype W] {A B : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hBA : ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A)
    (h : A.card * B.card < 9 * (Fintype.card W - B.card)) :
    2 * Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  obtain ⟨d, hdB, h8⟩ := exists_cross_of_mul_lt hBA 8 h
  exact two_mul_card_le_eight_mul_cm_twoLayer_of_cross hA hBA hdB h8

/-- `|A| |B| < 5 (|W| - |B|)` gives `2 |W| ≤ 4 cm (capGraph (twoLayer A B))`. -/
theorem two_mul_card_le_four_mul_cm_twoLayer_of_mul_lt [Fintype W] {A B : Finset W}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a + a' ∉ A) (hBA : ∀ b ∈ B, ∀ b' ∈ B, b + b' ∉ A)
    (h : A.card * B.card < 5 * (Fintype.card W - B.card)) :
    2 * Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph (twoLayer A B)) := by
  obtain ⟨d, hdB, h4⟩ := exists_cross_of_mul_lt hBA 4 h
  exact two_mul_card_le_four_mul_cm_twoLayer_of_cross hA hBA hdB h4

end CrossDirections

end HadwigerAndPlane
