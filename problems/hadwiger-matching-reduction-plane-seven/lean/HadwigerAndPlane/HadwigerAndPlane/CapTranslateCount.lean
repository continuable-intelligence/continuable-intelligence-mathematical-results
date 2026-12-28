import HadwigerAndPlane.CapFamilyCount

set_option autoImplicit false

/-!
# Translates of a touching matching and the share of small members in a family count

For a `ZMod 2`-module `V` and `S : Finset V` the graph `capGraph S` is invariant under every
translation `x ↦ x + t`. A touching matching `M` of size `k` therefore has the translates
`M + t`, all touching matchings of size `k`; the fibre of `t ↦ M + t` over a matching `N` lies in
a translate of the `2 k` points of `N`. So the number `N_k` of touching matchings of size
`k ≥ 1` of a translation-invariant graph with `k ≤ cm` is at least `|V| / (2 k)`.

* `capGraph_adj_add_right`, `isTouchingMatching_image_add`: translation invariance.
* `card_le_two_mul_card_touching`: `1 ≤ k ≤ cm G` gives `|V| ≤ 2 k N_k(G)`.
* `sum_card_filter_touching_eq`: the family count is `∑_{i ∈ F} N_k(G i)`.
* `card_mul_card_filter_le_two_mul_count`: `|V| · #{i ∈ F | k ≤ cm} ≤ 2 k · count`.
* `three_mul_card_lt_four_mul_card_filter_of_count`: at `|V| = 8 k` a count below `|F|`
  forces `3 |F| < 4 #{i ∈ F | cm < k}`: more than three quarters of the members are small.
* `cm_lt_of_lift_family`, `four_mul_card_le_count_of_lift_family`,
  `four_mul_card_le_count_of_orbit_family`: on a family of lifts of one set `S₀` (preimages
  under surjective additive maps, in particular the images of `S₀` under additive
  automorphisms and their subsets) a member with `cm < k` gives `cm (capGraph S₀) < k`, and
  `k ≤ cm (capGraph S₀)` gives a count of at least `4 |F|` at `|V| = 8 k`.
-/

namespace HadwigerAndPlane

open Finset

open scoped Classical in
/-- The family count is the sum over the members of their numbers of touching matchings of
size `k`. -/
theorem sum_card_filter_touching_eq {V ι : Type} [Fintype V] (F : Finset ι)
    (G : ι → SimpleGraph V) (k : ℕ) :
    ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (G i) M).card =
      ∑ i ∈ F, (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching (G i) M).card := by
  simp only [card_filter]
  exact sum_comm

section Translate

variable {V : Type} [AddCommGroup V]

/-- `capGraph S` is invariant under translations. -/
theorem capGraph_adj_add_right [Module (ZMod 2) V] {S : Finset V} {x y : V} (t : V)
    (h : (capGraph S).Adj x y) : (capGraph S).Adj (x + t) (y + t) := by
  refine capGraph_adj.2 ⟨fun hxy => (capGraph_adj.1 h).1 (add_right_cancel hxy), ?_⟩
  have hsum : x + t + (y + t) = x + y := by
    calc x + t + (y + t) = x + y + (t + t) := by abel
      _ = x + y := by rw [add_self_zmod_two, add_zero]
  rw [hsum]
  exact (capGraph_adj.1 h).2

/-- The translate of a touching matching of a translation-invariant graph is a touching
matching with the same number of members. -/
theorem isTouchingMatching_image_add [DecidableEq V] {G : SimpleGraph V}
    (hG : ∀ t x y, G.Adj x y → G.Adj (x + t) (y + t)) {M : Finset (Finset V)}
    (hM : IsTouchingMatching G M) (t : V) :
    IsTouchingMatching G (M.image fun e => e.image (· + t)) ∧
      (M.image fun e => e.image (· + t)).card = M.card := by
  have hinv : ∀ e : Finset V, (e.image (· + t)).image (· + -t) = e := fun e => by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rwa [add_neg_cancel_right]
    · intro hx
      exact ⟨x + t, ⟨x, hx, rfl⟩, add_neg_cancel_right x t⟩
  have hinj : Function.Injective fun e : Finset V => e.image (· + t) := by
    intro e f hef
    have hef' : e.image (· + t) = f.image (· + t) := hef
    calc e = (e.image (· + t)).image (· + -t) := (hinv e).symm
      _ = (f.image (· + t)).image (· + -t) := by rw [hef']
      _ = f := hinv f
  obtain ⟨h1, h2, h3⟩ := hM
  refine ⟨⟨fun e he => ?_, fun e he f hf hef => ?_, fun e he f hf hef => ?_⟩,
    card_image_of_injective _ hinj⟩
  · obtain ⟨a, haM, rfl⟩ := mem_image.1 he
    refine ⟨by rw [card_image_of_injective _ (add_left_injective t)]; exact (h1 a haM).1, ?_⟩
    rw [coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact hG t x y ((h1 a haM).2 hx hy fun h => hxy (by rw [h]))
  · obtain ⟨a, haM, rfl⟩ := mem_image.1 he
    obtain ⟨b, hbM, rfl⟩ := mem_image.1 hf
    exact (disjoint_image (add_left_injective t)).2 (h2 a haM b hbM fun h => hef (by rw [h]))
  · obtain ⟨a, haM, rfl⟩ := mem_image.1 he
    obtain ⟨b, hbM, rfl⟩ := mem_image.1 hf
    obtain ⟨v, hv, w, hw, hvw⟩ := h3 a haM b hbM fun h => hef (by rw [h])
    exact ⟨v + t, mem_image_of_mem _ hv, w + t, mem_image_of_mem _ hw, hG t v w hvw⟩

open scoped Classical in
/-- For a translation-invariant graph `G` on a finite additive group and `1 ≤ k ≤ cm G`, the
number `N` of touching matchings of size `k` satisfies `|V| ≤ 2 k N`. -/
theorem card_le_two_mul_card_touching [Fintype V] {G : SimpleGraph V}
    (hG : ∀ t x y, G.Adj x y → G.Adj (x + t) (y + t)) {k : ℕ} (hk : 1 ≤ k)
    (hcm : k ≤ connectedMatchingNumber G) :
    Fintype.card V ≤ 2 * k * (((univ : Finset (Finset V)).powersetCard k).filter
      fun M => IsTouchingMatching G M).card := by
  obtain ⟨M, hM, hMk⟩ := exists_isTouchingMatching_card_eq hcm
  obtain ⟨e₀, he₀⟩ : M.Nonempty := card_pos.1 (by omega)
  obtain ⟨x₀, hx₀⟩ : e₀.Nonempty := card_pos.1 (by rw [(hM.1 e₀ he₀).1]; norm_num)
  have hmaps : ∀ t ∈ (univ : Finset V), (M.image fun e => e.image (· + t)) ∈
      ((univ : Finset (Finset V)).powersetCard k).filter fun M => IsTouchingMatching G M := by
    intro t _
    obtain ⟨hT, hc⟩ := isTouchingMatching_image_add hG hM t
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc.trans hMk⟩, hT⟩
  have hfib : ∀ b ∈ ((univ : Finset (Finset V)).powersetCard k).filter
      (fun M => IsTouchingMatching G M),
      ((univ : Finset V).filter fun t => (M.image fun e => e.image (· + t)) = b).card ≤
        2 * k := by
    intro b hb
    obtain ⟨hbk, hbT⟩ := mem_filter.1 hb
    have hbc : b.card = k := (mem_powersetCard.1 hbk).2
    have hsub : ((univ : Finset V).filter fun t => (M.image fun e => e.image (· + t)) = b) ⊆
        (b.biUnion id).image (· - x₀) := by
      intro t ht
      have hbt := (mem_filter.1 ht).2
      have hmem : e₀.image (· + t) ∈ b := by
        rw [← hbt]
        exact mem_image_of_mem _ he₀
      exact mem_image.2 ⟨x₀ + t, mem_biUnion.2 ⟨_, hmem, mem_image_of_mem _ hx₀⟩, by abel⟩
    have hU : (b.biUnion id).card ≤ 2 * k := by
      calc (b.biUnion id).card ≤ ∑ e ∈ b, (id e).card := card_biUnion_le
        _ = ∑ _e ∈ b, 2 := sum_congr rfl fun e he => (hbT.1 e he).1
        _ = 2 * k := by rw [sum_const, smul_eq_mul, hbc, mul_comm]
    exact (card_le_card hsub).trans (card_image_le.trans hU)
  have h := card_le_mul_card_image_of_maps_to hmaps (2 * k) hfib
  rwa [card_univ] at h

end Translate

open scoped Classical in
/-- The family count bounds the members with `k ≤ cm`:
`|V| · #{i ∈ F | k ≤ cm (capGraph (S i))} ≤ 2 k · count`. -/
theorem card_mul_card_filter_le_two_mul_count {V ι : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (F : Finset ι) (S : ι → Finset V) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card V * (F.filter fun i => k ≤ connectedMatchingNumber (capGraph (S i))).card ≤
      2 * k * ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card := by
  rw [sum_card_filter_touching_eq F (fun i => capGraph (S i)) k, mul_sum]
  have key : ∀ i ∈ F.filter (fun i => k ≤ connectedMatchingNumber (capGraph (S i))),
      Fintype.card V ≤ 2 * k * (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph (S i)) M).card := fun i hi =>
    card_le_two_mul_card_touching (fun t _ _ h => capGraph_adj_add_right t h) hk
      (mem_filter.1 hi).2
  calc Fintype.card V * (F.filter fun i => k ≤ connectedMatchingNumber (capGraph (S i))).card
      = ∑ _i ∈ F.filter (fun i => k ≤ connectedMatchingNumber (capGraph (S i))),
          Fintype.card V := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ F.filter (fun i => k ≤ connectedMatchingNumber (capGraph (S i))),
          2 * k * (((univ : Finset (Finset V)).powersetCard k).filter
            fun M => IsTouchingMatching (capGraph (S i)) M).card := sum_le_sum key
    _ ≤ ∑ i ∈ F, 2 * k * (((univ : Finset (Finset V)).powersetCard k).filter
            fun M => IsTouchingMatching (capGraph (S i)) M).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

open scoped Classical in
/-- At `|V| = 8 k` a family count below `|F|` forces more than three quarters of the members
to have `cm < k`. -/
theorem three_mul_card_lt_four_mul_card_filter_of_count {V ι : Type} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (F : Finset ι) (S : ι → Finset V) {k : ℕ}
    (hV : Fintype.card V = 8 * k)
    (hcount : ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card < F.card) :
    3 * F.card < 4 * (F.filter fun i => connectedMatchingNumber (capGraph (S i)) < k).card := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  have hk : 1 ≤ k := by omega
  have h4 : 4 * (F.filter fun i => k ≤ connectedMatchingNumber (capGraph (S i))).card ≤
      ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card := by
    have h := card_mul_card_filter_le_two_mul_count F S hk
    rw [hV] at h
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * k by omega)
    calc 2 * k * (4 * (F.filter fun i => k ≤ connectedMatchingNumber (capGraph (S i))).card)
        = 8 * k * (F.filter fun i => k ≤ connectedMatchingNumber (capGraph (S i))).card := by
          ring
      _ ≤ _ := h
  have hsplit := card_filter_add_card_filter_not (s := F)
    (fun i => k ≤ connectedMatchingNumber (capGraph (S i)))
  have hneg : (F.filter fun i => ¬ k ≤ connectedMatchingNumber (capGraph (S i))) =
      F.filter fun i => connectedMatchingNumber (capGraph (S i)) < k :=
    filter_congr fun _ _ => not_le
  rw [hneg] at hsplit
  omega

/-- On a family of lifts of one set `S₀` (each member maps into `S₀` under a surjective additive
map), a member with `cm < k` gives `cm (capGraph S₀) < k`. -/
theorem cm_lt_of_lift_family {V W ι : Type} [AddCommGroup V] [Finite V] [AddCommGroup W]
    [Module (ZMod 2) W] [Finite W] {F : Finset ι} {S : ι → Finset V} {S₀ : Finset W}
    (π : ι → V →+ W) (hπ : ∀ i ∈ F, Function.Surjective (π i)) (h0 : (0 : W) ∉ S₀)
    (hS : ∀ i ∈ F, ∀ s ∈ S i, π i s ∈ S₀) {k : ℕ}
    (h : ∃ i ∈ F, connectedMatchingNumber (capGraph (S i)) < k) :
    connectedMatchingNumber (capGraph S₀) < k := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hi, hlt⟩ := h
  have hle := card_ker_mul_cm_le (π i) (hπ i hi) h0 (hS i hi)
  refine lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ ?_) hle) hlt
  exact card_pos.2 ⟨0, by simp⟩

open scoped Classical in
/-- On a family of lifts of one set `S₀` with `k ≤ cm (capGraph S₀)` and `|V| = 8 k`, the
family count is at least `4 |F|`. -/
theorem four_mul_card_le_count_of_lift_family {V W ι : Type} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (F : Finset ι) (S : ι → Finset V) (S₀ : Finset W) (π : ι → V →+ W)
    (hπ : ∀ i ∈ F, Function.Surjective (π i)) (h0 : (0 : W) ∉ S₀)
    (hS : ∀ i ∈ F, ∀ s ∈ S i, π i s ∈ S₀) {k : ℕ} (hV : Fintype.card V = 8 * k)
    (hk : k ≤ connectedMatchingNumber (capGraph S₀)) :
    4 * F.card ≤ ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  have hk1 : 1 ≤ k := by omega
  have hF : (F.filter fun i => k ≤ connectedMatchingNumber (capGraph (S i))) = F := by
    refine filter_true_of_mem fun i hi => ?_
    by_contra hlt
    exact absurd (cm_lt_of_lift_family π hπ h0 hS ⟨i, hi, not_le.1 hlt⟩) (not_lt.2 hk)
  have h := card_mul_card_filter_le_two_mul_count F S hk1
  rw [hF, hV] at h
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * k by omega)
  calc 2 * k * (4 * F.card) = 8 * k * F.card := by ring
    _ ≤ _ := h

open scoped Classical in
/-- On the orbit of a cap `S₀` under additive automorphisms `g i`, with `k ≤ cm (capGraph S₀)`
and `|V| = 8 k`, the family count is at least `4 |F|`. -/
theorem four_mul_card_le_count_of_orbit_family {V ι : Type} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] (F : Finset ι) (S₀ : Finset V) (g : ι → V ≃+ V)
    (hcap : ∀ x ∈ S₀, ∀ y ∈ S₀, x + y ∉ S₀) {k : ℕ} (hV : Fintype.card V = 8 * k)
    (hk : k ≤ connectedMatchingNumber (capGraph S₀)) :
    4 * F.card ≤ ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (capGraph (S₀.image (g i))) M).card := by
  refine four_mul_card_le_count_of_lift_family F (fun i => S₀.image (g i)) S₀
    (fun i => (g i).symm.toAddMonoidHom) (fun i _ => (g i).symm.surjective)
    (fun h => hcap 0 h 0 h (by rw [add_zero]; exact h)) (fun i _ s hs => ?_) hV hk
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
  simpa using ha

end HadwigerAndPlane
