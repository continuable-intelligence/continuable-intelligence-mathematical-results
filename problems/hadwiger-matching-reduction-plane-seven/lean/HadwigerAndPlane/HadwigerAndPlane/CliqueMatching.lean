import HadwigerAndPlane.CapGraph

set_option autoImplicit false

/-!
# Clique saturation: cliques bound the connected matching number

A clique `K` of a finite graph `G` whose vertices have enough neighbours outside `K` carries a
touching matching with `#K` members: Hall's condition gives an injection `f` with `f x ∉ K` and
`G.Adj x (f x)`, and the pairs `{x, f x}` (`x ∈ K`) pairwise touch through the edges of `K`.

* `card_le_cm_of_isClique_of_partners` (saturation law): a clique `K` and, for every `x ∈ K`, a
  set of at least `#K` neighbours of `x` outside `K` give `#K ≤ cm(G)`.
* `le_cm_of_two_mul_le_card_clique`: a clique with at least `2 j` vertices gives `j ≤ cm(G)`
  (half of it is matched into the other half).
* `card_le_cm_of_isClique_of_room`: a clique `K` whose vertices have at most `D` non-neighbours
  each, with `2 #K + D ≤ m`, gives `#K ≤ cm(G)`.
* `isClique_of_nonAdj`, `card_nonAdj_le`: at `α(G) ≤ 2` the non-neighbours of a vertex form a
  clique, so there are at most `2 cm(G) + 1` of them.
* `card_le_cm_of_isClique` (clique law at independence number two): `α(G) ≤ 2` and
  `4 cm(G) + 3 ≤ m` give `#K ≤ cm(G)` for every clique `K`; `cliqueNum_le_cm` and
  `cliqueNum_le_cm_of_lt` state it for the clique number, the second under `8 cm(G) + 4 < m`.
* Caps (`capGraph S`, `S` with no sum of two elements in `S`): `isClique_capGraph_self` and
  `isClique_capGraph_of_avoid` (`S` and every additive subgroup avoiding `S` are cliques),
  `card_le_cm_capGraph` (`#S ≤ cm` once `4 cm + 3 ≤ |V|`), `two_pow_le_eight_mul_cm_of_card`
  (`|V| = 2^n`, `2^(n-3) ≤ #S` give `2^n ≤ 8 cm`), `card_lt_of_eight_mul_cm_add_four_lt`
  (`8 cm + 4 < 2^n` gives `#S < 2^(n-3)`) and `exists_mem_of_eight_mul_cm_add_four_lt` (then `S`
  meets every additive subgroup with at least `2^(n-3)` elements).
-/

namespace HadwigerAndPlane

open Finset

section General

variable {V : Type}

/-- Saturation law: a clique `K` of `G` and, for every `x ∈ K`, a set `N x` of at least `#K`
neighbours of `x` outside `K` give a touching matching with `#K` members. -/
theorem card_le_cm_of_isClique_of_partners [Finite V] {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsClique (K : Set V)) (N : V → Finset V)
    (hN : ∀ x ∈ K, ∀ w ∈ N x, w ∉ K ∧ G.Adj x w) (hcard : ∀ x ∈ K, K.card ≤ (N x).card) :
    K.card ≤ connectedMatchingNumber G := by
  classical
  have hHall : ∀ s : Finset K, s.card ≤ (s.biUnion fun x => N x.1).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    · calc s.card ≤ (univ : Finset K).card := card_le_univ s
        _ = K.card := by simp
        _ ≤ (N x0.1).card := hcard x0.1 x0.2
        _ ≤ (s.biUnion fun x => N x.1).card :=
          card_le_card (subset_biUnion_of_mem (fun x : K => N x.1) hx0)
  obtain ⟨f, hf, hfN⟩ :=
    (all_card_le_biUnion_card_iff_exists_injective (fun x : K => N x.1)).1 hHall
  have hfK : ∀ x : K, f x ∉ K ∧ G.Adj x.1 (f x) := fun x => hN x.1 x.2 (f x) (hfN x)
  have hne : ∀ x : K, x.1 ≠ f x := fun x h => (hfK x).1 (by rw [← h]; exact x.2)
  calc K.card = K.attach.card := card_attach.symm
    _ ≤ connectedMatchingNumber G := by
      refine card_le_connectedMatchingNumber_of_family K.attach (fun x => ({x.1, f x} : Finset V))
        (fun x _ => card_pair (hne x)) (fun x _ => ?_) (fun x _ y _ hxy => ?_)
        (fun x _ y _ hxy => ?_)
      · rw [coe_pair]
        exact SimpleGraph.isClique_pair.2 fun _ => (hfK x).2
      · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        refine disjoint_left.2 fun z hz hz' => ?_
        rw [mem_insert, mem_singleton] at hz hz'
        rcases hz with rfl | rfl <;> rcases hz' with h | h
        · exact hxy' h
        · exact (hfK y).1 (by rw [← h]; exact x.2)
        · exact (hfK x).1 (by rw [h]; exact y.2)
        · exact hxy (hf h)
      · exact ⟨x.1, mem_insert_self _ _, y.1, mem_insert_self _ _,
          hK (mem_coe.2 x.2) (mem_coe.2 y.2) fun h => hxy (Subtype.ext h)⟩

/-- A clique with at least `2 j` vertices gives `j ≤ cm(G)`. -/
theorem le_cm_of_two_mul_le_card_clique [Finite V] {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsClique (C : Set V)) {j : ℕ} (hj : 2 * j ≤ C.card) :
    j ≤ connectedMatchingNumber G := by
  classical
  obtain ⟨A, hAC, hAj⟩ := exists_subset_card_eq (show j ≤ C.card by omega)
  have hA : G.IsClique (A : Set V) := hC.subset (coe_subset.2 hAC)
  have hsd : A.card ≤ (C \ A).card := by
    rw [card_sdiff_of_subset hAC]
    omega
  have key := card_le_cm_of_isClique_of_partners hA (fun _ => C \ A)
    (fun x hx w hw => ⟨(mem_sdiff.1 hw).2, hC (mem_coe.2 (hAC hx)) (mem_coe.2 (mem_sdiff.1 hw).1)
      fun h => (mem_sdiff.1 hw).2 (by rw [← h]; exact hx)⟩) fun _ _ => hsd
  rw [hAj] at key
  exact key

/-- A clique `K` whose vertices have at most `D` non-neighbours each, with `2 #K + D ≤ m`,
gives `#K ≤ cm(G)`. -/
theorem card_le_cm_of_isClique_of_room [Fintype V] {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsClique (K : Set V)) {D : ℕ}
    (hD : ∀ x ∈ K, ∀ A : Finset V, (∀ w ∈ A, w ≠ x ∧ ¬ G.Adj x w) → A.card ≤ D)
    (hroom : 2 * K.card + D ≤ Fintype.card V) :
    K.card ≤ connectedMatchingNumber G := by
  classical
  refine card_le_cm_of_isClique_of_partners hK (fun x => Kᶜ.filter fun w => G.Adj x w)
    (fun x _ w hw => ⟨mem_compl.1 (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩) fun x hx => ?_
  have h1 := card_filter_add_card_filter_not (s := Kᶜ) (fun w => G.Adj x w)
  have h2 : (Kᶜ.filter fun w => ¬ G.Adj x w).card ≤ D := hD x hx _ fun w hw =>
    ⟨fun h => mem_compl.1 (mem_filter.1 hw).1 (by rw [h]; exact hx), (mem_filter.1 hw).2⟩
  have h3 := card_add_card_compl K
  omega

/-- At `α(G) ≤ 2` the non-neighbours of a vertex form a clique. -/
theorem isClique_of_nonAdj [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) {x : V}
    {A : Finset V} (hA : ∀ w ∈ A, w ≠ x ∧ ¬ G.Adj x w) : G.IsClique (A : Set V) := by
  classical
  have := Fintype.ofFinite V
  intro v hv w hw hvw
  by_contra hadj
  obtain ⟨hvx, h1⟩ := hA v (mem_coe.1 hv)
  obtain ⟨hwx, h2⟩ := hA w (mem_coe.1 hw)
  have hind : G.IsIndepSet (({x, v, w} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact h1
      | exact fun h => h1 h.symm
      | exact h2
      | exact fun h => h2 h.symm
      | exact hadj
      | exact fun h => hadj h.symm
  have hcard : ({x, v, w} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair hvw]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hvx h.symm, fun h => hwx h.symm⟩
  have := hind.card_le_indepNum
  omega

/-- At `α(G) ≤ 2` a vertex has at most `2 cm(G) + 1` non-neighbours. -/
theorem card_nonAdj_le [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) {x : V}
    {A : Finset V} (hA : ∀ w ∈ A, w ≠ x ∧ ¬ G.Adj x w) :
    A.card ≤ 2 * connectedMatchingNumber G + 1 := by
  by_contra h
  have := le_cm_of_two_mul_le_card_clique (isClique_of_nonAdj hα hA)
    (j := connectedMatchingNumber G + 1) (by omega)
  omega

/-- Clique law at independence number two: `α(G) ≤ 2` and `4 cm(G) + 3 ≤ m` give
`#K ≤ cm(G)` for every clique `K`. -/
theorem card_le_cm_of_isClique [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hroom : 4 * connectedMatchingNumber G + 3 ≤ Fintype.card V) {K : Finset V}
    (hK : G.IsClique (K : Set V)) : K.card ≤ connectedMatchingNumber G := by
  by_contra hlt
  obtain ⟨A, hAK, hAc⟩ :=
    exists_subset_card_eq (show connectedMatchingNumber G + 1 ≤ K.card by omega)
  have hA : G.IsClique (A : Set V) := hK.subset (coe_subset.2 hAK)
  have := card_le_cm_of_isClique_of_room hA (D := 2 * connectedMatchingNumber G + 1)
    (fun _ _ B hB => card_nonAdj_le hα hB) (by omega)
  omega

/-- The clique law for the clique number. -/
theorem cliqueNum_le_cm [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hroom : 4 * connectedMatchingNumber G + 3 ≤ Fintype.card V) :
    G.cliqueNum ≤ connectedMatchingNumber G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  exact card_le_cm_of_isClique hα hroom hs.isClique

/-- Where `α(G) ≤ 2` and `8 cm(G) + 4 < m`, the clique number is at most the connected matching
number. -/
theorem cliqueNum_le_cm_of_lt [Fintype V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    (hlt : 8 * connectedMatchingNumber G + 4 < Fintype.card V) :
    G.cliqueNum ≤ connectedMatchingNumber G :=
  cliqueNum_le_cm hα (by omega)

end General

section Cap

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
/-- A cap is a clique of its own graph. -/
theorem isClique_capGraph_self {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    (capGraph S).IsClique (S : Set V) := fun x hx y hy hxy =>
  capGraph_adj.2 ⟨hxy, hcap x (mem_coe.1 hx) y (mem_coe.1 hy)⟩

omit [Module (ZMod 2) V] in
/-- An additive subgroup avoiding `S` is a clique of `capGraph S`. -/
theorem isClique_capGraph_of_avoid {S U : Finset V} (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U)
    (hUS : ∀ u ∈ U, u ∉ S) : (capGraph S).IsClique (U : Set V) := fun x hx y hy hxy =>
  capGraph_adj.2 ⟨hxy, hUS _ (hUadd x (mem_coe.1 hx) y (mem_coe.1 hy))⟩

/-- A cap has at most `cm(capGraph S)` elements once `4 cm + 3 ≤ |V|`. -/
theorem card_le_cm_capGraph [Fintype V] {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hroom : 4 * connectedMatchingNumber (capGraph S) + 3 ≤ Fintype.card V) :
    S.card ≤ connectedMatchingNumber (capGraph S) :=
  card_le_cm_of_isClique (indepNum_capGraph_le_two hcap) hroom (isClique_capGraph_self hcap)

/-- A cap with at least `2^(n-3)` elements in a space of `2^n` elements has `2^n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_card [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : 3 ≤ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hS : 2 ^ (n - 3) ≤ S.card) : 2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
  rw [show k + 3 - 3 = k by omega] at hS
  rw [hpow] at hV ⊢
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hr : 4 * connectedMatchingNumber (capGraph S) + 3 ≤ Fintype.card V
  · have := card_le_cm_capGraph hcap hr
    omega
  · omega

/-- A cap with `8 cm + 4 < 2^n` has fewer than `2^(n-3)` elements. -/
theorem card_lt_of_eight_mul_cm_add_four_lt [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : 3 ≤ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) : S.card < 2 ^ (n - 3) := by
  by_contra h
  have := two_pow_le_eight_mul_cm_of_card hV hn hcap (by omega)
  omega

/-- A cap with `8 cm + 4 < 2^n` meets every additive subgroup with at least `2^(n-3)`
elements. -/
theorem exists_mem_of_eight_mul_cm_add_four_lt [Fintype V] {S U : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn : 3 ≤ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n)
    (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hU : 2 ^ (n - 3) ≤ U.card) : ∃ u ∈ U, u ∈ S := by
  by_contra h
  push Not at h
  have hcl := card_le_cm_of_isClique (indepNum_capGraph_le_two hcap) (by omega)
    (isClique_capGraph_of_avoid hUadd h)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
  rw [show k + 3 - 3 = k by omega] at hU
  rw [hpow] at hlt
  omega

end Cap

end HadwigerAndPlane
