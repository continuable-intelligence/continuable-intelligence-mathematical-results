import Mathlib

/-!
# Connected graphs are covered by at most half as many induced trees as vertices

C. Bozeman, *On the tree cover number and the positive semidefinite maximum nullity of a graph*,
arXiv:1810.09728v3, Theorem 7: `T(G) ≤ ⌈n/2⌉` for every connected graph.
-/

set_option autoImplicit false

namespace TreeCoverDegeneracy

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- A set of vertices that is closed under parents is connected. -/
theorem connected_of_parent (S : Finset V) (r : V) (hr : r ∈ S) (d : V → ℕ) (π : V → V)
    (h : ∀ v ∈ S, v ≠ r → π v ∈ S ∧ G.Adj v (π v) ∧ d (π v) < d v) :
    (G.induce (S : Set V)).Connected := by
  have hreach : ∀ n, ∀ v (hv : v ∈ S), d v = n →
      (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hd
      by_cases hvr : v = r
      · subst hvr
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨h1, h2, h3⟩ := h v hv hvr
        have h4 := ih (d (π v)) (hd ▸ h3) (π v) h1 rfl
        have h5 : (G.induce (S : Set V)).Adj ⟨v, hv⟩ ⟨π v, h1⟩ := h2
        exact h5.reachable.trans h4
  have : Nonempty (S : Set V) := ⟨⟨r, hr⟩⟩
  refine ⟨fun a b => ?_⟩
  exact (hreach _ a.1 a.2 rfl).trans (hreach _ b.1 b.2 rfl).symm

/-- Parents in a connected set: the distance to `r` inside the set decreases by one. -/
theorem exists_parent (S : Finset V) (hS : (G.induce (S : Set V)).Connected) (r : V) (hr : r ∈ S) :
    ∃ (d : V → ℕ) (π : V → V), d r = 0 ∧
      ∀ v ∈ S, v ≠ r → π v ∈ S ∧ G.Adj v (π v) ∧ d v = d (π v) + 1 := by
  classical
  let H := G.induce (S : Set V)
  let r' : (S : Set V) := ⟨r, hr⟩
  have hstep : ∀ v : (S : Set V), v ≠ r' → ∃ w : (S : Set V), H.Adj v w ∧
      H.dist v r' = H.dist w r' + 1 := by
    intro v hv
    obtain ⟨p, hp⟩ := (hS.preconnected v r').exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hv
    | cons hadj q =>
      rename_i w
      refine ⟨w, hadj, ?_⟩
      have h1 : H.dist w r' ≤ q.length := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons] at hp
      have h2 : H.dist v r' ≤ H.dist w r' + 1 := by
        obtain ⟨q', hq'⟩ := (hS.preconnected w r').exists_walk_length_eq_dist
        have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj q')
        rw [SimpleGraph.Walk.length_cons, hq'] at this
        exact this
      have h3 : H.dist v r' = q.length + 1 := hp.symm
      omega
  choose! w hw1 hw2 using hstep
  refine ⟨fun v => if h : v ∈ S then H.dist ⟨v, h⟩ r' else 0,
    fun v => if h : v ∈ S then (w ⟨v, h⟩ : V) else v, by simp [hr, r'], fun v hv hvr => ?_⟩
  have hne : (⟨v, hv⟩ : (S : Set V)) ≠ r' := fun h => hvr (congrArg Subtype.val h)
  have hwS : ((w ⟨v, hv⟩ : (S : Set V)) : V) ∈ S := (w ⟨v, hv⟩).2
  simp only [hv, dif_pos]
  refine ⟨hwS, hw1 _ hne, ?_⟩
  simp only [hwS, dif_pos]
  exact hw2 _ hne

/-- A star whose leaves are pairwise nonadjacent induces a tree. -/
theorem isTree_induce_star (T : Finset V) (y : V) (hy : y ∈ T) (hadj : ∀ v ∈ T, v ≠ y → G.Adj v y)
    (hind : ∀ v ∈ T, ∀ w ∈ T, v ≠ y → w ≠ y → ¬ G.Adj v w) : (G.induce (T : Set V)).IsTree := by
  classical
  have heq : G.induce (T : Set V) = SimpleGraph.starGraph (⟨y, hy⟩ : (T : Set V)) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [SimpleGraph.starGraph_adj]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, ne_eq, Subtype.mk.injEq]
    constructor
    · intro h
      refine ⟨h.ne, ?_⟩
      by_contra hc
      rw [not_or] at hc
      exact hind a ha b hb hc.1 hc.2 h
    · rintro ⟨h1, rfl | rfl⟩
      · exact (hadj b hb (fun h => h1 h.symm)).symm
      · exact hadj a ha h1
  rw [heq]
  exact SimpleGraph.isTree_starGraph _

/-- A connected set with at least two vertices contains an induced tree with at least two vertices
whose removal leaves a connected set or nothing. -/
theorem exists_tree_removal [DecidableEq V] (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) (h2 : 2 ≤ S.card) :
    ∃ T ⊆ S, 2 ≤ T.card ∧ (G.induce (T : Set V)).IsTree ∧
      (S \ T = ∅ ∨ (G.induce ((S \ T : Finset V) : Set V)).Connected) := by
  classical
  obtain ⟨r, hr⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨d, π, hd0, hπ⟩ := exists_parent S hS r hr
  have hne : (S.erase r).Nonempty := card_pos.1 (by rw [card_erase_of_mem hr]; omega)
  obtain ⟨x, hx, hmax⟩ := exists_max_image (S.erase r) d hne
  obtain ⟨hxr, hxS⟩ := mem_erase.1 hx
  obtain ⟨y, hy⟩ : ∃ y, π x = y := ⟨_, rfl⟩
  obtain ⟨hyS, hxy, hdx⟩ := hπ x hxS hxr
  rw [hy] at hyS hxy hdx
  let C : Finset V := (S.erase r).filter fun v => π v = y
  have hCS : ∀ v ∈ C, v ∈ S ∧ v ≠ r ∧ π v = y := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hv
    exact ⟨mem_of_mem_erase h1, ne_of_mem_erase h1, h2⟩
  have hxC : x ∈ C := mem_filter.2 ⟨hx, hy⟩
  have hCd : ∀ v ∈ C, d v = d x := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := hCS v hv
    have := (hπ v h1 h2).2.2
    rw [h3] at this
    omega
  -- no vertex of `C` is a parent
  have hleaf : ∀ v ∈ S, v ≠ r → π v ∉ C := fun v hv hvr hc => by
    have h1 := (hπ v hv hvr).2.2
    have h2 := hCd _ hc
    have h3 := hmax v (mem_erase.2 ⟨hvr, hv⟩)
    omega
  have hyC : y ∉ C := hy ▸ hleaf x hxS hxr
  have hdlt : ∀ v ∈ S, v ≠ r → d (π v) < d v := fun v hv hvr => by
    have := (hπ v hv hvr).2.2
    omega
  by_cases hadj : ∃ a ∈ C, ∃ b ∈ C, G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := hadj
    have hsub : ({a, b} : Finset V) ⊆ C := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact ha
      · rwa [mem_singleton.1 hv]
    refine ⟨{a, b}, fun v hv => (hCS v (hsub hv)).1, (card_pair hab.ne).ge, ?_, Or.inr ?_⟩
    · refine isTree_induce_star _ a (mem_insert_self _ _) ?_ ?_
      · intro v hv hva
        rcases mem_insert.1 hv with rfl | hv
        · exact absurd rfl hva
        · rw [mem_singleton.1 hv]; exact hab.symm
      · intro v hv w hw hva hwa hvw
        have h3 : v = b := by
          rcases mem_insert.1 hv with rfl | hv
          · exact absurd rfl hva
          · exact mem_singleton.1 hv
        have h4 : w = b := by
          rcases mem_insert.1 hw with rfl | hw
          · exact absurd rfl hwa
          · exact mem_singleton.1 hw
        rw [h3, h4] at hvw
        exact G.loopless.irrefl _ hvw
    · refine connected_of_parent _ r (mem_sdiff.2 ⟨hr, fun h => (hCS r (hsub h)).2.1 rfl⟩) d π ?_
      intro v hv hvr
      obtain ⟨hvS, -⟩ := mem_sdiff.1 hv
      refine ⟨mem_sdiff.2 ⟨(hπ v hvS hvr).1, fun h => hleaf v hvS hvr (hsub h)⟩,
        (hπ v hvS hvr).2.1, hdlt v hvS hvr⟩
  · push Not at hadj
    have hTS : insert y C ⊆ S := fun v hv => by
      rcases mem_insert.1 hv with rfl | hv
      · exact hyS
      · exact (hCS v hv).1
    refine ⟨insert y C, hTS, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hyC]
      have : 0 < C.card := card_pos.2 ⟨x, hxC⟩
      omega
    · refine isTree_induce_star _ y (mem_insert_self _ _) ?_ ?_
      · intro v hv hvy
        have hvC := (mem_insert.1 hv).resolve_left hvy
        obtain ⟨h1, h2, h3⟩ := hCS v hvC
        rw [← h3]
        exact (hπ v h1 h2).2.1
      · intro v hv w hw hvy hwy
        exact hadj v ((mem_insert.1 hv).resolve_left hvy) w ((mem_insert.1 hw).resolve_left hwy)
    · by_cases hyr : y = r
      · -- every other vertex is a child of the root
        left
        rw [sdiff_eq_empty_iff_subset]
        intro v hv
        by_cases hvr : v = r
        · rw [hvr, ← hyr]; exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨hvr, hv⟩, ?_⟩)
          by_contra hπv
          obtain ⟨h1, -, h3⟩ := hπ v hv hvr
          have h4 : π v ≠ r := fun h => hπv (h.trans hyr.symm)
          have h5 := (hπ (π v) h1 h4).2.2
          have h6 := hmax v (mem_erase.2 ⟨hvr, hv⟩)
          rw [hyr, hd0] at hdx
          omega
      · right
        refine connected_of_parent _ r (mem_sdiff.2 ⟨hr, fun h => ?_⟩) d π ?_
        · rcases mem_insert.1 h with h | h
          · exact hyr h.symm
          · exact (hCS r h).2.1 rfl
        · intro v hv hvr
          obtain ⟨hvS, hvT⟩ := mem_sdiff.1 hv
          rw [mem_insert, not_or] at hvT
          refine ⟨mem_sdiff.2 ⟨(hπ v hvS hvr).1, fun h => ?_⟩, (hπ v hvS hvr).2.1,
            hdlt v hvS hvr⟩
          rcases mem_insert.1 h with h | h
          · exact hvT.2 (mem_filter.2 ⟨mem_erase.2 ⟨hvr, hvS⟩, h⟩)
          · exact hleaf v hvS hvr h

/-- Every connected graph on `n` vertices has a cover by at most `⌈n/2⌉` induced trees. -/
theorem exists_cover (n : ℕ) : ∀ S : Finset V, S.card = n →
    (G.induce (S : Set V)).Connected → ∃ C : Finset (Finset V),
      (∀ P ∈ C, (G.induce (P : Set V)).IsTree) ∧ (C : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ P ∈ C, P ⊆ S) ∧ (∀ v ∈ S, ∃ P ∈ C, v ∈ P) ∧ 2 * C.card ≤ n + 1 := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    have hpos : 0 < S.card := by
      obtain ⟨⟨v, hv⟩⟩ := hS.nonempty
      exact card_pos.2 ⟨v, hv⟩
    by_cases h2 : 2 ≤ S.card
    · obtain ⟨T, hTS, hT2, hT, hrest⟩ := exists_tree_removal S hS h2
      have hcard : (S \ T).card = S.card - T.card := card_sdiff_of_subset hTS
      have hle : T.card ≤ S.card := card_le_card hTS
      rcases hrest with h0 | hconn
      · refine ⟨{T}, fun P hP => ?_, ?_, fun P hP => ?_, fun v hv => ⟨T, mem_singleton_self _, ?_⟩,
          ?_⟩
        · rw [mem_singleton.1 hP]; exact hT
        · simp
        · rw [mem_singleton.1 hP]; exact hTS
        · exact sdiff_eq_empty_iff_subset.1 h0 hv
        · rw [card_singleton]; omega
      · obtain ⟨C, h1, h3, h4, h5, h6⟩ := ih _ (by omega) (S \ T) hcard hconn
        have hTC : ∀ P ∈ C, Disjoint T P := fun P hP =>
          disjoint_of_subset_right (h4 P hP) disjoint_sdiff
        have hnot : T ∉ C := fun h => by
          have h7 := hTC T h
          rw [disjoint_self_iff_empty] at h7
          rw [h7, card_empty] at hT2
          omega
        refine ⟨insert T C, fun P hP => ?_, ?_, fun P hP => ?_, fun v hv => ?_, ?_⟩
        · rcases mem_insert.1 hP with rfl | hP
          · exact hT
          · exact h1 P hP
        · rw [coe_insert, Set.pairwiseDisjoint_insert]
          exact ⟨h3, fun P hP _ => hTC P hP⟩
        · rcases mem_insert.1 hP with rfl | hP
          · exact hTS
          · exact (h4 P hP).trans sdiff_subset
        · by_cases hvT : v ∈ T
          · exact ⟨T, mem_insert_self _ _, hvT⟩
          · obtain ⟨P, hP, hvP⟩ := h5 v (mem_sdiff.2 ⟨hv, hvT⟩)
            exact ⟨P, mem_insert_of_mem hP, hvP⟩
        · rw [card_insert_of_notMem hnot]
          omega
    · have h1 : S.card = 1 := by omega
      obtain ⟨v, rfl⟩ := card_eq_one.1 h1
      refine ⟨{{v}}, fun P hP => ?_, by simp, fun P hP => ?_, fun w hw => ⟨{v}, by simp, hw⟩, ?_⟩
      · rw [mem_singleton.1 hP]
        refine isTree_induce_star _ v (mem_singleton_self _) ?_ ?_
        · exact fun w hw hne => absurd (mem_singleton.1 hw) hne
        · exact fun w hw _ _ hne _ => absurd (mem_singleton.1 hw) hne
      · rw [mem_singleton.1 hP]
      · rw [card_singleton, ← hn, card_singleton]

end TreeCoverDegeneracy
