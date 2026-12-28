import HadwigerAndPlane.CapListSubsetCount
import HadwigerAndPlane.CapCliquePartners

set_option autoImplicit false

/-!
# The extension law of touching matchings and the subset count on the sparse side

For a graph `G` on a finite vertex type write `E(G)` for its edges as two-element finsets and
`N_k(G)` for the number of touching matchings of size `k`. A touching matching `M` of size `k`
extends by every edge `f` disjoint from its `2k` vertices that touches each member of `M`, and each
touching matching of size `k + 1` arises from exactly `k + 1` such pairs. With every degree at most
`Δ` and at most `b` edges disjoint from an edge `e` that do not touch it,
`N_k(G) |E(G)| ≤ (k + 1) N_(k+1)(G) + N_k(G) (2kΔ + kb)`.

For a cap `S` of a finite `ZMod 2`-module `W` the graph `capGraph S` is regular of degree
`Δ = |W| - 1 - |S|`, `2 |E| = |W| Δ`, and an edge disjoint from `e = {c, d}` that does not touch it
has both ends in `c + S`, so `b = C(|S|, 2)`. Iterated from `N_0 = 1`, the law gives
`(|W|)_(2k) ≤ N_k(capGraph S) (m)_(2k)` whenever `8k ≤ m + 3` and
`4k(k - 1)(2Δ + C(|S|, 2)) ≤ (2k - 1)|W|Δ`; equivalently `C(|W|, m) ≤ N_k C(|W| - 2k, m - 2k)`,
so the count condition of `not_hadwigerFromSeven_of_cap_subset_count` fails on these caps.

* `card_edges_le_card_extension_add`, `sum_card_extension_le`: the double count of the extending
  pairs.
* `touching_count_mul_card_edges_le`: the extension law on a finite graph.
* `card_filter_mem_edges_capGraph`, `two_mul_card_edges_capGraph`, `card_untouched_capGraph_le`:
  degree, edge count and non-touching edges of `capGraph S`.
* `touching_count_capGraph_extension`: the extension law on `capGraph S`; at `k = 2` the step from
  pairs to triples.
* `descFactorial_le_touching_count_mul`, `choose_le_touching_count_mul_choose`,
  `not_subset_count_of_sparse`: the subset count on the sparse side.

No enumeration and no sample: two double counts, one bijection and one induction on `k`.
-/

namespace HadwigerAndPlane

open Finset

section Extension

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
open scoped Classical in
/-- The empty family is the touching matching of size `0`: `1 ≤ N_0(G)`. -/
theorem one_le_touching_count_zero (G : SimpleGraph V) :
    1 ≤ (((univ : Finset (Finset V)).powersetCard 0).filter
      fun M => IsTouchingMatching G M).card :=
  card_pos.2 ⟨∅, mem_filter.2 ⟨mem_powersetCard.2 ⟨empty_subset _, card_empty⟩,
    ⟨fun e he => absurd he (notMem_empty e), fun e he => absurd he (notMem_empty e),
      fun e he => absurd he (notMem_empty e)⟩⟩⟩

open scoped Classical in
/-- Every edge of `G` extends the touching matching `M` (disjoint from its vertices and touching
each member), or meets a vertex of `M`, or is disjoint from a member without touching it. -/
theorem card_edges_le_card_extension_add (G : SimpleGraph V) {Δ b : ℕ}
    (hdeg : ∀ u : V, (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => G.IsClique ↑f ∧ u ∈ f).card ≤ Δ)
    (hbad : ∀ e ∈ ((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f,
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V =>
        G.IsClique ↑f ∧ Disjoint e f ∧ ¬ ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card ≤ b)
    {M : Finset (Finset V)} (hM : IsTouchingMatching G M) :
    (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f).card ≤
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card +
        (2 * M.card * Δ + M.card * b) := by
  have hsub : ((univ : Finset V).powersetCard 2).filter (fun f : Finset V => G.IsClique ↑f) ⊆
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w) ∪
      (((M.biUnion id).biUnion fun u => ((univ : Finset V).powersetCard 2).filter
          fun f : Finset V => G.IsClique ↑f ∧ u ∈ f) ∪
        M.biUnion fun e => ((univ : Finset V).powersetCard 2).filter fun f : Finset V =>
          G.IsClique ↑f ∧ Disjoint e f ∧ ¬ ∃ v ∈ e, ∃ w ∈ f, G.Adj v w) := by
    intro f hf
    obtain ⟨hf2, hfc⟩ := mem_filter.1 hf
    by_cases hd : Disjoint f (M.biUnion id)
    · by_cases ht : ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w
      · exact mem_union_left _ (mem_filter.2 ⟨hf2, hfc, hd, ht⟩)
      · obtain ⟨e, he, hne⟩ : ∃ e ∈ M, ¬ ∃ v ∈ e, ∃ w ∈ f, G.Adj v w := by
          by_contra hc
          exact ht fun e he => Classical.byContradiction fun hx => hc ⟨e, he, hx⟩
        have hdis : Disjoint e f := (hd.mono_right (subset_biUnion_of_mem id he)).symm
        exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_filter.2
          ⟨hf2, hfc, hdis, hne⟩⟩))
    · obtain ⟨u, huf, huM⟩ := not_disjoint_iff.1 hd
      exact mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨u, huM, mem_filter.2
        ⟨hf2, hfc, huf⟩⟩))
  have h1 : ((M.biUnion id).biUnion fun u => ((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => G.IsClique ↑f ∧ u ∈ f).card ≤ 2 * M.card * Δ := by
    rw [← card_biUnion_of_isTouchingMatching hM]
    exact card_biUnion_le_card_mul _ _ _ fun u _ => hdeg u
  have h2 : (M.biUnion fun e => ((univ : Finset V).powersetCard 2).filter fun f : Finset V =>
      G.IsClique ↑f ∧ Disjoint e f ∧ ¬ ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card ≤
      M.card * b :=
    card_biUnion_le_card_mul _ _ _ fun e he => hbad e (mem_filter.2
      ⟨mem_powersetCard.2 ⟨subset_univ _, (hM.1 e he).1⟩, (hM.1 e he).2⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add h1 h2)) _

open scoped Classical in
/-- Each touching matching of size `k + 1` arises from at most `k + 1` pairs of a touching
matching of size `k` and an extending edge. -/
theorem sum_card_extension_le (G : SimpleGraph V) (k : ℕ) :
    ∑ M ∈ ((univ : Finset (Finset V)).powersetCard k).filter
        (fun M => IsTouchingMatching G M),
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card ≤
      (k + 1) * (((univ : Finset (Finset V)).powersetCard (k + 1)).filter
        fun M => IsTouchingMatching G M).card := by
  set T := ((univ : Finset (Finset V)).powersetCard k).filter
    (fun M => IsTouchingMatching G M) with hT
  set T' := ((univ : Finset (Finset V)).powersetCard (k + 1)).filter
    (fun M => IsTouchingMatching G M) with hT'
  set P := (univ : Finset V).powersetCard 2 with hP
  have hstep : ∀ f ∈ P, (T.filter fun M => G.IsClique (f : Set V) ∧
      Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card ≤
      (T'.filter fun M' => f ∈ M').card := by
    intro f hf
    have hf2 : f.card = 2 := (mem_powersetCard.1 hf).2
    have hnot : ∀ M : Finset (Finset V), Disjoint f (M.biUnion id) → f ∉ M := by
      intro M hd hfM
      obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < f.card)
      exact disjoint_left.1 hd ha (mem_biUnion.2 ⟨f, hfM, ha⟩)
    refine card_le_card_of_injOn (fun M => insert f M) ?_ ?_
    · intro M hM
      rw [mem_coe] at hM ⊢
      obtain ⟨hMT, hfc, hd, ht⟩ := mem_filter.1 hM
      obtain ⟨hMk, hTM⟩ := mem_filter.1 hMT
      have hfM := hnot M hd
      have hdj : ∀ g ∈ M, Disjoint f g := fun g hg =>
        hd.mono_right (subset_biUnion_of_mem id hg)
      have hins : IsTouchingMatching G (insert f M) := by
        refine ⟨fun e he => ?_, fun e he g hg hne => ?_, fun e he g hg hne => ?_⟩
        · rcases mem_insert.1 he with h | h
          · rw [h]
            exact ⟨hf2, hfc⟩
          · exact hTM.1 e h
        · rcases mem_insert.1 he with h | h <;> rcases mem_insert.1 hg with h' | h'
          · exact absurd (h.trans h'.symm) hne
          · rw [h]
            exact hdj g h'
          · rw [h']
            exact (hdj e h).symm
          · exact hTM.2.1 e h g h' hne
        · rcases mem_insert.1 he with h | h <;> rcases mem_insert.1 hg with h' | h'
          · exact absurd (h.trans h'.symm) hne
          · rw [h]
            obtain ⟨v, hv, w, hw, hvw⟩ := ht g h'
            exact ⟨w, hw, v, hv, hvw.symm⟩
          · rw [h']
            exact ht e h
          · exact hTM.2.2 e h g h' hne
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, hins⟩,
        mem_insert_self f M⟩
      rw [card_insert_of_notMem hfM, (mem_powersetCard.1 hMk).2]
    · intro M₁ hM₁ M₂ hM₂ h
      rw [mem_coe] at hM₁ hM₂
      have h₁ := hnot M₁ (mem_filter.1 hM₁).2.2.1
      have h₂ := hnot M₂ (mem_filter.1 hM₂).2.2.1
      have h' := congrArg (fun X => X.erase f) h
      simpa only [erase_insert h₁, erase_insert h₂] using h'
  calc ∑ M ∈ T, (P.filter fun f : Finset V => G.IsClique ↑f ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card
      = ∑ f ∈ P, (T.filter fun M => G.IsClique (f : Set V) ∧
        Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ f ∈ P, (T'.filter fun M' => f ∈ M').card := sum_le_sum hstep
    _ = ∑ M' ∈ T', (P.filter fun f => f ∈ M').card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ _M' ∈ T', (k + 1) := by
        refine sum_le_sum fun M' hM' => ?_
        rw [← (mem_powersetCard.1 (mem_filter.1 hM').1).2]
        exact card_le_card fun f hf => (mem_filter.1 hf).2
    _ = (k + 1) * T'.card := by rw [sum_const, smul_eq_mul, mul_comm]

end Extension

open scoped Classical in
/-- The extension law: with every degree at most `Δ` and at most `b` edges disjoint from an edge
that do not touch it, `N_k(G) |E(G)| ≤ (k + 1) N_(k+1)(G) + N_k(G) (2kΔ + kb)`. -/
theorem touching_count_mul_card_edges_le {V : Type} [Fintype V] (G : SimpleGraph V)
    {Δ b : ℕ}
    (hdeg : ∀ u : V, (((univ : Finset V).powersetCard 2).filter
      fun f : Finset V => G.IsClique ↑f ∧ u ∈ f).card ≤ Δ)
    (hbad : ∀ e ∈ ((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f,
      (((univ : Finset V).powersetCard 2).filter fun f : Finset V =>
        G.IsClique ↑f ∧ Disjoint e f ∧ ¬ ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card ≤ b)
    (k : ℕ) :
    (((univ : Finset (Finset V)).powersetCard k).filter fun M => IsTouchingMatching G M).card *
        (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f).card ≤
      (k + 1) * (((univ : Finset (Finset V)).powersetCard (k + 1)).filter
        fun M => IsTouchingMatching G M).card +
      (((univ : Finset (Finset V)).powersetCard k).filter fun M => IsTouchingMatching G M).card *
        (2 * k * Δ + k * b) := by
  classical
  set T := ((univ : Finset (Finset V)).powersetCard k).filter
    (fun M => IsTouchingMatching G M) with hT
  calc T.card * (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f).card
      = ∑ _M ∈ T, (((univ : Finset V).powersetCard 2).filter
          fun f : Finset V => G.IsClique ↑f).card := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ M ∈ T, ((((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
          Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card +
          (2 * k * Δ + k * b)) := by
        refine sum_le_sum fun M hM => ?_
        obtain ⟨hMk, hTM⟩ := mem_filter.1 hM
        have h := card_edges_le_card_extension_add G hdeg hbad hTM
        rwa [(mem_powersetCard.1 hMk).2] at h
    _ = ∑ M ∈ T, (((univ : Finset V).powersetCard 2).filter fun f : Finset V => G.IsClique ↑f ∧
          Disjoint f (M.biUnion id) ∧ ∀ e ∈ M, ∃ v ∈ e, ∃ w ∈ f, G.Adj v w).card +
          T.card * (2 * k * Δ + k * b) := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_right (sum_card_extension_le G k) _

/-- A two-element finset containing `u` is `{u, y}` with `u ≠ y`. -/
theorem exists_eq_pair_of_mem {α : Type} [DecidableEq α] {f : Finset α} {u : α}
    (hf : f.card = 2) (hu : u ∈ f) : ∃ y, u ≠ y ∧ f = {u, y} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hf
  rcases mem_insert.1 hu with rfl | hu
  · exact ⟨y, hxy, rfl⟩
  · rw [mem_singleton] at hu
    subst hu
    exact ⟨x, hxy.symm, pair_comm _ _⟩

/-- One step of the induction on `k`: from `D ≤ A F`, the extension law
`A E ≤ (j + 1) B + A (j c)`, `2E = NΔ`, `N ≤ 4Δ` and the sparse condition
`4k(k - 1)c ≤ (2k - 1)NΔ` with `j < k` and `8k ≤ m + 3`, the next falling factorials compare. -/
theorem descFactorial_step_le_of_sparse {A B D F E N Δ c j k m : ℕ} (hjk : j + 1 ≤ k)
    (h8 : 8 * k ≤ m + 3) (hΔ : N ≤ 4 * Δ) (hE : 2 * E = N * Δ)
    (hsp : 4 * k * (k - 1) * c ≤ (2 * k - 1) * N * Δ)
    (hext : A * E ≤ (j + 1) * B + A * (j * c)) (hD : D ≤ A * F) :
    (N - (2 * j + 1)) * ((N - 2 * j) * D) ≤ B * ((m - (2 * j + 1)) * ((m - 2 * j) * F)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hsp
  have hjc : j * c ≤ k * c := Nat.mul_le_mul_right c (by omega)
  have h1 : 4 * (k + 1) * (A * E) ≤
      4 * (k + 1) * ((j + 1) * B) + 4 * (k + 1) * (A * (j * c)) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hext
  have h2 : 4 * (k + 1) * (A * (j * c)) ≤ A * ((2 * k + 1) * N * Δ) := by
    calc 4 * (k + 1) * (A * (j * c)) ≤ 4 * (k + 1) * (A * (k * c)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hjc)
      _ = A * (4 * (k + 1) * k * c) := by ring
      _ ≤ A * ((2 * k + 1) * N * Δ) := Nat.mul_le_mul_left _ hsp
  have h3 : 4 * (k + 1) * (A * E) = A * ((2 * k + 1) * N * Δ) + A * (N * Δ) := by
    calc 4 * (k + 1) * (A * E) = 2 * (k + 1) * A * (2 * E) := by ring
      _ = _ := by rw [hE]; ring
  have key1 : A * (N * Δ) ≤ 4 * (k + 1) * ((j + 1) * B) := by linarith
  have h4 : A * (N * N) ≤ 4 * (A * (N * Δ)) := by
    calc A * (N * N) ≤ A * (N * (4 * Δ)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hΔ)
      _ = 4 * (A * (N * Δ)) := by ring
  have h5 : 4 * (k + 1) * ((j + 1) * B) ≤ 4 * (k + 1) * ((k + 1) * B) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hjk)
  have key2 : A * (N * N) ≤ 16 * (k + 1) * (k + 1) * B := by nlinarith
  have key3 : 16 * (k + 1) * (k + 1) ≤ (m - (2 * j + 1)) * (m - 2 * j) := by
    calc 16 * (k + 1) * (k + 1) = (4 * (k + 1)) * (4 * (k + 1)) := by ring
      _ ≤ (m - (2 * j + 1)) * (m - 2 * j) := Nat.mul_le_mul (by omega) (by omega)
  calc (N - (2 * j + 1)) * ((N - 2 * j) * D) ≤ N * (N * D) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    _ ≤ N * (N * (A * F)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hD)
    _ = A * (N * N) * F := by ring
    _ ≤ 16 * (k + 1) * (k + 1) * B * F := Nat.mul_le_mul_right _ key2
    _ ≤ (m - (2 * j + 1)) * (m - 2 * j) * B * F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ key3)
    _ = B * ((m - (2 * j + 1)) * ((m - 2 * j) * F)) := by ring

section Cap

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

open scoped Classical in
/-- For `0 ∉ S` the graph `capGraph S` is regular: the edges through `u` number
`|W| - 1 - |S|` (the edge `{u, y}` goes to `u + y`, the point `d` back to `{u, u + d}`). -/
theorem card_filter_mem_edges_capGraph {S : Finset W} (h0 : (0 : W) ∉ S) (u : W) :
    (((univ : Finset W).powersetCard 2).filter
      fun f : Finset W => (capGraph S).IsClique ↑f ∧ u ∈ f).card =
      Fintype.card W - 1 - S.card := by
  classical
  have hcard : (univ \ insert (0 : W) S).card = Fintype.card W - 1 - S.card := by
    rw [card_univ_sdiff, card_insert_of_notMem h0]
    omega
  rw [← hcard]
  refine card_nbij' (fun f => ∑ x ∈ f, x) (fun d => {u, u + d}) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_coe] at hf ⊢
    obtain ⟨hf2, hfc, hu⟩ := mem_filter.1 hf
    obtain ⟨y, hne, rfl⟩ := exists_eq_pair_of_mem (mem_powersetCard.1 hf2).2 hu
    rw [coe_pair, SimpleGraph.isClique_pair] at hfc
    obtain ⟨-, hyS⟩ := capGraph_adj.1 (hfc hne)
    refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
    simp only [sum_pair hne] at h
    rcases mem_insert.1 h with h | h
    · apply hne
      have hy := add_add_self_left u y
      rw [h, add_zero] at hy
      exact hy
    · exact hyS h
  · intro d hd
    rw [mem_coe] at hd ⊢
    obtain ⟨-, hd'⟩ := mem_sdiff.1 hd
    rw [mem_insert, not_or] at hd'
    have hne : u ≠ u + d := ne_add_of_ne_zero hd'.1 u
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_pair_eq_two_iff.2 hne⟩, ?_,
      mem_insert_self _ _⟩
    rw [coe_pair, SimpleGraph.isClique_pair]
    intro _
    exact capGraph_adj.2 ⟨hne, by rw [add_add_self_left]; exact hd'.2⟩
  · intro f hf
    rw [mem_coe] at hf
    obtain ⟨hf2, -, hu⟩ := mem_filter.1 hf
    obtain ⟨y, hne, rfl⟩ := exists_eq_pair_of_mem (mem_powersetCard.1 hf2).2 hu
    simp only [sum_pair hne, add_add_self_left]
  · intro d hd
    rw [mem_coe] at hd
    obtain ⟨-, hd'⟩ := mem_sdiff.1 hd
    rw [mem_insert, not_or] at hd'
    have hne : u ≠ u + d := ne_add_of_ne_zero hd'.1 u
    simp only [sum_pair hne, add_add_self_left]

open scoped Classical in
/-- For `0 ∉ S`: `2 |E(capGraph S)| = |W| (|W| - 1 - |S|)`. -/
theorem two_mul_card_edges_capGraph {S : Finset W} (h0 : (0 : W) ∉ S) :
    2 * (((univ : Finset W).powersetCard 2).filter
      fun f : Finset W => (capGraph S).IsClique ↑f).card =
      Fintype.card W * (Fintype.card W - 1 - S.card) := by
  classical
  have hsum := sum_card (B := ((univ : Finset W).powersetCard 2).filter
      fun f : Finset W => (capGraph S).IsClique ↑f) (n := Fintype.card W - 1 - S.card) fun u => by
    rw [filter_filter]
    convert card_filter_mem_edges_capGraph h0 u
  rw [← hsum, sum_congr rfl fun f hf => (mem_powersetCard.1 (mem_filter.1 hf).1).2, sum_const,
    smul_eq_mul]
  ring

open scoped Classical in
/-- An edge disjoint from a two-element `e` that touches no point of `e` has both ends in `c + S`
for `c ∈ e`: at most `C(|S|, 2)` such edges. -/
theorem card_untouched_capGraph_le {S : Finset W} {e : Finset W} (he : e.card = 2) :
    (((univ : Finset W).powersetCard 2).filter fun f : Finset W =>
      (capGraph S).IsClique ↑f ∧ Disjoint e f ∧
        ¬ ∃ v ∈ e, ∃ w ∈ f, (capGraph S).Adj v w).card ≤ S.card.choose 2 := by
  classical
  obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < e.card)
  calc _ ≤ ((S.image fun s => c + s).powersetCard 2).card := by
        refine card_le_card fun f hf => ?_
        obtain ⟨hf2, -, hd, hnt⟩ := mem_filter.1 hf
        refine mem_powersetCard.2 ⟨fun a ha => ?_, (mem_powersetCard.1 hf2).2⟩
        have hca : c ≠ a := fun h => disjoint_left.1 hd hc (by rw [h]; exact ha)
        have hS : c + a ∈ S := by
          by_contra hcS
          exact hnt ⟨c, hc, a, ha, capGraph_adj.2 ⟨hca, hcS⟩⟩
        exact mem_image.2 ⟨c + a, hS, add_add_self_left c a⟩
    _ = (S.image fun s => c + s).card.choose 2 := card_powersetCard _ _
    _ ≤ S.card.choose 2 := Nat.choose_le_choose 2 card_image_le

open scoped Classical in
/-- The extension law on `capGraph S` for a cap `S`, with `Δ = |W| - 1 - |S|`:
`N_k |E| ≤ (k + 1) N_(k+1) + N_k (2kΔ + k C(|S|, 2))`; at `k = 2` the step from pairs to
triples. -/
theorem touching_count_capGraph_extension {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (k : ℕ) :
    (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (((univ : Finset W).powersetCard 2).filter
          fun f : Finset W => (capGraph S).IsClique ↑f).card ≤
      (k + 1) * (((univ : Finset (Finset W)).powersetCard (k + 1)).filter
        fun M => IsTouchingMatching (capGraph S) M).card +
      (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (2 * k * (Fintype.card W - 1 - S.card) + k * S.card.choose 2) := by
  have h0 : (0 : W) ∉ S := fun h => hS 0 h 0 h (by rw [add_zero]; exact h)
  exact touching_count_mul_card_edges_le (capGraph S)
    (fun u => (card_filter_mem_edges_capGraph h0 u).le)
    (fun e he => card_untouched_capGraph_le (mem_powersetCard.1 (mem_filter.1 he).1).2) k

open scoped Classical in
/-- On the sparse side the first moment over the `m`-subsets fails:
`(|W|)_(2k) ≤ N_k(capGraph S) (m)_(2k)` for a cap `S`, `8k ≤ m + 3`, `m ≤ |W|` and
`4k(k - 1)(2Δ + C(|S|, 2)) ≤ (2k - 1)|W|Δ`, `Δ = |W| - 1 - |S|`. -/
theorem descFactorial_le_touching_count_mul {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {k m : ℕ} (h8 : 8 * k ≤ m + 3)
    (hmW : m ≤ Fintype.card W)
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card W - 1 - S.card) + S.card.choose 2) ≤
      (2 * k - 1) * Fintype.card W * (Fintype.card W - 1 - S.card)) :
    (Fintype.card W).descFactorial (2 * k) ≤
      (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * k) := by
  have h0 : (0 : W) ∉ S := fun h => hS 0 h 0 h (by rw [add_zero]; exact h)
  have h2S := two_mul_card_le_of_cap hS
  have hE := two_mul_card_edges_capGraph h0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.mul_zero, Nat.descFactorial_zero, Nat.mul_one]
    exact one_le_touching_count_zero (capGraph S)
  have hΔ : Fintype.card W ≤ 4 * (Fintype.card W - 1 - S.card) := by omega
  have key : ∀ j, j ≤ k → (Fintype.card W).descFactorial (2 * j) ≤
      (((univ : Finset (Finset W)).powersetCard j).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.descFactorial_zero, Nat.mul_one]
      exact one_le_touching_count_zero (capGraph S)
    | succ j ih =>
      intro hj
      have hD := ih (by omega)
      have hext := touching_count_capGraph_extension hS j
      rw [show 2 * j * (Fintype.card W - 1 - S.card) + j * S.card.choose 2 =
        j * (2 * (Fintype.card W - 1 - S.card) + S.card.choose 2) by ring] at hext
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simp only [Nat.descFactorial_succ]
      exact descFactorial_step_le_of_sparse hj h8 hΔ hE hsp hext hD
  exact key k le_rfl

open scoped Classical in
/-- The count condition of `not_hadwigerFromSeven_of_cap_subset_count` fails on the sparse side:
`C(|W|, m) ≤ N_k(capGraph S) C(|W| - 2k, m - 2k)` for a cap `S`, `8k ≤ m + 3` and
`4k(k - 1)(2Δ + C(|S|, 2)) ≤ (2k - 1)|W|Δ`, `Δ = |W| - 1 - |S|`. -/
theorem choose_le_touching_count_mul_choose {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {k m : ℕ} (h8 : 8 * k ≤ m + 3)
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card W - 1 - S.card) + S.card.choose 2) ≤
      (2 * k - 1) * Fintype.card W * (Fintype.card W - 1 - S.card)) :
    (Fintype.card W).choose m ≤
      (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * k).choose (m - 2 * k) := by
  rcases lt_or_ge (Fintype.card W) m with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.mul_zero, Nat.sub_zero]
    calc (Fintype.card W).choose m = 1 * (Fintype.card W).choose m := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (one_le_touching_count_zero (capGraph S))
  have h2k : 2 * k ≤ m := by omega
  have hd := descFactorial_le_touching_count_mul hS h8 hle hsp
  have hid : (Fintype.card W).choose m * m.descFactorial (2 * k) =
      (Fintype.card W - 2 * k).choose (m - 2 * k) * (Fintype.card W).descFactorial (2 * k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have hc := Nat.choose_mul (n := Fintype.card W) (k := m) (s := 2 * k) h2k
    calc (Fintype.card W).choose m * (Nat.factorial (2 * k) * m.choose (2 * k))
        = Nat.factorial (2 * k) * ((Fintype.card W).choose m * m.choose (2 * k)) := by ring
      _ = Nat.factorial (2 * k) * ((Fintype.card W).choose (2 * k) *
          (Fintype.card W - 2 * k).choose (m - 2 * k)) := by rw [hc]
      _ = _ := by ring
  have hpos : 0 < m.descFactorial (2 * k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos h2k)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (Fintype.card W).choose m * m.descFactorial (2 * k)
      = (Fintype.card W - 2 * k).choose (m - 2 * k) * (Fintype.card W).descFactorial (2 * k) :=
        hid
    _ ≤ (Fintype.card W - 2 * k).choose (m - 2 * k) *
        ((((univ : Finset (Finset W)).powersetCard k).filter
          fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * k)) :=
        Nat.mul_le_mul_left _ hd
    _ = _ := by ring

open scoped Classical in
/-- On the sparse side no cap meets the count condition of
`not_hadwigerFromSeven_of_cap_subset_count`. -/
theorem not_subset_count_of_sparse {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {k m : ℕ} (h8 : 8 * k ≤ m + 3)
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card W - 1 - S.card) + S.card.choose 2) ≤
      (2 * k - 1) * Fintype.card W * (Fintype.card W - 1 - S.card)) :
    ¬ ((((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * k).choose (m - 2 * k) < (Fintype.card W).choose m) :=
  not_lt.2 (choose_le_touching_count_mul_choose hS h8 hsp)

end Cap

end HadwigerAndPlane
