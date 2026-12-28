import RotaBinary.IndexCycleForm

/-!
# Index pair systems of the frame (e, e, J - I, J - I, W)

An index cycle form of `(e, e, J - I, J - I, W)` (`ComplementTwiceIndexCycle W`) carries two index
orders `s, t`. Only the unordered pairs `I c = {s c, t c}` carry information
(`IndexPairSystem W`): six `2`-sets of `Fin 6`, every point in at most two of them, each off its
rest pair `{π c, π (c + 1)}`, with `∑ x ∈ I c, W (β c) x = 1 + W (β c) (π c)` for `c ≠ 5`.

**A `2`-regular pair system is two permutations** (`exists_two_perms_of_pairs`): the bipartite
graph joining a column `c` to the two points of `I c` has all degrees at most `2` on the point side
and exactly `2` on the column side, so Hall's condition holds by double counting; an injective
choice `s c ∈ I c` is a permutation, and the other point `t c` is again a permutation.

Hence `Nonempty (ComplementTwiceIndexCycle W) ↔ Nonempty (IndexPairSystem W)` for every `W`
(`nonempty_complementTwiceIndexCycle_iff_indexPairSystem`), the cycle form of `W` is equivalent
to an index pair system (`nonempty_complementTwiceCycle_iff_indexPairSystem`), and an index pair
system places the frame in the tree-plus-one form (`IndexPairSystem.treePlusOnePlaced`).

**Slot law** (`exists_pairs_of_slots`, `nonempty_indexPairSystem_of_slots`): give every column two
disjoint slot sets `U c`, `V c`. If every point set `Y` contains at most `2 |Y|` of the twelve
slot sets, one point in each slot gives a system of pairs with every point in at most two of them
(Hall for the twelve slots against the twelve point copies `Fin 6 × Fin 2`). The parity of a column
is laid in its slots: every pair `{u, v}` with `u ∈ U c`, `v ∈ V c` passes. The law is exact:
the singleton slots `{s c}`, `{t c}` of an index cycle form satisfy the home inequality
(`card_slotHome_le_of_complementTwiceIndexCycle`), so `Nonempty (IndexPairSystem W)` iff some
slots satisfy it (`nonempty_indexPairSystem_iff_slots`).

## decide sites

The value laws `(2 : ZMod 2) = 0` and `∀ c : Fin 6, c ≠ c + 1`.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **A `2`-regular pair system is two permutations.** Six `2`-sets of `Fin 6`, every point in at
most two of them, are the pairs `{s c, t c}` of two permutations `s, t` with `s c ≠ t c`. -/
theorem exists_two_perms_of_pairs (F : Fin 6 → Finset (Fin 6)) (hcardF : ∀ c, (F c).card = 2)
    (hG : ∀ y, (univ.filter fun c => y ∈ F c).card ≤ 2) :
    ∃ s t : Equiv.Perm (Fin 6), ∀ c, s c ≠ t c ∧ F c = {s c, t c} := by
  classical
  have hall : ∀ S : Finset (Fin 6), S.card ≤ (S.biUnion F).card := by
    intro S
    have hdc := Finset.card_mul_le_card_mul (fun c x => x ∈ F c) (s := S) (t := S.biUnion F)
      (m := 2) (n := 2) ?_ ?_
    · omega
    · intro c hc
      rw [← hcardF c]
      apply card_le_card
      intro x hx
      rw [Finset.mem_bipartiteAbove]
      exact ⟨mem_biUnion.2 ⟨c, hc, hx⟩, hx⟩
    · intro x _
      refine le_trans (card_le_card ?_) (hG x)
      intro c hc
      rw [Finset.mem_bipartiteBelow] at hc
      rw [mem_filter]
      exact ⟨mem_univ _, hc.2⟩
  obtain ⟨f, hfinj, hfF⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective F).1 hall
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.1 hfinj
  have hother : ∀ c, ∃ y, (F c).erase (f c) = {y} := by
    intro c
    apply card_eq_one.1
    rw [card_erase_of_mem (hfF c), hcardF c]
  choose g hg using hother
  have hgF : ∀ c, g c ∈ F c ∧ g c ≠ f c := by
    intro c
    have hmem : g c ∈ (F c).erase (f c) := by
      rw [hg c]
      exact mem_singleton_self _
    exact ⟨mem_of_mem_erase hmem, ne_of_mem_erase hmem⟩
  have hginj : Function.Injective g := by
    intro c c' e
    by_contra hne
    obtain ⟨c'', hc''⟩ := hfbij.2 (g c)
    have h1 := hgF c
    have h2 := hgF c'
    have hc''F : g c ∈ F c'' := hc'' ▸ hfF c''
    have hne1 : c'' ≠ c := fun e' => h1.2 (by rw [← hc'', e'])
    have hne2 : c'' ≠ c' := fun e' => h2.2 (by rw [← e, ← hc'', e'])
    have hsub : ({c, c', c''} : Finset (Fin 6)) ⊆ univ.filter fun d => g c ∈ F d := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases hd with rfl | rfl | rfl
      · exact h1.1
      · exact e ▸ h2.1
      · exact hc''F
    have hcard3 : ({c, c', c''} : Finset (Fin 6)).card = 3 :=
      card_eq_three.2 ⟨c, c', c'', hne, Ne.symm hne1, Ne.symm hne2, rfl⟩
    have hle := (card_le_card hsub).trans (hG (g c))
    omega
  refine ⟨Equiv.ofBijective f hfbij, Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj),
    fun c => ⟨?_, ?_⟩⟩
  · simp only [Equiv.ofBijective_apply]
    exact Ne.symm (hgF c).2
  · simp only [Equiv.ofBijective_apply]
    rw [← hg c, insert_erase (hfF c)]

/-- An **index pair system** of `(e, e, J - I, J - I, W)`: a cyclic order `π`, the order `β` of
`W` and six index pairs `I c`, every point in at most two of them; the pair of a column avoids its
rest pair, the vector of a column `c ≠ 5` agrees on its rest pair and sums to `1 + W (β c) (π c)`
over its pair, the vector of column `5` separates its rest pair. -/
structure IndexPairSystem (W : Fin 6 → Fin 6 → ZMod 2) where
  π : Equiv.Perm (Fin 6)
  β : Equiv.Perm (Fin 6)
  I : Fin 6 → Finset (Fin 6)
  pair_card : ∀ c, (I c).card = 2
  deg_le : ∀ x, (univ.filter fun c => x ∈ I c).card ≤ 2
  rest : ∀ c, π c ∉ I c ∧ π (c + 1) ∉ I c
  agree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1))
  parity : ∀ c, c ≠ 5 → ∑ x ∈ I c, W (β c) x = 1 + W (β c) (π c)
  split : W (β 5) (π 5) ≠ W (β 5) (π 0)

/-- An index cycle form forgets the order of its index pairs (decide site: `(2 : ZMod 2) = 0`). -/
def ComplementTwiceIndexCycle.toIndexPairSystem {W : Fin 6 → Fin 6 → ZMod 2}
    (D : ComplementTwiceIndexCycle W) : IndexPairSystem W where
  π := D.π
  β := D.β
  I c := {D.s c, D.t c}
  pair_card c := card_pair (ne_of_nodup_four (D.nodup c)).1
  deg_le x := by
    have hsub : (univ.filter fun c => x ∈ ({D.s c, D.t c} : Finset (Fin 6))) ⊆
        {D.s.symm x, D.t.symm x} := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hc ⊢
      rcases hc with h | h
      · left
        rw [h, Equiv.symm_apply_apply]
      · right
        rw [h, Equiv.symm_apply_apply]
    exact (card_le_card hsub).trans card_le_two
  rest c := by
    obtain ⟨_, h2, h3, h4, h5, _⟩ := ne_of_nodup_four (D.nodup c)
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨⟨Ne.symm h2, Ne.symm h4⟩, ⟨Ne.symm h3, Ne.symm h5⟩⟩
  agree := D.agree
  parity c hc := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [sum_pair (ne_of_nodup_four (D.nodup c)).1]
    linear_combination D.odd c hc - W (D.β c) (D.π c) * h2
  split := D.split

/-- **An index pair system orders its pairs**: Hall gives the index orders `s, t` (decide sites:
`(2 : ZMod 2) = 0`, `∀ c : Fin 6, c ≠ c + 1`). -/
theorem IndexPairSystem.nonempty_complementTwiceIndexCycle {W : Fin 6 → Fin 6 → ZMod 2}
    (P : IndexPairSystem W) : Nonempty (ComplementTwiceIndexCycle W) := by
  obtain ⟨s, t, hst⟩ := exists_two_perms_of_pairs P.I P.pair_card P.deg_le
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hsucc : ∀ c : Fin 6, c ≠ c + 1 := by decide
  refine ⟨⟨P.π, s, t, P.β, fun c => ?_, P.agree, fun c hc => ?_, P.split⟩⟩
  · obtain ⟨hne, hI⟩ := hst c
    have hr := P.rest c
    rw [hI] at hr
    simp only [mem_insert, mem_singleton, not_or] at hr
    have hπ : P.π c ≠ P.π (c + 1) := fun e => hsucc c (P.π.injective e)
    exact nodup_four_of_ne hne (Ne.symm hr.1.1) (Ne.symm hr.2.1) (Ne.symm hr.1.2)
      (Ne.symm hr.2.2) hπ
  · obtain ⟨hne, hI⟩ := hst c
    have hp := P.parity c hc
    rw [hI, sum_pair hne] at hp
    linear_combination hp + W (P.β c) (P.π c) * h2

/-- **Index cycle forms are index pair systems**, for every `W`. -/
theorem nonempty_complementTwiceIndexCycle_iff_indexPairSystem (W : Fin 6 → Fin 6 → ZMod 2) :
    Nonempty (ComplementTwiceIndexCycle W) ↔ Nonempty (IndexPairSystem W) :=
  ⟨fun ⟨D⟩ => ⟨D.toIndexPairSystem⟩, fun ⟨P⟩ => P.nonempty_complementTwiceIndexCycle⟩

/-- **Cycle forms are index pair systems**, for every `W`. -/
theorem nonempty_complementTwiceCycle_iff_indexPairSystem (W : Fin 6 → Fin 6 → ZMod 2) :
    Nonempty (ComplementTwiceCycle W) ↔ Nonempty (IndexPairSystem W) :=
  (nonempty_complementTwiceCycle_iff W).trans
    (nonempty_complementTwiceIndexCycle_iff_indexPairSystem W)

/-- **An index pair system gives a tree-plus-one placement.** -/
theorem IndexPairSystem.treePlusOnePlaced {W : Fin 6 → Fin 6 → ZMod 2} (P : IndexPairSystem W) :
    TreePlusOnePlaced (twoWindowFrame complementBasis complementBasis W) := by
  obtain ⟨D⟩ := P.nonempty_complementTwiceIndexCycle
  exact treePlusOnePlaced_of_complementTwiceIndexCycle D

/-- **Index pair systems for all bases place every frame `(e, e, J - I, J - I, W)`.** -/
theorem treePlusOnePlaced_of_forall_indexPairSystem
    (h : ∀ W : Fin 6 → Fin 6 → ZMod 2, LinearIndependent (ZMod 2) W →
      Nonempty (IndexPairSystem W))
    (W : Fin 6 → Fin 6 → ZMod 2) (hW : LinearIndependent (ZMod 2) W) :
    TreePlusOnePlaced (twoWindowFrame complementBasis complementBasis W) := by
  obtain ⟨P⟩ := h W hW
  exact P.treePlusOnePlaced

/-- The basis `treeEdgeComplementBasis` has an index pair system. -/
theorem nonempty_indexPairSystem_treeEdgeComplementBasis :
    Nonempty (IndexPairSystem treeEdgeComplementBasis) :=
  ⟨treeEdgeComplementIndexCycle.toIndexPairSystem⟩

/-- The slot sets of two families: slot `(c, 0)` is `U c`, slot `(c, 1)` is `V c`. -/
def slotSet (U V : Fin 6 → Finset (Fin 6)) (σ : Fin 6 × Fin 2) : Finset (Fin 6) :=
  if σ.2 = 0 then U σ.1 else V σ.1

/-- **Slot law.** If every point set `Y` contains at most `2 |Y|` of the slot sets, there are
`u c ∈ U c`, `v c ∈ V c` with every point in at most two pairs `{u c, v c}` (Hall for the
slots against the point copies `Fin 6 × Fin 2`). -/
theorem exists_pairs_of_slots (U V : Fin 6 → Finset (Fin 6))
    (hhome : ∀ Y : Finset (Fin 6), (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card) :
    ∃ u v : Fin 6 → Fin 6, (∀ c, u c ∈ U c ∧ v c ∈ V c) ∧
      ∀ x, (univ.filter fun c => x ∈ ({u c, v c} : Finset (Fin 6))).card ≤ 2 := by
  classical
  set T : Fin 6 × Fin 2 → Finset (Fin 6 × Fin 2) := fun σ => slotSet U V σ ×ˢ univ with hT
  have hall : ∀ S : Finset (Fin 6 × Fin 2), S.card ≤ (S.biUnion T).card := by
    intro S
    have hB : S.biUnion T = (S.biUnion (slotSet U V)) ×ˢ univ := by
      ext ⟨x, i⟩
      simp [hT, mem_biUnion, mem_product]
    rw [hB, card_product, card_univ, Fintype.card_fin, mul_comm]
    refine (card_le_card ?_).trans (hhome _)
    intro σ hσ
    rw [mem_filter]
    exact ⟨mem_univ _, subset_biUnion_of_mem _ hσ⟩
  obtain ⟨f, hfinj, hfT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 hall
  have hmem : ∀ σ, (f σ).1 ∈ slotSet U V σ := by
    intro σ
    have h := hfT σ
    rw [hT, mem_product] at h
    exact h.1
  refine ⟨fun c => (f (c, 0)).1, fun c => (f (c, 1)).1, fun c => ⟨?_, ?_⟩, fun x => ?_⟩
  · simpa [slotSet] using hmem (c, 0)
  · simpa [slotSet] using hmem (c, 1)
  · set A := univ.filter fun c => x ∈ ({(f (c, 0)).1, (f (c, 1)).1} : Finset (Fin 6)) with hA
    let g : Fin 6 → Fin 2 := fun c => if (f (c, 0)).1 = x then (f (c, 0)).2 else (f (c, 1)).2
    have key : ∀ c ∈ A, ∃ j, f (c, j) = (x, g c) := by
      intro c hc
      rw [hA, mem_filter] at hc
      simp only [mem_insert, mem_singleton] at hc
      by_cases h0 : (f (c, 0)).1 = x
      · refine ⟨0, ?_⟩
        change f (c, 0) = (x, if (f (c, 0)).1 = x then (f (c, 0)).2 else (f (c, 1)).2)
        rw [if_pos h0]
        exact Prod.ext h0 rfl
      · refine ⟨1, ?_⟩
        have h1 : (f (c, 1)).1 = x := by
          rcases hc.2 with h | h
          · exact absurd h.symm h0
          · exact h.symm
        change f (c, 1) = (x, if (f (c, 0)).1 = x then (f (c, 0)).2 else (f (c, 1)).2)
        rw [if_neg h0]
        exact Prod.ext h1 rfl
    have hinj : Set.InjOn g A := by
      intro c hc c' hc' e
      obtain ⟨j, hj⟩ := key c hc
      obtain ⟨j', hj'⟩ := key c' hc'
      have hcc : f (c, j) = f (c', j') := by rw [hj, hj', e]
      exact (Prod.ext_iff.1 (hfinj hcc)).1
    have hle := card_le_card_of_injOn g (t := univ) (fun c _ => mem_coe.2 (mem_univ (g c))) hinj
    simpa using hle

/-- **Slot law for index pair systems.** Disjoint slots off the rest pairs whose cross pairs pass
the parity of their column, with the home inequality, give an index pair system. -/
theorem nonempty_indexPairSystem_of_slots {W : Fin 6 → Fin 6 → ZMod 2} (π β : Equiv.Perm (Fin 6))
    (U V : Fin 6 → Finset (Fin 6)) (hUV : ∀ c, Disjoint (U c) (V c))
    (hrest : ∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1))
    (hagree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1)))
    (hpar : ∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c, W (β c) u + W (β c) v = 1 + W (β c) (π c))
    (hsplit : W (β 5) (π 5) ≠ W (β 5) (π 0))
    (hhome : ∀ Y : Finset (Fin 6), (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card) :
    Nonempty (IndexPairSystem W) := by
  obtain ⟨u, v, huv, hdeg⟩ := exists_pairs_of_slots U V hhome
  have hne : ∀ c, u c ≠ v c := fun c e =>
    Finset.disjoint_left.1 (hUV c) (huv c).1 (by rw [e]; exact (huv c).2)
  refine ⟨⟨π, β, fun c => {u c, v c}, fun c => card_pair (hne c), hdeg, fun c => ?_, hagree,
    fun c hc => ?_, hsplit⟩⟩
  · have h1 := hrest c (u c) (mem_union_left _ (huv c).1)
    have h2 := hrest c (v c) (mem_union_right _ (huv c).2)
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨⟨Ne.symm h1.1, Ne.symm h2.1⟩, ⟨Ne.symm h1.2, Ne.symm h2.2⟩⟩
  · rw [sum_pair (hne c)]
    exact hpar c hc (u c) (huv c).1 (v c) (huv c).2

/-- **The singleton slots of an index cycle form satisfy the home inequality**: a point set `Y`
contains the slots `{s c}` for `c ∈ s⁻¹ Y` and `{t c}` for `c ∈ t⁻¹ Y`. -/
theorem card_slotHome_le_of_complementTwiceIndexCycle {W : Fin 6 → Fin 6 → ZMod 2}
    (D : ComplementTwiceIndexCycle W) (Y : Finset (Fin 6)) :
    (univ.filter fun σ => slotSet (fun c => {D.s c}) (fun c => {D.t c}) σ ⊆ Y).card ≤
      2 * Y.card := by
  classical
  have hsub : (univ.filter fun σ => slotSet (fun c => {D.s c}) (fun c => {D.t c}) σ ⊆ Y) ⊆
      (Y ×ˢ (univ : Finset (Fin 2))).image
        (fun p => (if p.2 = 0 then D.s.symm p.1 else D.t.symm p.1, p.2)) := by
    intro σ hσ
    obtain ⟨c, i⟩ := σ
    rw [mem_filter] at hσ
    rw [mem_image]
    by_cases hi : i = 0
    · subst hi
      have hc : D.s c ∈ Y := by
        have h := hσ.2
        simp only [slotSet, if_true, singleton_subset_iff] at h
        exact h
      exact ⟨(D.s c, 0), mem_product.2 ⟨hc, mem_univ _⟩, by simp⟩
    · have hc : D.t c ∈ Y := by
        have h := hσ.2
        simp only [slotSet, if_neg hi, singleton_subset_iff] at h
        exact h
      exact ⟨(D.t c, i), mem_product.2 ⟨hc, mem_univ _⟩, by simp [hi]⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]

/-- **The slot law is exact**: `W` has an index pair system iff some cyclic order, order of `W`
and slots satisfy the hypotheses of `nonempty_indexPairSystem_of_slots`. -/
theorem nonempty_indexPairSystem_iff_slots (W : Fin 6 → Fin 6 → ZMod 2) :
    Nonempty (IndexPairSystem W) ↔
      ∃ (π β : Equiv.Perm (Fin 6)) (U V : Fin 6 → Finset (Fin 6)),
        (∀ c, Disjoint (U c) (V c)) ∧ (∀ c x, x ∈ U c ∪ V c → x ≠ π c ∧ x ≠ π (c + 1)) ∧
        (∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1))) ∧
        (∀ c, c ≠ 5 → ∀ u ∈ U c, ∀ v ∈ V c, W (β c) u + W (β c) v = 1 + W (β c) (π c)) ∧
        W (β 5) (π 5) ≠ W (β 5) (π 0) ∧
        ∀ Y : Finset (Fin 6), (univ.filter fun σ => slotSet U V σ ⊆ Y).card ≤ 2 * Y.card := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨D⟩ := P.nonempty_complementTwiceIndexCycle
    have h2 : (2 : ZMod 2) = 0 := by decide
    refine ⟨D.π, D.β, fun c => {D.s c}, fun c => {D.t c}, fun c => ?_, fun c x hx => ?_, D.agree,
      fun c hc u hu v hv => ?_, D.split, card_slotHome_le_of_complementTwiceIndexCycle D⟩
    · exact disjoint_singleton.2 (ne_of_nodup_four (D.nodup c)).1
    · obtain ⟨_, h2', h3, h4, h5, _⟩ := ne_of_nodup_four (D.nodup c)
      rcases mem_union.1 hx with h | h
      · rw [mem_singleton.1 h]
        exact ⟨h2', h3⟩
      · rw [mem_singleton.1 h]
        exact ⟨h4, h5⟩
    · rw [mem_singleton.1 hu, mem_singleton.1 hv]
      linear_combination D.odd c hc - W (D.β c) (D.π c) * h2
  · rintro ⟨π, β, U, V, hUV, hrest, hagree, hpar, hsplit, hhome⟩
    exact nonempty_indexPairSystem_of_slots π β U V hUV hrest hagree hpar hsplit hhome

end RotaBinary
