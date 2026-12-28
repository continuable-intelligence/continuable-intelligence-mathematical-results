import RotaBinary.CycleFormPlacement

/-!
# Index cycle forms of the frame (e, e, J - I, J - I, W)

A cycle form of `(e, e, J - I, J - I, W)` (`ComplementTwiceCycle W`) carries a cyclic order `π`, the
unit orders `a, b`, the index orders `s, t`, the order `β` of `W` and a point `k`. Only `π`, `s`,
`t` and `β` carry information (`ComplementTwiceIndexCycle W`).

**The unit rows never obstruct** (`exists_two_perms_of_four_perms`): for four permutations
`p, q, r, u` of `Fin 6` whose values are distinct in every column, the bipartite graph joining a
column `c` to the two points off `p c, q c, r c, u c` is `2`-regular on both sides. Every point is
taken by four distinct columns, one for each permutation, so it is free in exactly two columns. By
double counting every set `S` of columns has at least `|S|` free points, Hall's theorem gives an
injective choice `a c` of a free point, and the other free point `b c` is again a permutation: a
point free in two columns `c ≠ c'` as `b c = b c'` would be the value `a c''` of a third column.

**The point `k` is determined**: `W (β 5)` separates `π 5` and `π 0`, so exactly one of them
completes `s 5, t 5` to an even reading.

Hence `Nonempty (ComplementTwiceCycle W) ↔ Nonempty (ComplementTwiceIndexCycle W)` for every `W`
(`nonempty_complementTwiceCycle_iff`), and an index cycle form places the frame in the tree-plus-one
form (`treePlusOnePlaced_of_complementTwiceIndexCycle`).

**Odd-set form of a path column** (`agree_and_odd_iff`): `w` agrees on `x, y` and reads `1` on
`s, t, x` iff `w` is odd on `{s, t, x}` and on `{s, t, y}`.

**A basis of least freedom** (`treeEdgeComplementBasis`): an edge complement `J - e_u - e_v` on a
path column leaves exactly two index pairs, the least positive number, and a basis holds at most
five of them; the five edge complements of the tree `01, 02, 03, 34, 45` with `e_1 + e_2 + e_5`
form a basis (`treeEdgeComplementBasis_linearIndependent`) with an index cycle form
(`treeEdgeComplementIndexCycle`), so its frame is tree-plus-one placed
(`treeEdgeComplement_treePlusOnePlaced`).

## decide sites

The value laws `∀ x y z : ZMod 2, y ≠ z → x + y = 0 ∨ x + z = 0`,
`∀ a b c d : ZMod 2, (c = d ∧ a + b + c = 1) ↔ (a + b + c = 1 ∧ a + b + d = 1)` and
`(2 : ZMod 2) = 0`; for the fixed index cycle form `treeEdgeComplementIndexCycle`: the inverse
laws of four fixed permutations, the distinctness of the four points of each of its six columns, its
agreement, parity and separation conditions.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- Four distinct points, as six inequalities. -/
theorem ne_of_nodup_four {p q r u : Fin 6} (h : [p, q, r, u].Nodup) :
    p ≠ q ∧ p ≠ r ∧ p ≠ u ∧ q ≠ r ∧ q ≠ u ∧ r ≠ u := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at h
  tauto

/-- Six inequalities give four distinct points. -/
theorem nodup_four_of_ne {p q r u : Fin 6} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ u) (h4 : q ≠ r)
    (h5 : q ≠ u) (h6 : r ≠ u) : [p, q, r, u].Nodup := by
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6]

/-- **Latin completion by two permutations.** Four permutations of `Fin 6` with distinct values in
every column extend to six: the two free points of every column are the values of two
permutations `a`, `b`. -/
theorem exists_two_perms_of_four_perms (p q r u : Equiv.Perm (Fin 6))
    (h : ∀ c, [p c, q c, r c, u c].Nodup) :
    ∃ a b : Equiv.Perm (Fin 6), ∀ c, [a c, b c, p c, q c, r c, u c].Nodup := by
  classical
  set F : Fin 6 → Finset (Fin 6) := fun c => ([p c, q c, r c, u c].toFinset)ᶜ with hF
  have hmemF : ∀ c x, x ∈ F c ↔ x ≠ p c ∧ x ≠ q c ∧ x ≠ r c ∧ x ≠ u c := by
    intro c x
    simp [hF]
  have hcardF : ∀ c, (F c).card = 2 := by
    intro c
    change ([p c, q c, r c, u c].toFinset)ᶜ.card = 2
    rw [card_compl, List.toFinset_card_of_nodup (h c)]
    simp
  have hsymm : ∀ y, [p.symm y, q.symm y, r.symm y, u.symm y].Nodup := by
    have key : ∀ f g : Equiv.Perm (Fin 6), (∀ c, f c ≠ g c) → ∀ y, f.symm y ≠ g.symm y :=
      fun f g hfg y e => hfg (f.symm y) (by rw [Equiv.apply_symm_apply, e, Equiv.apply_symm_apply])
    intro y
    exact nodup_four_of_ne (key p q (fun c => (ne_of_nodup_four (h c)).1) y)
      (key p r (fun c => (ne_of_nodup_four (h c)).2.1) y)
      (key p u (fun c => (ne_of_nodup_four (h c)).2.2.1) y)
      (key q r (fun c => (ne_of_nodup_four (h c)).2.2.2.1) y)
      (key q u (fun c => (ne_of_nodup_four (h c)).2.2.2.2.1) y)
      (key r u (fun c => (ne_of_nodup_four (h c)).2.2.2.2.2) y)
  have hG : ∀ y, (univ.filter fun c => y ∈ F c).card ≤ 2 := by
    intro y
    have hsub : (univ.filter fun c => y ∈ F c) ⊆
        ([p.symm y, q.symm y, r.symm y, u.symm y].toFinset)ᶜ := by
      intro c hc
      rw [mem_filter] at hc
      obtain ⟨h1, h2, h3, h4⟩ := (hmemF c y).1 hc.2
      rw [mem_compl, List.mem_toFinset]
      intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with e | e | e | e
      · exact h1 (by rw [e, Equiv.apply_symm_apply])
      · exact h2 (by rw [e, Equiv.apply_symm_apply])
      · exact h3 (by rw [e, Equiv.apply_symm_apply])
      · exact h4 (by rw [e, Equiv.apply_symm_apply])
    refine (card_le_card hsub).trans ?_
    rw [card_compl, List.toFinset_card_of_nodup (hsymm y)]
    simp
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
    fun c => ?_⟩
  simp only [Equiv.ofBijective_apply]
  obtain ⟨f1, f2, f3, f4⟩ := (hmemF c (f c)).1 (hfF c)
  obtain ⟨g1, g2, g3, g4⟩ := (hmemF c (g c)).1 (hgF c).1
  have hfg : f c ≠ g c := Ne.symm (hgF c).2
  exact List.nodup_cons.2 ⟨by simp [hfg, f1, f2, f3, f4],
    List.nodup_cons.2 ⟨by simp [g1, g2, g3, g4], h c⟩⟩

/-- An **index cycle form** of `(e, e, J - I, J - I, W)`: a cyclic order `π`, the index orders
`s, t` and the order `β` of `W`; the index pair of every column avoids its rest pair, the vector of
a column `c ≠ 5` agrees on its rest pair and reads `1` on `s c, t c, π c`, the vector of column `5`
separates its rest pair. -/
structure ComplementTwiceIndexCycle (W : Fin 6 → Fin 6 → ZMod 2) where
  π : Equiv.Perm (Fin 6)
  s : Equiv.Perm (Fin 6)
  t : Equiv.Perm (Fin 6)
  β : Equiv.Perm (Fin 6)
  nodup : ∀ c, [s c, t c, π c, π (c + 1)].Nodup
  agree : ∀ c, c ≠ 5 → W (β c) (π c) = W (β c) (π (c + 1))
  odd : ∀ c, c ≠ 5 → W (β c) (s c) + W (β c) (t c) + W (β c) (π c) = 1
  split : W (β 5) (π 5) ≠ W (β 5) (π 0)

/-- A cycle form forgets its unit orders and its point `k`. -/
def ComplementTwiceCycle.toIndexCycle {W : Fin 6 → Fin 6 → ZMod 2} (C : ComplementTwiceCycle W) :
    ComplementTwiceIndexCycle W where
  π := C.π
  s := C.s
  t := C.t
  β := C.β
  nodup c := (List.nodup_cons.1 (List.nodup_cons.1 (C.nodup c)).2).2
  agree := C.agree
  odd := C.odd
  split := C.split

/-- **An index cycle form extends to a cycle form**: the unit orders by Latin completion, the point
`k` by the separation of the last rest pair (decide site: a value law of `ZMod 2`). -/
theorem ComplementTwiceIndexCycle.nonempty_complementTwiceCycle {W : Fin 6 → Fin 6 → ZMod 2}
    (D : ComplementTwiceIndexCycle W) : Nonempty (ComplementTwiceCycle W) := by
  obtain ⟨a, b, hab⟩ :=
    exists_two_perms_of_four_perms D.s D.t D.π ((Equiv.addRight 1).trans D.π) fun c => D.nodup c
  have step : ∀ x y z : ZMod 2, y ≠ z → x + y = 0 ∨ x + z = 0 := by decide
  have hk : ∃ k, (k = D.π 5 ∨ k = D.π 0) ∧
      W (D.β 5) (D.s 5) + W (D.β 5) (D.t 5) + W (D.β 5) k = 0 := by
    rcases step (W (D.β 5) (D.s 5) + W (D.β 5) (D.t 5)) _ _ D.split with h0 | h0
    · exact ⟨D.π 5, Or.inl rfl, h0⟩
    · exact ⟨D.π 0, Or.inr rfl, h0⟩
  obtain ⟨k, hrest, heven⟩ := hk
  exact ⟨⟨D.π, a, b, D.s, D.t, D.β, k, fun c => hab c, D.agree, D.odd, D.split, hrest, heven⟩⟩

/-- **The unit rows never obstruct a cycle form**: a cycle form exists iff an index cycle form
exists, for every `W`. -/
theorem nonempty_complementTwiceCycle_iff (W : Fin 6 → Fin 6 → ZMod 2) :
    Nonempty (ComplementTwiceCycle W) ↔ Nonempty (ComplementTwiceIndexCycle W) :=
  ⟨fun ⟨C⟩ => ⟨C.toIndexCycle⟩, fun ⟨D⟩ => D.nonempty_complementTwiceCycle⟩

/-- **An index cycle form gives a tree-plus-one placement.** -/
theorem treePlusOnePlaced_of_complementTwiceIndexCycle {W : Fin 6 → Fin 6 → ZMod 2}
    (D : ComplementTwiceIndexCycle W) :
    TreePlusOnePlaced (twoWindowFrame complementBasis complementBasis W) := by
  obtain ⟨C⟩ := D.nonempty_complementTwiceCycle
  exact treePlusOnePlaced_of_complementTwiceCycle C

/-- **Odd-set form of a path column**: `w` agrees on `x, y` and reads `1` on `s, t, x` iff `w` is
odd on `{s, t, x}` and on `{s, t, y}` (decide site: a value law of `ZMod 2`). -/
theorem agree_and_odd_iff (w : Fin 6 → ZMod 2) (s t x y : Fin 6) :
    (w x = w y ∧ w s + w t + w x = 1) ↔ (w s + w t + w x = 1 ∧ w s + w t + w y = 1) := by
  have key : ∀ a b c d : ZMod 2, (c = d ∧ a + b + c = 1) ↔ (a + b + c = 1 ∧ a + b + d = 1) := by
    decide
  exact key (w s) (w t) (w x) (w y)


/-- The basis of the five edge complements `J - e_u - e_v` of the tree with edges
`01, 02, 03, 34, 45` and the leaf triple `e_1 + e_2 + e_5`. An edge complement on a path column
of a cycle form leaves exactly two index pairs, the least positive number any vector leaves, and
five is the most a basis holds. -/
def treeEdgeComplementBasis : Fin 6 → Fin 6 → ZMod 2 :=
  ![![0, 0, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 1], ![0, 1, 1, 0, 1, 1], ![1, 1, 1, 0, 0, 1],
    ![1, 1, 1, 1, 0, 0], ![0, 1, 1, 0, 0, 1]]

/-- The edge complements of the tree `01, 02, 03, 34, 45` with `e_1 + e_2 + e_5` form a basis: the
six coordinates of a dependence are six linear equations whose only solution is zero. -/
theorem treeEdgeComplementBasis_linearIndependent :
    LinearIndependent (ZMod 2) treeEdgeComplementBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ j, ∑ k, g k * treeEdgeComplementBasis k j = 0 := fun j => by
    simpa [Finset.sum_apply] using congrFun hg j
  have e0 : g 3 + g 4 = 0 := by simpa [Fin.sum_univ_six, treeEdgeComplementBasis] using ev 0
  have e1 : g 1 + g 2 + g 3 + g 4 + g 5 = 0 := by
    simpa [Fin.sum_univ_six, treeEdgeComplementBasis] using ev 1
  have e2 : g 0 + g 2 + g 3 + g 4 + g 5 = 0 := by
    simpa [Fin.sum_univ_six, treeEdgeComplementBasis] using ev 2
  have e3 : g 0 + g 1 + g 4 = 0 := by simpa [Fin.sum_univ_six, treeEdgeComplementBasis] using ev 3
  have e4 : g 0 + g 1 + g 2 = 0 := by simpa [Fin.sum_univ_six, treeEdgeComplementBasis] using ev 4
  have e5 : g 0 + g 1 + g 2 + g 3 + g 5 = 0 := by
    simpa [Fin.sum_univ_six, treeEdgeComplementBasis] using ev 5
  have h2 : (2 : ZMod 2) = 0 := by decide
  have g4 : g 4 = 0 := by
    linear_combination e1 + e2 + e3 - (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) * h2
  have g3 : g 3 = 0 := by linear_combination e0 - g4
  have g5 : g 5 = 0 := by linear_combination e4 + e5 - (g 0 + g 1 + g 2) * h2 - g3
  have g2 : g 2 = 0 := by
    linear_combination e1 + e2 + e4 - (g 0 + g 1 + g 2 + g 3 + g 4 + g 5) * h2
  have g1 : g 1 = 0 := by linear_combination e1 - g2 - g3 - g4 - g5
  have g0 : g 0 = 0 := by linear_combination e3 - g1 - g4
  intro k
  fin_cases k
  exacts [g0, g1, g2, g3, g4, g5]

/-- The index cycle form of `(e, e, J - I, J - I, treeEdgeComplementBasis)` on the order
`0, 1, 4, 3, 2, 5`: index pairs `25, 35, 02, 01, 14, 34` (one `6`-cycle `0 2 5 3 4 1`), vectors
`J - e_3 - e_4, J - e_0 - e_2, e_1 + e_2 + e_5, J - e_0 - e_1, J - e_0 - e_3, J - e_4 - e_5`
(decide sites). -/
def treeEdgeComplementIndexCycle : ComplementTwiceIndexCycle treeEdgeComplementBasis where
  π := ⟨![0, 1, 4, 3, 2, 5], ![0, 1, 4, 3, 2, 5], by decide, by decide⟩
  s := ⟨![2, 5, 0, 1, 4, 3], ![2, 3, 0, 5, 4, 1], by decide, by decide⟩
  t := ⟨![5, 3, 2, 0, 1, 4], ![3, 4, 2, 1, 5, 0], by decide, by decide⟩
  β := ⟨![3, 1, 5, 0, 2, 4], ![3, 1, 4, 0, 5, 2], by decide, by decide⟩
  nodup := by decide
  agree := by decide
  odd := by decide
  split := by decide

/-- **The frame `(e, e, J - I, J - I, treeEdgeComplementBasis)` is tree-plus-one placed.** -/
theorem treeEdgeComplement_treePlusOnePlaced :
    TreePlusOnePlaced (twoWindowFrame complementBasis complementBasis treeEdgeComplementBasis) :=
  treePlusOnePlaced_of_complementTwiceIndexCycle treeEdgeComplementIndexCycle

end RotaBinary
