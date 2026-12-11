import BipartiteThreeMoves.Basic

/-! # Union closure and the largest feasible sets -/

set_option autoImplicit false

namespace BipartiteThreeMoves

open Finset
open scoped symmDiff

universe u

section Iteration

variable {V : Type u} {f : Finset V → Finset V}

theorem iterate_subset (h : ∀ S, f S ⊆ S) (X : Finset V) (k : ℕ) : f^[k] X ⊆ X := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (h _).trans ih

theorem fixed_subset_iterate (h : ∀ S T, S ⊆ T → f S ⊆ f T) {Y X : Finset V} (hYX : Y ⊆ X)
    (hY : f Y = Y) (k : ℕ) : Y ⊆ f^[k] X := by
  induction k with
  | zero => exact hYX
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hY]
    exact h _ _ ih

/-- A strict round deletes a vertex, so the cardinality bounds stabilization. -/
theorem iterate_fixed (h : ∀ S, f S ⊆ S) (X : Finset V) (k : ℕ)
    (hk : X.card ≤ k) : f (f^[k] X) = f^[k] X := by
  induction k generalizing X with
  | zero =>
    have hX : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    rw [Function.iterate_zero_apply, hX]
    exact Finset.subset_empty.mp (h ∅)
  | succ k ih =>
    by_cases hf : f X = X
    · rw [Function.iterate_succ_apply, hf]
      rw [Function.iterate_fixed hf k, hf]
    · rw [Function.iterate_succ_apply]
      apply ih
      exact Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨h X, hf⟩)) hk)

end Iteration

variable {V : Type u} {G : SimpleGraph V} {R X Y Z P Q S : Finset V} {a b c u w : V}
  [DecidableEq V]

omit [DecidableEq V] in
/-- Growth from a nonempty set whose members are connected to one another. -/
theorem linked_of_base (hS : S.Nonempty) (hY : Pre G Y) (hSY : S ⊆ Y) (hYX : Y ⊆ X)
    (h : X ⊆ reach G X S) : Linked G X := by
  obtain ⟨s, hs⟩ := hS
  refine linked_of_hub (hYX (hSY hs)) fun x hx => ?_
  obtain ⟨t, ht, hw⟩ := mem_reach.mp (h hx)
  exact ((hY s (hSY hs) t (hSY ht)).mono hYX).trans hw

/-! ### Roof -/

theorem mem_roofRound {v : V} : v ∈ roofRound G R P Q u w X ↔ v ∈ X ∧
    v ∈ reach G ((P \ Q) ∪ X) (base P Q u w) ∧ v ∈ reach G ((Q \ P) ∪ X) {u, w} ∧
      ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ X := by
  classical
  simp only [roofRound, mem_filter]

theorem roofRound_subset : roofRound G R P Q u w X ⊆ X := fun _ h => (mem_roofRound.mp h).1

theorem roofRound_mono (h : X ⊆ Y) : roofRound G R P Q u w X ⊆ roofRound G R P Q u w Y := by
  intro v hv
  obtain ⟨h1, h2, h3, h4⟩ := mem_roofRound.mp hv
  exact mem_roofRound.mpr ⟨h h1, reach_mono (union_subset_union Subset.rfl h) h2,
    reach_mono (union_subset_union Subset.rfl h) h3,
    fun y a b c => union_subset_union Subset.rfl h (h4 y a b c)⟩

theorem Roof.base_subset (h : Roof G R P Q u w X) : base P Q u w ⊆ (P \ Q) ∪ X := by
  obtain ⟨-, -, hu, hw, -, -, -⟩ := h
  intro v hv
  simp only [base, mem_sdiff, mem_union, mem_insert, mem_singleton] at hv hu hw ⊢
  rcases hv with ⟨h | rfl | rfl, h'⟩ <;> tauto

theorem Roof.fixed (h : Roof G R P Q u w X) : roofRound G R P Q u w X = X := by
  refine Subset.antisymm roofRound_subset fun v hv => mem_roofRound.mpr ⟨hv, ?_, ?_, ?_⟩
  · have hb := h.base_subset
    obtain ⟨-, -, -, -, -, hl, s, hs⟩ := h
    exact mem_reach.mpr ⟨s, hs, hl.within (hb hs) (mem_union_right _ hv)⟩
  · exact h.2.2.2.2.1 (mem_union_right _ hv)
  · exact fun y he h1 h2 => h.2.1 v y he h1 h2 (mem_union_right _ hv)

/-- A fixed set that contains a feasible set is feasible. -/
theorem Roof.grow (hP : IsUp G R P) (hQ : IsUp G R Q) (h : Roof G R P Q u w X) (hXY : X ⊆ Y)
    (hd : Disjoint Y (P ∪ Q)) (hf : roofRound G R P Q u w Y = Y) : Roof G R P Q u w Y := by
  have hY : ∀ v ∈ Y, v ∈ reach G ((P \ Q) ∪ Y) (base P Q u w) ∧
      v ∈ reach G ((Q \ P) ∪ Y) {u, w} ∧
        ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ Y := by
    intro v hv
    rw [← hf] at hv
    exact (mem_roofRound.mp hv).2
  have hb := h.base_subset
  obtain ⟨-, -, hu, hw, hcov, hl, hne⟩ := h
  have hA : (Q \ P) ∪ X ⊆ (Q \ P) ∪ Y := union_subset_union Subset.rfl hXY
  have hB : (P \ Q) ∪ X ⊆ (P \ Q) ∪ Y := union_subset_union Subset.rfl hXY
  refine ⟨hd, ?_, hA hu, hA hw, ?_, ?_, hne⟩
  · intro a b he h1 h2 ha
    rcases mem_union.mp ha with ha | ha
    · exact mem_union_left _ ((hP.union hQ) a b he h1 h2 ha)
    · exact (hY a ha).2.2 b he h1 h2
  · intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact reach_mono hA (hcov (mem_union_left _ hv))
    · exact (hY v hv).2.1
  · refine linked_of_base hne (linked_iff.mp hl).2 hb hB fun v hv => ?_
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨s, hs⟩ := hne
      exact mem_reach.mpr ⟨s, hs, (hl.within (hb hs) (mem_union_left _ hv)).mono hB⟩
    · exact (hY v hv).1

theorem Roof.union (hP : IsUp G R P) (hQ : IsUp G R Q) (hX : Roof G R P Q u w X)
    (hY : Roof G R P Q u w Y) : Roof G R P Q u w (X ∪ Y) := by
  refine hX.grow hP hQ subset_union_left (disjoint_union_left.mpr ⟨hX.1, hY.1⟩) ?_
  refine Subset.antisymm roofRound_subset (union_subset ?_ ?_)
  · conv_lhs => rw [← hX.fixed]
    exact roofRound_mono subset_union_left
  · conv_lhs => rw [← hY.fixed]
    exact roofRound_mono subset_union_right

/-! ### Zigzag -/

theorem mem_zigzagRound {v : V} : v ∈ zigzagRound G R P Q u w X ↔ v ∈ X ∧
    v ∈ reach G (core G P Q u w X) (base P Q u w) ∧
    (v ∈ P → v ∈ downPart G P Q w X ∧
      ∀ y ∈ P ∩ Q, G.Adj y v → y ∉ R → v ∈ R → y ∈ X) ∧
    (v ∉ P → v ∈ upPart G P Q u X ∧ ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ X) := by
  classical
  simp only [zigzagRound, mem_filter]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases h : v ∈ P <;> simp [h]

theorem zigzagRound_subset : zigzagRound G R P Q u w X ⊆ X :=
  fun _ h => (mem_zigzagRound.mp h).1

theorem upPart_mono (h : X ⊆ Y) : upPart G P Q u X ⊆ upPart G P Q u Y :=
  reach_mono (union_subset_union Subset.rfl (sdiff_subset_sdiff h Subset.rfl))

theorem downPart_mono (h : X ⊆ Y) : downPart G P Q w X ⊆ downPart G P Q w Y :=
  reach_mono (union_subset_union Subset.rfl (inter_subset_inter h Subset.rfl))

theorem core_mono (h : X ⊆ Y) : core G P Q u w X ⊆ core G P Q u w Y :=
  union_subset_union (union_subset_union Subset.rfl h)
    (inter_subset_inter (inter_subset_inter Subset.rfl (upPart_mono h)) (downPart_mono h))

theorem zigzagRound_mono (h : X ⊆ Y) :
    zigzagRound G R P Q u w X ⊆ zigzagRound G R P Q u w Y := by
  intro v hv
  obtain ⟨h1, h2, h3, h4⟩ := mem_zigzagRound.mp hv
  exact mem_zigzagRound.mpr ⟨h h1, reach_mono (core_mono h) h2,
    fun hP => ⟨downPart_mono h (h3 hP).1, fun y a b c d => h ((h3 hP).2 y a b c d)⟩,
    fun hP => ⟨upPart_mono h (h4 hP).1,
      fun y a b c => union_subset_union Subset.rfl h ((h4 hP).2 y a b c)⟩⟩

theorem Zigzag.base_subset (h : Zigzag G R P Q u w X) : base P Q u w ⊆ core G P Q u w X := by
  obtain ⟨-, -, -, hu, hw, -, -, -, -, -⟩ := h
  intro v hv
  simp only [base, core, mem_sdiff, mem_union, mem_insert, mem_singleton, mem_inter] at hv hu hw ⊢
  rcases hv with ⟨h | rfl | rfl, h'⟩ <;> tauto

theorem Zigzag.fixed (h : Zigzag G R P Q u w X) : zigzagRound G R P Q u w X = X := by
  refine Subset.antisymm zigzagRound_subset fun v hv => mem_zigzagRound.mpr
    ⟨hv, ?_, fun hvP => ⟨?_, ?_⟩, fun hvP => ⟨?_, ?_⟩⟩
  · have hb := h.base_subset
    obtain ⟨-, -, -, -, -, -, -, -, hl, s, hs⟩ := h
    exact mem_reach.mpr ⟨s, hs, hl.within (hb hs) (mem_union_left _ (mem_union_right _ hv))⟩
  · exact h.2.2.2.2.2.2.1 (mem_inter.mpr ⟨hv, hvP⟩)
  · intro y hy he h1 h2
    by_contra hn
    exact (mem_sdiff.mp (h.2.2.1 y v he h1 h2 (mem_sdiff.mpr ⟨hy, hn⟩))).2 hv
  · exact h.2.2.2.2.2.1 (mem_sdiff.mpr ⟨hv, hvP⟩)
  · exact fun y he h1 h2 => h.2.1 v y he h1 h2 (mem_union_right _ hv)

theorem Zigzag.grow (hP : IsUp G R P) (hQ : IsUp G R Q) (h : Zigzag G R P Q u w X) (hXY : X ⊆ Y)
    (hd : Disjoint Y (P ∆ Q)) (hf : zigzagRound G R P Q u w Y = Y) : Zigzag G R P Q u w Y := by
  have hY : ∀ v ∈ Y, v ∈ reach G (core G P Q u w Y) (base P Q u w) ∧
      (v ∈ P → v ∈ downPart G P Q w Y ∧
        ∀ y ∈ P ∩ Q, G.Adj y v → y ∉ R → v ∈ R → y ∈ Y) ∧
      (v ∉ P → v ∈ upPart G P Q u Y ∧
        ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ Y) := by
    intro v hv
    rw [← hf] at hv
    exact (mem_zigzagRound.mp hv).2
  have hb := h.base_subset
  obtain ⟨-, -, -, hu, hw, -, -, hcov, hl, hne⟩ := h
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hne⟩
  · intro a b he h1 h2 ha
    rcases mem_union.mp ha with ha | ha
    · exact mem_union_left _ ((hP.union hQ) a b he h1 h2 ha)
    · by_cases haP : a ∈ P
      · exact mem_union_left _ (mem_union_left _ (hP a b he h1 h2 haP))
      · exact ((hY a ha).2.2 haP).2 b he h1 h2
  · intro a b he h1 h2 ha
    obtain ⟨ha, hn⟩ := mem_sdiff.mp ha
    have hbPQ := (hP.inter hQ) a b he h1 h2 ha
    exact mem_sdiff.mpr ⟨hbPQ, fun hbY =>
      hn (((hY b hbY).2.1 (mem_inter.mp hbPQ).1).2 a ha he h1 h2)⟩
  · exact union_subset_union Subset.rfl (sdiff_subset_sdiff hXY Subset.rfl) hu
  · exact union_subset_union Subset.rfl (inter_subset_inter hXY Subset.rfl) hw
  · exact fun v hv => ((hY v (mem_sdiff.mp hv).1).2.2 (mem_sdiff.mp hv).2).1
  · exact fun v hv => ((hY v (mem_inter.mp hv).1).2.1 (mem_inter.mp hv).2).1
  · exact hcov.trans (union_subset_union (upPart_mono hXY) (downPart_mono hXY))
  · refine linked_of_base hne (linked_iff.mp hl).2 hb (core_mono hXY) fun v hv => ?_
    have old : ∀ x ∈ core G P Q u w X, x ∈ reach G (core G P Q u w Y) (base P Q u w) := by
      intro x hx
      obtain ⟨s, hs⟩ := hne
      exact mem_reach.mpr ⟨s, hs, (hl.within (hb hs) hx).mono (core_mono hXY)⟩
    have fromY : ∀ z ∈ Y, z ∈ reach G (core G P Q u w Y) (base P Q u w) := fun z hz => (hY z hz).1
    have carry : ∀ z, Within G (core G P Q u w Y) v z →
        z ∈ reach G (core G P Q u w Y) (base P Q u w) →
        v ∈ reach G (core G P Q u w Y) (base P Q u w) := by
      intro z hz hr
      obtain ⟨s, hs, h⟩ := mem_reach.mp hr
      exact mem_reach.mpr ⟨s, hs, h.trans hz.symm⟩
    rcases mem_union.mp hv with hv' | hv'
    · rcases mem_union.mp hv' with hv' | hv'
      · exact old v (mem_union_left _ (mem_union_left _ hv'))
      · exact fromY v hv'
    · obtain ⟨h1, h3⟩ := mem_inter.mp hv'
      obtain ⟨h1, h2⟩ := mem_inter.mp h1
      rcases exit_up h1 h2 h3 with ⟨z, hz, h⟩ | hwu
      · exact carry z h (fromY z hz)
      rcases exit_down h1 h2 h3 with ⟨z, hz, h⟩ | hww
      · exact carry z h (fromY z hz)
      refine old v (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨h1, ?_⟩, ?_⟩))
      · exact mem_reach_singleton.mpr (hwu.symm.mono subset_union_left)
      · exact mem_reach_singleton.mpr (hww.symm.mono subset_union_left)

theorem Zigzag.union (hP : IsUp G R P) (hQ : IsUp G R Q) (hX : Zigzag G R P Q u w X)
    (hY : Zigzag G R P Q u w Y) : Zigzag G R P Q u w (X ∪ Y) := by
  refine hX.grow hP hQ subset_union_left (disjoint_union_left.mpr ⟨hX.1, hY.1⟩) ?_
  refine Subset.antisymm zigzagRound_subset (union_subset ?_ ?_)
  · conv_lhs => rw [← hX.fixed]
    exact zigzagRound_mono subset_union_left
  · conv_lhs => rw [← hY.fixed]
    exact zigzagRound_mono subset_union_right

section Finite

variable [Fintype V]

theorem roofLargest_fixed :
    roofRound G R P Q u w (roofLargest G R P Q u w) = roofLargest G R P Q u w :=
  iterate_fixed (fun _ => roofRound_subset) _ _ (card_le_univ _)

theorem roofLargest_disjoint : Disjoint (roofLargest G R P Q u w) (P ∪ Q) :=
  disjoint_left.mpr fun _ hv => mem_compl.mp (iterate_subset (fun _ => roofRound_subset) _ _ hv)

theorem Roof.subset_largest (h : Roof G R P Q u w X) : X ⊆ roofLargest G R P Q u w :=
  fixed_subset_iterate (fun _ _ => roofRound_mono)
    (fun _ hv => mem_compl.mpr (disjoint_left.mp h.1 hv)) h.fixed _

theorem Roof.largest (hP : IsUp G R P) (hQ : IsUp G R Q) (h : Roof G R P Q u w X) :
    Roof G R P Q u w (roofLargest G R P Q u w) :=
  h.grow hP hQ h.subset_largest roofLargest_disjoint roofLargest_fixed

theorem zigzagLargest_fixed :
    zigzagRound G R P Q u w (zigzagLargest G R P Q u w) = zigzagLargest G R P Q u w :=
  iterate_fixed (fun _ => zigzagRound_subset) _ _ (card_le_univ _)

theorem zigzagLargest_disjoint : Disjoint (zigzagLargest G R P Q u w) (P ∆ Q) :=
  disjoint_left.mpr fun _ hv => mem_compl.mp (iterate_subset (fun _ => zigzagRound_subset) _ _ hv)

theorem Zigzag.subset_largest (h : Zigzag G R P Q u w X) : X ⊆ zigzagLargest G R P Q u w :=
  fixed_subset_iterate (fun _ _ => zigzagRound_mono)
    (fun _ hv => mem_compl.mpr (disjoint_left.mp h.1 hv)) h.fixed _

theorem Zigzag.largest (hP : IsUp G R P) (hQ : IsUp G R Q) (h : Zigzag G R P Q u w X) :
    Zigzag G R P Q u w (zigzagLargest G R P Q u w) :=
  h.grow hP hQ h.subset_largest zigzagLargest_disjoint zigzagLargest_fixed

/-- The feasible sets are closed under union and the rounds end at the greatest of them. -/
theorem greatest : StatementGreatest.{u} := by
  intro V _ _ G R P Q hP hQ u w
  refine ⟨⟨fun X hX Y hY => Roof.union hP hQ hX hY, ?_, roofLargest_fixed⟩,
    ⟨fun X hX Y hY => Zigzag.union hP hQ hX hY, ?_, zigzagLargest_fixed⟩⟩
  · rintro ⟨X, hX⟩
    exact ⟨Roof.largest hP hQ hX, fun Y hY => Roof.subset_largest hY⟩
  · rintro ⟨X, hX⟩
    exact ⟨Zigzag.largest hP hQ hX, fun Y hY => Zigzag.subset_largest hY⟩

end Finite

end BipartiteThreeMoves
