import BipartiteThreeMoves.Basic

/-! # Routes and feasible sets

Every lazy route of three steps gives a feasible set of one of the tests, and conversely. -/

set_option autoImplicit false

namespace BipartiteThreeMoves

open Finset
open scoped symmDiff

universe u

variable {V : Type u} {G : SimpleGraph V} {R X Y Z P Q S U L : Finset V} {a b c u w : V}
  [DecidableEq V]

/-! ### Three steps up -/

theorem interval_of_up (h₁ : Up G P Y) (h₂ : Up G Y Z) (h₃ : Up G Z Q) :
    P = Q ∨ IntervalTest G P Q := by
  have hPQ : P ⊆ Q := h₁.1.trans (h₂.1.trans h₃.1)
  by_cases hD : (Q \ P).Nonempty
  · right
    obtain ⟨d, hd⟩ := hD
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Q \ P, (Y \ P).Nonempty → u ∈ Y \ P := by
      by_cases h : (Y \ P).Nonempty
      · obtain ⟨u, hu⟩ := h
        exact ⟨u, sdiff_subset_sdiff (h₂.1.trans h₃.1) Subset.rfl hu, fun _ => hu⟩
      · exact ⟨d, hd, fun h' => (h h').elim⟩
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ Q \ P, (Z \ Y).Nonempty → w ∈ Z \ Y := by
      by_cases h : (Z \ Y).Nonempty
      · obtain ⟨w, hw⟩ := h
        exact ⟨w, sdiff_subset_sdiff h₃.1 h₁.1 hw, fun _ => hw⟩
      · exact ⟨d, hd, fun h' => (h h').elim⟩
    have key : ∀ x ∈ (Q \ P) \ reach G (Q \ P) {u, w}, x ∈ Q \ Z := by
      intro x hx
      obtain ⟨hxD, hxr⟩ := mem_sdiff.mp hx
      obtain ⟨hxQ, hxP⟩ := mem_sdiff.mp hxD
      refine mem_sdiff.mpr ⟨hxQ, fun hxZ => hxr ?_⟩
      by_cases hxY : x ∈ Y
      · have hx' : x ∈ Y \ P := mem_sdiff.mpr ⟨hxY, hxP⟩
        exact mem_reach.mpr ⟨u, by simp, (h₁.2 u (hu' ⟨x, hx'⟩) x hx').mono
          (sdiff_subset_sdiff (h₂.1.trans h₃.1) Subset.rfl)⟩
      · have hx' : x ∈ Z \ Y := mem_sdiff.mpr ⟨hxZ, hxY⟩
        exact mem_reach.mpr ⟨w, by simp, (h₂.2 w (hw' ⟨x, hx'⟩) x hx').mono
          (sdiff_subset_sdiff h₃.1 h₁.1)⟩
    exact ⟨hPQ, u, hu, w, hw, fun x hx y hy => mem_reach_singleton.mpr
      ((h₃.2 x (key x hx) y (key y hy)).mono (sdiff_subset_sdiff Subset.rfl (h₁.1.trans h₂.1)))⟩
  · left
    exact Subset.antisymm hPQ (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hD))

/-- A chain of two lazy steps from `P` to `Z` along the components of `u` and `w` in `Z \ P`. -/
theorem up_two (hPZ : P ⊆ Z) (hZ : Z \ P ⊆ reach G (Z \ P) {u, w}) :
    Up G P (P ∪ reach G (Z \ P) {u}) ∧ Up G (P ∪ reach G (Z \ P) {u}) Z := by
  refine ⟨⟨subset_union_left, ?_⟩, ⟨union_subset hPZ (reach_subset.trans sdiff_subset), ?_⟩⟩
  · rw [union_sdiff_left]
    intro x hx y hy
    have hx := mem_reach_singleton.mp (mem_sdiff.mp hx).1
    have hy := mem_reach_singleton.mp (mem_sdiff.mp hy).1
    have hc : Closed G (Z \ P) (reach G (Z \ P) {u} \ P) := by
      have : reach G (Z \ P) {u} \ P = reach G (Z \ P) {u} :=
        sdiff_eq_self_of_disjoint (disjoint_left.mpr fun v hv =>
          (mem_sdiff.mp (reach_subset hv)).2)
      rw [this]
      exact closed_reach
    exact hc.within (mem_sdiff.mpr ⟨mem_reach_singleton.mpr hx, (mem_sdiff.mp hx.2.1).2⟩)
      (hx.symm.trans hy)
  · have he : Z \ (P ∪ reach G (Z \ P) {u}) = (Z \ P) \ reach G (Z \ P) {u} := by
      ext v
      simp only [mem_sdiff, mem_union]
      tauto
    rw [he]
    have hw : ∀ x ∈ (Z \ P) \ reach G (Z \ P) {u}, Within G (Z \ P) w x := by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      obtain ⟨s, hs, h⟩ := mem_reach.mp (hZ hx)
      rcases mem_insert.mp hs with rfl | hs
      · exact (hn (mem_reach_singleton.mpr h)).elim
      · rwa [← mem_singleton.mp hs]
    exact fun x hx y hy => closed_reach.sdiff.within hx ((hw x hx).symm.trans (hw y hy))

theorem three_of_interval (hP : IsUp G R P) (hQ : IsUp G R Q) (h : IntervalTest G P Q) :
    Three G R P Q := by
  obtain ⟨hPQ, u, _, w, _, hr⟩ := h
  have hM : Closed G (Q \ P) (reach G (Q \ P) {u, w}) := closed_reach
  set M := P ∪ reach G (Q \ P) {u, w} with hMdef
  have hMup : IsUp G R M := hP.add hQ hM
  have hPM : P ⊆ M := subset_union_left
  have hMD : M \ P = reach G (Q \ P) {u, w} := by
    rw [hMdef, union_sdiff_left]
    exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun v hv =>
      (mem_sdiff.mp (reach_subset hv)).2)
  have hcov : M \ P ⊆ reach G (M \ P) {u, w} := by
    intro x hx
    rw [hMD] at hx ⊢
    obtain ⟨s, hs, h⟩ := mem_reach.mp hx
    refine mem_reach.mpr ⟨s, hs, hM.within ?_ h⟩
    exact mem_reach.mpr ⟨s, hs, Within.refl h.1⟩
  obtain ⟨h1, h2⟩ := up_two hPM hcov
  refine ⟨_, M, hP.add hMup closed_reach, hMup, Or.inl h1, Or.inl h2, Or.inl
    ⟨union_subset hPQ (reach_subset.trans sdiff_subset), ?_⟩⟩
  have he : Q \ M = (Q \ P) \ reach G (Q \ P) {u, w} := by
    ext v
    simp only [hMdef, mem_sdiff, mem_union]
    tauto
  rw [he]
  exact fun x hx y hy => hM.sdiff.within hx (mem_reach_singleton.mp (hr x hx y hy))

/-! ### Two steps up, one step down -/

theorem roof_of_up (hZ : IsUp G R Z) (h₁ : Up G P Y) (h₂ : Up G Y Z) (h₃ : Up G Q Z) :
    P = Q ∨ IntervalTest G P Q ∨ IntervalTest G Q P ∨ ∃ u w X, Roof G R P Q u w X := by
  have hPZ : P ⊆ Z := h₁.1.trans h₂.1
  by_cases hB : (Z \ Q).Nonempty
  swap
  · have hZQ : Z = Q :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hB)) h₃.1
    subst hZQ
    rcases interval_of_up h₁ h₂ (⟨Subset.rfl, by simp [Pre]⟩ : Up G Z Z) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases hA : (Z \ P).Nonempty
  swap
  · have hZP : Z = P :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hA)) hPZ
    subst hZP
    have hr : Up G Z Z := ⟨Subset.rfl, by simp [Pre]⟩
    rcases interval_of_up h₃ hr hr with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h))
  refine Or.inr (Or.inr (Or.inr ?_))
  -- the union of the first two supports
  have hsplit : ∀ x ∈ Z \ P, x ∈ Y \ P ∨ x ∈ Z \ Y := by
    intro x hx
    by_cases hY : x ∈ Y
    · exact Or.inl (mem_sdiff.mpr ⟨hY, (mem_sdiff.mp hx).2⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, hY⟩)
  have hYZ : Y \ P ⊆ Z \ P := sdiff_subset_sdiff h₂.1 Subset.rfl
  have hZY : Z \ Y ⊆ Z \ P := sdiff_subset_sdiff Subset.rfl h₁.1
  -- anchors, one of them in `Z \ (P ∪ Q)` when this is possible
  have anchor : ∀ S : Finset V, S ⊆ Z \ P → ∃ u ∈ Z \ P, (S.Nonempty → u ∈ S) ∧
      ((S ∩ (Z \ (P ∪ Q))).Nonempty → u ∈ Z \ (P ∪ Q)) := by
    intro S hS
    by_cases h : (S ∩ (Z \ (P ∪ Q))).Nonempty
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, hS (mem_inter.mp hu).1, fun _ => (mem_inter.mp hu).1, fun _ => (mem_inter.mp hu).2⟩
    · by_cases h' : S.Nonempty
      · obtain ⟨u, hu⟩ := h'
        exact ⟨u, hS hu, fun _ => hu, fun h'' => (h h'').elim⟩
      · obtain ⟨u, hu⟩ := hA
        exact ⟨u, hu, fun h'' => (h' h'').elim, fun h'' => (h h'').elim⟩
  obtain ⟨u, hu, hu1, hu2⟩ := anchor _ hYZ
  obtain ⟨w, hw, hw1, hw2⟩ := anchor _ hZY
  have hAX : (Q \ P) ∪ (Z \ (P ∪ Q)) = Z \ P := by
    ext v
    have := @h₃.1 v
    simp only [mem_union, mem_sdiff]
    clear * - this
    tauto
  have hBX : (P \ Q) ∪ (Z \ (P ∪ Q)) = Z \ Q := by
    ext v
    have := @hPZ v
    simp only [mem_union, mem_sdiff]
    clear * - this
    tauto
  have hHX : P ∪ Q ∪ (Z \ (P ∪ Q)) = Z := union_sdiff_of_subset (union_subset hPZ h₃.1)
  refine ⟨u, w, Z \ (P ∪ Q), sdiff_disjoint, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hHX]
  · rwa [hAX]
  · rwa [hAX]
  · rw [hAX]
    intro x hx
    rcases hsplit x hx with h | h
    · exact mem_reach.mpr ⟨u, by simp, (h₁.2 u (hu1 ⟨x, h⟩) x h).mono hYZ⟩
    · exact mem_reach.mpr ⟨w, by simp, (h₂.2 w (hw1 ⟨x, h⟩) x h).mono hZY⟩
  · rw [hBX]
    exact linked_iff.mpr ⟨hB, h₃.2⟩
  · by_cases hPQ : (P \ Q).Nonempty
    · obtain ⟨b, hb⟩ := hPQ
      refine ⟨b, ?_⟩
      simp only [base, mem_sdiff, mem_union] at hb ⊢
      clear * - hb
      tauto
    · obtain ⟨x, hx⟩ := hB
      have hx' : x ∈ Z \ (P ∪ Q) := by
        rw [← hBX] at hx
        exact (mem_union.mp hx).resolve_left fun h => hPQ ⟨x, h⟩
      have hxP : x ∈ Z \ P := by
        rw [← hAX]
        exact mem_union_right _ hx'
      rcases hsplit x hxP with h | h
      · have := hu2 ⟨x, mem_inter.mpr ⟨h, hx'⟩⟩
        refine ⟨u, ?_⟩
        simp only [base, mem_sdiff, mem_union, mem_insert] at this ⊢
        clear * - this
        tauto
      · have := hw2 ⟨x, mem_inter.mpr ⟨h, hx'⟩⟩
        refine ⟨w, ?_⟩
        simp only [base, mem_sdiff, mem_union, mem_insert, mem_singleton] at this ⊢
        clear * - this
        tauto

theorem three_of_roof (hP : IsUp G R P) (h : Roof G R P Q u w X) : Three G R P Q := by
  obtain ⟨hd, hup, _, _, hcov, hlink, _⟩ := h
  have hd' : ∀ v ∈ X, v ∉ P ∧ v ∉ Q := by
    intro v hv
    have := disjoint_left.mp hd hv
    simpa only [mem_union, not_or] using this
  set Z := P ∪ Q ∪ X with hZ
  have hPZ : P ⊆ Z := subset_union_left.trans subset_union_left
  have hAX : (Q \ P) ∪ X = Z \ P := by
    ext v
    have := hd' v
    simp only [hZ, mem_union, mem_sdiff]
    clear * - this
    tauto
  have hBX : (P \ Q) ∪ X = Z \ Q := by
    ext v
    have := hd' v
    simp only [hZ, mem_union, mem_sdiff]
    clear * - this
    tauto
  rw [hAX] at hcov
  rw [hBX] at hlink
  obtain ⟨h1, h2⟩ := up_two hPZ hcov
  exact ⟨_, Z, hP.add hup closed_reach, hup, Or.inl h1, Or.inl h2, Or.inr
    ⟨subset_union_right.trans subset_union_left, (linked_iff.mp hlink).2⟩⟩

/-! ### Up, down, up -/

theorem zigzag_of_up (hG : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R)) (hP : IsUp G R P)
    (hQ : IsUp G R Q) (hU : IsUp G R U) (hL : IsUp G R L) (h₁ : Up G P U) (h₂ : Up G L U)
    (h₃ : Up G L Q) (n₁ : (U \ P).Nonempty) (n₂ : (U \ L).Nonempty) (n₃ : (Q \ L).Nonempty) :
    IntervalTest G P Q ∨ (∃ u w X, Roof G R P Q u w X) ∨ ∃ u w X, Zigzag G R P Q u w X := by
  set X := (U \ (P ∪ Q)) ∪ ((P ∩ Q) \ L) with hX
  have hPU : ∀ v, v ∈ P → v ∈ U := fun v hv => h₁.1 hv
  have hLU : ∀ v, v ∈ L → v ∈ U := fun v hv => h₂.1 hv
  have hLQ : ∀ v, v ∈ L → v ∈ Q := fun v hv => h₃.1 hv
  have hmemX : ∀ v, v ∈ X ↔ (v ∈ U ∧ v ∉ P ∧ v ∉ Q) ∨ (v ∈ P ∧ v ∈ Q ∧ v ∉ L) := by
    intro v
    simp only [hX, mem_union, mem_sdiff, mem_inter, not_or]
    tauto
  have choose : ∀ S T : Finset V, S.Nonempty → ∃ u ∈ S, (S ∩ T).Nonempty → u ∈ T := by
    intro S T hS
    by_cases h : (S ∩ T).Nonempty
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, (mem_inter.mp hu).1, fun _ => (mem_inter.mp hu).2⟩
    · obtain ⟨u, hu⟩ := hS
      exact ⟨u, hu, fun h' => (h h').elim⟩
  obtain ⟨u, hu, hu'⟩ := choose _ X n₁
  obtain ⟨w, hw, hw'⟩ := choose _ X n₃
  by_cases hXe : X.Nonempty
  swap
  · have hXe : ∀ v, v ∉ X := fun v hv => hXe ⟨v, hv⟩
    have hsub₁ : U \ P ⊆ Q \ P := by
      intro v hv
      have := hXe v
      rw [hmemX] at this
      simp only [mem_sdiff] at hv ⊢
      clear * - hv this
      tauto
    have hsub₃ : Q \ L ⊆ Q \ P := by
      intro v hv
      have := hXe v
      rw [hmemX] at this
      simp only [mem_sdiff] at hv ⊢
      clear * - hv this
      tauto
    have hsplit : ∀ v ∈ Q \ P, v ∈ U \ P ∨ v ∈ Q \ L := by
      intro v hv
      have := hLU v
      simp only [mem_sdiff] at hv ⊢
      clear * - hv this
      tauto
    by_cases hB : (P \ Q).Nonempty
    · obtain ⟨b, hb⟩ := hB
      refine Or.inr (Or.inl ⟨u, w, ∅, disjoint_empty_left _, ?_, ?_, ?_, ?_, ?_, b, ?_⟩)
      · rw [union_empty]
        exact hP.union hQ
      · rw [union_empty]
        exact hsub₁ hu
      · rw [union_empty]
        exact hsub₃ hw
      · rw [union_empty]
        intro v hv
        rcases hsplit v hv with h | h
        · exact mem_reach.mpr ⟨u, by simp, (h₁.2 u hu v h).mono hsub₁⟩
        · exact mem_reach.mpr ⟨w, by simp, (h₃.2 w hw v h).mono hsub₃⟩
      · rw [union_empty]
        have hBU : ∀ v ∈ P \ Q, v ∈ U \ L := by
          intro v hv
          have h1 := hPU v
          have h2 := hLQ v
          simp only [mem_sdiff] at hv ⊢
          clear * - hv h1 h2
          tauto
        refine linked_of_hub hb fun x hx => ?_
        refine (h₂.2 b (hBU b hb) x (hBU x hx)).stays
          (p := fun v => Within G (P \ Q) b v) (Within.refl hb) fun s t _ ht he hs => ?_
        have hs' := mem_sdiff.mp hs.2.1
        have ht' : t ∈ P \ Q := by
          have hX := hXe t
          rw [hmemX] at hX
          have htU := mem_sdiff.mp ht
          have hcr := fun h1 h2 => no_cross hG hP hQ hs'.1 hs'.2 (b := t) h1 h2 he
          simp only [mem_sdiff]
          clear * - hs' hX htU hcr
          tauto
        exact hs.trans (Within.edge hs.2.1 ht' he)
      · simp only [base, mem_sdiff, mem_union] at hb ⊢
        clear * - hb
        tauto
    · left
      have hB : ∀ v, v ∈ P → v ∈ Q := by
        intro v hv
        by_contra h
        exact hB ⟨v, mem_sdiff.mpr ⟨hv, h⟩⟩
      obtain ⟨z, hz⟩ := n₂
      have hz1 : z ∈ U \ P ∧ z ∈ Q \ L := by
        have hX := hXe z
        rw [hmemX] at hX
        have := hB z
        simp only [mem_sdiff] at hz ⊢
        clear * - hz hX this
        tauto
      have hzD := hsub₁ hz1.1
      refine ⟨hB, z, hzD, z, hzD, fun x hx => ?_⟩
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      refine (hn (mem_reach.mpr ⟨z, by simp, ?_⟩)).elim
      rcases hsplit x hx with h | h
      · exact (h₁.2 z hz1.1 x h).mono hsub₁
      · exact (h₃.2 z hz1.2 x h).mono hsub₃
  · refine Or.inr (Or.inr ⟨u, w, X, ?_⟩)
    have hs₁ : U \ P ⊆ (Q \ P) ∪ (X \ P) := by
      intro v hv
      have := hmemX v
      simp only [mem_sdiff, mem_union] at hv ⊢
      clear * - hv this
      tauto
    have hs₃ : Q \ L ⊆ (Q \ P) ∪ (X ∩ P) := by
      intro v hv
      have := hmemX v
      simp only [mem_sdiff, mem_union, mem_inter] at hv ⊢
      clear * - hv this
      tauto
    have hup : U \ P ⊆ upPart G P Q u X := fun v hv =>
      mem_reach_singleton.mpr ((h₁.2 u hu v hv).mono hs₁)
    have hdown : Q \ L ⊆ downPart G P Q w X := fun v hv =>
      mem_reach_singleton.mpr ((h₃.2 w hw v hv).mono hs₃)
    have hXP : X \ P ⊆ U \ P := by
      intro v hv
      have := hmemX v
      simp only [mem_sdiff] at hv ⊢
      clear * - hv this
      tauto
    have hXM : X ∩ P ⊆ Q \ L := by
      intro v hv
      have := hmemX v
      simp only [mem_sdiff, mem_inter] at hv ⊢
      clear * - hv this
      tauto
    have hmid : U \ L ⊆ core G P Q u w X := by
      intro v hv
      obtain ⟨hvU, hvL⟩ := mem_sdiff.mp hv
      by_cases hvP : v ∈ P <;> by_cases hvQ : v ∈ Q
      · exact mem_union_left _ (mem_union_right _ ((hmemX v).mpr (Or.inr ⟨hvP, hvQ, hvL⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hvP, hvQ⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvQ, hvP⟩,
          hup (mem_sdiff.mpr ⟨hvU, hvP⟩)⟩, hdown (mem_sdiff.mpr ⟨hvQ, hvL⟩)⟩)
      · exact mem_union_left _ (mem_union_right _ ((hmemX v).mpr (Or.inl ⟨hvU, hvP, hvQ⟩)))
    have hXmid : ∀ v ∈ X, v ∈ U \ L := by
      intro v hv
      have h1 := (hmemX v).mp hv
      have h2 := hPU v
      have h3 := hLQ v
      simp only [mem_sdiff]
      clear * - h1 h2 h3
      tauto
    refine ⟨?_, ?_, ?_, hs₁ hu, hs₃ hw, hXP.trans hup, hXM.trans hdown, ?_, ?_, ?_⟩
    · refine disjoint_left.mpr fun v hv hv' => ?_
      have h1 := (hmemX v).mp hv
      simp only [mem_symmDiff] at hv'
      clear * - h1 hv'
      tauto
    · have he : P ∪ Q ∪ X = Q ∪ U := by
        ext v
        have h1 := hmemX v
        have h2 := hPU v
        simp only [mem_union]
        clear * - h1 h2
        tauto
      rw [he]
      exact hQ.union hU
    · have he : (P ∩ Q) \ X = P ∩ L := by
        ext v
        have h1 := hmemX v
        have h2 := hLQ v
        simp only [mem_sdiff, mem_inter]
        clear * - h1 h2
        tauto
      rw [he]
      exact hP.inter hL
    · intro v hv
      have h1 := @hup v
      have h2 := @hdown v
      have h3 := hLU v
      simp only [mem_union, mem_sdiff] at hv h1 h2 ⊢
      clear * - hv h1 h2 h3
      tauto
    · -- every vertex of the middle support is connected to a member of `U \ L`
      have key : ∀ t ∈ core G P Q u w X, ∃ z ∈ U \ L, Within G (core G P Q u w X) t z := by
        intro t ht
        by_cases htm : t ∈ U \ L
        · exact ⟨t, htm, Within.refl ht⟩
        have hT : t ∈ Q \ P ∧ t ∈ upPart G P Q u X ∧ t ∈ downPart G P Q w X := by
          rcases mem_union.mp ht with ht | ht
          · refine (htm ?_).elim
            rcases mem_union.mp ht with ht | ht
            · obtain ⟨htP, htQ⟩ := mem_sdiff.mp ht
              exact mem_sdiff.mpr ⟨hPU t htP, fun htL => htQ (hLQ t htL)⟩
            · exact hXmid t ht
          · obtain ⟨h1, h3⟩ := mem_inter.mp ht
            exact ⟨(mem_inter.mp h1).1, (mem_inter.mp h1).2, h3⟩
        by_cases hXP' : (X \ P).Nonempty
        · have huX : u ∈ X := by
            obtain ⟨x, hx⟩ := hXP'
            exact hu' ⟨x, mem_inter.mpr ⟨hXP hx, (mem_sdiff.mp hx).1⟩⟩
          rcases exit_up hT.1 hT.2.1 hT.2.2 with ⟨z, hz, h⟩ | h
          · exact ⟨z, hXmid z hz, h⟩
          · have h1 := (hmemX u).mp huX
            have h2 := mem_sdiff.mp h.2.1
            clear * - h1 h2
            tauto
        · have hXM' : (X ∩ P).Nonempty := by
            obtain ⟨x, hx⟩ := hXe
            refine ⟨x, mem_inter.mpr ⟨hx, ?_⟩⟩
            by_contra hxP
            exact hXP' ⟨x, mem_sdiff.mpr ⟨hx, hxP⟩⟩
          have hwX : w ∈ X := by
            obtain ⟨x, hx⟩ := hXM'
            exact hw' ⟨x, mem_inter.mpr ⟨hXM hx, (mem_inter.mp hx).1⟩⟩
          rcases exit_down hT.1 hT.2.1 hT.2.2 with ⟨z, hz, h⟩ | h
          · exact ⟨z, hXmid z hz, h⟩
          · have h1 := (hmemX w).mp hwX
            have h2 := mem_sdiff.mp h.2.1
            clear * - h1 h2
            tauto
      obtain ⟨m, hm⟩ := n₂
      refine linked_of_hub (hmid hm) fun t ht => ?_
      obtain ⟨z, hz, h⟩ := key t ht
      exact ((h₂.2 m hm z hz).mono hmid).trans h.symm
    · obtain ⟨x, hx⟩ := hXe
      have hmemx := (hmemX x).mp hx
      by_cases hxP : x ∈ P
      · have hxw : w ∈ X := hw' ⟨x, mem_inter.mpr ⟨hXM (mem_inter.mpr ⟨hx, hxP⟩), hx⟩⟩
        have := (hmemX w).mp hxw
        refine ⟨w, ?_⟩
        simp only [base, mem_sdiff, mem_union, mem_insert, mem_singleton]
        clear * - this
        tauto
      · have hxu : u ∈ X := hu' ⟨x, mem_inter.mpr ⟨hXP (mem_sdiff.mpr ⟨hx, hxP⟩), hx⟩⟩
        have := (hmemX u).mp hxu
        refine ⟨u, ?_⟩
        simp only [base, mem_sdiff, mem_union, mem_insert, mem_singleton]
        clear * - this
        tauto

theorem three_of_zigzag (hP : IsUp G R P) (hQ : IsUp G R Q)
    (h : Zigzag G R P Q u w X) : Three G R P Q := by
  obtain ⟨hd, hup, hlow, hu, hw, hXP, hXM, hcov, hlink, _⟩ := h
  have hd' : ∀ v ∈ X, (v ∈ P ↔ v ∈ Q) := by
    intro v hv
    have := disjoint_left.mp hd hv
    simp only [mem_symmDiff] at this
    clear * - this
    tauto
  have hupS : ∀ v ∈ upPart G P Q u X, (v ∈ Q ∧ v ∉ P) ∨ (v ∈ X ∧ v ∉ P) := by
    intro v hv
    simpa only [mem_union, mem_sdiff] using reach_subset hv
  have hdownS : ∀ v ∈ downPart G P Q w X, (v ∈ Q ∧ v ∉ P) ∨ (v ∈ X ∧ v ∈ P) := by
    intro v hv
    simpa only [mem_union, mem_sdiff, mem_inter] using reach_subset hv
  have preReach : ∀ {D : Finset V} {s : V}, Pre G (reach G D {s}) := by
    intro D s x hx y hy
    exact closed_reach.within hx
      ((mem_reach_singleton.mp hx).symm.trans (mem_reach_singleton.mp hy))
  refine ⟨P ∪ upPart G P Q u X, Q \ downPart G P Q w X, ?_, ?_, Or.inl ⟨subset_union_left, ?_⟩,
    Or.inr ⟨?_, ?_⟩, Or.inl ⟨sdiff_subset, ?_⟩⟩
  · -- upper
    refine hP.add hup ⟨fun v hv => ?_, fun x hx y hy he => ?_⟩
    · have := hupS v hv
      simp only [mem_sdiff, mem_union]
      clear * - this
      tauto
    · refine closed_reach.2 x hx y ?_ he
      simp only [mem_sdiff, mem_union] at hy ⊢
      clear * - hy
      tauto
  · intro a b he h1 h2 ha
    obtain ⟨haQ, haC⟩ := mem_sdiff.mp ha
    have hbQ := hQ a b he h1 h2 haQ
    refine mem_sdiff.mpr ⟨hbQ, fun hb => haC ?_⟩
    refine closed_reach.2 b hb a ?_ he.symm
    by_cases haP : a ∈ P
    · have hbP := hP a b he h1 h2 haP
      have hbX : b ∈ X := by
        have := hdownS b hb
        clear * - this hbP haP
        tauto
      refine mem_union_right _ (mem_inter.mpr ⟨?_, haP⟩)
      by_contra haX
      exact (mem_sdiff.mp (hlow a b he h1 h2
        (mem_sdiff.mpr ⟨mem_inter.mpr ⟨haP, haQ⟩, haX⟩))).2 hbX
    · exact mem_union_left _ (mem_sdiff.mpr ⟨haQ, haP⟩)
  · have he : (P ∪ upPart G P Q u X) \ P = upPart G P Q u X := by
      ext v
      have := hupS v
      simp only [mem_sdiff, mem_union]
      clear * - this
      tauto
    rw [he]
    exact preReach
  · intro v hv
    have h1 := @hcov v
    simp only [mem_sdiff, mem_union] at hv h1 ⊢
    clear * - hv h1
    tauto
  · have he : (P ∪ upPart G P Q u X) \ (Q \ downPart G P Q w X) = core G P Q u w X := by
      ext v
      constructor
      · intro hv
        obtain ⟨hv1, hv2⟩ := mem_sdiff.mp hv
        have hv2 : v ∈ Q → v ∈ downPart G P Q w X := fun hQ => by
          by_contra hn
          exact hv2 (mem_sdiff.mpr ⟨hQ, hn⟩)
        rcases mem_union.mp hv1 with hvP | hvu
        · by_cases hvQ : v ∈ Q
          · rcases hdownS v (hv2 hvQ) with h | h
            · exact (h.2 hvP).elim
            · exact mem_union_left _ (mem_union_right _ h.1)
          · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hvP, hvQ⟩))
        · rcases hupS v hvu with h | h
          · exact mem_union_right _ (mem_inter.mpr
              ⟨mem_inter.mpr ⟨mem_sdiff.mpr h, hvu⟩, hv2 h.1⟩)
          · exact mem_union_left _ (mem_union_right _ h.1)
      · intro hv
        rcases mem_union.mp hv with hv | hv
        · rcases mem_union.mp hv with hv | hv
          · obtain ⟨hvP, hvQ⟩ := mem_sdiff.mp hv
            exact mem_sdiff.mpr ⟨mem_union_left _ hvP, fun h => hvQ (mem_sdiff.mp h).1⟩
          · by_cases hvP : v ∈ P
            · exact mem_sdiff.mpr ⟨mem_union_left _ hvP, fun h =>
                (mem_sdiff.mp h).2 (hXM (mem_inter.mpr ⟨hv, hvP⟩))⟩
            · exact mem_sdiff.mpr ⟨mem_union_right _ (hXP (mem_sdiff.mpr ⟨hv, hvP⟩)), fun h =>
                hvP ((hd' v hv).mpr (mem_sdiff.mp h).1)⟩
        · obtain ⟨h1, h3⟩ := mem_inter.mp hv
          exact mem_sdiff.mpr ⟨mem_union_right _ (mem_inter.mp h1).2, fun h =>
            (mem_sdiff.mp h).2 h3⟩
    rw [he]
    exact (linked_iff.mp hlink).2
  · have he : Q \ (Q \ downPart G P Q w X) = downPart G P Q w X := by
      rw [sdiff_sdiff_right_self]
      refine inter_eq_right.mpr fun v hv => ?_
      have h1 := hdownS v hv
      have h2 := hd' v
      clear * - h1 h2
      tauto
    rw [he]
    exact preReach

theorem Three.symm (h : Three G R P Q) : Three G R Q P := by
  obtain ⟨Y, Z, hY, hZ, h1, h2, h3⟩ := h
  exact ⟨Z, Y, hZ, hY, h3.symm, h2.symm, h1.symm⟩

end BipartiteThreeMoves
