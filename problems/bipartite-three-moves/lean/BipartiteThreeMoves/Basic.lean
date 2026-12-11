import BipartiteThreeMoves.Statement

/-! # Reachability in induced subgraphs, upper sets, lazy steps -/

set_option autoImplicit false

namespace BipartiteThreeMoves

open Finset
open scoped symmDiff

universe u

variable {V : Type u} {G : SimpleGraph V} {R X Y Z P Q S : Finset V} {a b c : V}

/-- Reachability in the subgraph induced by a finite vertex set. -/
def Within (G : SimpleGraph V) (X : Finset V) (a b : V) : Prop :=
  a ∈ X ∧ b ∈ X ∧ Relation.ReflTransGen
    (fun u v => u ∈ X ∧ v ∈ X ∧ G.Adj u v) a b

theorem Within.refl (ha : a ∈ X) : Within G X a a :=
  ⟨ha, ha, .refl⟩

theorem Within.edge (ha : a ∈ X) (hb : b ∈ X) (h : G.Adj a b) : Within G X a b :=
  ⟨ha, hb, .single ⟨ha, hb, h⟩⟩

theorem Within.symm (h : Within G X a b) : Within G X b a := by
  obtain ⟨ha, hb, hr⟩ := h
  refine ⟨hb, ha, ?_⟩
  clear ha hb
  induction hr with
  | refl => exact .refl
  | tail _ he ih =>
    exact (Relation.ReflTransGen.single ⟨he.2.1, he.1, he.2.2.symm⟩).trans ih

theorem Within.trans (h : Within G X a b) (j : Within G X b c) : Within G X a c :=
  ⟨h.1, j.2.1, h.2.2.trans j.2.2⟩

theorem Within.mono (h : Within G X a b) (hXY : X ⊆ Y) : Within G Y a b :=
  ⟨hXY h.1, hXY h.2.1,
    Relation.ReflTransGen.mono (fun _ _ h => ⟨hXY h.1, hXY h.2.1, h.2.2⟩) a b h.2.2⟩

theorem Within.stays {p : V → Prop} (h : Within G X a b) (ha : p a)
    (preserve : ∀ ⦃u v⦄, u ∈ X → v ∈ X → G.Adj u v → p u → p v) : p b := by
  obtain ⟨_, _, hw⟩ := h
  induction hw with
  | refl => exact ha
  | tail _ he ih => exact preserve he.1 he.2.1 he.2.2 (ih he.1)

theorem Within.induced_iff (ha : a ∈ X) (hb : b ∈ X) :
    Within G X a b ↔ (G.induce (X : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · rintro ⟨_, _, hw⟩
    induction hw with
    | refl => exact .refl
    | tail _ he ih => exact (ih he.1 he.1).tail he.2.2
  · intro h
    refine ⟨ha, hb, ?_⟩
    exact Relation.ReflTransGen.lift Subtype.val
      (fun u v he => ⟨u.property, v.property, he⟩) _ _ h

theorem mem_reach : b ∈ reach G X S ↔ ∃ s ∈ S, Within G X s b := by
  classical
  unfold reach
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, s, hs, hsX, hv, h⟩
    exact ⟨s, hs, (Within.induced_iff hsX hv).mpr h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨h.2.1, s, hs, h.1, h.2.1, (Within.induced_iff h.1 h.2.1).mp h⟩

/-- Any two members are connected inside the set; the empty set is admitted. -/
def Pre (G : SimpleGraph V) (X : Finset V) : Prop := ∀ x ∈ X, ∀ y ∈ X, Within G X x y

theorem linked_iff : Linked G X ↔ X.Nonempty ∧ Pre G X := by
  unfold Linked
  constructor
  · intro h
    obtain ⟨a⟩ := h.nonempty
    exact ⟨⟨a.1, a.2⟩, fun x hx y hy =>
      (Within.induced_iff hx hy).mpr (h.preconnected ⟨x, hx⟩ ⟨y, hy⟩)⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    have : Nonempty (X : Set V) := ⟨⟨a, ha⟩⟩
    exact ⟨fun x y => (Within.induced_iff x.2 y.2).mp (h x.1 x.2 y.1 y.2)⟩

theorem linked_of_hub (ha : a ∈ X) (h : ∀ x ∈ X, Within G X a x) : Linked G X :=
  linked_iff.mpr ⟨⟨a, ha⟩, fun x hx y hy => (h x hx).symm.trans (h y hy)⟩

theorem Linked.within (h : Linked G X) (ha : a ∈ X) (hb : b ∈ X) : Within G X a b :=
  (linked_iff.mp h).2 a ha b hb

theorem reach_subset : reach G X S ⊆ X := fun _ h => by
  obtain ⟨_, _, h⟩ := mem_reach.mp h
  exact h.2.1

theorem reach_mono (hXY : X ⊆ Y) : reach G X S ⊆ reach G Y S := fun _ h => by
  obtain ⟨s, hs, h⟩ := mem_reach.mp h
  exact mem_reach.mpr ⟨s, hs, h.mono hXY⟩

theorem mem_reach_singleton : b ∈ reach G X {a} ↔ Within G X a b := by
  simp [mem_reach]

/-- `S` is a union of components of `G[X]`. -/
def Closed (G : SimpleGraph V) (X S : Finset V) : Prop :=
  S ⊆ X ∧ ∀ x ∈ S, ∀ y ∈ X, G.Adj x y → y ∈ S

theorem closed_reach : Closed G X (reach G X S) := by
  refine ⟨reach_subset, fun x hx y hy he => ?_⟩
  obtain ⟨s, hs, h⟩ := mem_reach.mp hx
  exact mem_reach.mpr ⟨s, hs, h.trans (Within.edge h.2.1 hy he)⟩

theorem Closed.within (h : Closed G X S) (ha : a ∈ S) (hw : Within G X a b) : Within G S a b := by
  refine hw.stays (p := fun v => Within G S a v) (Within.refl ha) fun u v _ hv he hu => ?_
  exact hu.trans (Within.edge hu.2.1 (h.2 u hu.2.1 v hv he) he)

/-- The set with the classes exchanged. -/
theorem bip_of (h : G.IsBipartiteWith ((↑R : Set V)ᶜ) (R : Set V)) :
    ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R) := by
  intro a b he
  rcases h.mem_of_adj he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => (h1 h).elim, fun h => (h h2).elim⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩

/-- A lazy increasing step. -/
def Up (G : SimpleGraph V) [DecidableEq V] (P Z : Finset V) : Prop := P ⊆ Z ∧ Pre G (Z \ P)

variable [DecidableEq V]

theorem Closed.sdiff (h : Closed G X S) : Closed G X (X \ S) := by
  refine ⟨sdiff_subset, fun x hx y hy he => mem_sdiff.mpr ⟨hy, fun hS => ?_⟩⟩
  exact (mem_sdiff.mp hx).2 (h.2 y hS x (mem_sdiff.mp hx).1 he.symm)

theorem Closed.diff (h : Closed G X S) (h' : Closed G X Y) : Closed G X (S \ Y) := by
  refine ⟨sdiff_subset.trans h.1, fun x hx y hy he => mem_sdiff.mpr
    ⟨h.2 x (mem_sdiff.mp hx).1 y hy he, fun hS => ?_⟩⟩
  exact (mem_sdiff.mp hx).2 (h'.2 y hS x (h.1 (mem_sdiff.mp hx).1) he.symm)

theorem IsUp.union (hP : IsUp G R P) (hQ : IsUp G R Q) : IsUp G R (P ∪ Q) := by
  intro a b he h1 h2 h
  exact mem_union.mpr ((mem_union.mp h).imp (hP a b he h1 h2) (hQ a b he h1 h2))

theorem IsUp.inter (hP : IsUp G R P) (hQ : IsUp G R Q) : IsUp G R (P ∩ Q) := by
  intro a b he h1 h2 h
  exact mem_inter.mpr ⟨hP a b he h1 h2 (mem_inter.mp h).1, hQ a b he h1 h2 (mem_inter.mp h).2⟩

/-- Adding a union of components of the difference of two upper sets gives an upper set. -/
theorem IsUp.add (hP : IsUp G R P) (hZ : IsUp G R Z) (hS : Closed G (Z \ P) S) :
    IsUp G R (P ∪ S) := by
  intro a b he h1 h2 h
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (hP a b he h1 h2 h)
  · by_cases hb : b ∈ P
    · exact mem_union_left _ hb
    · exact mem_union_right _ (hS.2 a h b
        (mem_sdiff.mpr ⟨hZ a b he h1 h2 (mem_sdiff.mp (hS.1 h)).1, hb⟩) he)

omit [DecidableEq V] in
theorem no_cross (hG : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R)) (hP : IsUp G R P) (hQ : IsUp G R Q)
    (haP : a ∈ P) (haQ : a ∉ Q) (hbQ : b ∈ Q) (hbP : b ∉ P) : ¬G.Adj a b := by
  intro he
  by_cases ha : a ∈ R
  · exact haQ (hQ b a he.symm ((hG a b he).mp ha) ha hbQ)
  · have hb : b ∈ R := by
      by_contra hb
      exact ha ((hG a b he).mpr hb)
    exact hbP (hP a b he ha hb haP)

theorem flip_isUp (hG : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R)) :
    IsUp G R (X ∆ R) ↔ G.IsIndepSet (X : Set V) := by
  constructor
  · intro h a ha b hb _ he
    have ha : a ∈ X := ha
    have hb : b ∈ X := hb
    by_cases hr : a ∈ R
    · have hbR := (hG a b he).mp hr
      have ht := h b a he.symm hbR hr (mem_symmDiff.mpr (Or.inl ⟨hb, hbR⟩))
      simp [mem_symmDiff, ha, hr] at ht
    · have hbR : b ∈ R := by
        by_contra hn
        exact hr ((hG a b he).mpr hn)
      have ht := h a b he hr hbR (mem_symmDiff.mpr (Or.inl ⟨ha, hr⟩))
      simp [mem_symmDiff, hb, hbR] at ht
  · intro h a b he h1 h2 ha
    have haX : a ∈ X := by simpa [mem_symmDiff, h1] using ha
    have hbX : b ∉ X := fun hb => h (show a ∈ (X : Set V) from haX) hb he.ne he
    simp [mem_symmDiff, h2, hbX]

theorem flip_diff (P Q R : Finset V) : (P ∆ R) ∆ (Q ∆ R) = P ∆ Q := by
  ext v
  by_cases h : v ∈ R <;> simp [mem_symmDiff, h, or_comm, and_comm]

theorem flip_flip (P R : Finset V) : (P ∆ R) ∆ R = P := symmDiff_symmDiff_cancel_right R P

theorem diff_of_subset (h : P ⊆ Q) : P ∆ Q = Q \ P := by
  ext v
  simp only [mem_symmDiff, mem_sdiff]
  exact ⟨fun h' => h'.elim (fun hp => (hp.2 (h hp.1)).elim) id, Or.inr⟩

/-- One edge or no move, in terms of lazy steps. -/
theorem step_iff (hG : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R)) (hP : IsUp G R P) (hQ : IsUp G R Q) :
    (P = Q ∨ Linked G (P ∆ Q)) ↔ Up G P Q ∨ Up G Q P := by
  constructor
  · rintro (rfl | h)
    · exact Or.inl ⟨Subset.rfl, by simp [Pre]⟩
    · have hc : P ⊆ Q ∨ Q ⊆ P := by
        by_contra hc
        obtain ⟨a, haP, haQ⟩ := not_subset.mp (fun h => hc (Or.inl h))
        obtain ⟨b, hbQ, hbP⟩ := not_subset.mp (fun h => hc (Or.inr h))
        have hw := h.within (mem_symmDiff.mpr (Or.inl ⟨haP, haQ⟩))
          (mem_symmDiff.mpr (Or.inr ⟨hbQ, hbP⟩))
        have hs := hw.stays (p := fun v => v ∈ P ∧ v ∉ Q) ⟨haP, haQ⟩ (fun u v _ hv he hu => by
          rcases mem_symmDiff.mp hv with hv | hv
          · exact hv
          · exact (no_cross hG hP hQ hu.1 hu.2 hv.1 hv.2 he).elim)
        exact hbP hs.1
      rcases hc with hc | hc
      · rw [diff_of_subset hc] at h
        exact Or.inl ⟨hc, (linked_iff.mp h).2⟩
      · rw [symmDiff_comm, diff_of_subset hc] at h
        exact Or.inr ⟨hc, (linked_iff.mp h).2⟩
  · have key : ∀ {P Q : Finset V}, Up G P Q → P = Q ∨ Linked G (P ∆ Q) := by
      rintro P Q ⟨h, hp⟩
      by_cases hn : (Q \ P).Nonempty
      · right
        rw [diff_of_subset h]
        exact linked_iff.mpr ⟨hn, hp⟩
      · left
        exact Subset.antisymm h (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn))
    rintro (h | h)
    · exact key h
    · exact (key h).imp Eq.symm (by rw [symmDiff_comm]; exact id)

/-- A lazy route of three steps through upper sets. -/
def Three (G : SimpleGraph V) (R P Q : Finset V) : Prop :=
  ∃ Y Z, IsUp G R Y ∧ IsUp G R Z ∧ (Up G P Y ∨ Up G Y P) ∧ (Up G Y Z ∨ Up G Z Y) ∧
    (Up G Z Q ∨ Up G Q Z)

omit [DecidableEq V] in
theorem exists_walk_three {W : Type u} {K : SimpleGraph W} {x y : W} :
    (∃ p : K.Walk x y, p.length ≤ 3) ↔
      ∃ s t, (x = s ∨ K.Adj x s) ∧ (s = t ∨ K.Adj s t) ∧ (t = y ∨ K.Adj t y) := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact ⟨x, x, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    | cons h p =>
      cases p with
      | nil => exact ⟨y, y, Or.inr h, Or.inl rfl, Or.inl rfl⟩
      | cons h' p =>
        cases p with
        | nil => exact ⟨_, y, Or.inr h, Or.inr h', Or.inl rfl⟩
        | cons h'' p =>
          cases p with
          | nil => exact ⟨_, _, Or.inr h, Or.inr h', Or.inr h''⟩
          | cons h''' p =>
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
  · have one : ∀ {a b : W}, (a = b ∨ K.Adj a b) → ∃ p : K.Walk a b, p.length ≤ 1 := by
      rintro a b (rfl | h)
      · exact ⟨.nil, by simp⟩
      · exact ⟨.cons h .nil, by simp⟩
    rintro ⟨s, t, h1, h2, h3⟩
    obtain ⟨p, hp⟩ := one h1
    obtain ⟨q, hq⟩ := one h2
    obtain ⟨r, hr⟩ := one h3
    refine ⟨p.append (q.append r), ?_⟩
    simp only [SimpleGraph.Walk.length_append]
    omega

theorem route_iff (hG : ∀ a b, G.Adj a b → (a ∈ R ↔ b ∉ R))
    (I J : {I : Finset V // G.IsIndepSet (I : Set V)}) :
    RouteWithin G 3 I J ↔ Three G R (I.1 ∆ R) (J.1 ∆ R) := by
  have adj : ∀ S T : {I : Finset V // G.IsIndepSet (I : Set V)},
      (S = T ∨ (skeleton G).Adj S T) ↔ (Up G (S.1 ∆ R) (T.1 ∆ R) ∨ Up G (T.1 ∆ R) (S.1 ∆ R)) := by
    intro S T
    rw [← step_iff hG ((flip_isUp hG).mpr S.2) ((flip_isUp hG).mpr T.2), flip_diff]
    refine or_congr ⟨fun h => by rw [h], fun h => Subtype.ext ?_⟩ Iff.rfl
    simpa only [flip_flip] using congrArg (· ∆ R) h
  unfold RouteWithin Three
  rw [exists_walk_three]
  constructor
  · rintro ⟨S, T, h1, h2, h3⟩
    exact ⟨S.1 ∆ R, T.1 ∆ R, (flip_isUp hG).mpr S.2, (flip_isUp hG).mpr T.2,
      (adj _ _).mp h1, (adj _ _).mp h2, (adj _ _).mp h3⟩
  · rintro ⟨Y, Z, hY, hZ, h1, h2, h3⟩
    have hY' : IsUp G R ((Y ∆ R) ∆ R) := by rwa [flip_flip]
    have hZ' : IsUp G R ((Z ∆ R) ∆ R) := by rwa [flip_flip]
    refine ⟨⟨Y ∆ R, (flip_isUp hG).mp hY'⟩, ⟨Z ∆ R, (flip_isUp hG).mp hZ'⟩,
      (adj _ _).mpr ?_, (adj _ _).mpr ?_, (adj _ _).mpr ?_⟩ <;> simpa only [flip_flip]

/-! ### The connecting part of the middle support -/

section Exit

variable {t u w : V}

/-- A vertex of the connecting part is joined to `X` inside the middle support, or to the anchor
`u` inside `Q \ P`. -/
theorem exit_up (h : t ∈ Q \ P) (hu : t ∈ upPart G P Q u X) (hd : t ∈ downPart G P Q w X) :
    (∃ z ∈ X, Within G (core G P Q u w X) t z) ∨ Within G (Q \ P) t u := by
  have hT : ∀ v, v ∈ Q \ P → v ∈ upPart G P Q u X → v ∈ downPart G P Q w X →
      v ∈ core G P Q u w X := fun v h1 h2 h3 =>
    mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩)
  have hst := (mem_reach_singleton.mp hu).symm.stays (p := fun v =>
    (v ∈ upPart G P Q u X ∧ v ∈ downPart G P Q w X ∧ Within G (core G P Q u w X) t v ∧
      Within G (Q \ P) t v) ∨ ∃ z ∈ X, Within G (core G P Q u w X) t z)
    (Or.inl ⟨hu, hd, Within.refl (hT t h hu hd), Within.refl h⟩) (by
      intro s v hs hv he hp
      rcases hp with ⟨h2, h3, h4, h5⟩ | hp
      · rcases mem_union.mp hv with hv' | hv'
        · have hvu : v ∈ upPart G P Q u X := closed_reach.2 s h2 v hv he
          have hvd : v ∈ downPart G P Q w X := closed_reach.2 s h3 v (mem_union_left _ hv') he
          exact Or.inl ⟨hvu, hvd, h4.trans (Within.edge h4.2.1 (hT v hv' hvu hvd) he),
            h5.trans (Within.edge h5.2.1 hv' he)⟩
        · have hvX := (mem_sdiff.mp hv').1
          exact Or.inr ⟨v, hvX, h4.trans (Within.edge h4.2.1
            (mem_union_left _ (mem_union_right _ hvX)) he)⟩
      · exact Or.inr hp)
  exact hst.symm.imp id fun h => h.2.2.2

/-- The same for the anchor `w`. -/
theorem exit_down (h : t ∈ Q \ P) (hu : t ∈ upPart G P Q u X) (hd : t ∈ downPart G P Q w X) :
    (∃ z ∈ X, Within G (core G P Q u w X) t z) ∨ Within G (Q \ P) t w := by
  have hT : ∀ v, v ∈ Q \ P → v ∈ upPart G P Q u X → v ∈ downPart G P Q w X →
      v ∈ core G P Q u w X := fun v h1 h2 h3 =>
    mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨h1, h2⟩, h3⟩)
  have hst := (mem_reach_singleton.mp hd).symm.stays (p := fun v =>
    (v ∈ upPart G P Q u X ∧ v ∈ downPart G P Q w X ∧ Within G (core G P Q u w X) t v ∧
      Within G (Q \ P) t v) ∨ ∃ z ∈ X, Within G (core G P Q u w X) t z)
    (Or.inl ⟨hu, hd, Within.refl (hT t h hu hd), Within.refl h⟩) (by
      intro s v hs hv he hp
      rcases hp with ⟨h2, h3, h4, h5⟩ | hp
      · rcases mem_union.mp hv with hv' | hv'
        · have hvd : v ∈ downPart G P Q w X := closed_reach.2 s h3 v hv he
          have hvu : v ∈ upPart G P Q u X := closed_reach.2 s h2 v (mem_union_left _ hv') he
          exact Or.inl ⟨hvu, hvd, h4.trans (Within.edge h4.2.1 (hT v hv' hvu hvd) he),
            h5.trans (Within.edge h5.2.1 hv' he)⟩
        · have hvX := (mem_inter.mp hv').1
          exact Or.inr ⟨v, hvX, h4.trans (Within.edge h4.2.1
            (mem_union_left _ (mem_union_right _ hvX)) he)⟩
      · exact Or.inr hp)
  exact hst.symm.imp id fun h => h.2.2.2

end Exit

section Complement

variable [Fintype V]

theorem up_compl : Up G Qᶜ Pᶜ ↔ Up G P Q := by
  unfold Up
  rw [compl_subset_compl, show Pᶜ \ Qᶜ = Q \ P from compl_sdiff_compl ..]

theorem isUp_compl : IsUp G Rᶜ Xᶜ ↔ IsUp G R X := by
  constructor
  · intro h a b he h1 h2 ha
    by_contra hb
    exact mem_compl.mp (h b a he.symm (by simpa using h2) (by simpa using h1)
      (mem_compl.mpr hb)) ha
  · intro h a b he h1 h2 ha
    refine mem_compl.mpr fun hb => mem_compl.mp ha ?_
    exact h b a he.symm (by simpa using h2) (by simpa using h1) hb

end Complement

end BipartiteThreeMoves
