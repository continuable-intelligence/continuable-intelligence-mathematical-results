import BipartiteThreeMoves.Decision

/-! # Pairs at distance exactly three and models of the hypotheses -/

set_option autoImplicit false

namespace BipartiteThreeMoves.Sanity

open Finset
open scoped symmDiff

/-- The path `0 - 1 - 2 - 3 - 4`. -/
def path : SimpleGraph (Fin 5) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

instance : DecidableRel path.Adj := fun i j => by unfold path; infer_instance

/-- The second class of the path. -/
def right : Finset (Fin 5) := {1, 3}

theorem path_bipartite : path.IsBipartiteWith ((rightᶜ : Finset (Fin 5)) : Set (Fin 5))
    (right : Set (Fin 5)) where
  disjoint := by
    rw [coe_compl]
    exact disjoint_compl_left
  mem_of_adj := by
    intro v w h
    rw [mem_coe, mem_coe, mem_coe, mem_coe]
    revert v w
    decide

/-- A connected vertex set of the path that contains a vertex below `m` and a vertex above `m`
contains `m`. -/
theorem mem_between {X : Finset (Fin 5)} (h : Linked path X) {a b m : Fin 5} (ha : a ∈ X)
    (hb : b ∈ X) (ham : a < m) (hmb : m < b) : m ∈ X := by
  by_contra hm
  have := (h.within ha hb).stays (p := fun v => v < m) ham fun s t _ ht he hs => by
    have hne : t ≠ m := fun h => hm (h ▸ ht)
    have hne' : t.val ≠ m.val := fun h => hne (Fin.ext h)
    rcases he with he | he
    · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hs; omega)
    · exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hs; omega)
  exact absurd this (not_lt.mpr hmb.le)

/-- The change of the indicator of a vertex between two states. -/
def change (I J : Finset (Fin 5)) (k : Fin 5) : ℤ :=
  (if k ∈ I then 1 else 0) - if k ∈ J then 1 else 0

theorem change_cases (I J : Finset (Fin 5)) (k : Fin 5) :
    change I J k = 0 ∨ change I J k = 1 ∨ change I J k = -1 := by
  unfold change
  split_ifs <;> simp

theorem change_ne {I J : Finset (Fin 5)} {k : Fin 5} : change I J k ≠ 0 ↔ k ∈ I ∆ J := by
  unfold change
  rw [mem_symmDiff]
  split_ifs <;> simp_all

/-- Neighbours that both change do so in opposite directions. -/
theorem change_adj {I J : Finset (Fin 5)} (hI : path.IsIndepSet (I : Set (Fin 5)))
    (hJ : path.IsIndepSet (J : Set (Fin 5))) {a b : Fin 5} (h : path.Adj a b)
    (ha : change I J a ≠ 0) (hb : change I J b ≠ 0) : change I J a + change I J b = 0 := by
  have iI : ¬(a ∈ I ∧ b ∈ I) := fun hh => hI hh.1 hh.2 h.ne h
  have iJ : ¬(a ∈ J ∧ b ∈ J) := fun hh => hJ hh.1 hh.2 h.ne h
  rw [change_ne, mem_symmDiff] at ha hb
  unfold change
  split_ifs <;> simp_all

/-- The changes along one edge of the polytope form an alternating sequence of signs on an interval
of the path; both sums below are at most one. -/
theorem change_sums {I J : Finset (Fin 5)} (hI : path.IsIndepSet (I : Set (Fin 5)))
    (hJ : path.IsIndepSet (J : Set (Fin 5))) (h : Linked path (I ∆ J)) :
    change I J 0 - change I J 2 + change I J 4 ≤ 1 ∧
      change I J 0 + change I J 1 + change I J 2 + change I J 3 + change I J 4 ≤ 1 := by
  have bet : ∀ a m b : Fin 5, a < m → m < b → change I J a ≠ 0 → change I J b ≠ 0 →
      change I J m ≠ 0 := fun a m b h1 h2 ha hb =>
    change_ne.mpr (mem_between h (change_ne.mp ha) (change_ne.mp hb) h1 h2)
  have e01 := change_adj hI hJ (a := 0) (b := 1) (by decide)
  have e12 := change_adj hI hJ (a := 1) (b := 2) (by decide)
  have e23 := change_adj hI hJ (a := 2) (b := 3) (by decide)
  have e34 := change_adj hI hJ (a := 3) (b := 4) (by decide)
  have b012 := bet 0 1 2 (by decide) (by decide)
  have b013 := bet 0 1 3 (by decide) (by decide)
  have b014 := bet 0 1 4 (by decide) (by decide)
  have b024 := bet 0 2 4 (by decide) (by decide)
  have b123 := bet 1 2 3 (by decide) (by decide)
  have b124 := bet 1 2 4 (by decide) (by decide)
  have b234 := bet 2 3 4 (by decide) (by decide)
  have c0 := change_cases I J 0
  have c1 := change_cases I J 1
  have c2 := change_cases I J 2
  have c3 := change_cases I J 3
  have c4 := change_cases I J 4
  clear bet
  generalize change I J 0 = d0 at *
  generalize change I J 1 = d1 at *
  generalize change I J 2 = d2 at *
  generalize change I J 3 = d3 at *
  generalize change I J 4 = d4 at *
  rcases c0 with rfl | rfl | rfl <;> rcases c1 with rfl | rfl | rfl <;>
    rcases c2 with rfl | rfl | rfl <;> first
      | (exfalso; omega)
      | (rcases c3 with rfl | rfl | rfl <;> rcases c4 with rfl | rfl | rfl <;> omega)

/-- The weight `[0 ∈ I] - [2 ∈ I] + [4 ∈ I]`. -/
def weight (I : Finset (Fin 5)) : ℤ :=
  (if 0 ∈ I then 1 else 0) - (if 2 ∈ I then 1 else 0) + (if 4 ∈ I then 1 else 0)

/-- The number of elements. -/
def size (I : Finset (Fin 5)) : ℤ :=
  (if 0 ∈ I then 1 else 0) + (if 1 ∈ I then 1 else 0) + (if 2 ∈ I then 1 else 0) +
    (if 3 ∈ I then 1 else 0) + (if 4 ∈ I then 1 else 0)

theorem weight_step {I J : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))}}
    (h : (skeleton path).Adj I J) : weight I.1 ≤ weight J.1 + 1 := by
  have := (change_sums I.2 J.2 h).1
  simp only [change] at this
  unfold weight
  linarith

theorem size_step {I J : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))}}
    (h : (skeleton path).Adj I J) : size I.1 ≤ size J.1 + 1 := by
  have := (change_sums I.2 J.2 h).2
  simp only [change] at this
  unfold size
  linarith

theorem bound_route {f : Finset (Fin 5) → ℤ}
    (hf : ∀ I J, (skeleton path).Adj I J → f I.1 ≤ f J.1 + 1)
    {I J : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))}}
    (p : (skeleton path).Walk I J) : f I.1 ≤ f J.1 + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := hf _ _ h
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

/-- The number of edges of a shortest route is exactly `n`. -/
def Distance (n : ℕ) (I J : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))}) : Prop :=
  RouteWithin path n I J ∧ ∀ m < n, ¬RouteWithin path m I J

/-- Distance at least three from a function that changes by at most one along an edge. -/
theorem far {f : Finset (Fin 5) → ℤ}
    (hf : ∀ I J, (skeleton path).Adj I J → f I.1 ≤ f J.1 + 1)
    {I J : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))}}
    (h : f J.1 + 3 ≤ f I.1) : ∀ m < 3, ¬RouteWithin path m I J := by
  rintro m hm ⟨p, hp⟩
  have := bound_route hf p
  omega

theorem indep {I : Finset (Fin 5)} (h : ∀ a ∈ I, ∀ b ∈ I, ¬path.Adj a b) :
    path.IsIndepSet (I : Set (Fin 5)) := fun a ha b hb _ => h a ha b hb

/-- The vertices `0` and `4`. -/
def ends : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))} :=
  ⟨{0, 4}, indep (by decide)⟩

/-- The vertex `2`. -/
def middle : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))} :=
  ⟨{2}, indep (by decide)⟩

/-- The vertices `0`, `2`, `4`. -/
def all : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))} :=
  ⟨{0, 2, 4}, indep (by decide)⟩

/-- The empty set. -/
def none : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))} :=
  ⟨∅, indep (by decide)⟩

theorem linked_single {V : Type*} {G : SimpleGraph V} (v : V) : Linked G {v} :=
  linked_of_hub (mem_singleton_self v) fun x hx => by
    rw [mem_singleton.mp hx]
    exact Within.refl (mem_singleton_self v)

theorem adj_of {I J : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))}} (v : Fin 5)
    (h : I.1 ∆ J.1 = {v}) : (skeleton path).Adj I J := by
  change Linked path (I.1 ∆ J.1)
  rw [h]
  exact linked_single v

/-- The vertices `2` and `4`. -/
def upper : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))} :=
  ⟨{2, 4}, indep (by decide)⟩

/-- The vertex `4`. -/
def last : {I : Finset (Fin 5) // path.IsIndepSet (I : Set (Fin 5))} :=
  ⟨{4}, indep (by decide)⟩

/-- Incomparable endpoints at distance exactly three. -/
theorem distance_incomparable : Distance 3 ends middle ∧
    ¬ends.1 ∆ right ⊆ middle.1 ∆ right ∧ ¬middle.1 ∆ right ⊆ ends.1 ∆ right := by
  have h1 : (skeleton path).Adj ends last := adj_of 0 (by decide)
  have h2 : (skeleton path).Adj last none := adj_of 4 (by decide)
  have h3 : (skeleton path).Adj none middle := adj_of 2 (by decide)
  exact ⟨⟨⟨.cons h1 (.cons h2 (.cons h3 .nil)), le_rfl⟩,
    far (f := weight) (fun _ _ => weight_step) (by decide)⟩, by decide, by decide⟩

/-- Comparable endpoints at distance exactly three. -/
theorem distance_comparable : Distance 3 all none ∧ none.1 ∆ right ⊆ all.1 ∆ right := by
  have h1 : (skeleton path).Adj all upper := adj_of 0 (by decide)
  have h2 : (skeleton path).Adj upper last := adj_of 2 (by decide)
  have h3 : (skeleton path).Adj last none := adj_of 4 (by decide)
  exact ⟨⟨⟨.cons h1 (.cons h2 (.cons h3 .nil)), le_rfl⟩,
    far (f := size) (fun _ _ => size_step) (by decide)⟩, by decide⟩

/-- A route of length zero. -/
theorem distance_zero : RouteWithin path 0 ends ends := ⟨.nil, le_rfl⟩

/-! ### Models of the hypotheses -/

/-- The criterion speaks about the path with the pair `ends`, `middle`. -/
theorem main_witness : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (R : Finset V) (_ : G.IsBipartiteWith ((Rᶜ : Finset V) : Set V) (R : Set V))
    (_ _ : {I : Finset V // G.IsIndepSet (I : Set V)}), True :=
  ⟨Fin 5, inferInstance, inferInstance, path, right, path_bipartite, ends, middle, trivial⟩

theorem decision_witness : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj) (R : Finset V)
    (_ : G.IsBipartiteWith ((Rᶜ : Finset V) : Set V) (R : Set V))
    (_ _ : {I : Finset V // G.IsIndepSet (I : Set V)}), True :=
  ⟨Fin 5, inferInstance, inferInstance, path, inferInstance, right, path_bipartite, ends, middle,
    trivial⟩

theorem empty_up (X : Finset (Fin 3)) : IsUp (⊥ : SimpleGraph (Fin 3)) ∅ X :=
  fun _ _ h => h.elim

theorem roof_model : Roof (⊥ : SimpleGraph (Fin 3)) ∅ {0} {1, 2} 1 2 ∅ := by
  refine ⟨disjoint_empty_left _, empty_up _, by decide, by decide, ?_, ?_, ⟨0, by decide⟩⟩
  · intro v hv
    have h : v = 1 ∨ v = 2 := by
      revert v
      decide
    refine mem_reach.mpr ⟨v, ?_, Within.refl hv⟩
    rcases h with rfl | rfl <;> decide
  · rw [show (({0} : Finset (Fin 3)) \ {1, 2}) ∪ ∅ = {0} by decide]
    exact linked_single 0

theorem bot_within {X : Finset (Fin 3)} {a b : Fin 3}
    (h : Within (⊥ : SimpleGraph (Fin 3)) X a b) : b = a :=
  h.stays (p := fun v => v = a) rfl fun _ _ _ _ he _ => he.elim

theorem zigzag_model : Zigzag (⊥ : SimpleGraph (Fin 3)) ∅ {0} {1, 2} 1 2 ∅ := by
  refine ⟨disjoint_empty_left _, empty_up _, empty_up _, by decide, by decide, by simp, by simp,
    ?_, ?_, ⟨0, by decide⟩⟩
  · intro v hv
    have h : v = 1 ∨ v = 2 := by
      revert v
      decide
    rcases h with rfl | rfl
    · exact mem_union_left _ (mem_reach_singleton.mpr (Within.refl (by decide)))
    · exact mem_union_right _ (mem_reach_singleton.mpr (Within.refl (by decide)))
  · have he : core (⊥ : SimpleGraph (Fin 3)) {0} {1, 2} 1 2 ∅ = {0} := by
      ext v
      simp only [core, mem_union, mem_inter, upPart, downPart, mem_reach_singleton]
      constructor
      · rintro ((h | h) | ⟨⟨_, h1⟩, h2⟩)
        · exact (mem_sdiff.mp h).1
        · simp at h
        · exact absurd ((bot_within h1).symm.trans (bot_within h2)) (by decide)
      · intro h
        rw [mem_singleton.mp h]
        exact Or.inl (Or.inl (by decide))
    rw [he]
    exact linked_single 0

/-- A feasible set of `Roof` with an added vertex: the vertex `2` joins `{1}` and `{3}`. -/
theorem roof_model_path : Roof path right {1} {3} 3 3 {2} := by
  refine ⟨by decide, by unfold IsUp; decide, by decide, by decide, ?_, ?_, ⟨1, by decide⟩⟩
  · intro v hv
    have h : v = 3 ∨ v = 2 := by
      revert v
      decide
    refine mem_reach.mpr ⟨3, by decide, ?_⟩
    rcases h with rfl | rfl
    · exact Within.refl (by decide)
    · exact Within.edge (by decide) (by decide) (by decide)
  · refine linked_of_hub (a := 1) (by decide) fun v hv => ?_
    have h : v = 1 ∨ v = 2 := by
      revert v
      decide
    rcases h with rfl | rfl
    · exact Within.refl (by decide)
    · exact Within.edge (by decide) (by decide) (by decide)

/-- A feasible set of `Zigzag` for incomparable upper sets, with the added vertex `2` and the
removed common vertex `1`. -/
theorem zigzag_model_path : Zigzag path right {0, 1} {1, 3} 2 1 {1, 2} := by
  refine ⟨by decide, by unfold IsUp; decide, by unfold IsUp; decide, by decide, by decide, ?_, ?_,
    ?_, ?_, ⟨0, by decide⟩⟩
  · intro v hv
    have h : v = 2 := by
      revert v
      decide
    rw [h]
    exact mem_reach_singleton.mpr (Within.refl (by decide))
  · intro v hv
    have h : v = 1 := by
      revert v
      decide
    rw [h]
    exact mem_reach_singleton.mpr (Within.refl (by decide))
  · intro v hv
    have h : v = 3 := by
      revert v
      decide
    rw [h]
    exact mem_union_left _ (mem_reach_singleton.mpr
      (Within.edge (by decide) (by decide) (by decide)))
  · have hb : ∀ v : Fin 5, v ∈ ({0, 1} : Finset (Fin 5)) \ {1, 3} ∪ {1, 2} →
        v ∈ core path {0, 1} {1, 3} 2 1 {1, 2} := fun v hv => mem_union_left _ hv
    have h0 := hb 0 (by decide)
    have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide)
    refine linked_of_hub h1 fun v hv => ?_
    have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      have hl : ∀ x : Fin 5, x ∈ ({0, 1} : Finset (Fin 5)) \ {1, 3} ∪ {1, 2} →
          x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      have hr : ∀ x : Fin 5, x ∈ ({1, 3} : Finset (Fin 5)) \ {0, 1} →
          x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      rcases mem_union.mp hv with h | h
      · exact hl v h
      · exact hr v (mem_inter.mp (mem_inter.mp h).1).1
    rcases h with rfl | rfl | rfl | rfl
    · exact Within.edge h1 h0 (by decide)
    · exact Within.refl h1
    · exact Within.edge h1 h2 (by decide)
    · exact (Within.edge h1 h2 (by decide)).trans (Within.edge h2 hv (by decide))

/-- The greatest feasible sets of these two models are nonempty. -/
theorem largest_nonempty : (roofLargest path right {1} {3} 3 3).Nonempty ∧
    (zigzagLargest path right {0, 1} {1, 3} 2 1).Nonempty :=
  ⟨⟨2, roof_model_path.subset_largest (by decide)⟩,
    ⟨1, zigzag_model_path.subset_largest (by decide)⟩⟩

theorem greatest_witness : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (R P Q : Finset V) (_ : IsUp G R P) (_ : IsUp G R Q) (u w : V),
    (∃ _ : {X | Roof G R P Q u w X}.Nonempty, True) ∧
      ∃ _ : {X | Zigzag G R P Q u w X}.Nonempty, True :=
  ⟨Fin 3, inferInstance, inferInstance, ⊥, ∅, {0}, {1, 2}, empty_up _, empty_up _, 1, 2,
    ⟨⟨∅, roof_model⟩, trivial⟩, ⟨⟨∅, zigzag_model⟩, trivial⟩⟩

end BipartiteThreeMoves.Sanity
