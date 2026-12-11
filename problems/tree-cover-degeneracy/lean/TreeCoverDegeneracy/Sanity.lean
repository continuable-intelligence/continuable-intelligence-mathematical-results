import TreeCoverDegeneracy.Statement

/-!
# The definitions on simple objects

`T(G)` is a minimum and `M₊(G)` is a maximum; both are at most the number of vertices. `T(G) = 1`
exactly for trees. Tree covers are the finite partitions of the vertex set into parts inducing
trees. The hypothesis of the statement holds for the complete graphs on at least two vertices and
for all graphs of minimum degree at least `⌈n/2⌉`.
-/

set_option autoImplicit false

namespace TreeCoverDegeneracy

open GraphNullity

section Nullity

variable {V : Type*} [Fintype V]

/-- The nullity is the number of vertices minus the rank. -/
theorem rank_add_nullity (A : Matrix V V ℝ) : A.rank + nullity A = Fintype.card V := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  exact h

theorem nullity_le (A : Matrix V V ℝ) : nullity A ≤ Fintype.card V := by
  have := rank_add_nullity A
  omega

open scoped Classical in
/-- The Laplacian matrix of `G` is positive semidefinite and described by `G`. -/
theorem describes_lapMatrix (G : SimpleGraph V) : Describes (G.lapMatrix ℝ) G := by
  refine ⟨SimpleGraph.isSymm_lapMatrix ℝ G, fun i j hij => ?_⟩
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij]

/-- `M₊(G)` is a maximum: the set of nullities is nonempty and bounded. -/
theorem maxPsdNullity_isGreatest (G : SimpleGraph V) :
    IsGreatest {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ nullity A = k}
      (maxPsdNullity G) := by
  classical
  have hb : BddAbove {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ nullity A = k} :=
    ⟨Fintype.card V, by rintro _ ⟨A, _, _, rfl⟩; exact nullity_le A⟩
  have hn : {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ nullity A = k}.Nonempty :=
    ⟨_, G.lapMatrix ℝ, G.posSemidef_lapMatrix ℝ, describes_lapMatrix G, rfl⟩
  exact ⟨Nat.sSup_mem hn hb, fun _ hk => le_csSup hb hk⟩

theorem maxPsdNullity_le (G : SimpleGraph V) : maxPsdNullity G ≤ Fintype.card V := by
  obtain ⟨A, _, _, h⟩ := (maxPsdNullity_isGreatest G).1
  exact h ▸ nullity_le A

/-- Every admissible matrix bounds `M₊(G)` from below. -/
theorem le_maxPsdNullity {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A.PosSemidef)
    (hG : Describes A G) :
    nullity A ≤ maxPsdNullity G :=
  (maxPsdNullity_isGreatest G).2 ⟨A, hA, hG, rfl⟩

/-- `M₊(G) ≥ 1` on a nonempty vertex set: the Laplacian matrix is singular. -/
theorem one_le_maxPsdNullity [Nonempty V] (G : SimpleGraph V) : 1 ≤ maxPsdNullity G := by
  classical
  refine le_trans ?_ (le_maxPsdNullity (G.posSemidef_lapMatrix ℝ) (describes_lapMatrix G))
  rw [nullity, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have := h (fun _ => 1) (by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact G.lapMatrix_mulVec_const_eq_zero)
  exact one_ne_zero (congrFun this v)

end Nullity

section Cover

variable {V : Type*}

theorem induce_singleton_isTree (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).IsTree := by
  have : Subsingleton ((({v} : Finset V) : Set V) : Type _) := by
    rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.coe_sort
  have : Nonempty ((({v} : Finset V) : Set V) : Type _) := ⟨⟨v, by simp⟩⟩
  exact SimpleGraph.IsTree.of_subsingleton

/-- The cover by single vertices. -/
theorem isTreeCover_singletons [Fintype V] (G : SimpleGraph V) :
    IsTreeCover G
      (Finset.univ.map ⟨fun v : V => ({v} : Finset V), Finset.singleton_injective⟩) := by
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_, fun v => ⟨{v}, by simp, by simp⟩⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hP
    obtain ⟨v, rfl⟩ := hP
    exact induce_singleton_isTree G v
  · rw [Finset.mem_coe, Finset.mem_map] at hP hQ
    obtain ⟨v, _, rfl⟩ := hP
    obtain ⟨w, _, rfl⟩ := hQ
    refine Finset.disjoint_singleton.mpr ?_
    rintro rfl
    exact hPQ rfl

/-- `T(G)` is a minimum: the set of sizes of tree covers is nonempty. -/
theorem treeCoverNumber_isLeast [Finite V] (G : SimpleGraph V) :
    IsLeast {k | ∃ C : Finset (Finset V), IsTreeCover G C ∧ C.card = k} (treeCoverNumber G) := by
  have := Fintype.ofFinite V
  exact ⟨Nat.sInf_mem ⟨_, _, isTreeCover_singletons G, rfl⟩, fun _ hk => Nat.sInf_le hk⟩

theorem treeCoverNumber_le [Fintype V] (G : SimpleGraph V) : treeCoverNumber G ≤ Fintype.card V :=
  (treeCoverNumber_isLeast G).2 ⟨_, isTreeCover_singletons G, by simp⟩

theorem one_le_treeCoverNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ treeCoverNumber G := by
  obtain ⟨C, hC, h⟩ := (treeCoverNumber_isLeast G).1
  obtain ⟨P, hP, _⟩ := hC.2.2 (Classical.arbitrary V)
  rw [← h]
  exact Finset.card_pos.mpr ⟨P, hP⟩

/-- A graph has tree cover number one exactly when it is a tree. -/
theorem treeCoverNumber_eq_one_iff [Finite V] (G : SimpleGraph V) :
    treeCoverNumber G = 1 ↔ G.IsTree := by
  have := Fintype.ofFinite V
  constructor
  · intro h
    obtain ⟨C, hC, hc⟩ := (treeCoverNumber_isLeast G).1
    obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp (hc.trans h)
    have hP : (P : Set V) = Set.univ := by
      ext v
      obtain ⟨Q, hQ, hv⟩ := hC.2.2 v
      rw [Finset.mem_singleton] at hQ
      simpa [hQ] using hv
    have ht := hC.1 P (by simp)
    rw [hP] at ht
    exact G.induceUnivIso.isTree_iff.mp ht
  · intro h
    have : Nonempty V := h.connected.nonempty
    refine le_antisymm ((treeCoverNumber_isLeast G).2
      ⟨{Finset.univ}, ⟨?_, ?_, fun v => ?_⟩, by simp⟩)
      (one_le_treeCoverNumber G)
    · intro P hP
      rw [Finset.mem_singleton] at hP
      rw [hP, Finset.coe_univ]
      exact G.induceUnivIso.isTree_iff.mpr h
    · simp
    · exact ⟨Finset.univ, by simp, Finset.mem_univ v⟩

/-- `T(K₁) = 1`. -/
theorem treeCoverNumber_of_subsingleton [Subsingleton V] [Nonempty V] (G : SimpleGraph V) :
    treeCoverNumber G = 1 :=
  (treeCoverNumber_eq_one_iff G).mpr SimpleGraph.IsTree.of_subsingleton

/-- Tree covers are the partitions of the vertex set into parts that induce trees. -/
theorem isTreeCover_iff_finpartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset (Finset V)) :
    IsTreeCover G C ↔ ∃ P : Finpartition (Finset.univ : Finset V), P.parts = C ∧
      ∀ p ∈ P.parts, (G.induce (p : Set V)).IsTree := by
  constructor
  · rintro ⟨ht, hd, hc⟩
    refine ⟨⟨C, Finset.supIndep_iff_pairwiseDisjoint.mpr hd, ?_, fun h => ?_⟩, rfl, ht⟩
    · ext v
      simpa [Finset.mem_sup] using hc v
    · obtain ⟨v, hv⟩ := (ht _ h).connected.nonempty
      simp at hv
  · rintro ⟨P, rfl, ht⟩
    refine ⟨ht, P.disjoint, fun v => ?_⟩
    obtain ⟨p, hp, hv⟩ := P.exists_mem (Finset.mem_univ v)
    exact ⟨p, hp, hv⟩

end Cover

section Hypothesis

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem DegeneracyAtLeast.anti {G : SimpleGraph V} {k l : ℕ} (h : DegeneracyAtLeast G l)
    (hkl : k ≤ l) :
    DegeneracyAtLeast G k :=
  let ⟨S, hS, hd⟩ := h
  ⟨S, hS, fun v hv => hkl.trans (hd v hv)⟩

omit [Fintype V] in
/-- The degeneracy is at least `k` exactly when some nonempty set induces a subgraph of minimum
degree at least `k`. -/
theorem degeneracyAtLeast_iff_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    DegeneracyAtLeast G k ↔ ∃ S : Finset V, S.Nonempty ∧ k ≤ (G.induce (S : Set V)).minDegree := by
  classical
  have key : ∀ (S : Finset V) (v : (S : Set V)),
      (G.induce (S : Set V)).degree v = (G.neighborSet v ∩ S).ncard := by
    intro S v
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, 
      ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun w => ⟨w.1.1, w.2, w.1.2⟩
        invFun := fun w => ⟨⟨w.1, w.2.2⟩, w.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  constructor
  · rintro ⟨S, hS, h⟩
    have : Nonempty (S : Set V) := hS.to_subtype
    refine ⟨S, hS, SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_⟩
    rw [key]
    exact h v v.2
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, fun v hv => ?_⟩
    rw [← key S ⟨v, hv⟩]
    exact h.trans ((G.induce (S : Set V)).minDegree_le_degree _)

/-- The minimum degree bounds the degeneracy from below. -/
theorem degeneracyAtLeast_of_minDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : k ≤ G.minDegree) : DegeneracyAtLeast G k := by
  refine ⟨Finset.univ, Finset.univ_nonempty, fun v _ => ?_⟩
  rw [Finset.coe_univ, Set.inter_univ, Set.ncard_eq_toFinset_card',
    ← SimpleGraph.neighborFinset_def, SimpleGraph.card_neighborFinset_eq_degree]
  exact h.trans (G.minDegree_le_degree v)

/-- The complete graphs on at least two vertices satisfy the hypotheses of the statement. -/
theorem complete_satisfies (h : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).Connected ∧
      DegeneracyAtLeast (⊤ : SimpleGraph V) ((Fintype.card V + 1) / 2) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨SimpleGraph.connected_top, degeneracyAtLeast_of_minDegree _ ?_⟩
  refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v => ?_
  rw [SimpleGraph.complete_graph_degree]
  omega

/-- Satisfiability of the hypotheses of `Statement`, in the form of its quantifiers. -/
theorem statement_witness :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.Connected)
      (_ : DegeneracyAtLeast G ((Fintype.card V + 1) / 2)), True :=
  have h := complete_satisfies (V := Fin 5) (by simp)
  ⟨Fin 5, inferInstance, ⊤, h.1, h.2, trivial⟩

/-- The hypothesis fails on one vertex, so `K₁` is outside the class (there `T = 1 ≤ M₊` anyway).
-/
theorem not_degeneracyAtLeast_one [Subsingleton V] [Nonempty V] (G : SimpleGraph V) :
    ¬ DegeneracyAtLeast G ((Fintype.card V + 1) / 2) := by
  rintro ⟨S, ⟨v, hv⟩, h⟩
  have h1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, fun w => Subsingleton.elim w v⟩
  have h2 := h v hv
  have h3 : G.neighborSet v ∩ (S : Set V) = ∅ := by
    ext w
    simp [Subsingleton.elim w v]
  rw [h3, h1] at h2
  simp at h2

end Hypothesis

end TreeCoverDegeneracy
