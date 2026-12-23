import ConwayThrackle.GenParity
import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option autoImplicit false

/-!
# Two cycles in a graph with more edges than vertices

The bridge from graphs with directed edges to mathlib's simple graphs: `sgOf G keep` is the simple
graph of the edges of `G` that satisfy `keep`; its edge set has at least as many elements as the
kept edges (`card_le_edgeSet`, by the simplicity of `G`), and a cyclic walk of it is a `GCycle` of
`G` with kept edges (`exists_gcycle`). An acyclic graph on a finite nonempty vertex set has fewer
edges than vertices (`card_edgeSet_lt_of_isAcyclic`: it extends to a spanning tree of the complete
graph, mathlib `Connected.exists_isTree_le_of_le_of_isAcyclic`, `isTree_iff_connected_and_card`).

Hence (`exists_two_cycles`): a finite graph with `|E| > |V|` has a cycle `C`, and, after deleting
one edge of `C`, still `|E| - 1 ≥ |V|` edges, so a second cycle `D` that avoids that edge of `C`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt nxt_val prv)

variable {V E : Type} {G : DGraph V E}

/-- The edge `e` joins the vertices `x` and `y` (in either direction). -/
def Joins (G : DGraph V E) (e : E) (x y : V) : Prop :=
  (G.tl e = x ∧ G.hd e = y) ∨ (G.tl e = y ∧ G.hd e = x)

theorem Joins.symm {e : E} {x y : V} (h : Joins G e x y) : Joins G e y x := Or.symm h

/-- Two edges joining the same two vertices are equal (the graph is simple). -/
theorem Joins.unique {e f : E} {x y : V} (he : Joins G e x y) (hf : Joins G f x y) : e = f := by
  apply G.simple
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- The simple graph on `V` of the edges of `G` that satisfy `keep`. -/
def sgOf (G : DGraph V E) (keep : E → Prop) : SimpleGraph V where
  Adj x y := ∃ e, keep e ∧ Joins G e x y
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun x ⟨e, _, h⟩ => by
    rcases h with h | h <;> exact G.tl_ne_hd e (h.1.trans h.2.symm)⟩

/-- The kept edges inject into the edge set of `sgOf G keep`. -/
theorem card_le_edgeSet [Finite V] (keep : E → Prop) :
    Nat.card {e // keep e} ≤ Nat.card (sgOf G keep).edgeSet := by
  classical
  refine Nat.card_le_card_of_injective
    (fun e => ⟨s(G.tl e.1, G.hd e.1),
      (SimpleGraph.mem_edgeSet _).mpr ⟨e.1, e.2, Or.inl ⟨rfl, rfl⟩⟩⟩) ?_
  intro e f hef
  have h := congrArg Subtype.val hef
  simp only [Sym2.eq_iff] at h
  exact Subtype.ext (G.simple e.1 f.1 h)

/-- An acyclic graph on a finite nonempty vertex set has fewer edges than vertices
(it extends to a spanning tree of the complete graph). -/
theorem card_edgeSet_lt_of_isAcyclic [Finite V] [Nonempty V] (H : SimpleGraph V)
    (h : H.IsAcyclic) : Nat.card H.edgeSet < Nat.card V := by
  obtain ⟨F, hHF, -, hF⟩ :=
    (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top h
  have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp hF).2
  have h2 : Nat.card H.edgeSet ≤ Nat.card F.edgeSet :=
    Nat.card_mono (Set.toFinite _) (SimpleGraph.edgeSet_subset_edgeSet.mpr hHF)
  omega

/-- A cyclic walk of `sgOf G keep` gives a cycle of `G` all of whose edges are kept. -/
theorem exists_gcycle (keep : E → Prop) {u : V} (c : (sgOf G keep).Walk u u) (hc : c.IsCycle) :
    ∃ C : GCycle G c.length, ∀ k, keep (C.a k) := by
  classical
  have hadj : ∀ k : Fin c.length,
      ∃ e, keep e ∧ Joins G e (c.getVert k.val) (c.getVert (nxt k).val) := by
    intro k
    have h := c.adj_getVert_succ k.isLt
    have hn : c.getVert (nxt k).val = c.getVert (k.val + 1) := by
      rw [nxt_val]
      split_ifs with h'
      · rw [c.getVert_zero, h', c.getVert_length]
      · rfl
    rw [hn]
    exact h
  choose a ha using hadj
  refine ⟨{ v := fun k => c.getVert k.val, a := a, v_inj := ?_, a_ends := fun k => (ha k).2 },
    fun k => (ha k).1⟩
  intro k j hkj
  have hk := k.isLt
  have hj := j.isLt
  exact Fin.ext (hc.getVert_injOn' (show k.val ≤ c.length - 1 by omega)
    (show j.val ≤ c.length - 1 by omega) hkj)

/-- A graph with `|E| > |V|` has a cycle, and a second cycle avoiding one edge of the first. -/
theorem exists_two_cycles [Finite V] [Finite E] (h : Nat.card V < Nat.card E) :
    ∃ (p q : ℕ) (C : GCycle G p) (D : GCycle G q), 3 ≤ p ∧ 3 ≤ q ∧
      ∃ k, ∀ m, D.a m ≠ C.a k := by
  classical
  have hE : Nonempty E := by
    rcases (Nat.card_pos_iff.mp (by omega : 0 < Nat.card E)) with ⟨he, -⟩
    exact he
  obtain ⟨e₀⟩ := hE
  have : Nonempty V := ⟨G.tl e₀⟩
  -- the first cycle
  have hc1 : ¬ (sgOf G (fun _ => True)).IsAcyclic := by
    intro hac
    have h1 := card_edgeSet_lt_of_isAcyclic _ hac
    have h2 := card_le_edgeSet (G := G) (fun _ => True)
    have h3 : Nat.card {e : E // True} = Nat.card E := Nat.card_congr (Equiv.subtypeUnivEquiv
      (fun _ => trivial))
    omega
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hc1
  obtain ⟨u, c, hc⟩ := hc1
  obtain ⟨C, -⟩ := exists_gcycle _ c hc
  have hp := hc.three_le_length
  set k₀ : Fin c.length := ⟨0, by omega⟩
  -- the second cycle, without the edge `C.a k₀`
  have hc2 : ¬ (sgOf G (fun e => e ≠ C.a k₀)).IsAcyclic := by
    intro hac
    have h1 := card_edgeSet_lt_of_isAcyclic _ hac
    have h2 := card_le_edgeSet (G := G) (fun e => e ≠ C.a k₀)
    have h3 : Nat.card {e : E // e ≠ C.a k₀} + 1 = Nat.card E := by
      have := Fintype.ofFinite E
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
      have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
      omega
    omega
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hc2
  obtain ⟨u', d, hd⟩ := hc2
  obtain ⟨D, hD⟩ := exists_gcycle _ d hd
  exact ⟨_, _, C, D, hp, hd.three_le_length, k₀, hD⟩

end ConwayThrackle.Gen
