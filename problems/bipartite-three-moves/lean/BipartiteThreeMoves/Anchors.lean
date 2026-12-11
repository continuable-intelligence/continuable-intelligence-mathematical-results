import BipartiteThreeMoves.Decision

/-! # The last clause of the two feasibility conditions

On four vertices, the path `0 - 1 - 2` and the isolated vertex `3`, with `R = {1}`, `P = ∅`,
`Q = {1, 3}` and the anchors `1, 3`, the sets `{0}` and `{2}` satisfy all clauses of `Roof` and of
`Zigzag` except the last one, and their union does not. -/

set_option autoImplicit false

namespace BipartiteThreeMoves.Anchors

open Finset
open scoped symmDiff

universe u

variable {V : Type u} [DecidableEq V] (G : SimpleGraph V) (R P Q : Finset V) (u w : V)
  (X : Finset V)

/-- `Roof` without its last clause. -/
def RoofOpen : Prop :=
  Disjoint X (P ∪ Q) ∧ IsUp G R (P ∪ Q ∪ X) ∧ u ∈ (Q \ P) ∪ X ∧ w ∈ (Q \ P) ∪ X ∧
    (Q \ P) ∪ X ⊆ reach G ((Q \ P) ∪ X) {u, w} ∧ Linked G ((P \ Q) ∪ X)

/-- `Zigzag` without its last clause. -/
def ZigzagOpen : Prop :=
  Disjoint X (P ∆ Q) ∧ IsUp G R (P ∪ Q ∪ X) ∧ IsUp G R ((P ∩ Q) \ X) ∧
    u ∈ (Q \ P) ∪ (X \ P) ∧ w ∈ (Q \ P) ∪ (X ∩ P) ∧
    X \ P ⊆ upPart G P Q u X ∧ X ∩ P ⊆ downPart G P Q w X ∧
    Q \ P ⊆ upPart G P Q u X ∪ downPart G P Q w X ∧ Linked G (core G P Q u w X)

theorem roof_iff : Roof G R P Q u w X ↔ RoofOpen G R P Q u w X ∧ (base P Q u w).Nonempty := by
  simp only [Roof, RoofOpen, and_assoc]

theorem zigzag_iff :
    Zigzag G R P Q u w X ↔ ZigzagOpen G R P Q u w X ∧ (base P Q u w).Nonempty := by
  simp only [Zigzag, ZigzagOpen, and_assoc]

/-- If `P \ Q` is not empty, the last clause of the two conditions holds for all anchors. -/
theorem base_nonempty (h : (P \ Q).Nonempty) : (base P Q u w).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, mem_sdiff.mpr ⟨mem_union_left _ hx, fun hA =>
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hA).1⟩⟩

/-- If `P \ Q` is not empty, the last clause can be left out. -/
theorem clause_automatic (h : (P \ Q).Nonempty) :
    (Roof G R P Q u w X ↔ RoofOpen G R P Q u w X) ∧
      (Zigzag G R P Q u w X ↔ ZigzagOpen G R P Q u w X) := by
  rw [roof_iff, zigzag_iff]
  exact ⟨and_iff_left (base_nonempty P Q u w h), and_iff_left (base_nonempty P Q u w h)⟩

/-- The path `0 - 1 - 2` with the isolated vertex `3`. -/
def graph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i ≠ 3 ∧ j ≠ 3 ∧ (i = 1 ∨ j = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun i j => by unfold graph; infer_instance

theorem graph_bipartite :
    graph.IsBipartiteWith ((({1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) : Set (Fin 4))
      (({1} : Finset (Fin 4)) : Set (Fin 4)) where
  disjoint := by
    rw [coe_compl]
    exact disjoint_compl_left
  mem_of_adj := by
    intro v w h
    rw [mem_coe, mem_coe, mem_coe, mem_coe]
    revert v w
    decide

theorem empty_up : IsUp graph {1} ∅ := fun _ _ _ _ _ h => (notMem_empty _ h).elim

theorem full_up : IsUp graph {1} {1, 3} := by
  unfold IsUp
  decide

theorem singletons : RoofOpen graph {1} ∅ {1, 3} 1 3 {0} ∧ RoofOpen graph {1} ∅ {1, 3} 1 3 {2} ∧
    ZigzagOpen graph {1} ∅ {1, 3} 1 3 {0} ∧ ZigzagOpen graph {1} ∅ {1, 3} 1 3 {2} := by
  unfold RoofOpen ZigzagOpen core upPart downPart
  simp only [← reachRun_fst, ← linkedRun_fst]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem union_fails : ¬RoofOpen graph {1} ∅ {1, 3} 1 3 {0, 2} ∧
    ¬ZigzagOpen graph {1} ∅ {1, 3} 1 3 {0, 2} := by
  unfold RoofOpen ZigzagOpen core upPart downPart
  simp only [← reachRun_fst, ← linkedRun_fst]
  refine ⟨?_, ?_⟩ <;> decide

/-- Without the last clause the two families are not closed under union. -/
theorem not_supClosed : ¬SupClosed {X | RoofOpen graph {1} ∅ {1, 3} 1 3 X} ∧
    ¬SupClosed {X | ZigzagOpen graph {1} ∅ {1, 3} 1 3 X} := by
  have e : ({0} : Finset (Fin 4)) ⊔ {2} = {0, 2} := by decide
  obtain ⟨h1, h2, h3, h4⟩ := singletons
  refine ⟨fun h => union_fails.1 ?_, fun h => union_fails.2 ?_⟩
  · have := h h1 h2
    rwa [e] at this
  · have := h h3 h4
    rwa [e] at this

end BipartiteThreeMoves.Anchors
