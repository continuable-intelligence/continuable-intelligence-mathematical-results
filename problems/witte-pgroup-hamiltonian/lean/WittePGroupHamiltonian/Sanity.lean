import WittePGroupHamiltonian.Statement
import CayleyPGroupTimesTwo.Sanity

set_option autoImplicit false

/-!
# Sanity of `Statement`

* `connected_iff_closure_eq_top`: for every group `M` and every `S ⊆ M`, `mulCayley S` is
  connected iff `S` generates `M` (proved for every group; the proof is the one of the copied
  module `CayleyPGroupTimesTwo.Sanity`).
* `not_hasHamiltonianCycle_of_card_lt_three`: on fewer than three vertices no graph has a
  Hamiltonian cycle (every finite vertex type).
* `witness_main`: `p = 3`, `P = ℤ₃` (written `Multiplicative (ZMod 3)`), `S = P` satisfy every
  hypothesis of `Statement`, in the telescope form read by the gate.
* `witness_two`: `p = 2`, `P = ℤ₄`, `S = P` satisfy every hypothesis: the prime `2` is inside
  the range of `Statement`.
* `two_vertices_fails`: for the `2`-group `ℤ₂` the Cayley graph with `S = ℤ₂` is connected and
  has no Hamiltonian cycle: the hypothesis `3 ≤ |P|` is essential. `one_vertex_fails`: the same
  for the trivial group (a `3`-group, one vertex).
* `empty_generators_fails`: with `S = ∅` the Cayley graph on `ℤ₃` is not connected and has no
  Hamiltonian cycle: the connectivity hypothesis is essential.

The witnesses are fixed objects (`ℤ₃`, `ℤ₄`, `ℤ₂`, `1`), used only to show satisfiability and
the essential boundaries. Whether the hypothesis `IsPGroup p P` is essential is the folklore
conjecture quoted in `Statement.lean` (no connected Cayley graph on at least three vertices
without a Hamiltonian cycle is known), so no witness is offered for it.
-/

namespace WittePGroupHamiltonian

open SimpleGraph

/-- A Cayley graph is connected iff its generators generate the group. -/
theorem connected_iff_closure_eq_top {M : Type} [Group M] (S : Set M) :
    (mulCayley S).Connected ↔ Subgroup.closure S = ⊤ :=
  CayleyPGroupTimesTwo.connected_iff_closure_eq_top S

/-- No graph on fewer than three vertices has a Hamiltonian cycle. -/
theorem not_hasHamiltonianCycle_of_card_lt_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : Fintype.card V < 3) : ¬ HasHamiltonianCycle G := by
  rintro ⟨a, c, hc⟩
  have h1 := hc.length_eq
  have h2 := hc.isCycle.three_le_length
  omega

/-- The complete Cayley graph `mulCayley univ` of a group is connected. -/
theorem connected_univ (M : Type) [Group M] : (mulCayley (Set.univ : Set M)).Connected := by
  rw [connected_iff_closure_eq_top]
  exact Subgroup.closure_univ

/-- `ℤ₃` is a `3`-group. -/
theorem isPGroup_Z3 : IsPGroup 3 (Multiplicative (ZMod 3)) :=
  IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card])

/-- `ℤ₄` is a `2`-group. -/
theorem isPGroup_Z4 : IsPGroup 2 (Multiplicative (ZMod 4)) :=
  IsPGroup.of_card (n := 2) (by simp [Nat.card_eq_fintype_card])

/-- `ℤ₂` is a `2`-group. -/
theorem isPGroup_Z2 : IsPGroup 2 (Multiplicative (ZMod 2)) :=
  IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card])

/-- The trivial group is a `3`-group. -/
theorem isPGroup_unit : IsPGroup 3 Unit :=
  IsPGroup.of_card (n := 0) (by simp)

/-- Every hypothesis of `Statement` is satisfied by `p = 3`, `P = ℤ₃`, `S = P`. -/
theorem witness_main : ∃ p : ℕ, ∃ _ : p.Prime, ∃ P : Type, ∃ _ : Group P, ∃ _ : Fintype P,
    ∃ _ : DecidableEq P, ∃ _ : IsPGroup p P, ∃ _ : 3 ≤ Fintype.card P,
      ∃ S : Set P, ∃ _ : (mulCayley S).Connected, True :=
  ⟨3, Nat.prime_three, Multiplicative (ZMod 3), inferInstance, inferInstance, inferInstance,
    isPGroup_Z3, by simp, Set.univ, connected_univ _, trivial⟩

/-- Every hypothesis of `Statement` is satisfied by `p = 2`, `P = ℤ₄`, `S = P`. -/
theorem witness_two :
    Nat.Prime 2 ∧ IsPGroup 2 (Multiplicative (ZMod 4)) ∧
      3 ≤ Fintype.card (Multiplicative (ZMod 4)) ∧
      (mulCayley (Set.univ : Set (Multiplicative (ZMod 4)))).Connected :=
  ⟨Nat.prime_two, isPGroup_Z4, by simp, connected_univ _⟩

/-- For the `2`-group `ℤ₂` the connected Cayley graph with all elements as generators has no
Hamiltonian cycle: the hypothesis `3 ≤ |P|` is essential. -/
theorem two_vertices_fails :
    IsPGroup 2 (Multiplicative (ZMod 2)) ∧ ¬ 3 ≤ Fintype.card (Multiplicative (ZMod 2)) ∧
      (mulCayley (Set.univ : Set (Multiplicative (ZMod 2)))).Connected ∧
      ¬ HasHamiltonianCycle (mulCayley (Set.univ : Set (Multiplicative (ZMod 2)))) := by
  have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := by simp
  exact ⟨isPGroup_Z2, by omega, connected_univ _,
    not_hasHamiltonianCycle_of_card_lt_three _ (by omega)⟩

/-- For the trivial `3`-group the (connected, one-vertex) Cayley graph has no Hamiltonian
cycle. -/
theorem one_vertex_fails :
    IsPGroup 3 Unit ∧ ¬ 3 ≤ Fintype.card Unit ∧
      (mulCayley (Set.univ : Set Unit)).Connected ∧
      ¬ HasHamiltonianCycle (mulCayley (Set.univ : Set Unit)) := by
  have hc : Fintype.card Unit = 1 := by simp
  exact ⟨isPGroup_unit, by omega, connected_univ _,
    not_hasHamiltonianCycle_of_card_lt_three _ (by omega)⟩

/-- With no generators the Cayley graph on `ℤ₃` is not connected and has no Hamiltonian cycle:
the connectivity hypothesis is essential. -/
theorem empty_generators_fails :
    ¬ (mulCayley (∅ : Set (Multiplicative (ZMod 3)))).Connected ∧
      ¬ HasHamiltonianCycle (mulCayley (∅ : Set (Multiplicative (ZMod 3)))) := by
  refine ⟨?_, ?_⟩
  · rw [connected_iff_closure_eq_top, Subgroup.closure_empty]
    intro h
    have h1 := congrArg (fun H : Subgroup (Multiplicative (ZMod 3)) =>
      Multiplicative.ofAdd (1 : ZMod 3) ∈ H) h
    simp only [Subgroup.mem_top, eq_iff_iff, iff_true, Subgroup.mem_bot] at h1
    exact absurd h1 (by decide)
  · rintro ⟨a, c, hc⟩
    exact hc.isCycle.isCircuit.ne_bot (mulCayley_empty)

end WittePGroupHamiltonian
