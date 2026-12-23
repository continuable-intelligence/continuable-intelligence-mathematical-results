import CayleyPGroupTimesTwo.Statement

set_option autoImplicit false

/-!
# Sanity of the statements

* `connected_iff_closure_eq_top`: for every group `M` and every `S ⊆ M`, the Cayley graph
  `mulCayley S` is connected iff `S` generates `M` (the reading "connected iff S generates G" of
  the sources, proved for every group).
* `card_prod_C2`, `three_le_card_iff`: `|P × ℤ₂| = 2 |P|`, so the hypothesis
  `3 ≤ |P × ℤ₂|` of `Statement` says exactly that `P` is nontrivial (the source's `r = 2`).
* `not_hasHamiltonianCycle_of_card_lt_three`: on fewer than three vertices no graph has a
  Hamiltonian cycle (a cycle has length at least three and a Hamiltonian cycle has length equal to
  the number of vertices); this holds for every finite vertex type.
* `witness_main`: `p = 3`, `P = ℤ₃` (written `Multiplicative (ZMod 3)`), `S = P × ℤ₂` satisfy every
  hypothesis of `Statement`; `witness_abelian`, `witness_pgroup`: `ℤ₃` with `S = ℤ₃` satisfies
  every hypothesis of `AbelianStatement` and of `PGroupStatement`.
* `two_vertices_fails`: for the trivial group `P = 1` (a `3`-group) the Cayley graph of `1 × ℤ₂`
  with `S = 1 × ℤ₂` is connected and has no Hamiltonian cycle: the hypothesis `3 ≤ |P × ℤ₂|` is
  essential.
* `empty_generators_fails`: with `S = ∅` the Cayley graph on `ℤ₃ × ℤ₂` is not connected and has
  no Hamiltonian cycle: the connectivity hypothesis is essential.

The facts about `mulCayley`, cardinalities and Hamiltonian cycles are proved for every group and
every finite vertex type; the witnesses are fixed objects (`ℤ₃`, `1 × ℤ₂`) used only to show
satisfiability and the essential boundaries.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- Left multiplication by `d` preserves reachability in a Cayley graph. -/
theorem reachable_mul_left {M : Type} [Group M] (S : Set M) (d : M) {u v : M}
    (h : (mulCayley S).Reachable u v) : (mulCayley S).Reachable (d * u) (d * v) := by
  let f : mulCayley S →g mulCayley S :=
    { toFun := fun x => d * x
      map_rel' := fun hxy => (mulCayley_adj_mul_iff_right).2 hxy }
  exact h.map f

/-- A Cayley graph is connected iff its generators generate the group. -/
theorem connected_iff_closure_eq_top {M : Type} [Group M] (S : Set M) :
    (mulCayley S).Connected ↔ Subgroup.closure S = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro g _
    obtain ⟨w⟩ := h.preconnected 1 g
    suffices key : ∀ u v : M, (mulCayley S).Walk u v →
        u ∈ Subgroup.closure S → v ∈ Subgroup.closure S from
      key _ _ w (Subgroup.one_mem _)
    intro u v w
    induction w with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      rw [mulCayley_adj] at hab
      obtain ⟨-, h1 | h1⟩ := hab
      · have e : b = a * (a⁻¹ * b) := by group
        rw [e]
        exact Subgroup.mul_mem _ ha (Subgroup.subset_closure h1)
      · have e : b = a * (b⁻¹ * a)⁻¹ := by group
        rw [e]
        exact Subgroup.mul_mem _ ha (Subgroup.inv_mem _ (Subgroup.subset_closure h1))
  · intro h
    have reach : ∀ g : M, (mulCayley S).Reachable 1 g := by
      intro g
      have hg : g ∈ Subgroup.closure S := h ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        by_cases hx1 : (1 : M) = x
        · rw [← hx1]
        · refine Adj.reachable ?_
          rw [mulCayley_adj]
          exact ⟨hx1, Or.inl (by simpa using hx)⟩
      | one => exact Reachable.refl _
      | mul x y _ _ hx hy =>
        refine hx.trans ?_
        simpa using reachable_mul_left S x hy
      | inv x _ hx =>
        have := reachable_mul_left S x⁻¹ hx
        simp only [mul_one, inv_mul_cancel] at this
        exact this.symm
    exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

/-- `|P × ℤ₂| = 2 |P|`. -/
theorem card_prod_C2 (P : Type) [Fintype P] : Fintype.card (P × C2) = 2 * Fintype.card P := by
  rw [Fintype.card_prod, mul_comm]
  rfl

/-- The hypothesis `3 ≤ |P × ℤ₂|` says exactly that `P` is nontrivial. -/
theorem three_le_card_iff (P : Type) [Fintype P] :
    3 ≤ Fintype.card (P × C2) ↔ Nontrivial P := by
  rw [card_prod_C2, ← Fintype.one_lt_card_iff_nontrivial]
  omega

/-- No graph on fewer than three vertices has a Hamiltonian cycle. -/
theorem not_hasHamiltonianCycle_of_card_lt_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : Fintype.card V < 3) : ¬ HasHamiltonianCycle G := by
  rintro ⟨a, c, hc⟩
  have h1 := hc.length_eq
  have h2 := hc.isCycle.three_le_length
  omega

/-- The complete Cayley graph `mulCayley univ` of a nonempty group is connected. -/
theorem connected_univ (M : Type) [Group M] : (mulCayley (Set.univ : Set M)).Connected := by
  rw [connected_iff_closure_eq_top]
  exact Subgroup.closure_univ

/-- `ℤ₃` is a `3`-group. -/
theorem isPGroup_Z3 : IsPGroup 3 (Multiplicative (ZMod 3)) :=
  IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card])

/-- Every hypothesis of `Statement` is satisfied by `p = 3`, `P = ℤ₃`, `S = P × ℤ₂`. -/
theorem witness_main :
    Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ IsPGroup 3 (Multiplicative (ZMod 3)) ∧
      3 ≤ Fintype.card (Multiplicative (ZMod 3) × C2) ∧
      (mulCayley (Set.univ : Set (Multiplicative (ZMod 3) × C2))).Connected :=
  ⟨Nat.prime_three, by decide, isPGroup_Z3, by rw [card_prod_C2]; simp, connected_univ _⟩

/-- Every hypothesis of `AbelianStatement` is satisfied by `A = ℤ₃`, `S = A`. -/
theorem witness_abelian :
    3 ≤ Fintype.card (Multiplicative (ZMod 3)) ∧
      (mulCayley (Set.univ : Set (Multiplicative (ZMod 3)))).Connected :=
  ⟨by simp, connected_univ _⟩

/-- Every hypothesis of `PGroupStatement` is satisfied by `p = 3`, `P = ℤ₃`, `S = P`. -/
theorem witness_pgroup :
    Nat.Prime 3 ∧ IsPGroup 3 (Multiplicative (ZMod 3)) ∧
      3 ≤ Fintype.card (Multiplicative (ZMod 3)) ∧
      (mulCayley (Set.univ : Set (Multiplicative (ZMod 3)))).Connected :=
  ⟨Nat.prime_three, isPGroup_Z3, by simp, connected_univ _⟩

/-- The trivial group is a `3`-group. -/
theorem isPGroup_unit : IsPGroup 3 Unit :=
  IsPGroup.of_card (n := 0) (by simp)

/-- For the trivial `3`-group `P = 1`, the connected Cayley graph of `1 × ℤ₂` with all elements
as generators has no Hamiltonian cycle: the hypothesis `3 ≤ |P × ℤ₂|` is essential. -/
theorem two_vertices_fails :
    IsPGroup 3 Unit ∧ ¬ 3 ≤ Fintype.card (Unit × C2) ∧
      (mulCayley (Set.univ : Set (Unit × C2))).Connected ∧
      ¬ HasHamiltonianCycle (mulCayley (Set.univ : Set (Unit × C2))) := by
  have hc : Fintype.card (Unit × C2) = 2 := by rw [card_prod_C2]; simp
  exact ⟨isPGroup_unit, by omega, connected_univ _,
    not_hasHamiltonianCycle_of_card_lt_three _ (by omega)⟩

/-- With no generators the Cayley graph on `ℤ₃ × ℤ₂` is not connected and has no Hamiltonian
cycle: the connectivity hypothesis is essential. -/
theorem empty_generators_fails :
    ¬ (mulCayley (∅ : Set (Multiplicative (ZMod 3) × C2))).Connected ∧
      ¬ HasHamiltonianCycle (mulCayley (∅ : Set (Multiplicative (ZMod 3) × C2))) := by
  refine ⟨?_, ?_⟩
  · rw [connected_iff_closure_eq_top, Subgroup.closure_empty]
    intro h
    have h1 := congrArg (fun H : Subgroup (Multiplicative (ZMod 3) × C2) =>
      (Multiplicative.ofAdd (1 : ZMod 3), (1 : C2)) ∈ H) h
    simp only [Subgroup.mem_top, eq_iff_iff, iff_true, Subgroup.mem_bot] at h1
    exact absurd (congrArg Prod.fst h1) (by decide)
  · rintro ⟨a, c, hc⟩
    exact hc.isCycle.isCircuit.ne_bot (mulCayley_empty)

end CayleyPGroupTimesTwo
