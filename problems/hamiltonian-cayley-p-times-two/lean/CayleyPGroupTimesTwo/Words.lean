import CayleyPGroupTimesTwo.Statement

set_option autoImplicit false

/-!
# Hamiltonian cycles of Cayley graphs as label words

A closed walk in a Cayley graph is determined by its start and its word of labels. This file
proves, for every finite group and every finite vertex type, that the two descriptions of a
Hamiltonian cycle agree:

* `hasHamiltonianCycle_of_cyclic`: a sequence `f 0, ..., f (n - 1)` of `n = |V| ≥ 3` distinct
  vertices with `f i ~ f (i + 1)` and `f n = f 0` gives a Hamiltonian cycle (through mathlib's
  `cycleGraph_isContained_iff`).
* `walkProd s i = s 0 * ⋯ * s (i - 1)`, `IsHamWord S s`: the prefix products of the word
  `s 0, ..., s (n - 1)` (labels in `S ∪ S⁻¹`) are distinct for `i < n = |M|` and return to `1`
  at `i = n`.
* `hasHamiltonianCycle_of_isHamWord` and `exists_isHamWord_of_hasHamiltonianCycle`: for `|M| ≥ 3`,
  `mulCayley S` has a Hamiltonian cycle iff some Hamiltonian label word exists
  (`hasHamiltonianCycle_iff_exists_isHamWord`).
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- Prefix products of a label word: `walkProd s i = s 0 * s 1 * ⋯ * s (i - 1)`. -/
def walkProd {M : Type} [Monoid M] (s : ℕ → M) : ℕ → M
  | 0 => 1
  | i + 1 => walkProd s i * s i

@[simp] theorem walkProd_zero {M : Type} [Monoid M] (s : ℕ → M) : walkProd s 0 = 1 := rfl

@[simp] theorem walkProd_succ {M : Type} [Monoid M] (s : ℕ → M) (i : ℕ) :
    walkProd s (i + 1) = walkProd s i * s i := rfl

/-- A Hamiltonian label word of the Cayley graph `mulCayley S` on the finite group `M`: the labels
`s 0, ..., s (|M| - 1)` lie in `S ∪ S⁻¹`, the prefix products are pairwise distinct for
`i < |M|`, and the full product is `1`. -/
structure IsHamWord {M : Type} [Group M] [Fintype M] (S : Set M) (s : ℕ → M) : Prop where
  mem : ∀ i, i < Fintype.card M → s i ∈ S ∨ (s i)⁻¹ ∈ S
  close : walkProd s (Fintype.card M) = 1
  inj : ∀ i j, i < Fintype.card M → j < Fintype.card M → walkProd s i = walkProd s j → i = j

/-- A cyclic sequence of `|V| ≥ 3` distinct vertices with consecutive vertices adjacent is a
Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_cyclic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → V) (h3 : 3 ≤ Fintype.card V)
    (hclose : f (Fintype.card V) = f 0)
    (hinj : ∀ i j, i < Fintype.card V → j < Fintype.card V → f i = f j → i = j)
    (hadj : ∀ i, i < Fintype.card V → G.Adj (f i) (f (i + 1))) : HasHamiltonianCycle G := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
  have hsucc : ∀ a : Fin (m + 3), G.Adj (f a.val) (f (a + 1).val) := by
    intro a
    rw [Fin.val_add_one]
    split_ifs with ha
    · have hav : a.val = m + 2 := by rw [ha]; rfl
      have h1 := hadj a.val (by omega)
      rw [hav, show m + 2 + 1 = Fintype.card V by omega, hclose] at h1
      rw [hav]
      exact h1
    · exact hadj a.val (by omega)
  have key : cycleGraph (m + 3) ⊑ G := by
    refine ⟨⟨⟨fun i => f i.val, ?_⟩, ?_⟩⟩
    · intro u v huv
      rw [cycleGraph_adj'] at huv
      rcases huv with h | h
      · have h1 : u - v = 1 := Fin.ext (by rw [h]; rfl)
        have h2 : u = v + 1 := by rw [← h1, add_sub_cancel]
        rw [h2]
        exact (hsucc v).symm
      · have h1 : v - u = 1 := Fin.ext (by rw [h]; rfl)
        have h2 : v = u + 1 := by rw [← h1, add_sub_cancel]
        rw [h2]
        exact hsucc u
    · intro a b hab
      exact Fin.ext (hinj _ _ (by omega) (by omega) hab)
  obtain ⟨v, p, hp, hlen⟩ := (cycleGraph_isContained_iff (by omega)).1 key
  exact ⟨v, p, (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq).2 ⟨hp, by omega⟩⟩

/-- A Hamiltonian label word gives a Hamiltonian cycle of the Cayley graph (on `≥ 3` vertices). -/
theorem hasHamiltonianCycle_of_isHamWord {M : Type} [Group M] [Fintype M] [DecidableEq M]
    {S : Set M} {s : ℕ → M} (hs : IsHamWord S s) (h3 : 3 ≤ Fintype.card M) :
    HasHamiltonianCycle (mulCayley S) := by
  refine hasHamiltonianCycle_of_cyclic _ (walkProd s) h3 (by rw [hs.close]; rfl) hs.inj ?_
  intro i hi
  rw [mulCayley_adj, walkProd_succ]
  refine ⟨?_, by simpa [mul_assoc] using hs.mem i hi⟩
  intro h
  have h' : walkProd s i = walkProd s (i + 1) := by rw [walkProd_succ]; exact h
  by_cases hi1 : i + 1 < Fintype.card M
  · exact absurd (hs.inj i (i + 1) hi hi1 h') (by omega)
  · have he : i + 1 = Fintype.card M := by omega
    rw [he, hs.close, ← walkProd_zero s] at h'
    have := hs.inj i 0 hi (by omega) h'
    omega

/-- A Hamiltonian cycle of a Cayley graph on a finite group gives a Hamiltonian label word. -/
theorem exists_isHamWord_of_hasHamiltonianCycle {M : Type} [Group M] [Fintype M]
    [DecidableEq M] {S : Set M} (h : HasHamiltonianCycle (mulCayley S)) :
    ∃ s : ℕ → M, IsHamWord S s := by
  obtain ⟨a, p, hp⟩ := h
  have hlen := hp.length_eq
  let x : ℕ → M := fun i => p.getVert i
  let s : ℕ → M := fun i => (x i)⁻¹ * x (i + 1)
  have hw : ∀ i, walkProd s i = a⁻¹ * x i := by
    intro i
    induction i with
    | zero => simp [x]
    | succ i ih => rw [walkProd_succ, ih]; simp [s, mul_assoc]
  refine ⟨s, ⟨?_, ?_, ?_⟩⟩
  · intro i hi
    have hadj := p.adj_getVert_succ (i := i) (by omega)
    rw [mulCayley_adj] at hadj
    rcases hadj.2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by simpa [s, x] using h1)
  · rw [hw, ← hlen]
    simp [x]
  · intro i j hi hj hij
    rw [hw, hw] at hij
    exact hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (mul_left_cancel hij)

/-- For `|M| ≥ 3`: the Cayley graph `mulCayley S` has a Hamiltonian cycle iff it has a
Hamiltonian label word. -/
theorem hasHamiltonianCycle_iff_exists_isHamWord {M : Type} [Group M] [Fintype M]
    [DecidableEq M] (S : Set M) (h3 : 3 ≤ Fintype.card M) :
    HasHamiltonianCycle (mulCayley S) ↔ ∃ s : ℕ → M, IsHamWord S s :=
  ⟨exists_isHamWord_of_hasHamiltonianCycle, fun ⟨_, hs⟩ => hasHamiltonianCycle_of_isHamWord hs h3⟩

end CayleyPGroupTimesTwo
