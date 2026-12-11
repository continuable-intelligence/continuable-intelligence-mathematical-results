import PartitionPolytope.Main

/-!
# Checks of the definitions
-/

set_option autoImplicit false

namespace PartitionPolytope

open Finset

/-- A cyclic exchange moves exactly the items of its cycle, and item `j` goes to the cluster of the
next item of the cycle; the moved items are in pairwise distinct clusters. So the clustering
difference graph without loops is one simple directed cycle. -/
theorem move_iff {α β : Type*} (p q : α → β) :
    Move p q ↔ ∃ τ : Equiv.Perm α, τ.IsCycle ∧ (∀ j, τ j ≠ j ↔ p j ≠ q j) ∧
      Set.InjOn p {j | p j ≠ q j} ∧ ∀ j, q j = p (τ j) := by
  constructor
  · rintro ⟨τ, hτ, hb, rfl⟩
    have h : ∀ j, τ j ≠ j ↔ p j ≠ (p ∘ τ) j := fun j =>
      ⟨fun hj hc => hj (hb (fun h' => hj (τ.injective h')) hj hc.symm),
        fun hj hc => hj (by rw [Function.comp_apply, hc])⟩
    refine ⟨τ, hτ, h, ?_, fun _ => rfl⟩
    intro j hj k hk hjk
    exact hb ((h j).2 hj) ((h k).2 hk) hjk
  · rintro ⟨τ, hτ, h, hb, hq⟩
    exact ⟨τ, hτ, fun j hj k hk hjk => hb ((h j).1 hj) ((h k).1 hk) hjk, funext hq⟩

/-- A cyclic exchange keeps the shape. -/
theorem Move.shape_eq {α β : Type*} [Fintype α] [DecidableEq β] {p q : α → β} (h : Move p q) :
    shape p = shape q := by
  obtain ⟨τ, -, -, rfl⟩ := h
  funext v
  exact (Finset.card_equiv τ fun j => by simp).symm

/-- All partitions of a walk have the same shape. -/
theorem shape_eq_of_walk {α β : Type*} [Fintype α] [DecidableEq β] {p q : α → β}
    (w : (exchangeGraph α β).Walk p q) : shape p = shape q := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (Move.shape_eq h).trans ih

/-- The bounds of `Statement` and `StatementOutDegree` are `t ≤ ⌈4k/3⌉`. -/
theorem length_le_iff (t k : ℕ) : 3 * t ≤ 4 * k + 2 ↔ t ≤ ⌈(4 * k : ℚ) / 3⌉₊ := by
  have h : ⌈(4 * k : ℚ) / 3⌉₊ = (4 * k + 2) / 3 := by
    refine le_antisymm (Nat.ceil_le.2 ?_) ?_
    · have h : 4 * k ≤ 3 * ((4 * k + 2) / 3) := by omega
      have h' : (4 * k : ℚ) ≤ 3 * (((4 * k + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast h
      linarith
    · by_contra hc
      have h1 := Nat.le_ceil ((4 * k : ℚ) / 3)
      have h3 : 3 * ⌈(4 * k : ℚ) / 3⌉₊ + 1 ≤ 4 * k := by omega
      have h4 : (3 * (⌈(4 * k : ℚ) / 3⌉₊ : ℚ) + 1) ≤ 4 * k := by exact_mod_cast h3
      linarith
  rw [h]
  omega

/-- Every partition with two nonempty clusters has a partner of the same shape outside the class:
so the bounds for the class are not bounds for the diameter of a polytope. -/
theorem exists_opposite {α β : Type*} [Fintype α] [DecidableEq β] (p : α → β) {j k : α}
    (hjk : p j ≠ p k) : ∃ p', shape p = shape p' ∧ ¬ NoOppositeArcs p p' := by
  classical
  refine ⟨p ∘ Equiv.swap j k, ?_, fun h => h ⟨j, k, ?_, ?_, ?_⟩⟩
  · funext v
    exact (Finset.card_equiv (Equiv.swap j k) fun i => by simp).symm
  · simp
  · simp
  · simpa using hjk

/-- The cyclic shift on three clusters satisfies the hypotheses of `Statement`. -/
theorem shift_witness : shape (id : Fin 3 → Fin 3) = shape (fun j : Fin 3 => j + 1) ∧
    NoOppositeArcs (id : Fin 3 → Fin 3) (fun j => j + 1) ∧
    (id : Fin 3 → Fin 3) ≠ fun j => j + 1 := by
  refine ⟨by decide, ?_, by decide⟩
  unfold NoOppositeArcs
  decide

/-- The hypotheses of both statements are satisfied by a pair of different partitions. -/
theorem statement_witness : ∃ (m n : ℕ) (p p' : Fin m → Fin n) (_ : shape p = shape p')
    (_ : NoOppositeArcs p p'), True :=
  ⟨3, 3, id, fun j => j + 1, shift_witness.1, shift_witness.2.1, trivial⟩

/-- The exchange of two items between two clusters is outside the class. -/
theorem swap_outside : ¬ NoOppositeArcs (id : Fin 2 → Fin 2) (fun j => j + 1) :=
  fun h => h ⟨0, 1, by decide, by decide, by decide⟩

/-- The target of two disjoint three-cycles. -/
def twoShifts : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]

theorem twoShifts_class : shape (id : Fin 6 → Fin 6) = shape twoShifts ∧
    NoOppositeArcs (id : Fin 6 → Fin 6) twoShifts ∧ maxSize (id : Fin 6 → Fin 6) = 1 := by
  refine ⟨by decide, ?_, by decide⟩
  unfold NoOppositeArcs
  decide

/-- The bound is attained for `κ₁ = 1`: two disjoint three-cycles need two exchanges. -/
theorem two_le_length (w : (exchangeGraph (Fin 6) (Fin 6)).Walk id twoShifts) : 2 ≤ w.length := by
  by_contra hcon
  have hl : w.length = 0 ∨ w.length = 1 := by omega
  rcases hl with hl | hl
  · have h := congrFun (SimpleGraph.Walk.eq_of_length_eq_zero hl) 0
    exact absurd h (by decide)
  · obtain ⟨τ, hτ, -, h⟩ := SimpleGraph.Walk.adj_of_length_eq_one hl
    have hτ' : ∀ j, τ j = twoShifts j := fun j => (congrFun h j).symm
    have h0 : τ 0 ≠ 0 := by rw [hτ']; decide
    have h3 : τ 3 ≠ 3 := by rw [hτ']; decide
    obtain ⟨i, hi⟩ := (hτ.sameCycle h0 h3).exists_pow_eq'
    have hstep : ∀ j : Fin 6, j < 3 → twoShifts j < 3 := by decide
    have hlt : ∀ i : ℕ, (τ ^ i) 0 < 3 := by
      intro i
      induction i with
      | zero => rw [pow_zero, Equiv.Perm.one_apply]; decide
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hτ']
        exact hstep _ ih
    have := hlt i
    rw [hi.2] at this
    exact absurd this (by decide)

end PartitionPolytope
