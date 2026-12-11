import Mathlib

/-!
# Distances between partitions without opposite arcs

The definitions follow Borgwardt, Dvorak, Frederickson, Nix and Yoo, *Improved Decomposition Bounds
for Partition Polytopes and Odd-Covers*, arXiv:2507.12748v2, Section 1.1.

The vertices of the partition polytope `PP(κ₁, …, κₙ)` are the partitions `p : [m] → [n]` of shape
`(κ₁, …, κₙ)`, and two of them are joined by an edge if and only if `p' = p ∘ τ` for a nontrivial
`p`-cycle `τ`. Conjecture 1.3 of the source asks for the diameter bound `⌈4κ₁/3⌉ + c`.
`Statement` is the bound `⌈4κ₁/3⌉` for the pairs `p, p'` whose clustering difference graph has no
two opposite arcs. `StatementOutDegree` is the same bound with the largest out-degree of that
graph, loops suppressed, in the place of `κ₁`.
-/

set_option autoImplicit false

namespace PartitionPolytope

open Finset

section Definitions

variable {α β : Type*}

/-- `τ` is a `p`-balanced permutation: `p` is injective on the items moved by `τ`. -/
def Balanced (p : α → β) (τ : Equiv.Perm α) : Prop := Set.InjOn p {j | τ j ≠ j}

/-- A cyclic exchange: `q = p ∘ τ` for a nontrivial `p`-cycle `τ`. -/
def Move (p q : α → β) : Prop := ∃ τ : Equiv.Perm α, τ.IsCycle ∧ Balanced p τ ∧ q = p ∘ τ

/-- The graph of cyclic exchanges on all partitions `p : α → β`. A cyclic exchange keeps the shape,
so its restriction to one shape is the graph of the partition polytope of this shape. -/
def exchangeGraph (α β : Type*) : SimpleGraph (α → β) where
  Adj p q := Move p q
  symm := ⟨by
    rintro p q ⟨τ, hτ, hb, rfl⟩
    refine ⟨τ⁻¹, hτ.inv, ?_, ?_⟩
    · have hmoved : ∀ j, τ⁻¹ j ≠ j → τ j ≠ j := fun j hj h =>
        hj (Equiv.Perm.inv_eq_iff_eq.2 h.symm)
      intro j hj k hk h
      exact τ.injective (hb (fun h' => hmoved j hj (τ.injective h'))
        (fun h' => hmoved k hk (τ.injective h')) h)
    · funext j
      simp⟩
  loopless := ⟨by
    rintro p ⟨τ, ⟨j, hj, -⟩, hb, h⟩
    exact hj (hb (fun h' => hj (τ.injective h')) hj (congrFun h j).symm)⟩

/-- No two opposite arcs in the clustering difference graph of `p, p'`, whose arcs are
`p j → p' j`: there are no items `j`, `j'` with arcs `a → b` and `b → a`, `a ≠ b`. -/
def NoOppositeArcs (p p' : α → β) : Prop :=
  ¬ ∃ j j', p j = p' j' ∧ p' j = p j' ∧ p j ≠ p' j

variable [Fintype α] [DecidableEq β]

/-- The shape of a partition: the sizes of its clusters. -/
def shape (p : α → β) (v : β) : ℕ := #{j | p j = v}

/-- The out-degree of a cluster in the clustering difference graph, loops suppressed. -/
def outDegree (p p' : α → β) (v : β) : ℕ := #{j | p j = v ∧ p' j ≠ v}

variable [Fintype β]

/-- The size `κ₁` of a largest cluster. -/
def maxSize (p : α → β) : ℕ := univ.sup (shape p)

/-- The largest out-degree of the clustering difference graph, loops suppressed. -/
def maxOutDegree (p p' : α → β) : ℕ := univ.sup (outDegree p p')

end Definitions

/-- Two partitions of the same shape without opposite arcs in their clustering difference graph
are joined by at most `⌈4κ₁/3⌉` cyclic exchanges (`3t ≤ 4κ₁ + 2` is `t ≤ ⌈4κ₁/3⌉`). -/
def Statement : Prop :=
  ∀ (m n : ℕ) (p p' : Fin m → Fin n), shape p = shape p' → NoOppositeArcs p p' →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p', 3 * w.length ≤ 4 * maxSize p + 2

/-- The same bound with the largest out-degree of the clustering difference graph. -/
def StatementOutDegree : Prop :=
  ∀ (m n : ℕ) (p p' : Fin m → Fin n), shape p = shape p' → NoOppositeArcs p p' →
    ∃ w : (exchangeGraph (Fin m) (Fin n)).Walk p p', 3 * w.length ≤ 4 * maxOutDegree p p' + 2

end PartitionPolytope
