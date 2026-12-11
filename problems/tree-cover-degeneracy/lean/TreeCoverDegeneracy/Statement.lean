import TreeCoverDegeneracy.Basic

/-!
# The tree cover number and the positive semidefinite maximum nullity

The parameters `T(G)` and `M₊(G)` follow C. Bozeman, *On the tree cover number and the positive
semidefinite maximum nullity of a graph*, arXiv:1810.09728v3, Introduction. The question whether
`T(G) ≤ M₊(G)` for every graph is the conjecture of Barioli, Fallat, Mitchell and Narayan,
Electronic Journal of Linear Algebra 22 (2011), Section 4.

`Statement` is the case of connected simple graphs with a nonempty set `S` of vertices in which
every vertex has at least `⌈n/2⌉` neighbours inside `S`, that is, of degeneracy at least `⌈n/2⌉`.
-/

set_option autoImplicit false

namespace TreeCoverDegeneracy

open GraphNullity

section Parameters

variable {V : Type*}

/-- A tree cover of `G`: a collection of pairwise disjoint sets of vertices, each inducing a tree,
that cover all the vertices. A tree is connected, hence nonempty, so no member of the collection
is empty. -/
def IsTreeCover (G : SimpleGraph V) (C : Finset (Finset V)) : Prop :=
  (∀ P ∈ C, (G.induce (P : Set V)).IsTree) ∧ (C : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ v, ∃ P ∈ C, v ∈ P

/-- The tree cover number `T(G)`: the cardinality of a minimum tree cover. -/
noncomputable def treeCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ C : Finset (Finset V), IsTreeCover G C ∧ C.card = k}

variable [Fintype V]

/-- The maximum positive semidefinite nullity `M₊(G)`: the maximum of the nullity over the real
positive semidefinite matrices described by `G`. -/
noncomputable def maxPsdNullity (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ nullity A = k}

end Parameters

/-- The degeneracy of `G` is at least `k`: some nonempty set `S` of vertices is such that every
vertex of `S` has at least `k` neighbours in `S`. -/
def DegeneracyAtLeast {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ S).ncard

/-- For every connected simple graph `G` on `n` vertices whose degeneracy is at least `⌈n/2⌉`,
`T(G) ≤ M₊(G)`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    DegeneracyAtLeast G ((Fintype.card V + 1) / 2) → treeCoverNumber G ≤ maxPsdNullity G

end TreeCoverDegeneracy
