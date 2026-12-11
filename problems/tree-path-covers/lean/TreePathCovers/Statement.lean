import Mathlib

/-!
# Token sliding of `k`-path vertex covers on trees

A `k`-path vertex cover (`k`-PVC) of a graph is a set of vertices that meets every path on `k`
vertices. One slide moves one token along one edge to an empty vertex, and the sets before and after
it are `k`-PVCs. Sequences of slides are measured by their number of slides.
-/

set_option autoImplicit false

namespace TreePathCovers

variable {V : Type}

/-- `S` meets every path on exactly `k` vertices. -/
def IsPVC (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length + 1 = k → ∃ x ∈ p.support, x ∈ S

/-- One slide: a token moves along an edge to an empty vertex; both sets are `k`-PVCs. -/
def Slide [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (S T : Finset V) : Prop :=
  IsPVC G k S ∧ IsPVC G k T ∧ ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S ∧ T = insert v (S.erase u)

/-- `Route G k m S T`: a sequence of exactly `m` slides from the `k`-PVC `S` to the `k`-PVC `T`. -/
inductive Route [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : ℕ → Finset V → Finset V → Prop
  | nil {S : Finset V} : IsPVC G k S → Route G k 0 S S
  | cons {m : ℕ} {S T U : Finset V} : Slide G k S T → Route G k m T U → Route G k (m + 1) S U

/-- `Y` is reachable from `X` by slides. -/
def Reachable [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (X Y : Finset V) : Prop :=
  ∃ m, Route G k m X Y

/-- Every reachable pair of `k`-PVCs of every tree on `n` vertices, for every `k ≥ 2`, is joined by
at most `C * n ^ d` slides. -/
def TreeBound (C d : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ X Y : Finset V, Reachable G k X Y → ∃ m, m ≤ C * Fintype.card V ^ d ∧ Route G k m X Y

/-- A polynomial number of slides suffices on trees, with one polynomial for all `k`. -/
def Statement : Prop := ∃ C d : ℕ, TreeBound C d

/-- The same with the polynomial `6 * n ^ 4`. -/
def StatementExplicit : Prop := TreeBound 6 4

end TreePathCovers
