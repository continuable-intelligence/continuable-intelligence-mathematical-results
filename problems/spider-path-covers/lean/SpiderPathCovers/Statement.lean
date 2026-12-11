import Mathlib

/-!
# Token sliding of `k`-path vertex covers on spiders

A `k`-path vertex cover (`k`-PVC) of a graph is a set of vertices that meets every path on `k`
vertices. One slide moves one token along one edge to an empty vertex, and the sets before and after
it are `k`-PVCs. A spider is a tree with at most one vertex of degree at least three.
-/

set_option autoImplicit false

namespace SpiderPathCovers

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

/-- A spider: a tree with at most one vertex of degree at least three (paths are included). -/
def IsSpider [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ ∀ u v, 3 ≤ G.degree u → 3 ≤ G.degree v → u = v

/-- Every reachable pair of `k`-PVCs of every spider on `n` vertices, for every `k ≥ 2`, is joined
by at most `C * n ^ 2` slides. -/
def SpiderBound (C : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsSpider G → ∀ X Y : Finset V, Reachable G k X Y →
      ∃ m, m ≤ C * Fintype.card V ^ 2 ∧ Route G k m X Y

/-- A quadratic number of slides suffices on spiders, with one constant for all `k`. -/
def Statement : Prop := ∃ C : ℕ, SpiderBound C

/-- The same with the constant `3`. -/
def StatementExplicit : Prop := SpiderBound 3

/-- On the path with `2 * m * k` vertices some reachable pair needs at least `k * (k - 1) * m ^ 2`
slides. -/
def StatementLower : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 1 ≤ m → ∃ X Y : Finset (Fin (2 * m * k)),
    Reachable (SimpleGraph.pathGraph (2 * m * k)) k X Y ∧
      ∀ l, Route (SimpleGraph.pathGraph (2 * m * k)) k l X Y → k * (k - 1) * m ^ 2 ≤ l

end SpiderPathCovers
