import Mathlib

/-!
# Routes of length at most three on bipartite independent-set polytopes

Vertices of the independent-set polytope of a finite graph `G` are the independent sets, and two
of them are joined by an edge exactly when `G[I ∆ J]` is connected (Chvátal). For a bipartite `G`
with classes `Rᶜ` and `R` the map `I ↦ I ∆ R` turns independent sets into *upper sets* (sets
containing every neighbour in `R` of each of their members outside `R`) and keeps symmetric
differences. The criterion below is written for the upper sets `P = I ∆ R`, `Q = J ∆ R`.

Each test fixes two anchor vertices `u, w`. The feasible sets for fixed anchors are closed under
union, and the test inspects only the largest of them, which is reached from all admissible
vertices by at most `|V|` rounds of an explicit deletion operator.
-/

set_option autoImplicit false

namespace BipartiteThreeMoves

open Finset
open scoped symmDiff

universe u

variable {V : Type u}

section Model

variable (G : SimpleGraph V)

/-- The subgraph induced by `X` is connected; in particular `X` is nonempty. -/
def Linked (X : Finset V) : Prop := (G.induce (X : Set V)).Connected

variable [DecidableEq V]

/-- The graph of the independent-set polytope: vertices are independent sets, and `I, J` are
adjacent when `G[I ∆ J]` is connected. -/
def skeleton : SimpleGraph {I : Finset V // G.IsIndepSet (I : Set V)} where
  Adj I J := Linked G (I.1 ∆ J.1)
  symm := ⟨fun I J h => by rwa [symmDiff_comm] at h⟩
  loopless := ⟨fun I h => by
    obtain ⟨x⟩ := h.nonempty
    simpa using x.2⟩

/-- There is a route of at most `l` edges between `I` and `J`. -/
def RouteWithin (l : ℕ) (I J : {I : Finset V // G.IsIndepSet (I : Set V)}) : Prop :=
  ∃ p : (skeleton G).Walk I J, p.length ≤ l

end Model

section Tests

variable (G : SimpleGraph V) (R : Finset V)

/-- An upper set contains the neighbours in `R` of each of its members outside `R`. -/
def IsUp (X : Finset V) : Prop := ∀ a b, G.Adj a b → a ∉ R → b ∈ R → a ∈ X → b ∈ X

open Classical in
/-- The vertices of `X` that can be reached inside `G[X]` from a member of `S ∩ X`. -/
noncomputable def reach (X S : Finset V) : Finset V :=
  X.filter fun v => ∃ s ∈ S, ∃ (hs : s ∈ X) (hv : v ∈ X),
    (G.induce (X : Set V)).Reachable ⟨s, hs⟩ ⟨v, hv⟩

variable [DecidableEq V]

/-- Three increasing steps: `P ⊆ Q`, and after removing the components of two vertices `u, w` of
`Q \ P` at most one component of `G[Q \ P]` is left. Equivalently `G[Q \ P]` has one, two or three
components. -/
def IntervalTest (P Q : Finset V) : Prop :=
  P ⊆ Q ∧ ∃ u ∈ Q \ P, ∃ w ∈ Q \ P,
    ∀ x ∈ (Q \ P) \ reach G (Q \ P) {u, w}, ∀ y ∈ (Q \ P) \ reach G (Q \ P) {u, w},
      y ∈ reach G (Q \ P) {x}

/-! ### Two steps up, one step down

The middle state above both endpoints is `P ∪ Q ∪ X` with `X` outside `P ∪ Q`. -/

/-- The vertices from which the connection of `(P \ Q) ∪ X` is grown. -/
def base (P Q : Finset V) (u w : V) : Finset V := ((P \ Q) ∪ {u, w}) \ (Q \ P)

/-- `P ∪ Q ∪ X` is an upper set, every vertex of `(Q \ P) ∪ X` is connected to one of its members
`u, w` inside it, and `(P \ Q) ∪ X` is connected. -/
def Roof (P Q : Finset V) (u w : V) (X : Finset V) : Prop :=
  Disjoint X (P ∪ Q) ∧ IsUp G R (P ∪ Q ∪ X) ∧ u ∈ (Q \ P) ∪ X ∧ w ∈ (Q \ P) ∪ X ∧
    (Q \ P) ∪ X ⊆ reach G ((Q \ P) ∪ X) {u, w} ∧ Linked G ((P \ Q) ∪ X) ∧
    (base P Q u w).Nonempty

open Classical in
/-- One deletion round for `Roof`. -/
noncomputable def roofRound (P Q : Finset V) (u w : V) (X : Finset V) : Finset V :=
  X.filter fun v => v ∈ reach G ((P \ Q) ∪ X) (base P Q u w) ∧
    v ∈ reach G ((Q \ P) ∪ X) {u, w} ∧ ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ X

/-! ### Up, down, up

The states are `P ∪ up` and `Q \ down`, where `X` collects the vertices outside `P ∪ Q` that are
added and the vertices of `P ∩ Q` that are removed. -/

/-- The support of the first move: what `u` reaches in `(Q \ P) ∪ (X \ P)`. -/
noncomputable def upPart (P Q : Finset V) (u : V) (X : Finset V) : Finset V :=
  reach G ((Q \ P) ∪ (X \ P)) {u}

/-- The support of the last move: what `w` reaches in `(Q \ P) ∪ (X ∩ P)`. -/
noncomputable def downPart (P Q : Finset V) (w : V) (X : Finset V) : Finset V :=
  reach G ((Q \ P) ∪ (X ∩ P)) {w}

/-- The support of the middle move. -/
noncomputable def core (P Q : Finset V) (u w : V) (X : Finset V) : Finset V :=
  (P \ Q) ∪ X ∪ ((Q \ P) ∩ upPart G P Q u X ∩ downPart G P Q w X)

/-- `X` avoids `P ∆ Q`; `P ∪ Q ∪ X` and `(P ∩ Q) \ X` are upper sets; the added vertices and `u`
lie in the first support, the removed vertices and `w` in the last one, the two supports cover
`Q \ P`, and the middle support is connected. -/
def Zigzag (P Q : Finset V) (u w : V) (X : Finset V) : Prop :=
  Disjoint X (P ∆ Q) ∧ IsUp G R (P ∪ Q ∪ X) ∧ IsUp G R ((P ∩ Q) \ X) ∧
    u ∈ (Q \ P) ∪ (X \ P) ∧ w ∈ (Q \ P) ∪ (X ∩ P) ∧
    X \ P ⊆ upPart G P Q u X ∧ X ∩ P ⊆ downPart G P Q w X ∧
    Q \ P ⊆ upPart G P Q u X ∪ downPart G P Q w X ∧ Linked G (core G P Q u w X) ∧
    (base P Q u w).Nonempty

open Classical in
/-- One deletion round for `Zigzag`. -/
noncomputable def zigzagRound (P Q : Finset V) (u w : V) (X : Finset V) : Finset V :=
  X.filter fun v => v ∈ reach G (core G P Q u w X) (base P Q u w) ∧
    if v ∈ P then v ∈ downPart G P Q w X ∧ ∀ y ∈ P ∩ Q, G.Adj y v → y ∉ R → v ∈ R → y ∈ X
    else v ∈ upPart G P Q u X ∧ ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ X

variable [Fintype V]

/-- The result of `|V|` deletion rounds from all vertices outside `P ∪ Q`. -/
noncomputable def roofLargest (P Q : Finset V) (u w : V) : Finset V :=
  (roofRound G R P Q u w)^[Fintype.card V] (P ∪ Q)ᶜ

/-- Two steps up and one step down are possible. -/
def RoofTest (P Q : Finset V) : Prop := ∃ u w, Roof G R P Q u w (roofLargest G R P Q u w)

/-- The result of `|V|` deletion rounds from all vertices outside `P ∆ Q`. -/
noncomputable def zigzagLargest (P Q : Finset V) (u w : V) : Finset V :=
  (zigzagRound G R P Q u w)^[Fintype.card V] (P ∆ Q)ᶜ

/-- A step up, a step down and a step up are possible. -/
def ZigzagTest (P Q : Finset V) : Prop :=
  ∃ u w, Zigzag G R P Q u w (zigzagLargest G R P Q u w)

/-- The criterion for distance at most three between the upper sets `P` and `Q`. The tests with
complements are the tests of the graph whose two classes are exchanged. -/
def Criterion (P Q : Finset V) : Prop :=
  P = Q ∨ IntervalTest G P Q ∨ IntervalTest G Q P ∨
    RoofTest G R P Q ∨ RoofTest G R Q P ∨ RoofTest G Rᶜ Pᶜ Qᶜ ∨ RoofTest G Rᶜ Qᶜ Pᶜ ∨
    ZigzagTest G R P Q ∨ ZigzagTest G R Q P

end Tests

section Procedure

variable [DecidableEq V]

/-- Apply a counted round until it changes nothing, at most `k` times. The second component adds
the declared counts of these rounds. -/
def settle (f : Finset V → Finset V × ℕ) : ℕ → Finset V → Finset V × ℕ
  | 0, X => (X, 0)
  | k + 1, X =>
    let r := f X
    if r.1 = X then (X, r.2)
    else
      let s := settle f k r.1
      (s.1, r.2 + s.2)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)

/-- Growth inside `X` from `S ∩ X`; one round adds the neighbours in `X` and is counted once. -/
def reachRun (X S : Finset V) : Finset V × ℕ :=
  settle (fun Y => (Y ∪ X.filter fun v => ∃ y ∈ Y, G.Adj y v, 1)) (Fintype.card V) (X ∩ S)

/-- Connectedness of `G[X]`, by growth from the members of `X`. -/
def linkedRun (X : Finset V) : Bool × ℕ :=
  (decide (∃ x ∈ X, X ⊆ (reachRun G X {x}).1), ∑ x ∈ X, (reachRun G X {x}).2)

instance (X : Finset V) : Decidable (IsUp G R X) := by
  unfold IsUp; infer_instance

/-- The counted form of `IntervalTest`. The growth of a pair of anchors and the growth of a vertex
outside it are used, and charged, once each. -/
def intervalRun (P Q : Finset V) : Bool × ℕ :=
  let D := Q \ P
  let rest := fun u w => D \ (reachRun G D {u, w}).1
  let one := fun x E => decide (E ⊆ (reachRun G D {x}).1)
  let pair := fun u w =>
    let E := rest u w
    decide (∀ x ∈ E, one x E = true)
  (decide (P ⊆ Q ∧ ∃ u ∈ D, ∃ w ∈ D, pair u w = true),
    ∑ u ∈ D, ∑ w ∈ D, ((reachRun G D {u, w}).2 + ∑ x ∈ rest u w, (reachRun G D {x}).2))

/-- One counted round for `Roof`: a pass over the pairs of vertices and two growths. -/
def roofRoundRun (P Q : Finset V) (u w : V) (X : Finset V) : Finset V × ℕ :=
  let s := reachRun G ((P \ Q) ∪ X) (base P Q u w)
  let t := reachRun G ((Q \ P) ∪ X) {u, w}
  (X.filter fun v => v ∈ s.1 ∧ v ∈ t.1 ∧ ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ X,
    1 + s.2 + t.2)

/-- The counted test of one anchor pair for `Roof`. -/
def roofRun (P Q : Finset V) (u w : V) : Bool × ℕ :=
  let r := settle (roofRoundRun G R P Q u w) (Fintype.card V) (P ∪ Q)ᶜ
  let t := reachRun G ((Q \ P) ∪ r.1) {u, w}
  let c := linkedRun G ((P \ Q) ∪ r.1)
  (decide (Disjoint r.1 (P ∪ Q) ∧ IsUp G R (P ∪ Q ∪ r.1) ∧ u ∈ (Q \ P) ∪ r.1 ∧
      w ∈ (Q \ P) ∪ r.1 ∧ (Q \ P) ∪ r.1 ⊆ t.1 ∧ c.1 = true ∧ (base P Q u w).Nonempty),
    r.2 + 1 + t.2 + c.2)

/-- The growth for `upPart`. -/
def upRun (P Q : Finset V) (u : V) (X : Finset V) : Finset V × ℕ :=
  reachRun G ((Q \ P) ∪ (X \ P)) {u}

/-- The growth for `downPart`. -/
def downRun (P Q : Finset V) (w : V) (X : Finset V) : Finset V × ℕ :=
  reachRun G ((Q \ P) ∪ (X ∩ P)) {w}

/-- One counted round for `Zigzag`: a pass over the pairs of vertices and three growths. -/
def zigzagRoundRun (P Q : Finset V) (u w : V) (X : Finset V) : Finset V × ℕ :=
  let s := upRun G P Q u X
  let t := downRun G P Q w X
  let c := reachRun G ((P \ Q) ∪ X ∪ ((Q \ P) ∩ s.1 ∩ t.1)) (base P Q u w)
  (((X ∩ P ∩ c.1 ∩ t.1).filter fun v => ∀ y ∈ P ∩ Q, G.Adj y v → y ∉ R → v ∈ R → y ∈ X) ∪
      ((X \ P) ∩ c.1 ∩ s.1).filter fun v => ∀ y, G.Adj v y → v ∉ R → y ∈ R → y ∈ P ∪ Q ∪ X,
    1 + s.2 + t.2 + c.2)

/-- The counted test of one anchor pair for `Zigzag`. -/
def zigzagRun (P Q : Finset V) (u w : V) : Bool × ℕ :=
  let r := settle (zigzagRoundRun G R P Q u w) (Fintype.card V) (P ∆ Q)ᶜ
  let s := upRun G P Q u r.1
  let t := downRun G P Q w r.1
  let c := linkedRun G ((P \ Q) ∪ r.1 ∪ ((Q \ P) ∩ s.1 ∩ t.1))
  (decide (Disjoint r.1 (P ∆ Q) ∧ IsUp G R (P ∪ Q ∪ r.1) ∧ IsUp G R ((P ∩ Q) \ r.1) ∧
      u ∈ (Q \ P) ∪ (r.1 \ P) ∧ w ∈ (Q \ P) ∪ (r.1 ∩ P) ∧ r.1 \ P ⊆ s.1 ∧ r.1 ∩ P ⊆ t.1 ∧
      Q \ P ⊆ s.1 ∪ t.1 ∧ c.1 = true ∧ (base P Q u w).Nonempty),
    r.2 + 2 + s.2 + t.2 + c.2)

/-- A counted test over all pairs of anchors. -/
def overAnchors (f : V → V → Bool × ℕ) : Bool × ℕ :=
  (decide (∃ u w, (f u w).1 = true), ∑ u, ∑ w, (f u w).2)

/-- The executable decision for distance at most three between two independent sets `I, J` of a
graph with classes `Rᶜ, R`. The second component is the declared number of rounds, each growth
charged once; a round is one pass over the pairs of vertices. The Boolean and the count are
separate expressions: no type ties the count to an evaluation. -/
def decideThree (I J : Finset V) : Bool × ℕ :=
  let P := I ∆ R
  let Q := J ∆ R
  let i₁ := intervalRun G P Q
  let i₂ := intervalRun G Q P
  let r₁ := overAnchors (roofRun G R P Q)
  let r₂ := overAnchors (roofRun G R Q P)
  let r₃ := overAnchors (roofRun G Rᶜ Pᶜ Qᶜ)
  let r₄ := overAnchors (roofRun G Rᶜ Qᶜ Pᶜ)
  let z₁ := overAnchors (zigzagRun G R P Q)
  let z₂ := overAnchors (zigzagRun G R Q P)
  (decide (P = Q) || i₁.1 || i₂.1 || r₁.1 || r₂.1 || r₃.1 || r₄.1 || z₁.1 || z₂.1,
    i₁.2 + i₂.2 + r₁.2 + r₂.2 + r₃.2 + r₄.2 + z₁.2 + z₂.2)

end Procedure

/-- For a finite bipartite graph, two independent sets are joined by at most three edges of the
independent-set polytope exactly when the criterion holds for their upper sets. -/
def Statement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Finset V),
    G.IsBipartiteWith ((Rᶜ : Finset V) : Set V) (R : Set V) →
    ∀ I J : {I : Finset V // G.IsIndepSet (I : Set V)},
      RouteWithin G 3 I J ↔ Criterion G R (I.1 ∆ R) (J.1 ∆ R)

/-- For fixed anchors and upper sets `P, Q` the feasible sets of both tests are closed under union;
the result of the deletion rounds is stable under a further round, and it is the greatest feasible
set as soon as there is a feasible set. -/
def StatementGreatest : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R P Q : Finset V),
    IsUp G R P → IsUp G R Q → ∀ u w : V,
      (SupClosed {X | Roof G R P Q u w X} ∧
        ({X | Roof G R P Q u w X}.Nonempty →
          IsGreatest {X | Roof G R P Q u w X} (roofLargest G R P Q u w)) ∧
        roofRound G R P Q u w (roofLargest G R P Q u w) = roofLargest G R P Q u w) ∧
      (SupClosed {X | Zigzag G R P Q u w X} ∧
        ({X | Zigzag G R P Q u w X}.Nonempty →
          IsGreatest {X | Zigzag G R P Q u w X} (zigzagLargest G R P Q u w)) ∧
        zigzagRound G R P Q u w (zigzagLargest G R P Q u w) = zigzagLargest G R P Q u w)

/-- The executable decision is correct, and the declared number of rounds, each growth charged once,
is at most `46 |V| ^ 4`. The Boolean and the count are separate expressions. -/
def StatementDecision : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V), G.IsBipartiteWith ((Rᶜ : Finset V) : Set V) (R : Set V) →
    ∀ I J : {I : Finset V // G.IsIndepSet (I : Set V)},
      ((decideThree G R I.1 J.1).1 = true ↔ RouteWithin G 3 I J) ∧
        (decideThree G R I.1 J.1).2 ≤ 46 * Fintype.card V ^ 4

end BipartiteThreeMoves
