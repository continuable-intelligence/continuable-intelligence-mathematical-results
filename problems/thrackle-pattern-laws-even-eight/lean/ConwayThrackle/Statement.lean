import Mathlib

set_option autoImplicit false

/-!
# Conway's thrackle conjecture

A drawing of a finite simple graph `G` in the plane `ℝ²` places every vertex at a point (distinct
vertices at distinct points) and draws every edge as a smooth Jordan arc between the points of its
two ends that passes through no other vertex. It is a *thrackle* if every two distinct edges meet in
exactly one point, and this point is either a common end of the two edges or a proper transverse
crossing: an interior point of both arcs at which their velocity vectors are linearly independent.

`Statement`: every thrackle drawing of a finite simple graph has at most as many edges as vertices.
-/

namespace ConwayThrackle

open Set
open scoped ContDiff

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A thrackle drawing of the simple graph `G` in `ℝ²`, with smooth Jordan arcs.

* `pos x` is the point of the vertex `x`; distinct vertices have distinct points.
* `arc e`, restricted to `[0, 1]`, is the arc of the edge `e`: a `C^∞` map `ℝ → ℝ²` that is
  injective on `[0, 1]` with nowhere vanishing velocity there (a smooth Jordan arc), whose two end
  points `arc e 0`, `arc e 1` are exactly the points of the two ends of `e`, and which passes
  through the point of no other vertex.
* Every two distinct edges `e ≠ f` have exactly one common point `p`, and either `p` is the point
  of a common end of `e` and `f`, or `p = arc e s = arc f t` with `s, t ∈ (0, 1)` and the velocities
  `deriv (arc e) s`, `deriv (arc f) t` linearly independent (a proper transverse crossing). -/
structure Thrackle {V : Type} (G : SimpleGraph V) where
  /-- The point of a vertex -/
  pos : V → Plane
  /-- The arc of an edge, parametrised by `[0, 1]` -/
  arc : G.edgeSet → ℝ → Plane
  pos_injective : Function.Injective pos
  arc_smooth : ∀ e : G.edgeSet, ContDiff ℝ ∞ (arc e)
  arc_injOn : ∀ e : G.edgeSet, InjOn (arc e) (Icc 0 1)
  arc_regular : ∀ e : G.edgeSet, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc e) t ≠ 0
  arc_ends : ∀ (e : G.edgeSet) (x : V), x ∈ (e : Sym2 V) ↔ (pos x = arc e 0 ∨ pos x = arc e 1)
  arc_avoids : ∀ (e : G.edgeSet) (x : V), ∀ t ∈ Icc (0 : ℝ) 1, arc e t = pos x → x ∈ (e : Sym2 V)
  meet_once : ∀ e f : G.edgeSet, e ≠ f → ∃ p : Plane,
    arc e '' Icc 0 1 ∩ arc f '' Icc 0 1 = {p} ∧
    ((∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (f : Sym2 V) ∧ pos x = p) ∨
      (∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, arc e s = p ∧ arc f t = p ∧
        LinearIndependent ℝ ![deriv (arc e) s, deriv (arc f) t]))

/-- Conway's thrackle conjecture: a finite simple graph drawn in `ℝ²` as a thrackle (smooth Jordan
arcs, every two distinct edges meet exactly once, at a common end or at one proper transverse
crossing) has at most as many edges as vertices. -/
def Statement : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Thrackle G → Nat.card G.edgeSet ≤ Nat.card V

end ConwayThrackle
