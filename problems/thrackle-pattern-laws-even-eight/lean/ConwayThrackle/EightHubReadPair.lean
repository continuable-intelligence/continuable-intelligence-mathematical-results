import ConwayThrackle.EightHubRead

set_option autoImplicit false

/-!
# The two ends of one edge in the hub reading (side-free sums of the hub reading)

* `hubR_left_pair`: exactly one of `E(f, tl f)`, `E(f, hd f)` is on the left.
* `hubR_rho_pair` (from the corner `x`): `ρ(f, tl f) + ρ(f, hd f) = [f <_r e]` if `E(e, z)` is on
  the left, `1 + [e <_r f]` if it is on the right.
* `hubR_rhoY_pair` (from the corner `y`): `1 + [f <_r e]` on the left, `[e <_r f]` on the right.

On the figure-eight with `r = A₀`, `z = b₁`, `e = B₁` the hub equations `(b₁, b_y)`, `3 ≤ y ≤ m -
2`, read `ρ(B_{y-1}, b_y) - ρ(B_y, b_y)` on the left; weighted by `(-1)^y` every interior edge `B_t`
enters with both ends, so these sums turn the weighted left side into a function of the order
`<_{A₀}` alone.

All statements are laws for every pattern and every graph; no size parameter.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Laws

variable (P : Pattern G)

omit [DecidableEq E] in
/-- Exactly one of the two leg ends of `f` is on the left side of the cut. -/
theorem hubR_left_pair (r f : E) :
    hubR_Left P r f (G.tl f) ↔ ¬ hubR_Left P r f (G.hd f) := by
  have hne : G.hd f ≠ G.tl f := (G.tl_ne_hd f).symm
  unfold hubR_Left
  by_cases h : P.sgn f r = 1 <;> simp [h, hne]

omit [DecidableEq E] in
/-- **The two ends from the corner `x`.** -/
theorem hubR_rho_pair (r e f : E) (z : V) :
    hubR_rho P r z (G.tl f) e f + hubR_rho P r z (G.hd f) e f =
      if hubR_Left P r e z then (if P.lt r f e = true then 1 else 0)
      else 1 + (if P.lt r e f = true then 1 else 0) := by
  have hp := hubR_left_pair P r f
  unfold hubR_rho
  by_cases a : hubR_Left P r e z <;> by_cases b : hubR_Left P r f (G.tl f) <;>
    by_cases c : P.lt r f e = true <;> by_cases d : P.lt r e f = true <;>
    simp_all

omit [DecidableEq E] in
/-- **The two ends from the corner `y`.** -/
theorem hubR_rhoY_pair (r e f : E) (z : V) :
    hubR_rhoY P r z (G.tl f) e f + hubR_rhoY P r z (G.hd f) e f =
      if hubR_Left P r e z then 1 + (if P.lt r f e = true then 1 else 0)
      else (if P.lt r e f = true then 1 else 0) := by
  have hp := hubR_left_pair P r f
  unfold hubR_rhoY
  by_cases a : hubR_Left P r e z <;> by_cases b : hubR_Left P r f (G.tl f) <;>
    by_cases c : P.lt r f e = true <;> by_cases d : P.lt r e f = true <;>
    simp_all

end Laws

end ConwayThrackle.Gen.EightHub
