import G1AbsStability.Statement

set_option autoImplicit false

/-!
# The absolute-stability margin of `G₁` is exactly `73/34`

The plant is `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` (A. Kharitenko and C. W. Scherer,
arXiv:2210.14992v1, Section 4; A. Kharitenko, arXiv:2607.23599v1, Example 2, (10)) in positive
feedback with the members of `Δ₁(0, κ)`: the functions `φ` with `φ 0 = 0` and every difference
quotient in `[0, κ]`. The loop, well-posedness (total and causal), the uniform robust stability
`RobustlyStable κ` (one gain `γ` for the whole class, arXiv:2210.14992v1, Section 2.2) and
`κ_abs(G₁) = kappaAbs = sup {κ > 0 | RobustlyStable κ}` (P. Seiler and J. Carrasco,
arXiv:2009.02468v1, Section I: "the supremum of the set of values of k for which the Lurye system
is stable for all nonlinearities whose slope is restricted to [0, k]") are the definitions of the
module `G1AbsStability.Statement`, a byte-identical copy of the statement module of our project
on the interval (which proves `107/50 ≤ κ_abs(G₁) ≤ 73/34`).

Our note on that interval asks in its Section 4 whether Kharitenko's window hierarchy reaches
`κ_abs(G)` for second-order plants (`sup_N κ_N(G) = κ_abs(G)`). The value `κ_abs(G₁)` is the
right-hand side of that equation at `G₁`. `Statement`: the loop of `G₁` is robustly stable exactly
for the slope bounds `κ < 73/34`, so `κ_abs(G₁) = 73/34`, the slope of the period-three free
oscillation of `G1AbsStability.HasFreeOscillation`. The window numbers `κ_N(G₁)` are not part of
this statement.
-/

namespace G1AbsExact

open G1AbsStability

/-- The loop of `G₁` with `Δ₁(0, κ)` is robustly stable (uniform gain over the class) if and only
if `κ < 73/34`; hence `κ_abs(G₁) = 73/34`. -/
def Statement : Prop :=
  (∀ κ : ℝ, RobustlyStable κ ↔ κ < 73 / 34) ∧ kappaAbs = 73 / 34

end G1AbsExact
