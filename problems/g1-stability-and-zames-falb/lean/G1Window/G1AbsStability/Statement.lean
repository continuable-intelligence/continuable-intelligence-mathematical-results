import Mathlib

set_option autoImplicit false

/-!
# The absolute-stability threshold of the Lur'e loop of `G₁`

The plant is `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` (A. Kharitenko and C. W. Scherer,
arXiv:2210.14992v1, Section 4; A. Kharitenko, arXiv:2607.23599v1, Example 2, (10)). The
nonlinearities are the members of `Δ₁(0, κ)` (arXiv:2210.14992v1, Section 2.3): for finite `κ` the
functions `φ` with `φ 0 = 0` and every difference quotient in `[0, κ]`. The interconnection is
(arXiv:2210.14992v1, (1)): `e₂ = G₁ e₁ + u₂` and `e₁ - u₁ = φ(e₂)`, with signals in
`ℓ₂ₑ = ℝ^{ℕ₀}` and `G₁` the causal operator of the transfer function with zero initial conditions.

Well-posedness, stability and robust stability are those of arXiv:2210.14992v1, Section 2.2: the
relation `R(Δ) = {(u, e) | (1) holds}` is total and causal (well-posed) and bounded,
`‖P_N e‖ ≤ γ ‖P_N u‖ + β` for all `(u, e) ∈ R(Δ)` and `N ∈ ℕ₀`, where `P_N` keeps the samples
`0, …, N` (stable); robust stability against the class asks stability for each member and a finite
supremum of the gains (a uniform notion).

`κ_abs(G₁)` is the supremum of the slope bounds `κ > 0` for which the loop is robustly stable
(P. Seiler and J. Carrasco, arXiv:2009.02468v1, Section I: "the supremum of the set of values of
k for which the Lurye system is stable for all nonlinearities whose slope is restricted to
[0, k]").

`Statement`: robust stability for every `κ ≤ 107/50`; for every `κ ≥ 73/34` a member of the class
with a well-posed loop and a free oscillation (an input that vanishes from time `2` on with a
response that is `3`-periodic and nonzero from time `2` on), and no robust stability; hence
`107/50 ≤ κ_abs(G₁) ≤ 73/34`.
-/

namespace G1AbsStability

/-- `x = G₁ v` with zero initial conditions: the difference equation
`x_t + 1.8 x_{t-1} + 0.9 x_{t-2} = 1.1 v_{t-1} + 0.6 v_{t-2}` of
`G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)`, all signals zero at negative times. -/
def G1Out (v x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ x 1 = 11 / 10 * v 0 ∧
    ∀ t, x (t + 2) + 9 / 5 * x (t + 1) + 9 / 10 * x t = 11 / 10 * v (t + 1) + 3 / 5 * v t

/-- `φ(0) = 0` and every difference quotient of `φ` lies in `[0, κ]`. -/
def SlopeRestricted (κ : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ∀ a b : ℝ, a < b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ κ * (b - a)

/-- The interconnection (1) of `G₁` and `Δ_φ`: `e₂ = G₁ e₁ + u₂` and `e₁ - u₁ = φ(e₂)`
pointwise in time. -/
def Loop (φ : ℝ → ℝ) (u₁ u₂ e₁ e₂ : ℕ → ℝ) : Prop :=
  G1Out e₁ (fun t => e₂ t - u₂ t) ∧ ∀ t, e₁ t = u₁ t + φ (e₂ t)

/-- `‖P_N (f, g)‖₂`: the Euclidean norm of the samples `0, …, N` of the pair `(f, g)`. -/
noncomputable def cutNorm (N : ℕ) (f g : ℕ → ℝ) : ℝ :=
  Real.sqrt (∑ t ∈ Finset.range (N + 1), (f t ^ 2 + g t ^ 2))

/-- `R(Δ_φ)` is total: every input pair `u = (u₁, u₂)` has a response `e = (e₁, e₂)`. -/
def Total (φ : ℝ → ℝ) : Prop :=
  ∀ u₁ u₂ : ℕ → ℝ, ∃ e₁ e₂ : ℕ → ℝ, Loop φ u₁ u₂ e₁ e₂

/-- `R(Δ_φ)` is causal: for `(u, e), (u', e') ∈ R(Δ_φ)` with `P_N u = P_N u'` some `w` with
`(u', w) ∈ R(Δ_φ)` has `P_N w = P_N e`. -/
def Causal (φ : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, ∀ u₁ u₂ e₁ e₂ u₁' u₂' e₁' e₂' : ℕ → ℝ,
    Loop φ u₁ u₂ e₁ e₂ → Loop φ u₁' u₂' e₁' e₂' →
      (∀ t ≤ N, u₁ t = u₁' t ∧ u₂ t = u₂' t) →
        ∃ w₁ w₂ : ℕ → ℝ, Loop φ u₁' u₂' w₁ w₂ ∧ ∀ t ≤ N, w₁ t = e₁ t ∧ w₂ t = e₂ t

/-- Robust stability of the interconnection of `G₁` and `Δ₁(0, κ)`: for each member the
interconnection is well-posed (total and causal) and bounded, and one gain `γ` bounds every
member (`sup_Δ ‖R(Δ)‖ < ∞`), the offset `β` allowed to depend on the member. -/
def RobustlyStable (κ : ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, SlopeRestricted κ φ → Total φ ∧ Causal φ) ∧
    ∃ γ : ℝ, ∀ φ : ℝ → ℝ, SlopeRestricted κ φ → ∃ β : ℝ,
      ∀ u₁ u₂ e₁ e₂ : ℕ → ℝ, Loop φ u₁ u₂ e₁ e₂ → ∀ N : ℕ,
        cutNorm N e₁ e₂ ≤ γ * cutNorm N u₁ u₂ + β

/-- `κ_abs(G₁)`: the supremum of the slope bounds `κ > 0` with robust stability. -/
noncomputable def kappaAbs : ℝ :=
  sSup {κ : ℝ | 0 < κ ∧ RobustlyStable κ}

/-- A free oscillation at slope bound `κ`: a member `φ` of `Δ₁(0, κ)` with a well-posed loop, an
input `u₁` that vanishes from time `2` on (and `u₂ = 0`), and a response that is `3`-periodic from
time `2` on and nonzero there. -/
def HasFreeOscillation (κ : ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, SlopeRestricted κ φ ∧ Total φ ∧ Causal φ ∧
    ∃ u₁ e₁ e₂ : ℕ → ℝ, (∀ t, 2 ≤ t → u₁ t = 0) ∧ Loop φ u₁ 0 e₁ e₂ ∧
      (∀ t, 2 ≤ t → e₁ (t + 3) = e₁ t ∧ e₂ (t + 3) = e₂ t) ∧ e₁ 2 ≠ 0

/-- The loop of `G₁` is robustly stable for every slope bound `κ ≤ 107/50`; for every
`κ ≥ 73/34` it has a free oscillation and is not robustly stable; so
`107/50 ≤ κ_abs(G₁) ≤ 73/34`. -/
def Statement : Prop :=
  (∀ κ : ℝ, κ ≤ 107 / 50 → RobustlyStable κ) ∧
    (∀ κ : ℝ, 73 / 34 ≤ κ → HasFreeOscillation κ ∧ ¬ RobustlyStable κ) ∧
    107 / 50 ≤ kappaAbs ∧ kappaAbs ≤ 73 / 34

end G1AbsStability
