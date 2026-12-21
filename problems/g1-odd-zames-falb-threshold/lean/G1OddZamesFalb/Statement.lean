import G1OddZamesFalb.ZF.Frequencies
import G1OddZamesFalb.ZF.Statement
import G1AbsStability.Statement

set_option autoImplicit false

/-!
# Odd robust stability of the loop of `G₁` and the odd O'Shea-Zames-Falb test

The plant is `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` of A. Kharitenko and C. W. Scherer,
arXiv:2210.14992v1, Section 4, and of A. Kharitenko, arXiv:2607.23599v1, Example 2
(`ZamesFalbDiscrete.G1`, copied verbatim from our note "No O'Shea-Zames-Falb multiplier for the
plant of Kharitenko and Scherer at slope bound 2").

**The loop and robust stability.** The interconnection, the class `Δ₁(0, κ)`, well-posedness and
the truncated norms are those of our note on the absolute-stability interval of `G₁`
(`G1AbsStability`, copied verbatim; arXiv:2210.14992v1, Sections 2.2-2.3): `e₂ = G₁ e₁ + u₂` and
`e₁ - u₁ = φ(e₂)` (positive feedback, zero initial conditions), `φ ∈ Δ₁(0, κ)` when `φ 0 = 0` and
every difference quotient of `φ` lies in `[0, κ]` (`G1AbsStability.SlopeRestricted`), and robust
stability asks a well-posed bounded loop for each member and one gain for all members
(`G1AbsStability.RobustlyStable`). `OddRobustlyStable κ` is the same notion with the class
restricted to the odd members: `φ(-x) = -φ(x)`, monotone (difference quotients `≥ 0`) and
slope-restricted (difference quotients `≤ κ`).

**The multipliers and the test.** The multipliers for odd monotone nonlinearities are, cited from
Zhang-Carrasco-Heath, Definition 4 (the class `M_odd`), `M(e^{iω}) = 1 - ∑_j h_j e^{-iωj}` with a
real sequence `h`, `h_0 = 0` and `∑_j |h_j| ≤ 1` (`ZamesFalbFrequencies.IsOddMultiplier` and
`ZamesFalbFrequencies.multiplierResponse`, copied verbatim from our note "Two frequencies that
exclude a Zames-Falb multiplier"). After the loop transform `G ↦ G - 1/κ` (arXiv:2607.23599v1, end
of Section 2.2) the odd test for the slope bound `κ` asks for one such multiplier with
`Re {M(e^{iω}) (G(e^{iω}) - 1/κ)} < 0` for every `ω ∈ [0, 2π]`, the odd counterpart of the
monotone test `ZamesFalbDiscrete.OZFTest`.

`Statement`: for every slope bound `κ > 0`, the loop of `G₁` is robustly stable over the odd
members of `Δ₁(0, κ)` exactly when `κ < 37/17`, and exactly when the odd test certifies `G₁` at
`κ`. So at `G₁` the existence of an odd multiplier is necessary and sufficient for uniform robust
stability over the odd slope-restricted nonlinearities, and the common threshold is
`37/17 = 1 / G₁(1)`, the slope at which the odd linear member `φ(x) = κ x` puts a closed-loop pole
at `z = 1`.
-/

namespace G1OddZamesFalb

open Complex G1AbsStability

/-- The odd O'Shea-Zames-Falb test for the plant `G` and the slope bound `κ`: some multiplier
`M = 1 - ∑_j h_j e^{-iωj}` with `h_0 = 0` and `∑_j |h_j| ≤ 1` satisfies
`Re {M(e^{iω}) (G(e^{iω}) - 1/κ)} < 0` for every `ω ∈ [0, 2π]`. -/
def OddOZFTest (G : ℂ → ℂ) (κ : ℝ) : Prop :=
  ∃ h : ℤ → ℝ, ZamesFalbFrequencies.IsOddMultiplier h ∧ ∀ ω ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    (ZamesFalbFrequencies.multiplierResponse h ω *
      (G (exp (ω * I)) - ((1 / κ : ℝ) : ℂ))).re < 0

/-- `φ` is odd. -/
def IsOddFun (φ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, φ (-x) = -φ x

/-- Robust stability of the loop of `G₁` over the odd members of `Δ₁(0, κ)`: each gives a
well-posed (total and causal) and bounded loop, and one gain `γ` bounds all of them, the offset
`β` allowed to depend on the member. -/
def OddRobustlyStable (κ : ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, SlopeRestricted κ φ → IsOddFun φ → Total φ ∧ Causal φ) ∧
    ∃ γ : ℝ, ∀ φ : ℝ → ℝ, SlopeRestricted κ φ → IsOddFun φ → ∃ β : ℝ,
      ∀ u₁ u₂ e₁ e₂ : ℕ → ℝ, Loop φ u₁ u₂ e₁ e₂ → ∀ N : ℕ,
        cutNorm N e₁ e₂ ≤ γ * cutNorm N u₁ u₂ + β

/-- For every slope bound `κ > 0`: the loop of `G₁` is robustly stable over the odd members of
`Δ₁(0, κ)` exactly when `κ < 37/17`, and `κ < 37/17` exactly when the odd O'Shea-Zames-Falb
test certifies `G₁` at `κ`. -/
def Statement : Prop :=
  ∀ κ : ℝ, 0 < κ →
    (OddRobustlyStable κ ↔ κ < 37 / 17) ∧ (κ < 37 / 17 ↔ OddOZFTest ZamesFalbDiscrete.G1 κ)

end G1OddZamesFalb
