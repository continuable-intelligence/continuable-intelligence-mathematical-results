import Mathlib
import LiebThirringSum.TrialForm

set_option autoImplicit false

/-!
# Orthogonality of the levels

Let `ψ`, `φ` be bound states of `-d² - W` at the levels `-μ²`, `-ν²`, with `W` vanishing on
`|x| ≥ R` (`IsBoundState`). Their tails are exact exponentials, and the Wronskian
`ψ φ' - ψ' φ` has derivative `(ν² - μ²) ψ φ`. The integral of `ψ φ` over the line splits into
the two tails and `[-R, R]`, each in closed form:

* `integral_Ioi_mul_of_isBoundState`: `∫_{(R, ∞)} ψ φ = ψ(R) φ(R) / (μ + ν)`;
* `integral_Iic_mul_of_isBoundState`: `∫_{(-∞, -R]} ψ φ = ψ(-R) φ(-R) / (μ + ν)`;
* `wronskian_integral_of_isBoundState`:
  `(ν² - μ²) ∫_{-R}^{R} ψ φ = (μ - ν) (ψ(R) φ(R) + ψ(-R) φ(-R))`;
* `integrable_mul_of_isBoundState`: `ψ φ` is integrable on the line;
* `integral_mul_eq_zero_of_isBoundState`: `∫ ψ φ = 0` for `μ ≠ ν`;
* `integral_sq_of_isBoundState`: `∫ ψ² = ∫_{-R}^{R} ψ² + (ψ(R)² + ψ(-R)²) / (2 μ)`;
* `integral_sq_pos_of_isBoundState`: `0 < ∫ ψ²`.
-/

open MeasureTheory Set

namespace LiebThirringSum

theorem IsBoundState.continuous {W ψ : ℝ → ℝ} {R μ : ℝ} (h : IsBoundState W R μ ψ) :
    Continuous ψ := by
  obtain ⟨-, -, dψ, h1, -⟩ := h
  exact continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt

/-- On the right tail the product of two bound states is one exponential. -/
theorem mul_eq_exp_of_isBoundState_right {W₁ W₂ ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W₁ R μ ψ) (hφ : IsBoundState W₂ R ν φ) (x : ℝ) (hx : R ≤ x) :
    ψ x * φ x = ψ R * φ R * Real.exp ((μ + ν) * R) * Real.exp (-(μ + ν) * x) := by
  obtain ⟨-, -, dψ, h1, -, -, hr⟩ := hψ
  obtain ⟨-, -, dφ, k1, -, -, kr⟩ := hφ
  have e1 := tail_right_eq h1 hr x hx
  have e2 := tail_right_eq k1 kr x hx
  have hE : Real.exp (μ * (x - R)) * Real.exp (ν * (x - R)) * Real.exp ((μ + ν) * R) *
      Real.exp (-(μ + ν) * x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show μ * (x - R) + ν * (x - R) + (μ + ν) * R + -(μ + ν) * x = 0 by ring, Real.exp_zero]
  rw [← e1, ← e2]
  linear_combination (-(ψ x * φ x)) * hE

/-- On the left tail the product of two bound states is one exponential. -/
theorem mul_eq_exp_of_isBoundState_left {W₁ W₂ ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W₁ R μ ψ) (hφ : IsBoundState W₂ R ν φ) (x : ℝ) (hx : x ≤ -R) :
    ψ x * φ x = ψ (-R) * φ (-R) * Real.exp ((μ + ν) * R) * Real.exp ((μ + ν) * x) := by
  obtain ⟨-, -, dψ, h1, -, hl, -⟩ := hψ
  obtain ⟨-, -, dφ, k1, -, kl, -⟩ := hφ
  have e1 := tail_left_eq h1 hl x hx
  have e2 := tail_left_eq k1 kl x hx
  have hE : Real.exp (μ * (-R - x)) * Real.exp (ν * (-R - x)) * Real.exp ((μ + ν) * R) *
      Real.exp ((μ + ν) * x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show μ * (-R - x) + ν * (-R - x) + (μ + ν) * R + (μ + ν) * x = 0 by ring, Real.exp_zero]
  rw [← e1, ← e2]
  linear_combination (-(ψ x * φ x)) * hE

theorem integrableOn_Ioi_mul_of_isBoundState {W₁ W₂ ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W₁ R μ ψ) (hφ : IsBoundState W₂ R ν φ) :
    IntegrableOn (fun x => ψ x * φ x) (Ioi R) := by
  have hμν : 0 < μ + ν := add_pos hψ.1 hφ.1
  refine IntegrableOn.congr_fun
    (Integrable.const_mul (integrableOn_exp_mul_Ioi (a := -(μ + ν)) (by linarith) R)
      (ψ R * φ R * Real.exp ((μ + ν) * R))) (fun x hx => ?_) measurableSet_Ioi
  exact (mul_eq_exp_of_isBoundState_right hψ hφ x (le_of_lt hx)).symm

theorem integrableOn_Iic_mul_of_isBoundState {W₁ W₂ ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W₁ R μ ψ) (hφ : IsBoundState W₂ R ν φ) :
    IntegrableOn (fun x => ψ x * φ x) (Iic (-R)) := by
  have hμν : 0 < μ + ν := add_pos hψ.1 hφ.1
  refine IntegrableOn.congr_fun
    (Integrable.const_mul (integrableOn_exp_mul_Iic (a := μ + ν) hμν (-R))
      (ψ (-R) * φ (-R) * Real.exp ((μ + ν) * R))) (fun x hx => ?_) measurableSet_Iic
  exact (mul_eq_exp_of_isBoundState_left hψ hφ x hx).symm

/-- `∫_{(R, ∞)} ψ φ = ψ(R) φ(R) / (μ + ν)`. -/
theorem integral_Ioi_mul_of_isBoundState {W₁ W₂ ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W₁ R μ ψ) (hφ : IsBoundState W₂ R ν φ) :
    ∫ x in Ioi R, ψ x * φ x = ψ R * φ R / (μ + ν) := by
  have hμν : 0 < μ + ν := add_pos hψ.1 hφ.1
  have hE : ψ R * φ R * Real.exp ((μ + ν) * R) * Real.exp (-(μ + ν) * R) = ψ R * φ R := by
    rw [mul_assoc (ψ R * φ R), ← Real.exp_add,
      show (μ + ν) * R + -(μ + ν) * R = 0 by ring, Real.exp_zero, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => mul_eq_exp_of_isBoundState_right hψ hφ x (le_of_lt hx)),
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(μ + ν) < 0), neg_div_neg_eq,
    mul_div_assoc', hE]

/-- `∫_{(-∞, -R]} ψ φ = ψ(-R) φ(-R) / (μ + ν)`. -/
theorem integral_Iic_mul_of_isBoundState {W₁ W₂ ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W₁ R μ ψ) (hφ : IsBoundState W₂ R ν φ) :
    ∫ x in Iic (-R), ψ x * φ x = ψ (-R) * φ (-R) / (μ + ν) := by
  have hμν : 0 < μ + ν := add_pos hψ.1 hφ.1
  have hE : ψ (-R) * φ (-R) * Real.exp ((μ + ν) * R) * Real.exp ((μ + ν) * -R) =
      ψ (-R) * φ (-R) := by
    rw [mul_assoc (ψ (-R) * φ (-R)), ← Real.exp_add,
      show (μ + ν) * R + (μ + ν) * -R = 0 by ring, Real.exp_zero, mul_one]
  rw [setIntegral_congr_fun measurableSet_Iic
      (fun x hx => mul_eq_exp_of_isBoundState_left hψ hφ x hx),
    integral_const_mul, integral_exp_mul_Iic hμν, mul_div_assoc', hE]

/-- The Wronskian on `[-R, R]`: `(ν² - μ²) ∫_{-R}^{R} ψ φ = (μ - ν) (ψ(R) φ(R) + ψ(-R) φ(-R))`. -/
theorem wronskian_integral_of_isBoundState {W ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W R μ ψ) (hφ : IsBoundState W R ν φ) :
    (ν ^ 2 - μ ^ 2) * ∫ x in (-R)..R, ψ x * φ x =
      (μ - ν) * (ψ R * φ R + ψ (-R) * φ (-R)) := by
  have hψc := hψ.continuous
  have hφc := hφ.continuous
  obtain ⟨-, -, dψ, h1, h2, hl, hr⟩ := hψ
  obtain ⟨-, -, dφ, k1, k2, kl, kr⟩ := hφ
  have hd : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun y => ψ y * dφ y - dψ y * φ y)
      ((ν ^ 2 - μ ^ 2) * (ψ x * φ x)) x := fun x _ =>
    (((h1 x).mul (k2 x)).sub ((h2 x).mul (k1 x))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x => (ν ^ 2 - μ ^ 2) * (ψ x * φ x)) volume (-R) R :=
    (continuous_const.mul (hψc.mul hφc)).intervalIntegrable _ _
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at hF
  rw [hF, hr R le_rfl, kr R le_rfl, hl (-R) le_rfl, kl (-R) le_rfl]
  ring

/-- The product of two bound states is integrable on the line. -/
theorem integrable_mul_of_isBoundState {W₁ W₂ ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W₁ R μ ψ) (hφ : IsBoundState W₂ R ν φ) :
    Integrable fun x => ψ x * φ x := by
  have h3 : IntegrableOn (fun x => ψ x * φ x) (Icc (-R) R) :=
    (hψ.continuous.mul hφ.continuous).integrableOn_Icc
  have hU := ((integrableOn_Iic_mul_of_isBoundState hψ hφ).union h3).union
    (integrableOn_Ioi_mul_of_isBoundState hψ hφ)
  refine integrableOn_univ.mp (hU.mono_set fun x _ => ?_)
  by_cases hx1 : x ≤ -R
  · exact Or.inl (Or.inl hx1)
  by_cases hx2 : x ≤ R
  · exact Or.inl (Or.inr ⟨(not_le.mp hx1).le, hx2⟩)
  · exact Or.inr (not_le.mp hx2)

/-- The splitting of the line at `-R` and `R`. -/
theorem integral_eq_tails_add {f : ℝ → ℝ} (hf : Integrable f) (R : ℝ) :
    ∫ x, f x = (∫ x in Iic (-R), f x) + (∫ x in (-R)..R, f x) + ∫ x in Ioi R, f x := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := R) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic (a := -R) (b := R) hf.integrableOn hf.integrableOn]
  ring

/-- Bound states at different levels of the same potential are orthogonal: `∫ ψ φ = 0`. -/
theorem integral_mul_eq_zero_of_isBoundState {W ψ φ : ℝ → ℝ} {R μ ν : ℝ}
    (hψ : IsBoundState W R μ ψ) (hφ : IsBoundState W R ν φ) (hμν : μ ≠ ν) :
    ∫ x, ψ x * φ x = 0 := by
  have hpos : 0 < μ + ν := add_pos hψ.1 hφ.1
  have hne : μ + ν ≠ 0 := hpos.ne'
  have hW := wronskian_integral_of_isBoundState hψ hφ
  have hνμ : ν - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμν)
  have hM : (μ + ν) * (∫ x in (-R)..R, ψ x * φ x) = -(ψ R * φ R + ψ (-R) * φ (-R)) := by
    apply mul_left_cancel₀ hνμ
    linear_combination hW
  rw [integral_eq_tails_add (integrable_mul_of_isBoundState hψ hφ) R,
    integral_Iic_mul_of_isBoundState hψ hφ, integral_Ioi_mul_of_isBoundState hψ hφ]
  have key : (ψ (-R) * φ (-R) / (μ + ν) + (∫ x in (-R)..R, ψ x * φ x) +
      ψ R * φ R / (μ + ν)) * (μ + ν) = 0 := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
    linear_combination hM
  exact (mul_eq_zero.mp key).resolve_right hne

/-- The norm of a bound state: `∫ ψ² = ∫_{-R}^{R} ψ² + (ψ(R)² + ψ(-R)²) / (2 μ)`. -/
theorem integral_sq_of_isBoundState {W ψ : ℝ → ℝ} {R μ : ℝ} (hψ : IsBoundState W R μ ψ) :
    ∫ x, ψ x ^ 2 = (∫ x in (-R)..R, ψ x ^ 2) + (ψ R ^ 2 + ψ (-R) ^ 2) / (2 * μ) := by
  have e : (fun x => ψ x ^ 2) = fun x => ψ x * ψ x := funext fun x => sq (ψ x)
  rw [e, integral_eq_tails_add (integrable_mul_of_isBoundState hψ hψ) R,
    integral_Iic_mul_of_isBoundState hψ hψ, integral_Ioi_mul_of_isBoundState hψ hψ]
  ring

theorem integral_sq_pos_of_isBoundState {W ψ : ℝ → ℝ} {R μ : ℝ} (hψ : IsBoundState W R μ ψ) :
    0 < ∫ x, ψ x ^ 2 := by
  obtain ⟨x0, hx0⟩ := hψ.2.1
  have hc : Continuous fun x => ψ x ^ 2 := hψ.continuous.pow 2
  have hi : Integrable fun x => ψ x ^ 2 := by
    simpa only [sq] using integrable_mul_of_isBoundState hψ hψ
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (ψ x)) hi]
  exact hc.isOpen_support.measure_pos volume ⟨x0, pow_ne_zero 2 hx0⟩

end LiebThirringSum
