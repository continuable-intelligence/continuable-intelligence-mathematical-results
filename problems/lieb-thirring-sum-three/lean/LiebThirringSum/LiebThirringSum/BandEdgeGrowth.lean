import Mathlib
import LiebThirringSum.LocalPressure
import LiebThirringSum.ExponentialTailBasis

/-!
# The pressure of one period and the shift law at a band edge

For a family of eigenfunctions with potential `U = a ρ^{2/3} - b` and `ρ > 0` the pressure
`P = 2τ - ρ''/2 - (2a/5) ρ^{5/3}` is constant (`local_pressure_power_const`). Over one period
`[x₀, x₀ + p]` of `ρ'` it is fixed by the period integrals `T = ∫ τ` and `X = ∫ ρ^{5/3}`:

* `cell_pressure_eq`: `p P = 2T - (2a/5) X`;
* `zero_pressure_iff_cell`: for `p ≠ 0`, `P = 0` iff `5 T = a X`.

For `f'' = U f` with `U` of period `p`, let `b` be an antiperiodic solution, `b(x + p) = -b(x)`,
and `y` a solution with `W[b, y] ≠ 0`. Then the shift of `y` by one period is `-y` plus a
multiple of `b`, with the coefficient `G = W[y(· + p), y]/W[b, y]` (`bandShiftCoeff`):

* `shift_eq_neg_add_of_antiperiodic`: `y(x + p) = -y(x) + G b(x)`;
* `shift_iterate_of_antiperiodic`: `y(x + m p) = (-1)^m (y(x) - m G b(x))`;
* `abs_shift_iterate_ge`: `m |G| |b(x)| - |y(x)| ≤ |y(x + m p)|`;
* `bandShiftCoeff_eq_zero_iff`: `G = 0` iff `y` is antiperiodic;
* `bandShiftCoeff_eq_zero_of_bounded`, `antiperiodic_of_bounded_solution`: a bounded solution
  has `G = 0`, so it is antiperiodic.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Over one period `[x₀, x₀ + p]` of `ρ'`, `p (2τ - ρ''/2 - (2a/5) ρ^{5/3}) = 2T - (2a/5) X`. -/
theorem cell_pressure_eq {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (a b p x₀ T X : ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in x₀..x₀ + p, τ x)
    (hX : X = ∫ x in x₀..x₀ + p, ρ x ^ (5 / 3 : ℝ))
    (hper : deriv ρ (x₀ + p) = deriv ρ x₀) (x : ℝ) :
    p * (2 * τ x - deriv (deriv ρ) x / 2 - 2 * a / 5 * ρ x ^ (5 / 3 : ℝ))
      = 2 * T - 2 * a / 5 * X := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 2 * τ x - deriv (deriv ρ) x / 2 - 2 * a / 5 * ρ x ^ (5 / 3 : ℝ) := ⟨_, rfl⟩
  have hc : ∀ z, deriv (deriv ρ) z = 2 * (2 * τ z - 2 * a / 5 * ρ z ^ (5 / 3 : ℝ) - C) := by
    intro z
    have := local_pressure_power_const u u' ν E U ρ τ a b hρ hτ hu hu' hpos hU z x
    linarith
  have hcu' : ∀ j, Continuous (u' j) := fun j ↦
    continuous_iff_continuousAt.2 fun y ↦ (hu' j y).continuousAt
  have hcu : ∀ j, Continuous (u j) := fun j ↦
    continuous_iff_continuousAt.2 fun y ↦ (hu j y).continuousAt
  have hcτ : Continuous τ := by
    rw [show τ = fun w ↦ ∑ j, ν j * ‖u' j w‖ ^ 2 from funext hτ]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hcu' j).norm.pow 2)
  have hcρ : Continuous ρ := by
    rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hcu j).norm.pow 2)
  have hc53 : Continuous fun w ↦ ρ w ^ (5 / 3 : ℝ) :=
    hcρ.rpow_const fun w ↦ Or.inl (hpos w).ne'
  have hD : ∀ z, HasDerivAt (deriv ρ) (deriv (deriv ρ) z) z := by
    intro z
    have e : deriv ρ = fun y ↦ ∑ j, ν j * (2 * (starRingEnd ℂ (u j y) * u' j y).re) := by
      funext y
      rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
      exact (density_hasDerivAt u u' ν fun j ↦ hu j y).deriv
    rw [second_deriv_density u u' ν E U ρ τ hρ hτ hu hu' z, e, hτ]
    exact density_slope_hasDerivAt u u' ν E U (fun j ↦ hu j z) fun j ↦ hu' j z
  have hcD : Continuous (deriv (deriv ρ)) := by
    rw [show deriv (deriv ρ) = fun z ↦ 2 * (2 * τ z - 2 * a / 5 * ρ z ^ (5 / 3 : ℝ) - C)
      from funext hc]
    exact continuous_const.mul
      (((continuous_const.mul hcτ).sub (continuous_const.mul hc53)).sub continuous_const)
  have hI0 : ∫ z in x₀..x₀ + p, deriv (deriv ρ) z = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hD z)
      (hcD.intervalIntegrable _ _), hper, sub_self]
  have i1 : IntervalIntegrable (fun z ↦ 2 * τ z) volume x₀ (x₀ + p) :=
    (continuous_const.mul hcτ).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z ↦ 2 * a / 5 * ρ z ^ (5 / 3 : ℝ)) volume x₀ (x₀ + p) :=
    (continuous_const.mul hc53).intervalIntegrable _ _
  have hI1 : ∫ z in x₀..x₀ + p, deriv (deriv ρ) z = 2 * (2 * T - 2 * a / 5 * X - p * C) := by
    simp_rw [hc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (i1.sub i2)
      intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hT, ← hX]
    simp
  rw [← hC]
  linarith

/-- The pressure of a period vanishes iff `5 T = a X`. -/
theorem zero_pressure_iff_cell {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (a b p x₀ T X : ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in x₀..x₀ + p, τ x)
    (hX : X = ∫ x in x₀..x₀ + p, ρ x ^ (5 / 3 : ℝ))
    (hper : deriv ρ (x₀ + p) = deriv ρ x₀) (hp : p ≠ 0) (x : ℝ) :
    2 * τ x - deriv (deriv ρ) x / 2 - 2 * a / 5 * ρ x ^ (5 / 3 : ℝ) = 0 ↔ 5 * T = a * X := by
  have h := cell_pressure_eq u u' ν E U ρ τ a b p x₀ T X hρ hτ hu hu' hpos hU hT hX hper x
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    linear_combination (-5 / 2 : ℝ) * h
  · intro h5
    have h2 : p * (2 * τ x - deriv (deriv ρ) x / 2 - 2 * a / 5 * ρ x ^ (5 / 3 : ℝ)) = 0 := by
      rw [h]
      linear_combination (2 / 5 : ℝ) * h5
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hp
    · exact h3

/-- The shift of a solution of `f'' = U f` by a period of `U` is again a solution. -/
theorem hasDerivAt_shift_solution (U f f' : ℝ → ℝ) (p : ℝ) (hU : Function.Periodic U p)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (U x * f x) x) (x : ℝ) :
    HasDerivAt (fun t ↦ f (t + p)) (f' (x + p)) x ∧
      HasDerivAt (fun t ↦ f' (t + p)) (U x * f (x + p)) x := by
  refine ⟨HasDerivAt.comp_add_const x p (hf (x + p)), ?_⟩
  have h := HasDerivAt.comp_add_const x p (hf' (x + p))
  rwa [hU x] at h

/-- The derivative of an antiperiodic differentiable function is antiperiodic. -/
theorem antiperiodic_deriv_of_solution (f f' : ℝ → ℝ) (p : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (ha : Function.Antiperiodic f p) :
    Function.Antiperiodic f' p := by
  intro x
  have h1 : HasDerivAt (fun t ↦ f (t + p)) (f' (x + p)) x :=
    HasDerivAt.comp_add_const x p (hf (x + p))
  have h2 : HasDerivAt (fun t ↦ f (t + p)) (-f' x) x := by
    have e : (fun t ↦ f (t + p)) = fun t ↦ -f t := funext ha
    rw [e]
    exact (hf x).neg
  exact h1.unique h2

/-- The shift coefficient `W[y(· + p), y](x₀) / W[b, y](x₀)`. -/
noncomputable def bandShiftCoeff (b b' y y' : ℝ → ℝ) (p x₀ : ℝ) : ℝ :=
  (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀) / (b x₀ * y' x₀ - b' x₀ * y x₀)

/-- With `U` of period `p`, an antiperiodic solution `b` and a solution `y` with
`W[b, y] ≠ 0`, one has `y(x + p) = -y(x) + G b(x)` for `G = bandShiftCoeff b b' y y' p x₀`. -/
theorem shift_eq_neg_add_of_antiperiodic (U b b' y y' : ℝ → ℝ) (p x₀ : ℝ)
    (hU : Function.Periodic U p)
    (hb : ∀ x, HasDerivAt b (b' x) x) (hb' : ∀ x, HasDerivAt b' (U x * b x) x)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (U x * y x) x)
    (hanti : Function.Antiperiodic b p) (hw : b x₀ * y' x₀ - b' x₀ * y x₀ ≠ 0) (x : ℝ) :
    y (x + p) = -y x + bandShiftCoeff b b' y y' p x₀ * b x := by
  have hanti' := antiperiodic_deriv_of_solution b b' p hb hanti
  have hs : ∀ t, HasDerivAt (fun s ↦ y (s + p)) (y' (t + p)) t := fun t ↦
    (hasDerivAt_shift_solution U y y' p hU hy hy' t).1
  have hs' : ∀ t, HasDerivAt (fun s ↦ y' (s + p)) (U t * y (t + p)) t := fun t ↦
    (hasDerivAt_shift_solution U y y' p hU hy hy' t).2
  have w1 := wronskian_eq_of_ode U b b' y y' hb hb' hy hy' x x₀
  have w2 := wronskian_eq_of_ode U (fun s ↦ y (s + p)) (fun s ↦ y' (s + p)) y y' hs hs' hy hy'
    x x₀
  beta_reduce at w2
  have w3 := wronskian_eq_of_ode U b b' y y' hb hb' hy hy' (x + p) x₀
  rw [hanti x, hanti' x] at w3
  have key : (b x₀ * y' x₀ - b' x₀ * y x₀) * y (x + p)
      = -(b x₀ * y' x₀ - b' x₀ * y x₀) * y x
        + (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀) * b x := by
    linear_combination (-y (x + p)) * w1 + b x * w2 + (-y x) * w3
  have hinv : (b x₀ * y' x₀ - b' x₀ * y x₀) * (b x₀ * y' x₀ - b' x₀ * y x₀)⁻¹ = 1 :=
    mul_inv_cancel₀ hw
  unfold bandShiftCoeff
  rw [div_eq_mul_inv]
  linear_combination (b x₀ * y' x₀ - b' x₀ * y x₀)⁻¹ * key - (y (x + p) + y x) * hinv

/-- Iterating the shift law: `y(x + m p) = (-1)^m (y(x) - m G b(x))`. -/
theorem shift_iterate_of_antiperiodic (b y : ℝ → ℝ) (p G : ℝ)
    (hanti : Function.Antiperiodic b p) (hshift : ∀ x, y (x + p) = -y x + G * b x)
    (m : ℕ) (x : ℝ) :
    y (x + m * p) = (-1) ^ m * (y x - m * G * b x) := by
  have hb : ∀ k : ℕ, b (x + k * p) = (-1) ^ k * b x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x + ((k + 1 : ℕ) : ℝ) * p = (x + k * p) + p := by
        push_cast
        ring
      rw [e, hanti, ih]
      ring
  induction m with
  | zero => simp
  | succ k ih =>
    have e : x + ((k + 1 : ℕ) : ℝ) * p = (x + k * p) + p := by
      push_cast
      ring
    rw [e, hshift, ih, hb k]
    push_cast
    ring

/-- Linear growth along the period lattice: `m |G| |b(x)| - |y(x)| ≤ |y(x + m p)|`. -/
theorem abs_shift_iterate_ge (b y : ℝ → ℝ) (p G : ℝ)
    (hanti : Function.Antiperiodic b p) (hshift : ∀ x, y (x + p) = -y x + G * b x)
    (m : ℕ) (x : ℝ) :
    m * |G| * |b x| - |y x| ≤ |y (x + m * p)| := by
  rw [shift_iterate_of_antiperiodic b y p G hanti hshift m x, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  have h1 : |(m : ℝ) * G * b x| = m * |G| * |b x| := by
    rw [abs_mul, abs_mul, Nat.abs_cast]
  have h2 := abs_sub_abs_le_abs_sub ((m : ℝ) * G * b x) (y x)
  rw [h1, abs_sub_comm] at h2
  exact h2

/-- A bounded `y` with the shift law and `b ≠ 0` somewhere has shift coefficient `0`. -/
theorem bandShiftCoeff_eq_zero_of_bounded (b y : ℝ → ℝ) (p G M : ℝ)
    (hanti : Function.Antiperiodic b p) (hshift : ∀ x, y (x + p) = -y x + G * b x)
    (hM : ∀ x, |y x| ≤ M) (hb0 : ∃ x, b x ≠ 0) : G = 0 := by
  obtain ⟨x, hx⟩ := hb0
  by_contra hG
  have hpos : 0 < |G| * |b x| := mul_pos (abs_pos.2 hG) (abs_pos.2 hx)
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * M + 1) / (|G| * |b x|))
  have h := abs_shift_iterate_ge b y p G hanti hshift m x
  have h1 := hM (x + m * p)
  have h2 := hM x
  have h3 : 2 * M + 1 < m * |G| * |b x| := by
    rw [mul_assoc]
    rwa [div_lt_iff₀ hpos] at hm
  linarith

/-- The shift coefficient vanishes iff the solution `y` is antiperiodic. -/
theorem bandShiftCoeff_eq_zero_iff (U b b' y y' : ℝ → ℝ) (p x₀ : ℝ)
    (hU : Function.Periodic U p)
    (hb : ∀ x, HasDerivAt b (b' x) x) (hb' : ∀ x, HasDerivAt b' (U x * b x) x)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (U x * y x) x)
    (hanti : Function.Antiperiodic b p) (hw : b x₀ * y' x₀ - b' x₀ * y x₀ ≠ 0) :
    bandShiftCoeff b b' y y' p x₀ = 0 ↔ Function.Antiperiodic y p := by
  constructor
  · intro hG x
    have h := shift_eq_neg_add_of_antiperiodic U b b' y y' p x₀ hU hb hb' hy hy' hanti hw x
    rw [hG, zero_mul, add_zero] at h
    exact h
  · intro hya
    have hya' := antiperiodic_deriv_of_solution y y' p hy hya
    unfold bandShiftCoeff
    rw [hya x₀, hya' x₀]
    ring

/-- With `U` of period `p`, an antiperiodic solution `b` and a solution `y` with
`W[b, y] ≠ 0`, a bounded `y` is antiperiodic. -/
theorem antiperiodic_of_bounded_solution (U b b' y y' : ℝ → ℝ) (p x₀ M : ℝ)
    (hU : Function.Periodic U p)
    (hb : ∀ x, HasDerivAt b (b' x) x) (hb' : ∀ x, HasDerivAt b' (U x * b x) x)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (U x * y x) x)
    (hanti : Function.Antiperiodic b p) (hw : b x₀ * y' x₀ - b' x₀ * y x₀ ≠ 0)
    (hM : ∀ x, |y x| ≤ M) : Function.Antiperiodic y p := by
  have hb0 : ∃ x, b x ≠ 0 := by
    by_contra hne
    have h : ∀ x, b x = 0 := fun x ↦ by
      by_contra hx
      exact hne ⟨x, hx⟩
    have hbz : b = fun _ ↦ 0 := funext h
    have hd : b' x₀ = 0 := by
      have h1 := hb x₀
      rw [hbz] at h1
      exact h1.unique (hasDerivAt_const x₀ 0)
    apply hw
    rw [h x₀, hd]
    ring
  have hG := bandShiftCoeff_eq_zero_of_bounded b y p (bandShiftCoeff b b' y y' p x₀) M hanti
    (shift_eq_neg_add_of_antiperiodic U b b' y y' p x₀ hU hb hb' hy hy' hanti hw) hM hb0
  exact (bandShiftCoeff_eq_zero_iff U b b' y y' p x₀ hU hb hb' hy hy' hanti hw).1 hG

end LiebThirringSum
