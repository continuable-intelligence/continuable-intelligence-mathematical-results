import Mathlib
import LiebThirringSum.BandEdgeGrowth

/-!
# The transfer law of a periodic cell and an explicit open band edge

For `f'' = U f` with `U` of period `p` and a solution `y` with `W[y(· + p), y] ≠ 0`, the shift
by two periods is a combination of the shift by one period and of `y`:

* `shift_two_eq_trace`: `y(x + 2p) = t y(x + p) - y(x)` with `t = cellTrace y y' p x₀`;
* `shift_iterate_cellChebyshev`: `y(x + m p + p) = C_{m+1}(t) y(x + p) - C_m(t) y(x)`, where
  `C_0 = 0`, `C_1 = 1`, `C_{m+2} = t C_{m+1} - C_m` (`cellChebyshev`),
  and `shift_two_deriv` for `y'`;
* `zone_secular_eq`: the Wronskian of `y(· + n p + p)` with any `r` is
  `C_{n+1}(t) W[y(· + p), r] - C_n(t) W[y, r]`;
* `cellChebyshev_mul_sin`, `zone_secular_sin`: at `t = 2 cos θ`, `sin θ C_m = sin (m θ)`;
* `shift_two_of_antiperiodic`, `cellChebyshev_neg_two`: at a band edge `t = -2` and
  `C_m(-2) = (-1)^(m+1) m`.

An explicit potential of period `π` with an open band edge, for `-1 < ε`, with
`g = (1 + ε sin² x)^(-1/2)` (`gapWeight`): `U = -(1 + 3ε - 2ε sin² x) g⁴`
(`gapPotential`), the antiperiodic solution `b = g sin x` and the solution
`y = g (ε x sin x - cos x)`, with `W[b, y] = 1` and `y(x + π) = -y(x) - ε π b(x)`, so the
shift coefficient of `y` is `-ε π`
(`bandShiftCoeff_gap`). On an edge with `G_y ≠ 0` every solution with `W[b, s] ≠ 0` has a
nonzero shift coefficient (`bandShiftCoeff_ne_zero_of_open_edge`); for this potential that is
every `s` with `s(0) ≠ 0` (`gap_band_edge_open`).
-/

open Real

namespace LiebThirringSum

/-- `C_0 = 0`, `C_1 = 1`, `C_{m+2} = t C_{m+1} - C_m`. -/
noncomputable def cellChebyshev (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => t * cellChebyshev t (m + 1) - cellChebyshev t m

theorem cellChebyshev_zero (t : ℝ) : cellChebyshev t 0 = 0 := rfl

theorem cellChebyshev_one (t : ℝ) : cellChebyshev t 1 = 1 := rfl

theorem cellChebyshev_add_two (t : ℝ) (m : ℕ) :
    cellChebyshev t (m + 1 + 1) = t * cellChebyshev t (m + 1) - cellChebyshev t m := rfl

/-- `sin θ · C_m(2 cos θ) = sin (m θ)`. -/
theorem cellChebyshev_mul_sin (θ : ℝ) (m : ℕ) :
    sin θ * cellChebyshev (2 * cos θ) m = sin (m * θ) := by
  have key : ∀ k : ℕ, sin θ * cellChebyshev (2 * cos θ) k = sin (k * θ) ∧
      sin θ * cellChebyshev (2 * cos θ) (k + 1) = sin ((k + 1 : ℕ) * θ) := by
    intro k
    induction k with
    | zero => simp [cellChebyshev_zero, cellChebyshev_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : sin (((k + 1 + 1 : ℕ) : ℝ) * θ)
          = 2 * cos θ * sin (((k + 1 : ℕ) : ℝ) * θ) - sin ((k : ℝ) * θ) := by
        have ha : ((k + 1 + 1 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by
          push_cast
          ring
        have hb : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by
          push_cast
          ring
        rw [ha, hb, sin_add, sin_sub]
        ring
      rw [cellChebyshev_add_two, e]
      linear_combination (2 * cos θ) * ih.2 - ih.1
  exact (key m).1

/-- `C_m(-2) = (-1)^(m+1) m`. -/
theorem cellChebyshev_neg_two (m : ℕ) : cellChebyshev (-2) m = (-1) ^ (m + 1) * m := by
  have key : ∀ k : ℕ, cellChebyshev (-2) k = (-1) ^ (k + 1) * k ∧
      cellChebyshev (-2) (k + 1) = (-1) ^ (k + 1 + 1) * ((k + 1 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => norm_num [cellChebyshev_zero, cellChebyshev_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [cellChebyshev_add_two, ih.1, ih.2]
      push_cast
      ring
  exact (key m).1

/-- The coefficient `W[y(· + 2p), y](x₀) / W[y(· + p), y](x₀)`. -/
noncomputable def cellTrace (y y' : ℝ → ℝ) (p x₀ : ℝ) : ℝ :=
  (y (x₀ + p + p) * y' x₀ - y' (x₀ + p + p) * y x₀)
    / (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀)

/-- For `U` of period `p` and a solution `y` with `W[y(· + p), y] ≠ 0`,
`y(x + 2p) = t y(x + p) - y(x)` with `t = cellTrace y y' p x₀`. -/
theorem shift_two_eq_trace (U y y' : ℝ → ℝ) (p x₀ : ℝ) (hU : Function.Periodic U p)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (U x * y x) x)
    (hw : y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀ ≠ 0) (x : ℝ) :
    y (x + p + p) = cellTrace y y' p x₀ * y (x + p) - y x := by
  have hs : ∀ t, HasDerivAt (fun s ↦ y (s + p)) (y' (t + p)) t := fun t ↦
    (hasDerivAt_shift_solution U y y' p hU hy hy' t).1
  have hs' : ∀ t, HasDerivAt (fun s ↦ y' (s + p)) (U t * y (t + p)) t := fun t ↦
    (hasDerivAt_shift_solution U y y' p hU hy hy' t).2
  have hss : ∀ t, HasDerivAt (fun s ↦ y (s + p + p)) (y' (t + p + p)) t := fun t ↦
    (hasDerivAt_shift_solution U (fun s ↦ y (s + p)) (fun s ↦ y' (s + p)) p hU hs hs' t).1
  have hss' : ∀ t, HasDerivAt (fun s ↦ y' (s + p + p)) (U t * y (t + p + p)) t := fun t ↦
    (hasDerivAt_shift_solution U (fun s ↦ y (s + p)) (fun s ↦ y' (s + p)) p hU hs hs' t).2
  have w1 := wronskian_eq_of_ode U (fun s ↦ y (s + p)) (fun s ↦ y' (s + p)) y y' hs hs' hy hy'
    x x₀
  have w2 := wronskian_eq_of_ode U (fun s ↦ y (s + p + p)) (fun s ↦ y' (s + p + p)) y y' hss
    hss' hy hy' x x₀
  have w3 := wronskian_eq_of_ode U (fun s ↦ y (s + p)) (fun s ↦ y' (s + p)) y y' hs hs' hy hy'
    (x + p) x₀
  beta_reduce at w1 w2 w3
  have key : (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀) * y (x + p + p)
      = (y (x₀ + p + p) * y' x₀ - y' (x₀ + p + p) * y x₀) * y (x + p)
        - (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀) * y x := by
    linear_combination (-y (x + p + p)) * w1 + y (x + p) * w2 + (-y x) * w3
  have hinv : (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀)
      * (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀)⁻¹ = 1 := mul_inv_cancel₀ hw
  unfold cellTrace
  rw [div_eq_mul_inv]
  linear_combination (y (x₀ + p) * y' x₀ - y' (x₀ + p) * y x₀)⁻¹ * key
    - (y (x + p + p) + y x) * hinv

/-- Iterating `y(x + 2p) = t y(x + p) - y(x)`:
`y(x + m p + p) = C_{m+1}(t) y(x + p) - C_m(t) y(x)`. -/
theorem shift_iterate_cellChebyshev (y : ℝ → ℝ) (p t : ℝ)
    (h2 : ∀ x, y (x + p + p) = t * y (x + p) - y x) (m : ℕ) (x : ℝ) :
    y (x + m * p + p) = cellChebyshev t (m + 1) * y (x + p) - cellChebyshev t m * y x := by
  have key : ∀ k : ℕ,
      y (x + k * p + p) = cellChebyshev t (k + 1) * y (x + p) - cellChebyshev t k * y x ∧
      y (x + (k + 1 : ℕ) * p + p)
        = cellChebyshev t (k + 1 + 1) * y (x + p) - cellChebyshev t (k + 1) * y x := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [cellChebyshev_zero, cellChebyshev_one], ?_⟩
      have e : x + ((0 + 1 : ℕ) : ℝ) * p + p = x + p + p := by norm_num
      rw [e, h2 x, cellChebyshev_add_two]
      simp only [zero_add, cellChebyshev_one, cellChebyshev_zero]
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : x + ((k + 1 + 1 : ℕ) : ℝ) * p + p = (x + (k : ℝ) * p + p) + p + p := by
        push_cast
        ring
      have e2 : (x + (k : ℝ) * p + p) + p = x + ((k + 1 : ℕ) : ℝ) * p + p := by
        push_cast
        ring
      rw [e1, h2, e2, ih.1, ih.2, cellChebyshev_add_two t (k + 1), cellChebyshev_add_two t k]
      ring
  exact (key m).1

/-- The two-period law passes from `y` to `y'`. -/
theorem shift_two_deriv (y y' : ℝ → ℝ) (p t : ℝ) (hy : ∀ x, HasDerivAt y (y' x) x)
    (h2 : ∀ x, y (x + p + p) = t * y (x + p) - y x) (x : ℝ) :
    y' (x + p + p) = t * y' (x + p) - y' x := by
  have d1 : HasDerivAt (fun s ↦ y (s + p + p)) (y' (x + p + p)) x :=
    HasDerivAt.comp_add_const x p (HasDerivAt.comp_add_const (x + p) p (hy (x + p + p)))
  have d2 : HasDerivAt (fun s ↦ t * y (s + p) - y s) (t * y' (x + p) - y' x) x :=
    ((HasDerivAt.comp_add_const x p (hy (x + p))).const_mul t).sub (hy x)
  have e : (fun s ↦ y (s + p + p)) = fun s ↦ t * y (s + p) - y s := funext h2
  rw [e] at d1
  exact d1.unique d2

/-- The Wronskian of `y(· + n p + p)` with any `r`:
`C_{n+1}(t) W[y(· + p), r] - C_n(t) W[y, r]`. -/
theorem zone_secular_eq (y y' r r' : ℝ → ℝ) (p t : ℝ) (hy : ∀ x, HasDerivAt y (y' x) x)
    (h2 : ∀ x, y (x + p + p) = t * y (x + p) - y x) (n : ℕ) (x : ℝ) :
    y (x + n * p + p) * r' x - y' (x + n * p + p) * r x
      = cellChebyshev t (n + 1) * (y (x + p) * r' x - y' (x + p) * r x)
        - cellChebyshev t n * (y x * r' x - y' x * r x) := by
  rw [shift_iterate_cellChebyshev y p t h2 n x,
    shift_iterate_cellChebyshev y' p t (shift_two_deriv y y' p t hy h2) n x]
  ring

/-- At `t = 2 cos θ`: `sin θ · W = sin((n + 1) θ) W[y(· + p), r] - sin(n θ) W[y, r]`. -/
theorem zone_secular_sin (y y' r r' : ℝ → ℝ) (p θ : ℝ) (hy : ∀ x, HasDerivAt y (y' x) x)
    (h2 : ∀ x, y (x + p + p) = 2 * cos θ * y (x + p) - y x) (n : ℕ) (x : ℝ) :
    sin θ * (y (x + n * p + p) * r' x - y' (x + n * p + p) * r x)
      = sin ((n + 1 : ℕ) * θ) * (y (x + p) * r' x - y' (x + p) * r x)
        - sin (n * θ) * (y x * r' x - y' x * r x) := by
  rw [zone_secular_eq y y' r r' p (2 * cos θ) hy h2 n x, ← cellChebyshev_mul_sin θ (n + 1),
    ← cellChebyshev_mul_sin θ n]
  ring

/-- At a band edge the trace is `-2`: `y(x + 2p) = -2 y(x + p) - y(x)`. -/
theorem shift_two_of_antiperiodic (b y : ℝ → ℝ) (p G : ℝ)
    (hanti : Function.Antiperiodic b p) (hshift : ∀ x, y (x + p) = -y x + G * b x) (x : ℝ) :
    y (x + p + p) = -2 * y (x + p) - y x := by
  rw [hshift (x + p), hanti x, hshift x]
  ring

/-- `1 + ε sin² x > 0` for `-1 < ε`. -/
theorem gapBase_pos {ε : ℝ} (hε : -1 < ε) (x : ℝ) : 0 < 1 + ε * sin x ^ 2 := by
  have h0 := sq_nonneg (sin x)
  have h1 := sin_sq_le_one x
  rcases le_or_gt 0 ε with h | h
  · nlinarith [mul_nonneg h h0]
  · nlinarith [mul_le_mul_of_nonpos_left h1 h.le]

/-- `g(x) = (1 + ε sin² x)^(-1/2)`. -/
noncomputable def gapWeight (ε x : ℝ) : ℝ := (Real.sqrt (1 + ε * sin x ^ 2))⁻¹

/-- `U(x) = -(1 + 3ε - 2ε sin² x) g(x)⁴`. -/
noncomputable def gapPotential (ε x : ℝ) : ℝ :=
  -(1 + 3 * ε - 2 * ε * sin x ^ 2) * gapWeight ε x ^ 4

/-- The antiperiodic solution `b = g sin x`. -/
noncomputable def gapEdgeSolution (ε x : ℝ) : ℝ := sin x * gapWeight ε x

/-- `b' = g³ cos x`. -/
noncomputable def gapEdgeSolutionDeriv (ε x : ℝ) : ℝ := cos x * gapWeight ε x ^ 3

/-- The growing solution `y = g (ε x sin x - cos x)`. -/
noncomputable def gapGrowingSolution (ε x : ℝ) : ℝ := (ε * x * sin x - cos x) * gapWeight ε x

/-- `y' = g³ (sin x (1 + 2ε + ε² sin² x) + ε x cos x)`. -/
noncomputable def gapGrowingSolutionDeriv (ε x : ℝ) : ℝ :=
  (sin x * (1 + 2 * ε + ε ^ 2 * sin x ^ 2) + ε * x * cos x) * gapWeight ε x ^ 3

theorem gapWeight_sq_mul {ε : ℝ} (hε : -1 < ε) (x : ℝ) :
    gapWeight ε x ^ 2 * (1 + ε * sin x ^ 2) = 1 := by
  have hp := gapBase_pos hε x
  unfold gapWeight
  rw [inv_pow, Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

theorem hasDerivAt_gapWeight {ε : ℝ} (hε : -1 < ε) (x : ℝ) :
    HasDerivAt (gapWeight ε) (-(ε * sin x * cos x) * gapWeight ε x ^ 3) x := by
  have hp := gapBase_pos hε x
  have h1 : HasDerivAt (fun t ↦ sin t ^ 2) (2 * sin x * cos x) x := by
    simpa using (hasDerivAt_sin x).fun_pow 2
  have h2 : HasDerivAt (fun t ↦ 1 + ε * sin t ^ 2) (ε * (2 * sin x * cos x)) x :=
    (h1.const_mul ε).const_add 1
  have hr : Real.sqrt (1 + ε * sin x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have h3 := (h2.sqrt hp.ne').inv hr
  have e : -(ε * (2 * sin x * cos x) / (2 * Real.sqrt (1 + ε * sin x ^ 2)))
        / Real.sqrt (1 + ε * sin x ^ 2) ^ 2
      = -(ε * sin x * cos x) * gapWeight ε x ^ 3 := by
    unfold gapWeight
    field_simp
  exact h3.congr_deriv e

theorem hasDerivAt_gapEdgeSolution {ε : ℝ} (hε : -1 < ε) (x : ℝ) :
    HasDerivAt (gapEdgeSolution ε) (gapEdgeSolutionDeriv ε x) x := by
  have A := gapWeight_sq_mul hε x
  have h := (hasDerivAt_sin x).mul (hasDerivAt_gapWeight hε x)
  have e : cos x * gapWeight ε x + sin x * (-(ε * sin x * cos x) * gapWeight ε x ^ 3)
      = gapEdgeSolutionDeriv ε x := by
    unfold gapEdgeSolutionDeriv
    linear_combination (-(cos x * gapWeight ε x)) * A
  exact h.congr_deriv e

theorem hasDerivAt_gapEdgeSolutionDeriv {ε : ℝ} (hε : -1 < ε) (x : ℝ) :
    HasDerivAt (gapEdgeSolutionDeriv ε) (gapPotential ε x * gapEdgeSolution ε x) x := by
  have A := gapWeight_sq_mul hε x
  have B := sin_sq_add_cos_sq x
  have hg3 : HasDerivAt (fun t ↦ gapWeight ε t ^ 3)
      (3 * gapWeight ε x ^ 2 * (-(ε * sin x * cos x) * gapWeight ε x ^ 3)) x := by
    simpa using (hasDerivAt_gapWeight hε x).fun_pow 3
  have h := (hasDerivAt_cos x).mul hg3
  have e : -sin x * gapWeight ε x ^ 3
        + cos x * (3 * gapWeight ε x ^ 2 * (-(ε * sin x * cos x) * gapWeight ε x ^ 3))
      = gapPotential ε x * gapEdgeSolution ε x := by
    unfold gapPotential gapEdgeSolution
    linear_combination (sin x * gapWeight ε x ^ 3) * A
      + (-3 * ε * sin x * gapWeight ε x ^ 5) * B
  exact h.congr_deriv e

theorem hasDerivAt_gapGrowingSolution {ε : ℝ} (hε : -1 < ε) (x : ℝ) :
    HasDerivAt (gapGrowingSolution ε) (gapGrowingSolutionDeriv ε x) x := by
  have A := gapWeight_sq_mul hε x
  have B := sin_sq_add_cos_sq x
  have h := ((((hasDerivAt_id' x).const_mul ε).mul (hasDerivAt_sin x)).sub
    (hasDerivAt_cos x)).mul (hasDerivAt_gapWeight hε x)
  have e : (ε * 1 * sin x + ε * x * cos x - -sin x) * gapWeight ε x
        + (ε * x * sin x - cos x) * (-(ε * sin x * cos x) * gapWeight ε x ^ 3)
      = gapGrowingSolutionDeriv ε x := by
    unfold gapGrowingSolutionDeriv
    linear_combination (-(ε * sin x + ε * x * cos x + sin x) * gapWeight ε x) * A
      + (ε * sin x * gapWeight ε x ^ 3) * B
  exact h.congr_deriv e

theorem hasDerivAt_gapGrowingSolutionDeriv {ε : ℝ} (hε : -1 < ε) (x : ℝ) :
    HasDerivAt (gapGrowingSolutionDeriv ε) (gapPotential ε x * gapGrowingSolution ε x) x := by
  have A := gapWeight_sq_mul hε x
  have B := sin_sq_add_cos_sq x
  have hs2 : HasDerivAt (fun t ↦ sin t ^ 2) (2 * sin x * cos x) x := by
    simpa using (hasDerivAt_sin x).fun_pow 2
  have hg3 : HasDerivAt (fun t ↦ gapWeight ε t ^ 3)
      (3 * gapWeight ε x ^ 2 * (-(ε * sin x * cos x) * gapWeight ε x ^ 3)) x := by
    simpa using (hasDerivAt_gapWeight hε x).fun_pow 3
  have hN := ((hasDerivAt_sin x).mul ((hs2.const_mul (ε ^ 2)).const_add (1 + 2 * ε))).add
    (((hasDerivAt_id' x).const_mul ε).mul (hasDerivAt_cos x))
  have h := hN.mul hg3
  have e : (cos x * (1 + 2 * ε + ε ^ 2 * sin x ^ 2) + sin x * (ε ^ 2 * (2 * sin x * cos x))
        + (ε * 1 * cos x + ε * x * -sin x)) * gapWeight ε x ^ 3
        + (sin x * (1 + 2 * ε + ε ^ 2 * sin x ^ 2) + ε * x * cos x)
          * (3 * gapWeight ε x ^ 2 * (-(ε * sin x * cos x) * gapWeight ε x ^ 3))
      = gapPotential ε x * gapGrowingSolution ε x := by
    unfold gapPotential gapGrowingSolution
    linear_combination (-(cos x * (1 + 3 * ε + 3 * ε ^ 2 * sin x ^ 2) - ε * x * sin x)
        * gapWeight ε x ^ 3) * A
      + (-3 * ε ^ 2 * x * sin x * gapWeight ε x ^ 5) * B
  exact h.congr_deriv e

theorem gapWeight_add_pi (ε x : ℝ) : gapWeight ε (x + π) = gapWeight ε x := by
  unfold gapWeight
  rw [sin_add_pi, neg_sq]

theorem gapPotential_periodic (ε : ℝ) : Function.Periodic (gapPotential ε) π := by
  intro x
  unfold gapPotential
  rw [gapWeight_add_pi, sin_add_pi, neg_sq]

theorem gapEdgeSolution_antiperiodic (ε : ℝ) :
    Function.Antiperiodic (gapEdgeSolution ε) π := by
  intro x
  unfold gapEdgeSolution
  rw [sin_add_pi, gapWeight_add_pi]
  ring

theorem gapGrowingSolution_add_pi (ε x : ℝ) :
    gapGrowingSolution ε (x + π)
      = -gapGrowingSolution ε x + -(ε * π) * gapEdgeSolution ε x := by
  unfold gapGrowingSolution gapEdgeSolution
  rw [sin_add_pi, cos_add_pi, gapWeight_add_pi]
  ring

theorem gapGrowingSolutionDeriv_add_pi (ε x : ℝ) :
    gapGrowingSolutionDeriv ε (x + π)
      = -gapGrowingSolutionDeriv ε x + -(ε * π) * gapEdgeSolutionDeriv ε x := by
  unfold gapGrowingSolutionDeriv gapEdgeSolutionDeriv
  rw [sin_add_pi, cos_add_pi, gapWeight_add_pi]
  ring

/-- `W[b, y] = 1`. -/
theorem gapWronskian_eq_one {ε : ℝ} (hε : -1 < ε) (x : ℝ) :
    gapEdgeSolution ε x * gapGrowingSolutionDeriv ε x
      - gapEdgeSolutionDeriv ε x * gapGrowingSolution ε x = 1 := by
  have A := gapWeight_sq_mul hε x
  have B := sin_sq_add_cos_sq x
  unfold gapEdgeSolution gapGrowingSolutionDeriv gapEdgeSolutionDeriv gapGrowingSolution
  linear_combination (gapWeight ε x ^ 2 * (1 + ε * sin x ^ 2) + 1) * A
    + gapWeight ε x ^ 4 * B

/-- The shift coefficient of `y` against `b` is `-ε π`. -/
theorem bandShiftCoeff_gap {ε : ℝ} (hε : -1 < ε) (x₀ : ℝ) :
    bandShiftCoeff (gapEdgeSolution ε) (gapEdgeSolutionDeriv ε) (gapGrowingSolution ε)
      (gapGrowingSolutionDeriv ε) π x₀ = -(ε * π) := by
  have hW := gapWronskian_eq_one hε x₀
  unfold bandShiftCoeff
  rw [hW, div_one, gapGrowingSolution_add_pi, gapGrowingSolutionDeriv_add_pi]
  linear_combination (-(ε * π)) * hW

/-- On an edge where some solution `y` has `G_y ≠ 0`, every solution `s` with
`W[b, s] ≠ 0` has `G_s ≠ 0`. -/
theorem bandShiftCoeff_ne_zero_of_open_edge (U b b' y y' s s' : ℝ → ℝ) (p x₀ : ℝ)
    (hU : Function.Periodic U p)
    (hb : ∀ x, HasDerivAt b (b' x) x) (hb' : ∀ x, HasDerivAt b' (U x * b x) x)
    (hy : ∀ x, HasDerivAt y (y' x) x) (hy' : ∀ x, HasDerivAt y' (U x * y x) x)
    (hs : ∀ x, HasDerivAt s (s' x) x) (hs' : ∀ x, HasDerivAt s' (U x * s x) x)
    (hanti : Function.Antiperiodic b p) (hwy : b x₀ * y' x₀ - b' x₀ * y x₀ ≠ 0)
    (hG : bandShiftCoeff b b' y y' p x₀ ≠ 0) (hws : b x₀ * s' x₀ - b' x₀ * s x₀ ≠ 0) :
    bandShiftCoeff b b' s s' p x₀ ≠ 0 := by
  intro hGs
  have hsa := (bandShiftCoeff_eq_zero_iff U b b' s s' p x₀ hU hb hb' hs hs' hanti hws).1 hGs
  apply hG
  rw [bandShiftCoeff_eq_zero_iff U b b' y y' p x₀ hU hb hb' hy hy' hanti hwy]
  intro x
  have w1 := wronskian_eq_of_ode U b b' s s' hb hb' hs hs' x x₀
  have w2 := wronskian_eq_of_ode U y y' s s' hy hy' hs hs' x x₀
  have w3 := wronskian_eq_of_ode U b b' y y' hb hb' hy hy' x x₀
  have v1 := wronskian_eq_of_ode U b b' s s' hb hb' hs hs' (x + p) x₀
  have v2 := wronskian_eq_of_ode U y y' s s' hy hy' hs hs' (x + p) x₀
  have v3 := wronskian_eq_of_ode U b b' y y' hb hb' hy hy' (x + p) x₀
  have c1 : (b x * s' x - b' x * s x) * y x
      = (y x * s' x - y' x * s x) * b x + (b x * y' x - b' x * y x) * s x := by ring
  have c2 : (b (x + p) * s' (x + p) - b' (x + p) * s (x + p)) * y (x + p)
      = (y (x + p) * s' (x + p) - y' (x + p) * s (x + p)) * b (x + p)
        + (b (x + p) * y' (x + p) - b' (x + p) * y (x + p)) * s (x + p) := by ring
  rw [w1, w2, w3] at c1
  rw [v1, v2, v3, hanti x, hsa x] at c2
  apply mul_left_cancel₀ hws
  linear_combination c2 + c1

/-- For `-1 < ε`, `ε ≠ 0` the band edge of `gapPotential ε` at `b` is open: `y` is not
antiperiodic, and every solution `s` with `s(0) ≠ 0` has a nonzero shift coefficient. -/
theorem gap_band_edge_open {ε : ℝ} (hε : -1 < ε) (hε0 : ε ≠ 0) (s s' : ℝ → ℝ)
    (hs : ∀ x, HasDerivAt s (s' x) x) (hs' : ∀ x, HasDerivAt s' (gapPotential ε x * s x) x)
    (hs0 : s 0 ≠ 0) :
    ¬ Function.Antiperiodic (gapGrowingSolution ε) π ∧
      bandShiftCoeff (gapEdgeSolution ε) (gapEdgeSolutionDeriv ε) s s' π 0 ≠ 0 := by
  have hb := hasDerivAt_gapEdgeSolution hε
  have hb' := hasDerivAt_gapEdgeSolutionDeriv hε
  have hy := hasDerivAt_gapGrowingSolution hε
  have hy' := hasDerivAt_gapGrowingSolutionDeriv hε
  have hU := gapPotential_periodic ε
  have hanti := gapEdgeSolution_antiperiodic ε
  have hwy : gapEdgeSolution ε 0 * gapGrowingSolutionDeriv ε 0
      - gapEdgeSolutionDeriv ε 0 * gapGrowingSolution ε 0 ≠ 0 := by
    rw [gapWronskian_eq_one hε 0]
    exact one_ne_zero
  have hG : bandShiftCoeff (gapEdgeSolution ε) (gapEdgeSolutionDeriv ε) (gapGrowingSolution ε)
      (gapGrowingSolutionDeriv ε) π 0 ≠ 0 := by
    rw [bandShiftCoeff_gap hε 0]
    exact neg_ne_zero.2 (mul_ne_zero hε0 pi_ne_zero)
  have hb0 : gapEdgeSolution ε 0 = 0 := by simp [gapEdgeSolution]
  have hb1 : gapEdgeSolutionDeriv ε 0 = 1 := by simp [gapEdgeSolutionDeriv, gapWeight]
  have hws : gapEdgeSolution ε 0 * s' 0 - gapEdgeSolutionDeriv ε 0 * s 0 ≠ 0 := by
    rw [hb0, hb1]
    simpa using hs0
  refine ⟨fun h ↦ hG ?_, bandShiftCoeff_ne_zero_of_open_edge _ _ _ _ _ s s' π 0 hU hb hb' hy
    hy' hs hs' hanti hwy hG hws⟩
  exact (bandShiftCoeff_eq_zero_iff _ _ _ _ _ π 0 hU hb hb' hy hy' hanti hwy).2 h

end LiebThirringSum
