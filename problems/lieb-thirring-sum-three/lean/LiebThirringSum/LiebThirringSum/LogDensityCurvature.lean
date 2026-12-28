import LiebThirringSum.LocalPressure

/-!
# The curvature law of the logarithm of a self-consistent density on the line

Let `u_1, …, u_N : ℝ → ℂ` solve `u_j'' = -(U + E_j) u_j` with `U = a ρ^{2/3} - b`, occupations
`ν_j ≥ 0`, `ρ = ∑_j ν_j |u_j|² > 0`, `τ = ∑_j ν_j |u_j'|²`, and let the constant of the local
pressure law be fixed by one period, `a = 5T/X` (`local_pressure_power`). Then:

* `sq_deriv_density_le`: `ρ'² ≤ 4 ρ τ` at every point (Cauchy-Schwarz with the weights `ν_j`);
* `density_curvature`: `ρ ρ'' - ρ'² ≥ -(4T/X) ρ^{2/3} ρ²`;
* `log_density_slope_hasDerivAt`, `log_density_curvature_quot`, `log_density_curvature`:
  `(log ρ)'' = (ρ'' ρ - ρ'²)/ρ² ≥ -(4T/X) ρ^{2/3}`;
* `sq_deriv_density_eq_of_real`, `density_curvature_eq_of_real`: for one orbital whose `ū u'` is
  real at the point both bounds are equalities, so the constant `4T/X` cannot be lowered;
* `descent_speed_sq_le`: for any `w` with `w'' ≥ -β e^{2w/3}` on `[c, d]`, `w'(c) = 0` and
  `w' ≤ 0` on `[c, d]`, the first integral gives `w'(x)² ≤ 3β (e^{2w(c)/3} - e^{2w(x)/3})`;
* `log_density_descent`: the edge law; on a descent `[c, d]` from a critical point `c` of `ρ`,
  `(ρ'/ρ)² ≤ 3 (4T/X) (ρ(c)^{2/3} - ρ(x)^{2/3})`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The slope of the density is bounded by its kinetic density: `ρ'² ≤ 4 ρ τ`. -/
theorem sq_deriv_density_le {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (ρ τ : ℝ → ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) {x : ℝ}
    (hu : ∀ j, HasDerivAt (u j) (u' j x) x) :
    deriv ρ x ^ 2 ≤ 4 * ρ x * τ x := by
  have hd : deriv ρ x = ∑ j, ν j * (2 * (starRingEnd ℂ (u j x) * u' j x).re) := by
    rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
    exact (density_hasDerivAt u u' ν hu).deriv
  have hre : ∀ j, |(starRingEnd ℂ (u j x) * u' j x).re| ≤ ‖u j x‖ * ‖u' j x‖ := by
    intro j
    calc |(starRingEnd ℂ (u j x) * u' j x).re| ≤ ‖starRingEnd ℂ (u j x) * u' j x‖ :=
          Complex.abs_re_le_norm _
      _ = ‖u j x‖ * ‖u' j x‖ := by rw [norm_mul, Complex.norm_conj]
  have h1 : |deriv ρ x| ≤ 2 * ∑ j, ν j * (‖u j x‖ * ‖u' j x‖) := by
    rw [hd, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hν j), abs_mul, abs_two]
    have h := hre j
    have h' := hν j
    nlinarith
  have h2 : (∑ j, ν j * (‖u j x‖ * ‖u' j x‖)) ^ 2 ≤
      (∑ j, ν j * ‖u j x‖ ^ 2) * ∑ j, ν j * ‖u' j x‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ √(ν j) * ‖u j x‖)
      (fun j ↦ √(ν j) * ‖u' j x‖)
    have e1 : ∀ j, √(ν j) * ‖u j x‖ * (√(ν j) * ‖u' j x‖) = ν j * (‖u j x‖ * ‖u' j x‖) := by
      intro j
      rw [show √(ν j) * ‖u j x‖ * (√(ν j) * ‖u' j x‖)
        = (√(ν j) * √(ν j)) * (‖u j x‖ * ‖u' j x‖) by ring, Real.mul_self_sqrt (hν j)]
    have e2 : ∀ (j : Fin N) (z : ℝ), (√(ν j) * z) ^ 2 = ν j * z ^ 2 := by
      intro j z
      rw [mul_pow, Real.sq_sqrt (hν j)]
    simp only [e1, e2] at hcs
    exact hcs
  have hS : 0 ≤ ∑ j, ν j * (‖u j x‖ * ‖u' j x‖) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h3 : deriv ρ x ^ 2 ≤ (2 * ∑ j, ν j * (‖u j x‖ * ‖u' j x‖)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [hρ, hτ]
  nlinarith

/-- The curvature law of a self-consistent density: `ρ ρ'' - ρ'² ≥ -(4T/X) ρ^{2/3} ρ²`. -/
theorem density_curvature {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ) :
    -(4 * T / X) * ρ x ^ (2 / 3 : ℝ) * ρ x ^ 2 ≤ ρ x * deriv (deriv ρ) x - deriv ρ x ^ 2 := by
  have hp := local_pressure_power u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  have hs := sq_deriv_density_le u u' ν hν ρ τ hρ hτ fun j ↦ hu j x
  have h53 : ρ x ^ (5 / 3 : ℝ) = ρ x ^ (2 / 3 : ℝ) * ρ x := by
    rw [← Real.rpow_add_one (hpos x).ne']
    norm_num
  have hdd : deriv (deriv ρ) x = 4 * τ x - 4 * T / X * (ρ x ^ (2 / 3 : ℝ) * ρ x) := by
    rw [← h53]
    linear_combination (-2 : ℝ) * hp
  have e : ρ x * (4 * τ x - 4 * T / X * (ρ x ^ (2 / 3 : ℝ) * ρ x)) - deriv ρ x ^ 2
      - -(4 * T / X) * ρ x ^ (2 / 3 : ℝ) * ρ x ^ 2 = 4 * ρ x * τ x - deriv ρ x ^ 2 := by ring
  rw [hdd]
  linarith

/-- The slope `(log ρ)' = ρ'/ρ` of a positive density of eigenfunctions has the derivative
`(ρ'' ρ - ρ' ρ')/ρ²`. -/
theorem log_density_slope_hasDerivAt {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ : ℝ → ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (x : ℝ) :
    HasDerivAt (fun y ↦ deriv ρ y / ρ y)
      ((deriv (deriv ρ) x * ρ x - deriv ρ x * deriv ρ x) / ρ x ^ 2) x := by
  have hd : HasDerivAt ρ (deriv ρ x) x := by
    have h := density_hasDerivAt u u' ν fun j ↦ hu j x
    rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
    exact h.differentiableAt.hasDerivAt
  have hD : HasDerivAt (deriv ρ) (deriv (deriv ρ) x) x := by
    have e : deriv ρ = fun y ↦ ∑ j, ν j * (2 * (starRingEnd ℂ (u j y) * u' j y).re) := by
      funext y
      rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
      exact (density_hasDerivAt u u' ν fun j ↦ hu j y).deriv
    have h := density_slope_hasDerivAt u u' ν E U (fun j ↦ hu j x) fun j ↦ hu' j x
    rw [← e] at h
    exact h.differentiableAt.hasDerivAt
  exact hD.div hd (hpos x).ne'

/-- The curvature law for the slope `ρ'/ρ`: `(ρ'' ρ - ρ' ρ')/ρ² ≥ -(4T/X) ρ^{2/3}`. -/
theorem log_density_curvature_quot {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ) :
    -(4 * T / X) * ρ x ^ (2 / 3 : ℝ)
      ≤ (deriv (deriv ρ) x * ρ x - deriv ρ x * deriv ρ x) / ρ x ^ 2 := by
  rw [le_div_iff₀ (pow_pos (hpos x) 2)]
  have hc := density_curvature u u' ν E hν U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  have e : ρ x * deriv (deriv ρ) x - deriv ρ x ^ 2
      = deriv (deriv ρ) x * ρ x - deriv ρ x * deriv ρ x := by ring
  linarith

/-- The curvature law in logarithmic form: `(log ρ)'' ≥ -(4T/X) ρ^{2/3}`. -/
theorem log_density_curvature {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ) :
    -(4 * T / X) * ρ x ^ (2 / 3 : ℝ) ≤ deriv (deriv fun y ↦ Real.log (ρ y)) x := by
  have hlog : deriv (fun y ↦ Real.log (ρ y)) = fun y ↦ deriv ρ y / ρ y := by
    funext y
    have h := density_hasDerivAt u u' ν fun j ↦ hu j y
    have hd : HasDerivAt ρ (deriv ρ y) y := by
      rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
      exact h.differentiableAt.hasDerivAt
    exact (hd.log (hpos y).ne').deriv
  rw [hlog, (log_density_slope_hasDerivAt u u' ν E U ρ hρ hu hu' hpos x).deriv]
  exact log_density_curvature_quot u u' ν E hν U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0
    ha hper x

/-- For one orbital whose `ū u'` is real at the point, `ρ'² = 4 ρ τ` there. -/
theorem sq_deriv_density_eq_of_real (u u' : Fin 1 → ℝ → ℂ) (ν : Fin 1 → ℝ) (ρ τ : ℝ → ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    {x : ℝ} (hu : ∀ j, HasDerivAt (u j) (u' j x) x)
    (hreal : (starRingEnd ℂ (u 0 x) * u' 0 x).im = 0) :
    deriv ρ x ^ 2 = 4 * ρ x * τ x := by
  have hd : deriv ρ x = ∑ j, ν j * (2 * (starRingEnd ℂ (u j x) * u' j x).re) := by
    rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
    exact (density_hasDerivAt u u' ν hu).deriv
  have hn : (starRingEnd ℂ (u 0 x) * u' 0 x).re ^ 2 = ‖u 0 x‖ ^ 2 * ‖u' 0 x‖ ^ 2 := by
    have h := Complex.sq_norm (starRingEnd ℂ (u 0 x) * u' 0 x)
    rw [Complex.normSq_apply, hreal, norm_mul, Complex.norm_conj] at h
    rw [← mul_pow, h]
    ring
  rw [hd, hρ, hτ]
  simp only [Fin.sum_univ_one]
  rw [mul_pow, mul_pow, hn]
  ring

/-- For one orbital whose `ū u'` is real at the point, the curvature law is an equality there:
`ρ ρ'' - ρ'² = -(4T/X) ρ^{2/3} ρ²`. -/
theorem density_curvature_eq_of_real (u u' : Fin 1 → ℝ → ℂ) (ν E : Fin 1 → ℝ)
    (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ)
    (hreal : (starRingEnd ℂ (u 0 x) * u' 0 x).im = 0) :
    ρ x * deriv (deriv ρ) x - deriv ρ x ^ 2 = -(4 * T / X) * ρ x ^ (2 / 3 : ℝ) * ρ x ^ 2 := by
  have hp := local_pressure_power u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  have hs := sq_deriv_density_eq_of_real u u' ν ρ τ hρ hτ (fun j ↦ hu j x) hreal
  have h53 : ρ x ^ (5 / 3 : ℝ) = ρ x ^ (2 / 3 : ℝ) * ρ x := by
    rw [← Real.rpow_add_one (hpos x).ne']
    norm_num
  have hdd : deriv (deriv ρ) x = 4 * τ x - 4 * T / X * (ρ x ^ (2 / 3 : ℝ) * ρ x) := by
    rw [← h53]
    linear_combination (-2 : ℝ) * hp
  rw [hdd]
  linear_combination (-1 : ℝ) * hs

/-- The first integral of a descent under the curvature bound `w'' ≥ -β e^{2w/3}`: if `w'(c) = 0`
and `w' ≤ 0` on `[c, d]`, then `w'(x)² ≤ 3β (e^{2w(c)/3} - e^{2w(x)/3})` on `[c, d]`. -/
theorem descent_speed_sq_le {w w' w'' : ℝ → ℝ} {β c d : ℝ} (hcd : c ≤ d)
    (hw : ∀ y ∈ Icc c d, HasDerivAt w (w' y) y)
    (hw' : ∀ y ∈ Icc c d, HasDerivAt w' (w'' y) y)
    (hcurv : ∀ y ∈ Icc c d, -(β * exp (2 * w y / 3)) ≤ w'' y)
    (hdesc : ∀ y ∈ Icc c d, w' y ≤ 0) (h0 : w' c = 0) {x : ℝ} (hx : x ∈ Icc c d) :
    w' x ^ 2 ≤ 3 * β * (exp (2 * w c / 3) - exp (2 * w x / 3)) := by
  set F : ℝ → ℝ := fun y ↦ w' y ^ 2 / 2 + 3 * β / 2 * exp (2 * w y / 3) with hF
  have hFd : ∀ y ∈ Icc c d, HasDerivAt F (w' y * (w'' y + β * exp (2 * w y / 3))) y := by
    intro y hy
    have h1 := ((hw' y hy).pow 2).div_const 2
    have h2 := ((((hw y hy).const_mul 2).div_const 3).exp).const_mul (3 * β / 2)
    refine (h1.add h2).congr_deriv ?_
    push_cast
    ring
  have hanti : AntitoneOn F (Icc c d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c d) ?_ ?_ ?_
    · exact fun y hy ↦ (hFd y hy).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y hy ↦ (hFd y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hy' := Ioo_subset_Icc_self hy
      rw [(hFd y hy').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hdesc y hy') (by linarith [hcurv y hy'])
  have hle := hanti (left_mem_Icc.2 hcd) hx hx.1
  simp only [hF, h0] at hle
  linarith

/-- The edge law of a self-consistent density: on a descent `[c, d]` from a critical point `c`
(`ρ'(c) = 0` and `ρ' ≤ 0` on `[c, d]`) the slope of `log ρ` obeys
`(ρ'/ρ)² ≤ 3 (4T/X) (ρ(c)^{2/3} - ρ(x)^{2/3})`. -/
theorem log_density_descent {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) {c d : ℝ} (hcd : c ≤ d) (h0 : deriv ρ c = 0)
    (hdesc : ∀ y ∈ Icc c d, deriv ρ y ≤ 0) {x : ℝ} (hx : x ∈ Icc c d) :
    (deriv ρ x / ρ x) ^ 2 ≤ 3 * (4 * T / X) * (ρ c ^ (2 / 3 : ℝ) - ρ x ^ (2 / 3 : ℝ)) := by
  have hexp : ∀ y, exp (2 * Real.log (ρ y) / 3) = ρ y ^ (2 / 3 : ℝ) := by
    intro y
    rw [Real.rpow_def_of_pos (hpos y)]
    congr 1
    ring
  have hd : ∀ y, HasDerivAt ρ (deriv ρ y) y := by
    intro y
    have h := density_hasDerivAt u u' ν fun j ↦ hu j y
    rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
    exact h.differentiableAt.hasDerivAt
  have key := descent_speed_sq_le (w := fun y ↦ Real.log (ρ y))
    (w' := fun y ↦ deriv ρ y / ρ y)
    (w'' := fun y ↦ (deriv (deriv ρ) y * ρ y - deriv ρ y * deriv ρ y) / ρ y ^ 2)
    (β := 4 * T / X) hcd (fun y _ ↦ (hd y).log (hpos y).ne')
    (fun y _ ↦ log_density_slope_hasDerivAt u u' ν E U ρ hρ hu hu' hpos y)
    (fun y _ ↦ by
      rw [hexp y, ← neg_mul]
      exact log_density_curvature_quot u u' ν E hν U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX
        hX0 ha hper y)
    (fun y hy ↦ div_nonpos_iff.2 (Or.inr ⟨hdesc y hy, (hpos y).le⟩)) (by simp [h0]) hx
  simp only [hexp] at key
  exact key

end LiebThirringSum
