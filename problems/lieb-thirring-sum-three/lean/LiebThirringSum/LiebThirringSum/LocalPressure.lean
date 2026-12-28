import LiebThirringSum.WeightedBathtub

/-!
# The local pressure law of a family of eigenfunctions on the line

Let `u_1, …, u_N : ℝ → ℂ` have derivatives `u_j'`, and let each `u_j'` be differentiable with
`u_j'' = -(U + E_j) u_j` for a real potential `U` and real levels `E_j`. With real occupations
`ν_j` put `ρ = ∑_j ν_j |u_j|²` and `τ = ∑_j ν_j |u_j'|²`. Then `ρ' = ∑_j ν_j 2 Re(ū_j u_j')` and
`ρ'' = 2τ - 2 ∑_j ν_j (U + E_j) |u_j|²`, so

* `(2τ - ρ''/2)' = U' ρ` wherever `U` has derivative `U'` (the local pressure law);
* `ρ'' ≥ 2τ` at every point where `U + E_j ≤ 0` for all `j`, when every `ν_j ≥ 0`;
* for `U = a ρ^{2/3} - b` with `ρ > 0` the function `2τ - ρ''/2 - (2a/5) ρ^{5/3}` is constant;
* if moreover `ρ'(1) = ρ'(0)` and `a = 5T/X` with `T = ∫₀¹ τ` and `X = ∫₀¹ ρ^{5/3} ≠ 0`, then
  `2τ - ρ''/2 = (2T/X) ρ^{5/3}` at every point.

Declarations:
* `re_conj_mul_hasDerivAt`: `(Re(ū u'))' = |u'|² - q |u|²` when `u'' = -q u`;
* `density_slope_hasDerivAt`, `second_deriv_density`: the second derivative of the density;
* `pressure_term_hasDerivAt`, `local_pressure_hasDerivAt`: the local pressure law;
* `two_mul_kinetic_le_second_deriv`: convexity of the density where every level lies below `-U`;
* `local_pressure_power_const`, `local_pressure_power`: the law for `U = a ρ^{2/3} - b`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Along a solution of `u'' = -q u` at `x`, the derivative of `Re(ū u')` is
`|u'|² - q |u|²`. -/
theorem re_conj_mul_hasDerivAt (u u' : ℝ → ℂ) (q : ℝ) {x : ℝ}
    (hu : HasDerivAt u (u' x) x) (hu' : HasDerivAt u' ((-q) • u x) x) :
    HasDerivAt (fun y ↦ (starRingEnd ℂ (u y) * u' y).re) (‖u' x‖ ^ 2 - q * ‖u x‖ ^ 2) x := by
  have h := HasDerivAt.inner ℝ hu hu'
  have e : (fun y ↦ (starRingEnd ℂ (u y) * u' y).re) = fun y ↦ @inner ℝ ℂ _ (u y) (u' y) := by
    funext y
    rw [Complex.inner, mul_comm]
  rw [e]
  refine h.congr_deriv ?_
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- The derivative of `ρ' = ∑_j ν_j 2 Re(ū_j u_j')` at a point where `u_j'' = -(U + E_j) u_j`. -/
theorem density_slope_hasDerivAt {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U : ℝ → ℝ) {x : ℝ} (hu : ∀ j, HasDerivAt (u j) (u' j x) x)
    (hu' : ∀ j, HasDerivAt (u' j) ((-(U x + E j)) • u j x) x) :
    HasDerivAt (fun y ↦ ∑ j, ν j * (2 * (starRingEnd ℂ (u j y) * u' j y).re))
      (2 * ∑ j, ν j * ‖u' j x‖ ^ 2 - 2 * ∑ j, ν j * ((U x + E j) * ‖u j x‖ ^ 2)) x := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun y ↦ ν j * (2 * (starRingEnd ℂ (u j y) * u' j y).re))
        (ν j * (2 * (‖u' j x‖ ^ 2 - (U x + E j) * ‖u j x‖ ^ 2))) x := fun j _ ↦
    ((re_conj_mul_hasDerivAt (u j) (u' j) (U x + E j) (hu j) (hu' j)).const_mul 2).const_mul
      (ν j)
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The summed pressure term `∑_j ν_j (|u_j'|² + (U + E_j) |u_j|²)` has derivative `U' ρ`. -/
theorem pressure_term_hasDerivAt {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U : ℝ → ℝ) {U' x : ℝ} (hu : ∀ j, HasDerivAt (u j) (u' j x) x)
    (hu' : ∀ j, HasDerivAt (u' j) ((-(U x + E j)) • u j x) x) (hU : HasDerivAt U U' x) :
    HasDerivAt (fun y ↦ ∑ j, ν j * (‖u' j y‖ ^ 2 + (U y + E j) * ‖u j y‖ ^ 2))
      (U' * ∑ j, ν j * ‖u j x‖ ^ 2) x := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun y ↦ ν j * (‖u' j y‖ ^ 2 + (U y + E j) * ‖u j y‖ ^ 2))
        (ν j * (U' * ‖u j x‖ ^ 2)) x := by
    intro j _
    have h1 := (hu' j).norm_sq
    have h2 := (hU.add_const (E j)).mul (hu j).norm_sq
    refine ((h1.add h2).const_mul (ν j)).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_comm (u' j x) (u j x)]
    ring
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- With `u_j'' = -(U + E_j) u_j` at every point, `ρ'' = 2τ - 2 ∑_j ν_j (U + E_j) |u_j|²`. -/
theorem second_deriv_density {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (x : ℝ) :
    deriv (deriv ρ) x = 2 * τ x - 2 * ∑ j, ν j * ((U x + E j) * ‖u j x‖ ^ 2) := by
  have e : deriv ρ = fun y ↦ ∑ j, ν j * (2 * (starRingEnd ℂ (u j y) * u' j y).re) := by
    funext y
    rw [show ρ = fun z ↦ ∑ j, ν j * ‖u j z‖ ^ 2 from funext hρ]
    exact (density_hasDerivAt u u' ν fun j ↦ hu j y).deriv
  rw [e, hτ]
  exact (density_slope_hasDerivAt u u' ν E U (fun j ↦ hu j x) fun j ↦ hu' j x).deriv

/-- The local pressure law: `(2τ - ρ''/2)' = U' ρ`. -/
theorem local_pressure_hasDerivAt {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U U' ρ τ : ℝ → ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y)
    (hU : ∀ y, HasDerivAt U (U' y) y) (x : ℝ) :
    HasDerivAt (fun y ↦ 2 * τ y - deriv (deriv ρ) y / 2) (U' x * ρ x) x := by
  have e : (fun y ↦ 2 * τ y - deriv (deriv ρ) y / 2)
      = fun y ↦ ∑ j, ν j * (‖u' j y‖ ^ 2 + (U y + E j) * ‖u j y‖ ^ 2) := by
    funext y
    rw [second_deriv_density u u' ν E U ρ τ hρ hτ hu hu' y, hτ]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [e, hρ]
  exact pressure_term_hasDerivAt u u' ν E U (fun j ↦ hu j x) (fun j ↦ hu' j x) (hU x)

/-- Where every level lies below `-U` (`U + E_j ≤ 0`) and the occupations are nonnegative,
the density is convex: `ρ'' ≥ 2τ`. -/
theorem two_mul_kinetic_le_second_deriv {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) {x : ℝ}
    (hν : ∀ j, 0 ≤ ν j) (hF : ∀ j, U x + E j ≤ 0) :
    2 * τ x ≤ deriv (deriv ρ) x := by
  rw [second_deriv_density u u' ν E U ρ τ hρ hτ hu hu' x]
  have h : ∑ j, ν j * ((U x + E j) * ‖u j x‖ ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hν j) (mul_nonpos_of_nonpos_of_nonneg (hF j) (sq_nonneg _))
  linarith

/-- For the potential `U = a ρ^{2/3} - b` with `ρ > 0`, the function
`2τ - ρ''/2 - (2a/5) ρ^{5/3}` takes the same value at every two points. -/
theorem local_pressure_power_const {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (a b : ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (x y : ℝ) :
    2 * τ x - deriv (deriv ρ) x / 2 - 2 * a / 5 * ρ x ^ (5 / 3 : ℝ)
      = 2 * τ y - deriv (deriv ρ) y / 2 - 2 * a / 5 * ρ y ^ (5 / 3 : ℝ) := by
  have hd : ∀ z, HasDerivAt ρ (∑ j, ν j * (2 * (starRingEnd ℂ (u j z) * u' j z).re)) z := by
    intro z
    rw [show ρ = fun w ↦ ∑ j, ν j * ‖u j w‖ ^ 2 from funext hρ]
    exact density_hasDerivAt u u' ν fun j ↦ hu j z
  have hUd : ∀ z, HasDerivAt U (a * ((∑ j, ν j * (2 * (starRingEnd ℂ (u j z) * u' j z).re))
      * (2 / 3 : ℝ) * ρ z ^ ((2 / 3 : ℝ) - 1))) z := by
    intro z
    rw [show U = fun w ↦ a * ρ w ^ (2 / 3 : ℝ) - b from funext hU]
    exact (((hd z).rpow_const (Or.inl (hpos z).ne')).const_mul a).sub_const b
  have hP : ∀ z, HasDerivAt (fun w ↦ 2 * τ w - deriv (deriv ρ) w / 2
      - 2 * a / 5 * ρ w ^ (5 / 3 : ℝ)) 0 z := by
    intro z
    have h1 := local_pressure_hasDerivAt u u' ν E U _ ρ τ hρ hτ hu hu' hUd z
    have h2 := ((hd z).rpow_const (p := (5 / 3 : ℝ)) (Or.inl (hpos z).ne')).const_mul (2 * a / 5)
    refine (h1.sub h2).congr_deriv ?_
    have hz : ρ z ^ ((2 / 3 : ℝ) - 1) * ρ z = ρ z ^ ((5 / 3 : ℝ) - 1) := by
      rw [← rpow_add_one (hpos z).ne']
      norm_num
    rw [← hz]
    ring
  exact is_const_of_deriv_eq_zero (fun z ↦ (hP z).differentiableAt) (fun z ↦ (hP z).deriv) x y

/-- The local pressure law with its constant fixed by one period: for `U = a ρ^{2/3} - b`,
`ρ > 0`, `ρ'(1) = ρ'(0)`, `T = ∫₀¹ τ`, `X = ∫₀¹ ρ^{5/3} ≠ 0` and `a = 5T/X`,
one has `2τ - ρ''/2 = (2T/X) ρ^{5/3}` at every point. -/
theorem local_pressure_power {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (a b T X : ℝ) (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2)
    (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2) (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ) :
    2 * τ x - deriv (deriv ρ) x / 2 = 2 * T / X * ρ x ^ (5 / 3 : ℝ) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 2 * τ 0 - deriv (deriv ρ) 0 / 2 - 2 * a / 5 * ρ 0 ^ (5 / 3 : ℝ) := ⟨_, rfl⟩
  have hc : ∀ z, deriv (deriv ρ) z = 2 * (2 * τ z - 2 * a / 5 * ρ z ^ (5 / 3 : ℝ) - C) := by
    intro z
    have := local_pressure_power_const u u' ν E U ρ τ a b hρ hτ hu hu' hpos hU z 0
    linarith
  have hcu : ∀ j, Continuous (u j) := fun j ↦
    continuous_iff_continuousAt.2 fun y ↦ (hu j y).continuousAt
  have hcu' : ∀ j, Continuous (u' j) := fun j ↦
    continuous_iff_continuousAt.2 fun y ↦ (hu' j y).continuousAt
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
  have hI0 : ∫ z in (0 : ℝ)..1, deriv (deriv ρ) z = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hD z)
      (hcD.intervalIntegrable _ _), hper, sub_self]
  have i1 : IntervalIntegrable (fun z ↦ 2 * τ z) volume 0 1 :=
    (continuous_const.mul hcτ).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun z ↦ 2 * a / 5 * ρ z ^ (5 / 3 : ℝ)) volume 0 1 :=
    (continuous_const.mul hc53).intervalIntegrable _ _
  have hI1 : ∫ z in (0 : ℝ)..1, deriv (deriv ρ) z = 2 * (2 * T - 2 * a / 5 * X - C) := by
    simp_rw [hc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (i1.sub i2)
      intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hT, ← hX]
    simp
  have h2 : 2 * a / 5 * X = 2 * T := by
    rw [ha]
    field_simp
  have hC0 : C = 0 := by linarith
  have h3 : 2 * a / 5 = 2 * T / X := by
    rw [ha]
    ring
  rw [hc x, hC0, h3]
  ring

end LiebThirringSum
