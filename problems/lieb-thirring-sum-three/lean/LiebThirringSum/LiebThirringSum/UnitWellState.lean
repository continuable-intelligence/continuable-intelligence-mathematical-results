import LiebThirringSum.UnitWellLevels
import LiebThirringSum.SquareWellTail

set_option autoImplicit false

/-!
# Bound states of the one-dimensional unit well

For `t > 0` and `1 ≤ n ≤ ⌈√t / π⌉` let `k = k_n(t)` be the root of the phase equation
(`wellRoot t n`), `α = arcsin (k / √t)` and `κ = √(d_n(t))`. The profile equal to `sin α e^{κ x}`
on `x ≤ 0`, `sin (k x + α)` on `[0, 1]` and `sin (k + α) e^{-κ (x - 1)}` on `x ≥ 1` is
differentiable on the line and solves `ψ'' = (d_n(t) - t 1_[0,1]) ψ` off the two edges: it is a
bound state of `-d²/dx² - t 1_[0,1]` at the energy `-d_n(t)`.

* `hasDerivAt_wellProfile`, `hasDerivAt_wellProfileDeriv`: the profile with the two edge matches
  `k cos α = κ sin α`, `k cos (k + α) = -(κ sin (k + α))` is differentiable everywhere, and its
  derivative solves `ψ'' = (κ² - (κ² + k²) 1_[0,1]) ψ` off `{0, 1}`;
* `wellProfileDeriv_of_nonpos`, `wellProfileDeriv_of_one_le`: the tail laws `ψ' = κ ψ` on `x ≤ 0`
  and `ψ' = -κ ψ` on `x ≥ 1`; `abs_wellProfile_le_of_nonpos`, `abs_wellProfile_le_of_one_le`:
  `|ψ x| ≤ e^{κ x}` and `|ψ x| ≤ e^{-κ (x - 1)}` there;
* `wellRoot_eq_sqrt_mul_sin`, `sqrt_wellDepth_eq_sqrt_mul_cos`, `wellRoot_add_two_mul_wellAngle`:
  `k = √t sin α`, `κ = √t cos α`, `k + 2 α = n π`;
* `hasDerivAt_unitWellState`, `hasDerivAt_unitWellStateDeriv`, `unitWellStateDeriv_of_nonpos`,
  `unitWellStateDeriv_of_one_le`, `unitWellState_zero`: the bound state at the `n`-th level, with
  `ψ'' = (d_n(t) - t 1_[0,1]) ψ` off `{0, 1}` and `ψ 0 = k / √t > 0`.
-/

open Real Set Filter Topology

namespace LiebThirringSum

/-- The profile `sin α e^{κ x}` for `x ≤ 0`, `sin (k x + α)` for `0 < x ≤ 1`,
`sin (k + α) e^{-κ (x - 1)}` for `x > 1`. -/
noncomputable def wellProfile (k α κ x : ℝ) : ℝ :=
  if x ≤ 0 then sin α * exp (κ * x)
  else if x ≤ 1 then sin (k * x + α)
  else sin (k + α) * exp (-(κ * (x - 1)))

/-- The derivative of `wellProfile`, branch by branch. -/
noncomputable def wellProfileDeriv (k α κ x : ℝ) : ℝ :=
  if x ≤ 0 then κ * (sin α * exp (κ * x))
  else if x ≤ 1 then k * cos (k * x + α)
  else -(κ * (sin (k + α) * exp (-(κ * (x - 1)))))

theorem hasDerivAt_wellProfile_left (α κ y : ℝ) :
    HasDerivAt (fun z ↦ sin α * exp (κ * z)) (κ * (sin α * exp (κ * y))) y := by
  have h := (((hasDerivAt_id' y).const_mul κ).exp).const_mul (sin α)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_wellProfile_mid (k α y : ℝ) :
    HasDerivAt (fun z ↦ sin (k * z + α)) (k * cos (k * y + α)) y := by
  have h := (((hasDerivAt_id' y).const_mul k).add_const α).sin
  exact h.congr_deriv (by ring)

theorem hasDerivAt_wellProfile_right (k α κ y : ℝ) :
    HasDerivAt (fun z ↦ sin (k + α) * exp (-(κ * (z - 1))))
      (-(κ * (sin (k + α) * exp (-(κ * (y - 1)))))) y := by
  have h := ((((hasDerivAt_id' y).sub_const 1).const_mul (-κ)).exp).const_mul (sin (k + α))
  simp only [neg_mul] at h
  exact h.congr_deriv (by ring)

/-- With the edge matches `k cos α = κ sin α` and `k cos (k + α) = -(κ sin (k + α))` the profile is
differentiable on the whole line with derivative `wellProfileDeriv`. -/
theorem hasDerivAt_wellProfile {k α κ : ℝ} (h0 : k * cos α = κ * sin α)
    (h1 : k * cos (k + α) = -(κ * sin (k + α))) (x : ℝ) :
    HasDerivAt (wellProfile k α κ) (wellProfileDeriv k α κ x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : wellProfile k α κ =ᶠ[𝓝 x] fun z ↦ sin α * exp (κ * z) := by
      filter_upwards [Iio_mem_nhds hx] with z hz
      rw [wellProfile, if_pos (le_of_lt hz)]
    rw [wellProfileDeriv, if_pos hx.le]
    exact (hasDerivAt_wellProfile_left α κ x).congr_of_eventuallyEq heq
  · have hv : wellProfileDeriv k α κ 0 = k * cos (k * 0 + α) := by
      rw [wellProfileDeriv, if_pos le_rfl]
      simp only [mul_zero, zero_add, exp_zero, mul_one]
      exact h0.symm
    have hl : HasDerivWithinAt (wellProfile k α κ) (wellProfileDeriv k α κ 0) (Iic 0) 0 := by
      have h := (hasDerivAt_wellProfile_left α κ 0).hasDerivWithinAt (s := Iic 0)
      rw [wellProfileDeriv, if_pos le_rfl]
      refine h.congr (fun z hz ↦ ?_) ?_
      · rw [wellProfile, if_pos (show z ≤ 0 from hz)]
      · rw [wellProfile, if_pos le_rfl]
    have hr : HasDerivWithinAt (wellProfile k α κ) (wellProfileDeriv k α κ 0) (Icc 0 1) 0 := by
      have h := (hasDerivAt_wellProfile_mid k α 0).hasDerivWithinAt (s := Icc 0 1)
      rw [hv]
      refine h.congr (fun z hz ↦ ?_) ?_
      · rcases eq_or_lt_of_le hz.1 with h' | h'
        · subst h'
          simp [wellProfile]
        · rw [wellProfile, if_neg (not_le.2 h'), if_pos hz.2]
      · simp [wellProfile]
    refine (hl.union hr).hasDerivAt ?_
    refine Filter.mem_of_superset (Iio_mem_nhds (zero_lt_one' ℝ)) fun z hz ↦ ?_
    by_cases h : z ≤ 0
    · exact Or.inl h
    · exact Or.inr ⟨(not_le.1 h).le, (show z < 1 from hz).le⟩
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have heq : wellProfile k α κ =ᶠ[𝓝 x] fun z ↦ sin (k * z + α) := by
        filter_upwards [Ioo_mem_nhds hx hx1] with z hz
        rw [wellProfile, if_neg (not_le.2 hz.1), if_pos hz.2.le]
      rw [wellProfileDeriv, if_neg (not_le.2 hx), if_pos hx1.le]
      exact (hasDerivAt_wellProfile_mid k α x).congr_of_eventuallyEq heq
    · have hv : wellProfileDeriv k α κ 1 = k * cos (k * 1 + α) := by
        rw [wellProfileDeriv, if_neg (not_le.2 one_pos), if_pos le_rfl]
      have hl : HasDerivWithinAt (wellProfile k α κ) (wellProfileDeriv k α κ 1) (Icc 0 1) 1 := by
        have h := (hasDerivAt_wellProfile_mid k α 1).hasDerivWithinAt (s := Icc 0 1)
        rw [hv]
        refine h.congr (fun z hz ↦ ?_) ?_
        · rcases eq_or_lt_of_le hz.1 with h' | h'
          · subst h'
            simp [wellProfile]
          · rw [wellProfile, if_neg (not_le.2 h'), if_pos hz.2]
        · rw [wellProfile, if_neg (not_le.2 one_pos), if_pos le_rfl]
      have hr : HasDerivWithinAt (wellProfile k α κ) (wellProfileDeriv k α κ 1) (Ici 1) 1 := by
        have h := (hasDerivAt_wellProfile_right k α κ 1).hasDerivWithinAt (s := Ici 1)
        have hv' : wellProfileDeriv k α κ 1 =
            -(κ * (sin (k + α) * exp (-(κ * (1 - 1))))) := by
          rw [hv]
          simp only [sub_self, mul_zero, neg_zero, exp_zero, mul_one]
          exact h1
        rw [hv']
        refine h.congr (fun z hz ↦ ?_) ?_
        · rcases eq_or_lt_of_le (show (1 : ℝ) ≤ z from hz) with h' | h'
          · subst h'
            rw [wellProfile, if_neg (not_le.2 one_pos), if_pos le_rfl]
            simp
          · rw [wellProfile, if_neg (not_le.2 (one_pos.trans h')), if_neg (not_le.2 h')]
        · rw [wellProfile, if_neg (not_le.2 one_pos), if_pos le_rfl]
          simp
      refine (hl.union hr).hasDerivAt ?_
      refine Filter.mem_of_superset (Ioi_mem_nhds one_pos) fun z hz ↦ ?_
      by_cases h : z ≤ 1
      · exact Or.inl ⟨(show (0 : ℝ) < z from hz).le, h⟩
      · exact Or.inr (not_le.1 h).le
    · have heq : wellProfile k α κ =ᶠ[𝓝 x] fun z ↦ sin (k + α) * exp (-(κ * (z - 1))) := by
        filter_upwards [Ioi_mem_nhds hx1] with z hz
        rw [wellProfile, if_neg (not_le.2 (one_pos.trans (show (1 : ℝ) < z from hz))),
          if_neg (not_le.2 (show (1 : ℝ) < z from hz))]
      rw [wellProfileDeriv, if_neg (not_le.2 hx), if_neg (not_le.2 hx1)]
      exact (hasDerivAt_wellProfile_right k α κ x).congr_of_eventuallyEq heq

/-- Off the edges the derivative of the profile is differentiable and
`ψ'' = (κ² - (κ² + k²) 1_[0,1]) ψ`. -/
theorem hasDerivAt_wellProfileDeriv {k α κ x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (wellProfileDeriv k α κ)
      ((κ ^ 2 - (Icc (0 : ℝ) 1).indicator (fun _ ↦ κ ^ 2 + k ^ 2) x) *
        wellProfile k α κ x) x := by
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · have heq : wellProfileDeriv k α κ =ᶠ[𝓝 x] fun z ↦ κ * (sin α * exp (κ * z)) := by
      filter_upwards [Iio_mem_nhds hx] with z hz
      rw [wellProfileDeriv, if_pos (le_of_lt hz)]
    have h := ((hasDerivAt_wellProfile_left α κ x).const_mul κ).congr_of_eventuallyEq heq
    refine h.congr_deriv ?_
    rw [indicator_of_notMem (show x ∉ Icc (0 : ℝ) 1 from fun hm ↦ absurd hm.1 (not_le.2 hx)),
      wellProfile, if_pos hx.le]
    ring
  · rcases lt_or_gt_of_ne hx1 with hx1 | hx1
    · have heq : wellProfileDeriv k α κ =ᶠ[𝓝 x] fun z ↦ k * cos (k * z + α) := by
        filter_upwards [Ioo_mem_nhds hx hx1] with z hz
        rw [wellProfileDeriv, if_neg (not_le.2 hz.1), if_pos hz.2.le]
      have hc : HasDerivAt (fun z ↦ k * cos (k * z + α)) (k * (-sin (k * x + α) * (k * 1))) x :=
        ((((hasDerivAt_id' x).const_mul k).add_const α).cos).const_mul k
      have h := hc.congr_of_eventuallyEq heq
      refine h.congr_deriv ?_
      rw [indicator_of_mem (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.le, hx1.le⟩), wellProfile,
        if_neg (not_le.2 hx), if_pos hx1.le]
      ring
    · have heq : wellProfileDeriv k α κ =ᶠ[𝓝 x]
          fun z ↦ -(κ * (sin (k + α) * exp (-(κ * (z - 1))))) := by
        filter_upwards [Ioi_mem_nhds hx1] with z hz
        rw [wellProfileDeriv, if_neg (not_le.2 (one_pos.trans (show (1 : ℝ) < z from hz))),
          if_neg (not_le.2 (show (1 : ℝ) < z from hz))]
      have h :=
        (((hasDerivAt_wellProfile_right k α κ x).const_mul κ).neg).congr_of_eventuallyEq heq
      refine h.congr_deriv ?_
      rw [indicator_of_notMem (show x ∉ Icc (0 : ℝ) 1 from fun hm ↦ absurd hm.2 (not_le.2 hx1)),
        wellProfile, if_neg (not_le.2 hx), if_neg (not_le.2 hx1)]
      ring

/-- The left tail law `ψ' = κ ψ` on `x ≤ 0`. -/
theorem wellProfileDeriv_of_nonpos {k α κ x : ℝ} (hx : x ≤ 0) :
    wellProfileDeriv k α κ x = κ * wellProfile k α κ x := by
  rw [wellProfileDeriv, wellProfile, if_pos hx, if_pos hx]

/-- The right tail law `ψ' = -κ ψ` on `x ≥ 1`, with the right edge match. -/
theorem wellProfileDeriv_of_one_le {k α κ x : ℝ} (h1 : k * cos (k + α) = -(κ * sin (k + α)))
    (hx : 1 ≤ x) : wellProfileDeriv k α κ x = -(κ * wellProfile k α κ x) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · rw [wellProfileDeriv, wellProfile, if_neg (not_le.2 one_pos), if_pos le_rfl,
      if_neg (not_le.2 one_pos), if_pos le_rfl, mul_one, h1]
  · rw [wellProfileDeriv, wellProfile, if_neg (not_le.2 (one_pos.trans hx')),
      if_neg (not_le.2 hx'), if_neg (not_le.2 (one_pos.trans hx')), if_neg (not_le.2 hx')]

/-- `|ψ x| ≤ e^{κ x}` on the left tail. -/
theorem abs_wellProfile_le_of_nonpos {k α κ x : ℝ} (hx : x ≤ 0) :
    |wellProfile k α κ x| ≤ exp (κ * x) := by
  rw [wellProfile, if_pos hx, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one α)

/-- `|ψ x| ≤ e^{-κ (x - 1)}` on the right tail. -/
theorem abs_wellProfile_le_of_one_le {k α κ x : ℝ} (hx : 1 ≤ x) :
    |wellProfile k α κ x| ≤ exp (-(κ * (x - 1))) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · rw [wellProfile, if_neg (not_le.2 one_pos), if_pos le_rfl, sub_self, mul_zero, neg_zero,
      exp_zero, mul_one]
    exact abs_sin_le_one _
  · rw [wellProfile, if_neg (not_le.2 (one_pos.trans hx')), if_neg (not_le.2 hx'), abs_mul,
      abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one _)

/-- The angle `α = arcsin (k_n / √t)` of the `n`-th level of the unit well. -/
noncomputable def wellAngle (t : ℝ) (n : ℕ) : ℝ := arcsin (wellRoot t n / √t)

/-- The bound state of `-d²/dx² - t 1_[0,1]` at the `n`-th level. -/
noncomputable def unitWellState (t : ℝ) (n : ℕ) : ℝ → ℝ :=
  wellProfile (wellRoot t n) (wellAngle t n) √(wellDepth t n)

/-- The derivative of the bound state. -/
noncomputable def unitWellStateDeriv (t : ℝ) (n : ℕ) : ℝ → ℝ :=
  wellProfileDeriv (wellRoot t n) (wellAngle t n) √(wellDepth t n)

theorem sin_wellAngle {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    sin (wellAngle t n) = wellRoot t n / √t := by
  obtain ⟨h0, h1⟩ := (wellRoot_param ht hn hN).1
  exact sin_arcsin (by linarith) h1.le

theorem wellAngle_mem_Ioo {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    wellAngle t n ∈ Ioo 0 (π / 2) := by
  obtain ⟨h0, h1⟩ := (wellRoot_param ht hn hN).1
  exact ⟨arcsin_pos.2 h0, arcsin_lt_pi_div_two.2 h1⟩

/-- `k_n = √t sin α`. -/
theorem wellRoot_eq_sqrt_mul_sin {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) : wellRoot t n = √t * sin (wellAngle t n) := by
  have hs : √t ≠ 0 := (sqrt_pos.2 ht).ne'
  rw [sin_wellAngle ht hn hN]
  field_simp

/-- `√(d_n(t)) = √t cos α`. -/
theorem sqrt_wellDepth_eq_sqrt_mul_cos {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) : √(wellDepth t n) = √t * cos (wellAngle t n) := by
  rw [wellAngle, cos_arcsin, (wellRoot_param ht hn hN).2.2, sqrt_mul ht.le]

/-- The level equation `k_n + 2 α = n π`. -/
theorem wellRoot_add_two_mul_wellAngle {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) : wellRoot t n + 2 * wellAngle t n = n * π :=
  (wellRoot_spec ht hn hN).1

theorem wellRoot_mul_cos_wellAngle {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) :
    wellRoot t n * cos (wellAngle t n) = √(wellDepth t n) * sin (wellAngle t n) := by
  rw [wellRoot_eq_sqrt_mul_sin ht hn hN, sqrt_wellDepth_eq_sqrt_mul_cos ht hn hN]
  ring

theorem wellRoot_mul_cos_add_wellAngle {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) :
    wellRoot t n * cos (wellRoot t n + wellAngle t n) =
      -(√(wellDepth t n) * sin (wellRoot t n + wellAngle t n)) := by
  have hlev : wellRoot t n * 1 + 2 * wellAngle t n = n * π := by
    rw [mul_one]; exact wellRoot_add_two_mul_wellAngle ht hn hN
  have h := wellLevel_right_match (wellRoot_eq_sqrt_mul_sin ht hn hN)
    (sqrt_wellDepth_eq_sqrt_mul_cos ht hn hN) hlev
  rwa [mul_one] at h

/-- The bound state is differentiable on the line with derivative `unitWellStateDeriv`. -/
theorem hasDerivAt_unitWellState {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) (x : ℝ) :
    HasDerivAt (unitWellState t n) (unitWellStateDeriv t n x) x :=
  hasDerivAt_wellProfile (wellRoot_mul_cos_wellAngle ht hn hN)
    (wellRoot_mul_cos_add_wellAngle ht hn hN) x

/-- Off the edges `ψ'' = (d_n(t) - t 1_[0,1]) ψ`: the bound state at the energy `-d_n(t)`. -/
theorem hasDerivAt_unitWellStateDeriv {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (unitWellStateDeriv t n)
      ((wellDepth t n - (Icc (0 : ℝ) 1).indicator (fun _ ↦ t) x) * unitWellState t n x) x := by
  have e1 : √(wellDepth t n) ^ 2 = wellDepth t n := sq_sqrt (wellDepth_pos ht hn hN).le
  have e2 : √(wellDepth t n) ^ 2 + wellRoot t n ^ 2 = t := by
    rw [e1, wellDepth]
    ring
  have h := hasDerivAt_wellProfileDeriv (k := wellRoot t n) (α := wellAngle t n)
    (κ := √(wellDepth t n)) hx0 hx1
  rw [e2, e1] at h
  exact h

/-- The left tail law of the bound state, `ψ' = √(d_n) ψ` on `x ≤ 0`. -/
theorem unitWellStateDeriv_of_nonpos (t : ℝ) (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    unitWellStateDeriv t n x = √(wellDepth t n) * unitWellState t n x :=
  wellProfileDeriv_of_nonpos hx

/-- The right tail law of the bound state, `ψ' = -√(d_n) ψ` on `x ≥ 1`. -/
theorem unitWellStateDeriv_of_one_le {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) {x : ℝ} (hx : 1 ≤ x) :
    unitWellStateDeriv t n x = -(√(wellDepth t n) * unitWellState t n x) :=
  wellProfileDeriv_of_one_le (wellRoot_mul_cos_add_wellAngle ht hn hN) hx

/-- The bound state does not vanish: `ψ 0 = k_n / √t > 0`. -/
theorem unitWellState_zero {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    unitWellState t n 0 = wellRoot t n / √t ∧ 0 < unitWellState t n 0 := by
  have h : unitWellState t n 0 = wellRoot t n / √t := by
    rw [unitWellState, wellProfile, if_pos le_rfl, mul_zero, exp_zero, mul_one,
      sin_wellAngle ht hn hN]
  exact ⟨h, h ▸ (wellRoot_param ht hn hN).1.1⟩

end LiebThirringSum
