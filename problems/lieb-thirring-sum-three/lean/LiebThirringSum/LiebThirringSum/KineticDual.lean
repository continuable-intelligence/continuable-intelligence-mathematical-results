import LiebThirringSum.KyFanBound
import LiebThirringSum.ScaledBridge
import LiebThirringSum.LocalCompactness

set_option autoImplicit false

/-!
# The kinetic energy inequality from the spectral inequality

For `c > 0`, the spectral inequality `Σ|λ_j| ≤ c L^cl_{1,3} ∫ V^{5/2}` for every `V ≥ 0` in
`L^{5/2}(ℝ³)` implies, for every orthonormal family `u₁, …, u_N ∈ H¹(ℝ³)`, the kinetic energy
inequality `Σ_j ∫ |∇u_j|² ≥ c^{-2/3} K₃^cl ∫ ρ^{5/3}`, `ρ = Σ_j |u_j|²`
(`kineticInequalityWith_of_spectralBound`). With `spectralBound_of_kinetic` the two forms are
equivalent for every `c > 0` (`spectralBound_iff_kineticInequalityWith`); at `c = 1`,
`Statement ↔ ∀ N, KineticInequality N` (`statement_iff_kineticInequality`).

The law.
* For `r ≥ 0` the map `t ↦ t r - c L^cl_{1,3} t^{5/2}` is nonnegative on `[0, t*]`,
  `t* = (6π² r / c)^{2/3}` (`fermiLevel_sign`), and its value at `t*` is
  `c^{-2/3} K₃^cl r^{5/3}` (`fermiLevel_eq`); the constants meet through
  `L^cl_{1,3} · 6π² = 2/5` (`Lcl13_mul_six_pi_sq`).
* The potential `V_n(x) = 1{‖x‖ ≤ n} min(t*(ρ(x)), n)` is measurable, `0 ≤ V_n ≤ n`, and vanishes
  outside the ball of radius `n`. The Ky Fan lower bound for `V_n` with the spectral inequality
  gives `∫ (V_n ρ - c L^cl_{1,3} V_n^{5/2}) ≤ Σ_j ∫ |∇u_j|²` (`lintegral_fermi_le_kinetic`).
* At every `x` the integrand equals `c^{-2/3} K₃^cl ρ(x)^{5/3}` once `n ≥ max(‖x‖, t*(ρ(x)))`, so
  Fatou's lemma closes the estimate; the integral of `ρ^{5/3}` is not assumed finite.
-/

open MeasureTheory Filter

namespace LiebThirringSum

/-- `L^cl_{1,3} · 6π² = 2/5`. -/
theorem Lcl13_mul_six_pi_sq : Lcl13 * (6 * Real.pi ^ 2) = 2 / 5 := by
  rw [Lcl13, one_div, inv_mul_eq_div, div_eq_iff (by positivity)]
  ring

/-- `2 / (5 L^cl_{1,3}) = 6π²`. -/
theorem two_div_five_mul_Lcl13 : 2 / (5 * Lcl13) = 6 * Real.pi ^ 2 := by
  rw [div_eq_iff (mul_pos (by norm_num) Lcl13_pos).ne']
  linear_combination (-5 : ℝ) * Lcl13_mul_six_pi_sq

/-- The Fermi level `t*(r) = (6π² r / c)^{2/3}` of the density `r` at the constant `c`. -/
noncomputable def fermiLevel (c r : ℝ) : ℝ :=
  (6 * Real.pi ^ 2 / c * r) ^ ((2 : ℝ) / 3)

theorem fermiLevel_nonneg {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) : 0 ≤ fermiLevel c r :=
  Real.rpow_nonneg (mul_nonneg (div_nonneg (by positivity) hc) hr) _

theorem fermiLevel_rpow_three_halves {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    fermiLevel c r ^ ((3 : ℝ) / 2) = 6 * Real.pi ^ 2 / c * r := by
  rw [fermiLevel, ← Real.rpow_mul (mul_nonneg (div_nonneg (by positivity) hc) hr),
    show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.rpow_one]

theorem mul_Lcl13_mul_div {c : ℝ} (hc : 0 < c) :
    c * Lcl13 * (6 * Real.pi ^ 2 / c) = 2 / 5 := by
  rw [← Lcl13_mul_six_pi_sq]
  field_simp

/-- On `[0, t*]`: `c L^cl_{1,3} t^{5/2} ≤ t r`. -/
theorem fermiLevel_sign {c r t : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (htr : t ≤ fermiLevel c r) : c * Lcl13 * t ^ ((5 : ℝ) / 2) ≤ t * r := by
  have h32 : t ^ ((3 : ℝ) / 2) ≤ 6 * Real.pi ^ 2 / c * r := by
    rw [← fermiLevel_rpow_three_halves hc.le hr]
    exact Real.rpow_le_rpow ht htr (by norm_num)
  have h52 : t ^ ((5 : ℝ) / 2) = t * t ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add' ht (by norm_num), Real.rpow_one]
  have hcL : 0 ≤ c * Lcl13 := (mul_pos hc Lcl13_pos).le
  rw [h52]
  calc c * Lcl13 * (t * t ^ ((3 : ℝ) / 2)) ≤ c * Lcl13 * (t * (6 * Real.pi ^ 2 / c * r)) := by
        gcongr
    _ = 2 / 5 * (t * r) := by rw [← mul_Lcl13_mul_div hc]; ring
    _ ≤ t * r := by nlinarith [mul_nonneg ht hr]

/-- At `t* = (6π² r / c)^{2/3}`: `t* r - c L^cl_{1,3} t*^{5/2} = c^{-2/3} K₃^cl r^{5/3}`. -/
theorem fermiLevel_eq {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    fermiLevel c r * r - c * Lcl13 * fermiLevel c r ^ ((5 : ℝ) / 2) =
      c ^ (-(2 / 3 : ℝ)) * Kcl3 * r ^ ((5 : ℝ) / 3) := by
  have hs0 : 0 ≤ 6 * Real.pi ^ 2 / c := div_nonneg (by positivity) hc.le
  have hT0 : 0 ≤ fermiLevel c r := fermiLevel_nonneg hc.le hr
  have h52 : fermiLevel c r ^ ((5 : ℝ) / 2) = fermiLevel c r * (6 * Real.pi ^ 2 / c * r) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add' hT0 (by norm_num), Real.rpow_one,
      fermiLevel_rpow_three_halves hc.le hr]
  have hTr : fermiLevel c r * r =
      c ^ (-(2 / 3 : ℝ)) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) * r ^ ((5 : ℝ) / 3) := by
    rw [fermiLevel, Real.mul_rpow hs0 hr, Real.div_rpow (by positivity) hc.le,
      Real.rpow_neg hc.le, show (5 : ℝ) / 3 = 2 / 3 + 1 by norm_num,
      Real.rpow_add' hr (by norm_num), Real.rpow_one]
    ring
  rw [h52, Kcl3]
  calc fermiLevel c r * r - c * Lcl13 * (fermiLevel c r * (6 * Real.pi ^ 2 / c * r))
      = (1 - c * Lcl13 * (6 * Real.pi ^ 2 / c)) * (fermiLevel c r * r) := by ring
    _ = _ := by rw [mul_Lcl13_mul_div hc, hTr]; ring

/-- The truncated Fermi potential `V_n(x) = 1{‖x‖ ≤ n} min(t*(ρ(x)), n)`. -/
noncomputable def truncFermi (c : ℝ) (ρ : E3 → ℝ) (n : ℕ) : E3 → ℝ :=
  (Metric.closedBall (0 : E3) n).indicator fun x ↦ min (fermiLevel c (ρ x)) n

theorem truncFermi_nonneg {c : ℝ} (hc : 0 < c) {ρ : E3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (n : ℕ)
    (x : E3) : 0 ≤ truncFermi c ρ n x :=
  Set.indicator_nonneg (fun y _ ↦ le_min (fermiLevel_nonneg hc.le (hρ y)) (Nat.cast_nonneg n)) x

theorem truncFermi_le (c : ℝ) (ρ : E3 → ℝ) (n : ℕ) (x : E3) : truncFermi c ρ n x ≤ n := by
  unfold truncFermi
  by_cases hx : x ∈ Metric.closedBall (0 : E3) n
  · rw [Set.indicator_of_mem hx]
    exact min_le_right _ _
  · rw [Set.indicator_of_notMem hx]
    exact Nat.cast_nonneg n

theorem truncFermi_le_fermiLevel {c : ℝ} (hc : 0 < c) {ρ : E3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (n : ℕ)
    (x : E3) : truncFermi c ρ n x ≤ fermiLevel c (ρ x) := by
  unfold truncFermi
  by_cases hx : x ∈ Metric.closedBall (0 : E3) n
  · rw [Set.indicator_of_mem hx]
    exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx]
    exact fermiLevel_nonneg hc.le (hρ x)

theorem truncFermi_eq_zero (c : ℝ) (ρ : E3 → ℝ) {n : ℕ} {x : E3} (hx : (n : ℝ) < ‖x‖) :
    truncFermi c ρ n x = 0 := by
  unfold truncFermi
  exact Set.indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.2 hx) _

theorem truncFermi_eq_fermiLevel {c : ℝ} {ρ : E3 → ℝ} {n : ℕ} {x : E3} (hx : ‖x‖ ≤ n)
    (hn : fermiLevel c (ρ x) ≤ n) : truncFermi c ρ n x = fermiLevel c (ρ x) := by
  have hmem : x ∈ Metric.closedBall (0 : E3) n := by rwa [mem_closedBall_zero_iff]
  simp only [truncFermi, Set.indicator_of_mem hmem, min_eq_left hn]

theorem truncFermi_aemeasurable (c : ℝ) {ρ : E3 → ℝ} (hρ : AEMeasurable ρ volume) (n : ℕ) :
    AEMeasurable (truncFermi c ρ n) volume := by
  unfold truncFermi fermiLevel
  exact (((hρ.const_mul _).pow_const _).min aemeasurable_const).indicator measurableSet_closedBall

theorem density_aemeasurable {N : ℕ} {u : Fin N → E3 → ℂ} (hu : ∀ j, MemLp (u j) 2) :
    AEMeasurable (density u) volume := by
  unfold density
  exact Finset.aemeasurable_fun_sum _ fun j _ ↦
    (hu j).aestronglyMeasurable.norm.aemeasurable.pow_const 2

/-- The Ky Fan lower bound at `V_n` with the spectral inequality:
`∫ (V_n ρ - c L^cl_{1,3} V_n^{5/2}) ≤ Σ_j ∫ |∇u_j|²`. -/
theorem lintegral_fermi_le_kinetic {c : ℝ} (hc : 0 < c) (hS : SpectralBound c) {N : ℕ}
    (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ)
    (hu : ∀ j, IsH1WithGradient (u j) (G j)) (ho : IsOrthonormalFamily u) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (truncFermi c (density u) n x * density u x -
        c * Lcl13 * truncFermi c (density u) n x ^ ((5 : ℝ) / 2)) ≤
      ∑ j, kinetic (G j) := by
  have hρm : AEMeasurable (density u) volume := density_aemeasurable fun j ↦ (hu j).1
  set V := truncFermi c (density u) n with hVdef
  have hV0 : ∀ x, 0 ≤ V x := truncFermi_nonneg hc (density_nonneg u) n
  have hVM : ∀ x, V x ≤ n := truncFermi_le c (density u) n
  have hVR : ∀ x, (n : ℝ) < ‖x‖ → V x = 0 := fun x hx ↦ truncFermi_eq_zero c (density u) hx
  have hVa : AEMeasurable V volume := truncFermi_aemeasurable c hρm n
  have hVm : AEStronglyMeasurable V volume := hVa.aestronglyMeasurable
  have hVL : MemLp V (5 / 2) := memLp_of_le_of_eq_zero hVm hV0 hVM hVR
  have hKF := ofReal_sum_neg_formValue_le_negEigenvalueSum hVm hV0 hVM hVR u G hu ho
  have hSp := hS V hV0 hVL
  have hcL : 0 ≤ c * Lcl13 := (mul_pos hc Lcl13_pos).le
  set Y := ENNReal.ofReal (c * Lcl13) * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) with hY
  have hYtop : Y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_rpow_lt_top hV0 hVL).ne
  have hint : ∀ j, Integrable (fun x ↦ V x * ‖u j x‖ ^ 2) := fun j ↦
    integrable_potential_mul_sq hVm hV0 hVM (hu j).1
  have hsplit : ∫⁻ x, ENNReal.ofReal (V x * density u x) =
      ∑ j, ∫⁻ x, ENNReal.ofReal (V x * ‖u j x‖ ^ 2) := by
    rw [← lintegral_finsetSum' _ fun j _ ↦ (hint j).aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rw [density, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hV0 x) (sq_nonneg _)]
  have hA : ENNReal.ofReal (∑ j, ∫ x, V x * ‖u j x‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (V x * density u x) := by
    rw [hsplit, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      integral_nonneg fun x ↦ mul_nonneg (hV0 x) (sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ ↦ ofReal_integral_eq_lintegral_ofReal (hint j)
      (Eventually.of_forall fun x ↦ mul_nonneg (hV0 x) (sq_nonneg _))
  have hB : ENNReal.ofReal (∑ j, ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) = ∑ j, kinetic (G j) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ ↦ (kinetic_eq_ofReal (hu j)).symm
  have hAB : ∫⁻ x, ENNReal.ofReal (V x * density u x) ≤ ∑ j, kinetic (G j) + Y := by
    rw [← hA, ← hB, add_comm]
    calc ENNReal.ofReal (∑ j, ∫ x, V x * ‖u j x‖ ^ 2)
        = ENNReal.ofReal ((∑ j, ((∫ x, V x * ‖u j x‖ ^ 2) - ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2)) +
            ∑ j, ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) := by
          rw [← Finset.sum_add_distrib]
          exact congrArg ENNReal.ofReal
            (Finset.sum_congr rfl fun j _ ↦ (sub_add_cancel _ _).symm)
      _ ≤ ENNReal.ofReal (∑ j, ((∫ x, V x * ‖u j x‖ ^ 2) - ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2)) +
            ENNReal.ofReal (∑ j, ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) := ENNReal.ofReal_add_le
      _ ≤ Y + ENNReal.ofReal (∑ j, ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) :=
          add_le_add (hKF.trans hSp) le_rfl
  have hpt : ∀ x, ENNReal.ofReal (V x * density u x) =
      ENNReal.ofReal (V x * density u x - c * Lcl13 * V x ^ ((5 : ℝ) / 2)) +
        ENNReal.ofReal (c * Lcl13) * ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) := by
    intro x
    have hs := fermiLevel_sign hc (density_nonneg u x) (hV0 x)
      (truncFermi_le_fermiLevel hc (density_nonneg u) n x)
    rw [← ENNReal.ofReal_mul hcL, ← ENNReal.ofReal_add (by linarith)
      (mul_nonneg hcL (Real.rpow_nonneg (hV0 x) _))]
    congr 1
    ring
  have hFa : AEMeasurable (fun x ↦ ENNReal.ofReal (V x * density u x -
      c * Lcl13 * V x ^ ((5 : ℝ) / 2))) volume :=
    ((hVa.mul hρm).sub ((hVa.pow_const _).const_mul _)).ennreal_ofReal
  have hsum : ∫⁻ x, ENNReal.ofReal (V x * density u x) =
      (∫⁻ x, ENNReal.ofReal (V x * density u x - c * Lcl13 * V x ^ ((5 : ℝ) / 2))) + Y := by
    rw [lintegral_congr hpt, lintegral_add_left' hFa,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hY]
  rw [hsum] at hAB
  exact (ENNReal.add_le_add_iff_right hYtop).1 hAB

/-- For `c > 0`, the spectral inequality with constant `c L^cl_{1,3}` implies the kinetic energy
inequality with constant `c^{-2/3} K₃^cl` for every `N`. -/
theorem kineticInequalityWith_of_spectralBound {c : ℝ} (hc : 0 < c) (hS : SpectralBound c)
    (N : ℕ) : KineticInequalityWith (c ^ (-(2 / 3 : ℝ)) * Kcl3) N := by
  intro u G hu ho
  have hρm : AEMeasurable (density u) volume := density_aemeasurable fun j ↦ (hu j).1
  have hK0 : 0 ≤ c ^ (-(2 / 3 : ℝ)) * Kcl3 := mul_nonneg (Real.rpow_nonneg hc.le _) Kcl3_pos.le
  set F : ℕ → E3 → ENNReal := fun n x ↦ ENNReal.ofReal (truncFermi c (density u) n x *
      density u x - c * Lcl13 * truncFermi c (density u) n x ^ ((5 : ℝ) / 2)) with hF
  have hlim : ∀ x, liminf (fun n ↦ F n x) atTop =
      ENNReal.ofReal (c ^ (-(2 / 3 : ℝ)) * Kcl3 * density u x ^ ((5 : ℝ) / 3)) := by
    intro x
    obtain ⟨m, hm⟩ := exists_nat_ge (max ‖x‖ (fermiLevel c (density u x)))
    have hev : ∀ᶠ n in atTop, F n x =
        ENNReal.ofReal (c ^ (-(2 / 3 : ℝ)) * Kcl3 * density u x ^ ((5 : ℝ) / 3)) := by
      filter_upwards [eventually_ge_atTop m] with n hn
      have hn' : max ‖x‖ (fermiLevel c (density u x)) ≤ n := hm.trans (Nat.cast_le.2 hn)
      rw [hF]
      dsimp only
      rw [truncFermi_eq_fermiLevel (le_of_max_le_left hn') (le_of_max_le_right hn'),
        fermiLevel_eq hc (density_nonneg u x)]
    rw [liminf_congr hev, liminf_const]
  have hFm : ∀ n, AEMeasurable (F n) volume := fun n ↦
    (((truncFermi_aemeasurable c hρm n).mul hρm).sub
      (((truncFermi_aemeasurable c hρm n).pow_const _).const_mul _)).ennreal_ofReal
  calc ENNReal.ofReal (c ^ (-(2 / 3 : ℝ)) * Kcl3) *
        ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
      = ∫⁻ x, ENNReal.ofReal (c ^ (-(2 / 3 : ℝ)) * Kcl3 * density u x ^ ((5 : ℝ) / 3)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul hK0).symm
    _ = ∫⁻ x, liminf (fun n ↦ F n x) atTop := lintegral_congr fun x ↦ (hlim x).symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, F n x) atTop := lintegral_liminf_le' hFm
    _ ≤ ∑ j, kinetic (G j) := liminf_le_of_frequently_le'
        (Frequently.of_forall fun n ↦ lintegral_fermi_le_kinetic hc hS u G hu ho n)

/-- For `c > 0` the spectral inequality with constant `c L^cl_{1,3}` is equivalent to the kinetic
energy inequality with constant `c^{-2/3} K₃^cl` for every `N`. -/
theorem spectralBound_iff_kineticInequalityWith {c : ℝ} (hc : 0 < c) :
    SpectralBound c ↔ ∀ N, KineticInequalityWith (c ^ (-(2 / 3 : ℝ)) * Kcl3) N :=
  ⟨fun h N ↦ kineticInequalityWith_of_spectralBound hc h N, spectralBound_of_kinetic hc⟩

/-- The spectral form of the question implies its kinetic form for every `N`. -/
theorem kineticInequality_of_statement (h : Statement) (N : ℕ) : KineticInequality N := by
  have h1 := kineticInequalityWith_of_spectralBound one_pos (spectralBound_one_iff.2 h) N
  rw [Real.one_rpow, one_mul] at h1
  exact (kineticInequalityWith_Kcl3_iff N).1 h1

/-- The spectral and the kinetic forms of the question are equivalent. -/
theorem statement_iff_kineticInequality : Statement ↔ ∀ N, KineticInequality N :=
  ⟨fun h N ↦ kineticInequality_of_statement h N, statement_of_kinetic⟩

/-- One orthonormal family violating the kinetic energy inequality refutes the question. -/
theorem not_statement_of_not_kineticInequality (h : ∃ N, ¬ KineticInequality N) :
    ¬ Statement := fun hS ↦
  let ⟨N, hN⟩ := h
  hN (kineticInequality_of_statement hS N)

end LiebThirringSum
