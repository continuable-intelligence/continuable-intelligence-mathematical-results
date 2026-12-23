import LiebThirringPair.Statement

set_option autoImplicit false

/-!
# Sanity of the statement

* the constants: `L^cl_{1,3} = Γ(2) / ((4π)^{3/2} Γ(7/2)) = 1/(15 π²)`, and `K₃^cl` and `L^cl_{1,3}`
  satisfy the duality relation `((1 + d/2) L)^{1 + 2/d} ((1 + 2/d) K)^{1 + d/2} = 1` at `d = 3`;
* the integrals in the hypotheses are integrals of integrable functions, so none of them is the
  default value of a non-integrable integrand, and the kinetic energy of an `H¹` function is finite;
* degenerate objects: a family with a zero member or a repeated member is never orthonormal, and the
  empty family (`N = 0`) satisfies the inequality; at `N = 2` the hypotheses read off as
  `‖u₁‖ = ‖u₂‖ = 1`, `⟨u₁, u₂⟩ = 0` and the density as `|u₁|² + |u₂|²`;
* satisfiability: two normalised smooth bumps with disjoint supports, with their classical partial
  derivatives as weak gradients, satisfy every hypothesis of `Statement`.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringPair

/-! ## The constants -/

theorem Kcl3_pos : 0 < Kcl3 := by
  unfold Kcl3
  positivity

theorem Gamma_seven_halves : Real.Gamma (7 / 2) = 15 / 8 * √Real.pi := by
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h2 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h3 : Real.Gamma (7 / 2) = 5 / 2 * Real.Gamma (5 / 2) := by
    rw [show (7 : ℝ) / 2 = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [h3, h2, h1, Real.Gamma_one_half_eq]
  ring

/-- The semiclassical constant `L^cl_{γ,d} = Γ(γ + 1) / ((4π)^{d/2} Γ(γ + 1 + d/2))` at `γ = 1`,
`d = 3` is `1/(15 π²)`. -/
theorem Lcl13_eq :
    Real.Gamma 2 / ((4 * Real.pi) ^ ((3 : ℝ) / 2) * Real.Gamma (7 / 2)) =
      1 / (15 * Real.pi ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : (4 * Real.pi) ^ ((3 : ℝ) / 2) = 8 * Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have hspos : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  rw [Real.Gamma_two, hs, Gamma_seven_halves]
  field_simp
  nlinarith [hsq]

/-- The duality relation `((1 + d/2) L)^{1 + 2/d} ((1 + 2/d) K)^{1 + d/2} = 1` at `d = 3` between
`L = 1/(15 π²)` and `K = K₃^cl`. -/
theorem Kcl3_dual :
    ((1 + 3 / 2) * (1 / (15 * Real.pi ^ 2))) ^ ((1 : ℝ) + 2 / 3) *
      ((1 + 2 / 3) * Kcl3) ^ ((1 : ℝ) + 3 / 2) = 1 := by
  have ha : 0 < 6 * Real.pi ^ 2 := by positivity
  have e1 : (1 + 3 / 2) * (1 / (15 * Real.pi ^ 2)) = (6 * Real.pi ^ 2)⁻¹ := by
    field_simp
    ring
  have e2 : (1 + 2 / 3) * Kcl3 = (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
    unfold Kcl3
    ring
  rw [e1, e2, Real.inv_rpow ha.le, ← Real.rpow_mul ha.le]
  rw [show (2 : ℝ) / 3 * (1 + 3 / 2) = 1 + 2 / 3 by norm_num]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne'

/-! ## The integrals of the hypotheses are integrals of integrable functions -/

theorem integrable_l2Inner {u v : E3 → ℂ} (hu : MemLp u 2) (hv : MemLp v 2) :
    Integrable (fun x ↦ starRingEnd ℂ (u x) * v x) :=
  hu.star.integrable_mul (q := 2) hv

theorem integrable_weak_left {u : E3 → ℂ} (hu : MemLp u 2) {φ : E3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i : Fin 3) :
    Integrable (fun x ↦ u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  have hd : MemLp (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  exact hu.integrable_mul (q := 2) hd

theorem integrable_weak_right {g : E3 → ℂ} (hg : MemLp g 2) {φ : E3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ g x * φ x) :=
  hg.integrable_mul (q := 2) (hφ.continuous.memLp_of_hasCompactSupport hφc)

/-- The kinetic energy of an `H¹` function is finite, so the right side of `Statement` is a real
number and the inequality is not satisfied by an infinite right side. -/
theorem kinetic_lt_top {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH1WithGradient u G) :
    kinetic G < ⊤ := by
  unfold kinetic
  refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
  have hi := (h.2 i).1
  exact ((memLp_two_iff_integrable_sq_norm hi.1).1 hi).lintegral_lt_top

/-! ## Degenerate objects and the rank `N = 2` read off -/

/-- Conjugate symmetry of the `L²` inner product. -/
theorem l2Inner_swap (u v : E3 → ℂ) : l2Inner v u = starRingEnd ℂ (l2Inner u v) := by
  unfold l2Inner
  rw [← integral_conj]
  congr 1
  funext x
  simp [mul_comm]

/-- At `N = 2` orthonormality is the three conditions `‖u₁‖ = ‖u₂‖ = 1`, `⟨u₁, u₂⟩ = 0`. -/
theorem isOrthonormalFamily_two_iff (u : Fin 2 → E3 → ℂ) :
    IsOrthonormalFamily u ↔
      l2Inner (u 0) (u 0) = 1 ∧ l2Inner (u 1) (u 1) = 1 ∧ l2Inner (u 0) (u 1) = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 0, by simpa using h 1 1, by simpa using h 0 1⟩
  · rintro ⟨h00, h11, h01⟩ j k
    fin_cases j <;> fin_cases k
    · simpa using h00
    · simpa using h01
    · have h10 : l2Inner (u 1) (u 0) = 0 := by rw [l2Inner_swap, h01, map_zero]
      simpa using h10
    · simpa using h11

/-- At `N = 2` the density is `|u₁|² + |u₂|²`. -/
theorem density_two (u : Fin 2 → E3 → ℂ) (x : E3) :
    density u x = ‖u 0 x‖ ^ 2 + ‖u 1 x‖ ^ 2 := by
  simp [density, Fin.sum_univ_two]

/-- A family with a zero member is never orthonormal (so `u₂ = 0` is excluded). -/
theorem not_isOrthonormalFamily_of_zero {N : ℕ} (u : Fin N → E3 → ℂ) (j : Fin N)
    (h : u j = 0) : ¬ IsOrthonormalFamily u := by
  intro hu
  have := hu j j
  simp [l2Inner, h] at this

/-- A family with a repeated member is never orthonormal (so `u₁ = u₂` is excluded). -/
theorem not_isOrthonormalFamily_of_repeat {N : ℕ} (u : Fin N → E3 → ℂ) {j k : Fin N}
    (hjk : j ≠ k) (h : u j = u k) : ¬ IsOrthonormalFamily u := by
  intro hu
  have h1 := hu j k
  have h2 := hu k k
  rw [if_neg hjk, h] at h1
  rw [if_pos rfl, h1] at h2
  exact zero_ne_one h2

/-- The empty family (`N = 0`): both sides vanish. -/
theorem kineticInequality_zero : KineticInequality 0 := by
  intro u G _ _
  simp [density, Real.zero_rpow (show (5 : ℝ) / 3 ≠ 0 by norm_num)]

/-! ## Satisfiability: two normalised bumps with disjoint supports -/

/-- The centre of the second bump. -/
noncomputable def c₂ : E3 := EuclideanSpace.single 0 10

/-- A smooth bump equal to `1` on the closed unit ball around `0` and supported in the ball of
radius `2`. -/
noncomputable def bump₁ : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The same bump around `c₂`. -/
noncomputable def bump₂ : ContDiffBump c₂ := ⟨1, 2, by norm_num, by norm_num⟩

/-- The bump normalised in `L²`, as a complex-valued function. -/
noncomputable def wave {c : E3} (b : ContDiffBump c) : E3 → ℂ :=
  fun x ↦ (((√(∫ y, b y ^ 2))⁻¹ * b x : ℝ) : ℂ)

/-- Its classical partial derivatives. -/
noncomputable def waveGrad {c : E3} (b : ContDiffBump c) : Fin 3 → E3 → ℂ :=
  fun i x ↦ fderiv ℝ (wave b) x (EuclideanSpace.single i 1)

theorem wave_contDiff {c : E3} (b : ContDiffBump c) : ContDiff ℝ ∞ (wave b) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff)

theorem wave_hasCompactSupport {c : E3} (b : ContDiffBump c) : HasCompactSupport (wave b) :=
  b.hasCompactSupport.mono fun x hx h ↦ hx (by simp [wave, h])

theorem wave_isH1 {c : E3} (b : ContDiffBump c) : IsH1WithGradient (wave b) (waveGrad b) := by
  have hc := wave_contDiff b
  have hs := wave_hasCompactSupport b
  refine ⟨hc.continuous.memLp_of_hasCompactSupport hs, fun i ↦ ⟨?_, ?_⟩⟩
  · exact ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) _)
  · intro φ hφ hφc
    have hdφ : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdu : Continuous fun x ↦ fderiv ℝ (wave b) x (EuclideanSpace.single i 1) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := wave b) (g := φ) (v := EuclideanSpace.single i 1)
      ((hdu.mul hφ.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
      ((hc.continuous.mul hdφ).integrable_of_hasCompactSupport (hs.mul_right))
      ((hc.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hs.mul_right))
      (fun x _ ↦ (hc.differentiable (by simp)) x) (fun x _ ↦ (hφ.differentiable (by simp)) x)
    simpa [waveGrad] using h

theorem integral_bump_sq_pos {c : E3} (b : ContDiffBump c) : 0 < ∫ y, b y ^ 2 := by
  refine (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (b.hasCompactSupport.mono fun y hy h ↦ hy (by simp [h])) (fun y ↦ by positivity) (x := c) ?_
  simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]

theorem l2Inner_wave_self {c : E3} (b : ContDiffBump c) : l2Inner (wave b) (wave b) = 1 := by
  have hI := integral_bump_sq_pos b
  have hpt : ∀ x, starRingEnd ℂ (wave b x) * wave b x =
      ((((√(∫ y, b y ^ 2))⁻¹) ^ 2 * b x ^ 2 : ℝ) : ℂ) := by
    intro x
    simp only [wave, Complex.conj_ofReal]
    push_cast
    ring
  unfold l2Inner
  simp_rw [hpt]
  rw [integral_complex_ofReal, integral_const_mul, inv_pow, Real.sq_sqrt hI.le,
    inv_mul_cancel₀ hI.ne']
  simp

theorem norm_c₂ : ‖c₂‖ = 10 := by
  simp [c₂]

theorem l2Inner_wave_disjoint : l2Inner (wave bump₁) (wave bump₂) = 0 := by
  have hpt : ∀ x, starRingEnd ℂ (wave bump₁ x) * wave bump₂ x = 0 := by
    intro x
    by_cases hx : dist x 0 < 2
    · have h2 : bump₂ x = 0 := by
        apply bump₂.zero_of_le_dist
        have := dist_triangle (0 : E3) x c₂
        rw [dist_comm (0 : E3) x, dist_zero_left, norm_c₂] at this
        change (2 : ℝ) ≤ dist x c₂
        linarith
      simp [wave, h2]
    · have h1 : bump₁ x = 0 := bump₁.zero_of_le_dist (by change (2 : ℝ) ≤ dist x 0; linarith)
      simp [wave, h1]
  unfold l2Inner
  simp_rw [hpt]
  simp

/-- The pair of normalised bumps. -/
noncomputable def pair : Fin 2 → E3 → ℂ := ![wave bump₁, wave bump₂]

/-- Their weak gradients. -/
noncomputable def pairGrad : Fin 2 → Fin 3 → E3 → ℂ := ![waveGrad bump₁, waveGrad bump₂]

theorem pair_isH1 : ∀ j : Fin 2, IsH1WithGradient (pair j) (pairGrad j) := by
  intro j
  fin_cases j
  · exact wave_isH1 bump₁
  · exact wave_isH1 bump₂

theorem pair_isOrthonormalFamily : IsOrthonormalFamily pair :=
  (isOrthonormalFamily_two_iff pair).2
    ⟨l2Inner_wave_self bump₁, l2Inner_wave_self bump₂, l2Inner_wave_disjoint⟩

/-- Every hypothesis of `Statement` is satisfiable at once. -/
theorem statement_witness :
    ∃ u : Fin 2 → E3 → ℂ, ∃ G : Fin 2 → Fin 3 → E3 → ℂ,
      ∃ _ : (∀ j : Fin 2, IsH1WithGradient (u j) (G j)), ∃ _ : IsOrthonormalFamily u, True :=
  ⟨pair, pairGrad, pair_isH1, pair_isOrthonormalFamily, trivial⟩

end LiebThirringPair
