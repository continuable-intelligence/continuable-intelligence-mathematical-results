import GaussianRidge.Basic

set_option autoImplicit false

/-!
# Polar coordinates for the standard Gaussian measure
-/

namespace GaussianRidge

open MeasureTheory ProbabilityTheory Set Metric

variable {d : ℕ}

/-- The density of the standard Gaussian measure, as a function of the norm. -/
noncomputable def dens (d : ℕ) (r : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2)

theorem dens_pos (d : ℕ) (r : ℝ) : 0 < dens d r := by
  have := Real.pi_pos
  unfold dens; positivity

theorem continuous_dens (d : ℕ) : Continuous (dens d) := by unfold dens; fun_prop

theorem integrable_dens (d : ℕ) : Integrable fun x : Space d => dens d ‖x‖ := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space d) (b := 1 / 2) (by norm_num)
  have h1 : Integrable fun x : Space d => Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    by_contra hcon
    rw [integral_undef hcon] at h
    have : 0 < (Real.pi / (1 / 2)) ^ ((Module.finrank ℝ (Space d) : ℝ) / 2) := by
      have := Real.pi_pos
      positivity
    linarith
  refine (h1.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr (ae_of_all _ fun x => ?_)
  simp only [dens]
  congr 2; ring

theorem gauss_eq_withDensity (d : ℕ) :
    gauss d = volume.withDensity fun x : Space d => ENNReal.ofReal (dens d ‖x‖) := by
  have : IsFiniteMeasure (volume.withDensity fun x : Space d => ENNReal.ofReal (dens d ‖x‖)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_dens d).2
  have hm : Measurable fun x : Space d => ENNReal.ofReal (dens d ‖x‖) :=
    (((continuous_dens d).comp continuous_norm).measurable).ennreal_ofReal
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [gauss, charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Space d) (b := 1 / 2)
    (by norm_num) Complex.I t
  have e : ∀ x : Space d, (ENNReal.ofReal (dens d ‖x‖)).toReal •
      Complex.exp ((inner ℝ x t : ℝ) * Complex.I) =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2) * ‖x‖ ^ 2 + Complex.I * (inner ℝ t x : ℝ)) := fun x => by
    rw [ENNReal.toReal_ofReal (dens_pos d _).le, dens, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast
    ring
  simp only [e]
  rw [integral_const_mul, h]
  have hp : (0 : ℝ) < 2 * Real.pi := by have := Real.pi_pos; positivity
  have e2 : ((Real.pi : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (Space d) : ℂ) / 2) =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hp.le, finrank_euclideanSpace_fin]
    push_cast
    congr 1; ring
  rw [e2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hp,
    show -(d : ℝ) / 2 + d / 2 = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  rw [Complex.I_sq]
  ring

theorem integral_gauss (f : Space d → ℝ) :
    ∫ x, f x ∂gauss d = ∫ x, dens d ‖x‖ * f x := by
  have hm : Measurable fun x : Space d => ENNReal.ofReal (dens d ‖x‖) :=
    (((continuous_dens d).comp continuous_norm).measurable).ennreal_ofReal
  rw [gauss_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (dens_pos d _).le]

/-- Polar coordinates for a function of the norm times a homogeneous function. -/
theorem integral_polar (hd : 1 ≤ d) (f : ℝ → ℝ) {P : Space d → ℝ} {k : ℕ}
    (hP : ∀ (r : ℝ) (x : Space d), 0 < r → P (r • x) = r ^ k * P x) :
    ∫ x : Space d, f ‖x‖ * P x =
      (∫ θ : sphere (0 : Space d) 1, P θ ∂(volume : Measure (Space d)).toSphere) *
        ∫ r : Ioi (0 : ℝ), f r * (r : ℝ) ^ k ∂Measure.volumeIoiPow (d - 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  calc ∫ x : Space d, f ‖x‖ * P x
      = ∫ x : ({0}ᶜ : Set (Space d)), f ‖(x : Space d)‖ * P x
          ∂(volume.comap ((↑) : ({0}ᶜ : Set (Space d)) → Space d)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          fun x : Space d => f ‖x‖ * P x, restrict_compl_singleton]
    _ = ∫ z : sphere (0 : Space d) 1 × Ioi (0 : ℝ), P z.1 * (f z.2 * (z.2 : ℝ) ^ k)
          ∂(volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1)) := by
        have h := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
        rw [finrank_euclideanSpace_fin] at h
        rw [← h.integral_comp (Homeomorph.measurableEmbedding _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hx : 0 < ‖(x : Space d)‖ := norm_pos_iff.2 x.2
        have e := hP ‖(x : Space d)‖ (‖(x : Space d)‖⁻¹ • (x : Space d)) hx
        rw [smul_inv_smul₀ hx.ne'] at e
        simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
        rw [e]; ring
    _ = _ := integral_prod_mul (fun θ : sphere (0 : Space d) 1 => P θ)
        fun r : Ioi (0 : ℝ) => f r * (r : ℝ) ^ k

/-- The mean of a function over the sphere. -/
noncomputable def sphMean (P : Space d → ℝ) : ℝ :=
  (∫ θ : sphere (0 : Space d) 1, P θ ∂(volume : Measure (Space d)).toSphere) /
    ∫ _ : sphere (0 : Space d) 1, (1 : ℝ) ∂(volume : Measure (Space d)).toSphere

/-- A radial function pairs with a homogeneous function of degree `k` as with `‖x‖^k`. -/
theorem integral_radial_mul (hd : 1 ≤ d) (φ : ℝ → ℝ) {P : Space d → ℝ} {k : ℕ}
    (hP : ∀ (r : ℝ) (x : Space d), 0 < r → P (r • x) = r ^ k * P x) :
    ∫ x, φ ‖x‖ * P x ∂gauss d = sphMean P * ∫ x, φ ‖x‖ * ‖x‖ ^ k ∂gauss d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := integral_polar hd (fun r => dens d r * φ r) hP
  have h2 := integral_polar hd (fun r => dens d r * φ r) (P := fun x : Space d => ‖x‖ ^ k) (k := k)
    fun r x hr => by rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  have h3 : ∀ θ : sphere (0 : Space d) 1, ‖(θ : Space d)‖ ^ k = 1 := fun θ => by simp
  simp only [h3] at h2
  have h4 : (∫ _ : sphere (0 : Space d) 1, (1 : ℝ) ∂(volume : Measure (Space d)).toSphere) ≠ 0 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.toSphere_real_apply_univ,
      finrank_euclideanSpace_fin]
    have : 0 < (volume : Measure (Space d)).real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [integral_gauss, integral_gauss]
  simp only [← mul_assoc]
  rw [h1, h2, sphMean, div_mul_eq_mul_div, eq_div_iff h4]
  ring

/-- The moments of the norm. -/
theorem integral_norm_pow_succ (hd : 1 ≤ d) (k : ℕ) :
    ∫ x : Space d, ‖x‖ ^ (2 * (k + 1)) ∂gauss d =
      (d + 2 * k) * ∫ x : Space d, ‖x‖ ^ (2 * k) ∂gauss d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have e : ∀ j : ℕ, ∫ x : Space d, ‖x‖ ^ (2 * j) ∂gauss d =
      (d • (volume : Measure (Space d)).real (ball 0 1) • (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
        ((1 / 2 : ℝ) ^ (-((2 * j + d : ℝ) / 2)) * (1 / 2) * Real.Gamma ((2 * j + d) / 2)) := by
    intro j
    rw [integral_gauss, integral_fun_norm_addHaar volume fun r => dens d r * r ^ (2 * j),
      finrank_euclideanSpace_fin]
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (2 * j + d - 1 : ℝ)) (b := 1 / 2)
      two_pos (by
        have : (0 : ℝ) ≤ j := by positivity
        linarith) (by norm_num)
    rw [show (2 * j + d - 1 + 1 : ℝ) = 2 * j + d by ring, neg_div] at h
    have e3 : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • (dens d r * r ^ (2 * j)) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          ∫ r in Ioi (0 : ℝ), r ^ (2 * j + d - 1 : ℝ) * Real.exp (-(1 / 2) * r ^ (2 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      simp only [dens, smul_eq_mul]
      rw [show (2 * j + d - 1 : ℝ) = ((2 * j + (d - 1) : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_sub hd]; push_cast; ring, Real.rpow_natCast, pow_add,
        Real.rpow_two, show -r ^ 2 / 2 = -(1 / 2) * r ^ 2 by ring]
      ring
    rw [e3, h]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  rw [e, e]
  have h1 : ((2 * (k + 1 : ℕ) + d : ℝ) / 2) = (2 * k + d) / 2 + 1 := by push_cast; ring
  have h2 : (0 : ℝ) < (2 * k + d) / 2 := by positivity
  rw [h1, Real.Gamma_add_one h2.ne', neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
    Real.rpow_neg_one]
  ring

theorem integral_norm_pow_pos (hd : 1 ≤ d) (k : ℕ) :
    0 < ∫ x : Space d, ‖x‖ ^ (2 * k) ∂gauss d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [integral_norm_pow_succ hd]
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity

end GaussianRidge
