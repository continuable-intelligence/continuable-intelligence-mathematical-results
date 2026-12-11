import Mathlib

set_option autoImplicit false

/-!
# Density of the polynomials under a measure with exponential moments
-/

namespace GaussianRidge

open MeasureTheory ProbabilityTheory Polynomial Filter Topology

/-- The inner product of `L²` as an integral. -/
theorem inner_toLp {E : Type*} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  exact mul_comm _ _

/-- A measure on the line with exponential moments near zero is determined by its moments. -/
theorem ext_of_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 ∈ interior (integrableExpSet id μ)) (hν : 0 ∈ interior (integrableExpSet id ν))
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) : μ = ν := by
  set I : Set ℝ := interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν) with hI
  have hIc : Convex ℝ I := convex_integrableExpSet.interior.inter convex_integrableExpSet.interior
  have hSc : Convex ℝ {z : ℂ | z.re ∈ I} := hIc.is_linear_preimage Complex.reLm.isLinear
  have h1 : AnalyticOnNhd ℂ (complexMGF id μ) {z | z.re ∈ I} :=
    analyticOnNhd_complexMGF.mono fun z hz => hz.1
  have h2 : AnalyticOnNhd ℂ (complexMGF id ν) {z | z.re ∈ I} :=
    analyticOnNhd_complexMGF.mono fun z hz => hz.2
  have h0 : (0 : ℂ) ∈ {z : ℂ | z.re ∈ I} := by simpa using ⟨hμ, hν⟩
  have e : ∀ n : ℕ, iteratedDeriv n (complexMGF id μ) 0 = iteratedDeriv n (complexMGF id ν) 0 := by
    intro n
    rw [iteratedDeriv_complexMGF (by simpa using hμ), iteratedDeriv_complexMGF (by simpa using hν)]
    simp only [id, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow]
    rw [integral_complex_ofReal, integral_complex_ofReal, h n]
  have hev : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν := by
    have p1 := (h1 0 h0).hasFPowerSeriesAt
    have p2 := (h2 0 h0).hasFPowerSeriesAt
    simp only [e] at p1
    have p3 := p1.sub p2
    rw [sub_self] at p3
    filter_upwards [p3.eventually_eq_zero] with z hz
    exact sub_eq_zero.1 hz
  have heq := h1.eqOn_of_preconnected_of_eventuallyEq h2 hSc.isPreconnected h0 hev
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  refine heq ?_
  simpa using ⟨hμ, hν⟩

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
theorem memLp_exp (hν : 0 ∈ interior (integrableExpSet id ν)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), MemLp (fun x => Real.exp (t * x)) 2 ν := by
  have h1 : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => 2 * t := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h1.eventually (mem_interior_iff_mem_nhds.1 hν)] with t ht
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have ht' : Integrable (fun x => Real.exp (2 * t * id x)) ν := ht
  refine ht'.congr (ae_of_all _ fun x => ?_)
  simp only [id]
  rw [← Real.exp_nat_mul]
  congr 1; push_cast; ring

theorem memLp_pow (hν : 0 ∈ interior (integrableExpSet id ν)) (n : ℕ) :
    MemLp (fun x : ℝ => x ^ n) 2 ν := by
  have h := memLp_of_mem_interior_integrableExpSet (X := id) hν (2 * n : NNReal)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using memLp_const 1
  have h2 := h.norm_rpow_div (n : ENNReal)
  have e : ((2 * n : NNReal) : ENNReal) / n = 2 := by
    push_cast
    rw [mul_div_assoc, ENNReal.div_self (by simpa using hn.ne') (by simp), mul_one]
  rw [e] at h2
  refine (memLp_norm_iff (by fun_prop)).1 (h2.congr_norm (by fun_prop) (ae_of_all _ fun x => ?_))
  simp

/-- A square integrable function with vanishing moments is zero. -/
theorem ae_zero_of_moments (hν : 0 ∈ interior (integrableExpSet id ν)) {f : ℝ → ℝ}
    (hf : MemLp f 2 ν) (h : ∀ n : ℕ, ∫ x, f x * x ^ n ∂ν = 0) : f =ᵐ[ν] 0 := by
  have hfi : Integrable f ν := hf.integrable one_le_two
  -- the measure with density the positive part of `g`
  have fin : ∀ g : ℝ → ℝ, MemLp g 2 ν →
      IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (g x)) :=
    fun g hg => isFiniteMeasure_withDensity_ofReal (hg.integrable one_le_two).2
  have dens : ∀ g : ℝ → ℝ, MemLp g 2 ν → ∀ k : ℝ → ℝ,
      ∫ x, k x ∂(ν.withDensity fun x => ENNReal.ofReal (g x)) = ∫ x, max (g x) 0 * k x ∂ν := by
    intro g hg k
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg.1.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal']
  have posp : ∀ g : ℝ → ℝ, MemLp g 2 ν → MemLp (fun x => max (g x) 0) 2 ν := fun g hg => hg.pos_part
  have exps : ∀ g : ℝ → ℝ, MemLp g 2 ν →
      0 ∈ interior (integrableExpSet id (ν.withDensity fun x => ENNReal.ofReal (g x))) := by
    intro g hg
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [memLp_exp hν] with t ht
    change Integrable (fun x => Real.exp (t * id x)) _
    rw [integrable_withDensity_iff_integrable_smul₀' hg.1.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine ((posp g hg).integrable_mul ht).congr (ae_of_all _ fun x => ?_)
    simp [ENNReal.toReal_ofReal']
  have hn : MemLp (fun x => -f x) 2 ν := hf.neg
  have := fin f hf
  have := fin _ hn
  have i1 : ∀ n : ℕ, Integrable (fun x => max (f x) 0 * x ^ n) ν := fun n =>
    (posp f hf).integrable_mul (memLp_pow hν n)
  have i2 : ∀ n : ℕ, Integrable (fun x => max (-f x) 0 * x ^ n) ν := fun n =>
    (posp _ hn).integrable_mul (memLp_pow hν n)
  have key := ext_of_moments (exps f hf) (exps _ hn) fun n => by
    rw [dens f hf, dens _ hn, ← sub_eq_zero,
      ← integral_sub (i1 n) (i2 n)]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h n)
    rw [← sub_mul]
    congr 1
    rcases le_total (f x) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  rw [withDensity_eq_iff hf.1.aemeasurable.ennreal_ofReal hn.1.aemeasurable.ennreal_ofReal
    hfi.lintegral_lt_top.ne] at key
  filter_upwards [key] with x hx
  rcases le_total (f x) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0, eq_comm, ENNReal.ofReal_eq_zero] at hx
    exact le_antisymm h0 (by simpa using hx)
  · rw [ENNReal.ofReal_of_nonpos (p := -f x) (by linarith), ENNReal.ofReal_eq_zero] at hx
    exact le_antisymm hx h0

theorem memLp_polynomial (hν : 0 ∈ interior (integrableExpSet id ν)) (p : ℝ[X]) :
    MemLp (fun x => p.eval x) 2 ν := by
  simp only [eval_eq_sum_range]
  exact memLp_finsetSum _ fun i _ => (memLp_pow hν i).const_mul _

/-- Polynomials are dense in `L²` of a measure with exponential moments. -/
theorem exists_polynomial_near (hν : 0 ∈ interior (integrableExpSet id ν)) {f : ℝ → ℝ}
    (hf : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε) : ∃ p : ℝ[X], ∫ x, (f x - p.eval x) ^ 2 ∂ν < ε := by
  have hp := memLp_polynomial hν
  have hzero : (0 : Lp ℝ 2 ν) = (hp 0).toLp _ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 ν, (hp 0).coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp
  set K : Submodule ℝ (Lp ℝ 2 ν) :=
    { carrier := {k | ∃ p : ℝ[X], k = (hp p).toLp _}
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        refine ⟨p + q, ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp)
      zero_mem' := ⟨0, hzero⟩
      smul_mem' := by
        rintro c _ ⟨p, rfl⟩
        refine ⟨C c * p, ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp) } with hK
  have hbot : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro k hk
    have hk' : MemLp k 2 ν := Lp.memLp k
    have e : hk'.toLp _ = k := Lp.toLp_coeFn k hk'
    have h0 := ae_zero_of_moments hν hk' fun n => by
      have h1 := (Submodule.mem_orthogonal' _ _).1 hk ((hp (X ^ n)).toLp _) ⟨X ^ n, rfl⟩
      rw [← e, inner_toLp] at h1
      simpa using h1
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h0
  have hmem : hf.toLp f ∈ closure (K : Set (Lp ℝ 2 ν)) := by
    rw [← Submodule.topologicalClosure_coe, K.topologicalClosure_eq_top_iff.2 hbot]
    trivial
  obtain ⟨_, ⟨p, rfl⟩, hpd⟩ := Metric.mem_closure_iff.1 hmem (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨p, ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub, Real.lt_sqrt (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_toLp] at hpd
  refine lt_of_eq_of_lt ?_ hpd
  congr 1 with x
  rw [sq]; rfl

end GaussianRidge
