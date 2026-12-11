import BalancedNymanPositive.AH.BoundaryRemainder

/-! # Taylor subtraction at a boundary pole of arbitrary order

Iterating divided differences at zero simultaneously identifies the coefficients of
the actual carrier symbol and reduces every remainder's domination to the simple-pole bound.
No differentiability estimate at large frequencies is required. -/
open Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace ArithmeticHeight.JetRemainder
open CriticalSymbols

def carrier (ν x : ℝ) : ℂ := v (ν+x/(2*Real.pi))

theorem analytic_carrier (ν : ℝ) : AnalyticAt ℝ (carrier ν) 0 := by
  let c := fun x : ℝ => coordinate (ν+x/(2*Real.pi))
  have hc : AnalyticAt ℝ c 0 := by
    unfold c coordinate
    have h : AnalyticAt ℝ (fun x : ℝ => 2*Real.pi*(ν+x/(2*Real.pi))) 0 := by fun_prop
    exact (analyticAt_const).add ((((Complex.ofRealCLM.analyticAt _).comp h)).mul analyticAt_const)
  have hr : AnalyticAt ℝ (fun x => 1-c x) 0 := analyticAt_const.sub hc
  have hγ (z : ℂ) (hn : Gammaℝ z ≠ 0) : AnalyticAt ℝ Gammaℝ z := by
    have hv : AnalyticAt ℂ (fun z : ℂ => (Gammaℝ z)⁻¹) z := differentiable_Gammaℝ_inv.analyticAt z
    have hgi : AnalyticAt ℂ Gammaℝ z := by
      simpa only [Pi.inv_def,inv_inv] using hv.inv (inv_ne_zero hn)
    exact hgi.restrictScalars
  have hcz : (c 0).re = 1/2 := coordinate_re _
  have hγc : Gammaℝ (c 0) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hcz]; norm_num)
  have hγr : Gammaℝ (1-c 0) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp [hcz]; norm_num)
  have hrz : 1-c 0 ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [hcz] at this
  have hgc : AnalyticAt ℝ (fun x => Gammaℝ (c x)) 0 := (hγ _ hγc).comp (f:=c) hc
  have hgr : AnalyticAt ℝ (fun x => Gammaℝ (1-c x)) 0 := (hγ _ hγr).comp (f:=fun x => 1-c x) hr
  exact ((hc.div hr hrz).pow 3).mul (hgc.div hgr hγr)

def shifted (b : ℝ → ℂ) : ℕ → ℝ → ℂ :=
  Nat.rec b (fun _ prev => dslope prev 0)

def coefficient (ν : ℝ) (j : ℕ) : ℂ := shifted (carrier ν) j 0

def polynomial (b : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (k+1), shifted b j 0 * (x:ℂ)^j

theorem subtract_polynomial (b : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    b x - polynomial b k x = (x:ℂ)^k * (shifted b k x - shifted b k 0) := by
  induction k with
  | zero => simp [polynomial,shifted]
  | succ k ih =>
    have h : (x:ℂ)*shifted b (k+1) x = shifted b k x - shifted b k 0 := by
      simpa [shifted,Complex.real_smul] using sub_smul_dslope (shifted b k) 0 x
    unfold polynomial at ih ⊢
    rw [Finset.sum_range_succ]
    linear_combination ih - (x:ℂ)^k*h

private theorem shifted_properties {b : ℝ → ℂ} (ha : AnalyticAt ℝ b 0) (hc : Continuous b)
    (hB : ∃ C, ∀ x, ‖b x‖ ≤ C) (k : ℕ) :
    AnalyticAt ℝ (shifted b k) 0 ∧ Continuous (shifted b k) ∧ ∃ C, ∀ x, ‖shifted b k x‖ ≤ C := by
  induction k with
  | zero => exact ⟨ha,hc,hB⟩
  | succ k ih =>
    obtain ⟨⟨p,hp⟩,hsc,C,hC⟩ := ih
    have han : AnalyticAt ℝ (shifted b (k+1)) 0 := ⟨_,hp.has_fpower_series_dslope_fslope⟩
    have hct : Continuous (shifted b (k+1)) := continuous_iff_continuousAt.mpr fun x => by
      by_cases hx : x=0
      · subst x; exact han.continuousAt
      · exact (continuousAt_dslope_of_ne hx).mpr hsc.continuousAt
    obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
        hct.continuousOn
    refine ⟨han,hct,max D (2*C),fun x => ?_⟩
    by_cases hx : |x| ≤ 1
    · exact (hD x (abs_le.mp hx)).trans (le_max_left ..)
    · have hp : 1 < |x| := lt_of_not_ge hx
      have hx' : x ≠ 0 := by intro hh; subst x; norm_num at hp
      change ‖dslope (shifted b k) 0 x‖ ≤ max D (2*C)
      rw [dslope_of_ne _ hx',slope,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv]
      apply le_trans _ (le_max_right ..)
      have hl := norm_sub_le (shifted b k x) (shifted b k 0)
      have hbx : ‖shifted b k x - shifted b k 0‖ ≤ 2*C := by linarith [hC x,hC 0]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp.le)).trans hbx

def quotient (b : ℝ → ℂ) (k : ℕ) (δ x : ℝ) : ℂ :=
  (b x - polynomial b k x) / ((δ:ℂ)+(x:ℂ)*I)^(k+1)

private theorem quotient_le (b : ℝ → ℂ) (k : ℕ) (δ x : ℝ) :
    ‖quotient b k δ x‖ ≤ ‖BoundaryRemainder.quotient (shifted b k) δ x‖ := by
  let z := (δ:ℂ)+(x:ℂ)*I
  have hx : |x| ≤ ‖z‖ := by simpa [z] using (Complex.abs_im_le_norm z)
  rw [quotient,subtract_polynomial,BoundaryRemainder.quotient]
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  change |x|^k * _ / ‖z‖^(k+1) ≤ _ / ‖z‖
  by_cases hz : z = 0
  · simp [hz]
  · have hzp := norm_pos_iff.mpr hz
    rw [div_le_div_iff₀ (pow_pos hzp _) hzp,pow_succ]
    calc
      _ ≤ ‖z‖^k * ‖shifted b k x-shifted b k 0‖ * ‖z‖ := by gcongr
      _ = _ := by ring

theorem common_majorant (ν : ℝ) (k : ℕ) : ∃ B : ℝ → ℝ, Integrable B ∧
    ∀ δ x, ‖quotient (carrier ν) k δ x‖^2 ≤ B x := by
  have hc : Continuous (carrier ν) := v_continuous.comp (continuous_const.add
      (continuous_id.div_const _))
  obtain ⟨ha,_,C,hC⟩ := shifted_properties (analytic_carrier ν) hc ⟨1,fun x => (v_norm _).le⟩ k
  obtain ⟨B,hB,h⟩ := BoundaryRemainder.common_majorant _ ha.differentiableAt C hC
  exact ⟨B,hB,fun δ x => (pow_le_pow_left₀ (norm_nonneg _) (quotient_le _ k δ x) 2).trans (h δ x)⟩

private theorem quotient_meas (ν : ℝ) (k : ℕ) (δ : ℝ) : Measurable (quotient (carrier ν) k δ) := by
  have hc : Continuous (carrier ν) := v_continuous.comp (continuous_const.add
      (continuous_id.div_const _))
  unfold quotient polynomial
  fun_prop

theorem squared_error (ν : ℝ) (k : ℕ) : Tendsto (fun δ : ℝ =>
    ∫ x : ℝ, ‖quotient (carrier ν) k δ x - quotient (carrier ν) k 0 x‖^2) (𝓝 0) (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := common_majorant ν k
  let q := quotient (carrier ν) k
  have hlim : Tendsto (fun δ : ℝ => ∫ x : ℝ, ‖q δ x - q 0 x‖^2) (𝓝 0) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4*B x)
    · exact .of_forall fun δ => (((quotient_meas ν k δ).sub (quotient_meas ν k 0)).norm.pow_const
        2).aestronglyMeasurable
    · apply Eventually.of_forall; intro δ; apply ae_of_all; intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (q δ x) (q 0 x)) 2
      have ha : ‖q δ x‖^2 ≤ B x := h δ x
      have hb : ‖q 0 x‖^2 ≤ B x := h 0 x
      nlinarith [ha,hb,sq_nonneg (‖q δ x‖-‖q 0 x‖)]
    · exact hB.const_mul _
    · filter_upwards [volume.ae_ne (0:ℝ)] with x hx
      have hqt : ContinuousAt (fun δ : ℝ => q δ x) 0 := by
        unfold q quotient
        fun_prop (disch := simp [hx])
      simpa using ((hqt.tendsto.sub_const (q 0 x)).norm.pow 2)
  simpa using hlim


open PacketLocalization (LogSpace)

def regularFn (ν : ℝ) (k : ℕ) (δ ξ : ℝ) : ℂ :=
  quotient (carrier ν) k δ (2*Real.pi*(ξ-ν))

theorem regular_memLp (ν : ℝ) (k : ℕ) (δ : ℝ) : MemLp (regularFn ν k δ) 2 volume := by
  have hm := quotient_meas ν k δ
  have hq : Integrable (fun x => ‖quotient (carrier ν) k δ x‖ ^ 2) := by
    obtain ⟨B,hB,h⟩ := common_majorant ν k
    exact hB.mono' (hm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa using h δ x)
  apply (memLp_two_iff_integrable_sq_norm
    (hm.comp (measurable_const.mul (measurable_id.sub measurable_const))).aestronglyMeasurable).mpr
  exact (hq.comp_mul_left' (R:=2*Real.pi) (by positivity)).comp_sub_right ν

def regular (ν : ℝ) (k : ℕ) (δ : ℝ) : LogSpace :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((regular_memLp ν k δ).toLp _)

theorem regular_limit (ν : ℝ) (k : ℕ) : Tendsto (regular ν k) (𝓝 0) (𝓝 (regular ν k 0)) := by
  let r := fun δ => (regular_memLp ν k δ).toLp _
  change Tendsto (fun δ => (Lp.fourierTransformₗᵢ ℝ ℂ).symm (r δ)) _ _
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.continuousAt.tendsto.comp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let f := fun δ x => ‖quotient (carrier ν) k δ x -
    quotient (carrier ν) k 0 x‖^2
  have he (δ : ℝ) : ‖r δ-r 0‖^2 = |(2*Real.pi)⁻¹| * ∫ x, f δ x := by
    rw [FourierBridge.L2_norm_sq_eq_integral]
    calc _ = ∫ ξ : ℝ, f δ (2*Real.pi*(ξ-ν)) := by
           apply integral_congr_ae
           filter_upwards [Lp.coeFn_sub (r δ) (r 0), (regular_memLp ν k δ).coeFn_toLp,
             (regular_memLp ν k 0).coeFn_toLp] with ξ h a b₀
           change (r δ) ξ = _ at a; change (r 0) ξ = _ at b₀
           rw [h]; change ‖r δ ξ-r 0 ξ‖^2 = _; rw [a,b₀]; rfl
         _ = ∫ ξ : ℝ, f δ (2*Real.pi*ξ) := integral_sub_right_eq_self (fun ξ : ℝ => f δ (2*Real.pi
             *ξ)) ν
         _ = _ := Measure.integral_comp_mul_left _ _
  have hbase := (squared_error ν k).const_mul |(2*Real.pi)⁻¹|
  have hsq : Tendsto (fun δ => ‖r δ-r 0‖^2) (𝓝 0) (𝓝 0) := by
    simp only [he]
    simp only [mul_zero] at hbase
    exact hbase
  change Tendsto (fun δ => ‖r δ - r 0‖) _ _
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)


/-- Coefficient multiplying the pole of order k−i+1 in the j-th Taylor term. -/
def principal (ν δ : ℝ) (j i : ℕ) : ℂ :=
  coefficient ν j * (-I)^j * (j.choose i : ℂ) * (-(δ:ℂ))^(j-i)

@[simp] theorem coefficient_zero (ν : ℝ) : coefficient ν 0 = v ν := by
  simp [coefficient,shifted,carrier]

theorem principal_limit (ν : ℝ) (j i : ℕ) :
    Tendsto (fun δ : ℝ => principal ν δ j i) (𝓝 0) (𝓝 (principal ν 0 j i)) := by
  apply ContinuousAt.tendsto
  unfold principal
  fun_prop

theorem principal_zero (ν : ℝ) {i j : ℕ} (hij : i ≤ j) :
    principal ν 0 j i = if i = j then coefficient ν j * (-I)^j else 0 := by
  by_cases he : i=j
  · subst i; simp [principal]
  · have h : j-i ≠ 0 := by omega
    simp [principal,he,h]

/-- The actual symbol divided by the Abel denominator equals the finite list of lower
poles plus its L² regular part, at every frequency and every positive Abel parameter. -/
theorem split (ν δ : ℝ) (hd : 0 < δ) (k : ℕ) (ξ : ℝ) :
    let z := (δ:ℂ)+↑(2*Real.pi*(ξ-ν))*I
    v ξ / z^(k+1) =
      (∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (j+1), principal ν δ j i / z^(k-i+1)) +
        regularFn ν k δ ξ := by
  dsimp only
  let x := 2*Real.pi*(ξ-ν)
  let z := (δ:ℂ)+(x:ℂ)*I
  have hz : z ≠ 0 := by intro h; have hv := congrArg Complex.re h; simp [z] at hv; linarith
  have hpi : 2*Real.pi ≠ 0 := by positivity
  have hb : carrier ν x = v ξ := by unfold carrier x; congr 1; field_simp; ring
  have hx : (x:ℂ) = (-I)*(z + (-(δ:ℂ))) := by simp [z]; ring_nf; simp
  have hP : polynomial (carrier ν) k x / z^(k+1) =
      ∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (j+1), principal ν δ j i / z^(k-i+1) := by
    unfold polynomial
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by simpa using hj
    change coefficient ν j*(x:ℂ)^j / z^(k+1) = _
    rw [hx,mul_pow,add_pow]
    rw [← mul_assoc,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≤ j := by simpa using hi
    have hzi : z^(k+1) = z^i * z^(k-i+1) := by rw [←pow_add]; congr 1; omega
    rw [hzi,principal]
    field_simp [hz]
  change v ξ / z^(k+1) = _ + (carrier ν x-polynomial (carrier ν) k x)/z^(k+1)
  rw [←hP,hb]
  ring

end ArithmeticHeight.JetRemainder
