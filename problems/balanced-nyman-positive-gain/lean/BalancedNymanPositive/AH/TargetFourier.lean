import BalancedNymanPositive.AH.AbelCut
import BalancedNymanPositive.AH.TargetJets

/-! Convergence of sharp oscillatory target pairings in logarithmic time.
Lean's complex inner product conjugates the wave in the first argument. -/
namespace ArithmeticHeight.TargetFourier
open Complex Filter Set MeasureTheory FourierTransform Topology
open scoped ComplexConjugate ComplexInnerProductSpace
open PacketLocalization (LogSpace)
noncomputable section

def d (ν ξ : ℝ) : ℂ := ↑(2*Real.pi*(ξ-ν))*I

def sharpFn (ν T : ℝ) : ℝ → ℂ :=
  (Ioc 0 T).indicator fun y : ℝ ↦ exp (↑(2*Real.pi*ν)*I*y)

private theorem sharp_memLp (ν T : ℝ) (p : ENNReal) : MemLp (sharpFn ν T) p volume := by
  have hf := memLp_indicator_const (μ := (volume : Measure ℝ)) p
    (s:=Ioc 0 T) measurableSet_Ioc (1:ℝ) (Or.inr measure_Ioc_lt_top.ne)
  have hmeas : Measurable (sharpFn ν T) := by
    unfold sharpFn
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  apply hf.mono' hmeas.aestronglyMeasurable
  apply ae_of_all; intro y
  by_cases hy : y ∈ Ioc 0 T
  · simp [sharpFn,hy,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  · simp [sharpFn,hy]

def sharp (ν T : ℝ) : LogSpace := (sharp_memLp ν T 2).toLp _

private theorem fourier_sharp (ν T : ℝ) (hT : 0 < T) {ξ : ℝ} (hξ : ξ ≠ ν) :
    𝓕 (sharpFn ν T) ξ = (exp (-d ν ξ*T)-1)/(-d ν ξ) := by
  have hd : -d ν ξ ≠ 0 := by
    unfold d
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
        (by positivity) (sub_ne_zero.mpr hξ))) I_ne_zero)
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he : (fun x : ℝ ↦ exp (↑(-2*Real.pi*x*ξ)*I) • sharpFn ν T x) =
      (Ioc 0 T).indicator (fun x : ℝ ↦ exp (-d ν ξ * x)) := by
    funext x
    by_cases hx : x ∈ Ioc 0 T
    · simp only [sharpFn,indicator_of_mem hx,smul_eq_mul,← exp_add]
      congr 1; unfold d; push_cast; ring
    · simp [sharpFn,hx]
  rw [he,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hT.le,
      integral_exp_mul_complex hd]
  simp

private theorem conj_sharp_atom (ν T ξ : ℝ) (hT : 0 < T) :
    conj (𝓕 (sharpFn ν T) ξ) * d ν ξ = exp (d ν ξ*T)-1 := by
  by_cases hξ : ξ = ν
  · subst ξ; simp [d]
  rw [fourier_sharp ν T hT hξ]
  have hc : conj (d ν ξ) = -d ν ξ := by
    unfold d; rw [map_mul,Complex.conj_ofReal,Complex.conj_I]; ring
  have hd : d ν ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (by positivity) (sub_ne_zero.mpr hξ))) I_ne_zero
  rw [map_div₀,map_sub,← Complex.exp_conj,map_mul,map_neg,hc]
  simp [hd]

/-- The actual oscillatory interval pairing, in the orientation used by the paper. -/
theorem pairing_sharp_time (ν T : ℝ) (hT : 0 < T) (g : LogSpace) :
    ⟪sharp ν T,g⟫ = ∫ y in 0..T, exp (-↑(2*Real.pi*ν)*I*y)*g y := by
  rw [L2.inner_def,intervalIntegral.integral_of_le hT.le,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [(sharp_memLp ν T 2).coeFn_toLp] with y hy
  change (sharp ν T) y = sharpFn ν T y at hy
  rw [hy]
  by_cases hz : y ∈ Ioc (0:ℝ) T
  · simp only [sharpFn,indicator_of_mem hz,RCLike.inner_apply',←Complex.exp_conj,map_mul,
      Complex.conj_I,Complex.conj_ofReal]
    ring_nf
  · simp [sharpFn,hz]

private theorem oscillatory (ν : ℝ) (q : ℝ → ℂ) :
    Tendsto (fun T : ℝ ↦ ∫ ξ : ℝ, exp (d ν ξ*T)*q ξ) atTop (𝓝 0) := by
  let Q := fun x : ℝ ↦ q (x+ν)
  have ht := ((Real.zero_at_infty_fourier Q).mono_left atBot_le_cocompact).comp
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ ↦ -x) atTop atBot)
  apply ht.congr
  intro T
  change 𝓕 Q (-T) = _
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_add_right_eq_self (fun ξ : ℝ ↦ exp (d ν ξ
      *T)*q ξ) ν]
  congr 1; funext ξ
  simp only [smul_eq_mul,Q]
  congr 2; unfold d; push_cast; ring

/-- The singularity in the Fourier transform of the sharp window cancels against
one zero of the target spectrum. The remaining integral has a finite limit. -/
theorem regular_sharp (ν : ℝ) (g : LogSpace) (q : ℝ → ℂ) (hq : Integrable q)
    (hF : ⇑(𝓕 g : LogSpace) =ᵐ[volume] fun ξ ↦ d ν ξ * q ξ) :
    Tendsto (fun T ↦ ⟪sharp ν T,g⟫) atTop (𝓝 (-(∫ ξ, q ξ))) := by
  have hi (T : ℝ) : Integrable (fun ξ : ℝ ↦ exp (d ν ξ*T)*q ξ) := by
    apply hq.norm.mono'
    · have hm : Continuous (fun ξ : ℝ ↦ exp (d ν ξ*T)) := by unfold d; fun_prop
      exact hm.aestronglyMeasurable.mul hq.1
    · apply ae_of_all; intro ξ
      simp [Complex.norm_exp,d,Complex.mul_re,Complex.mul_im]
  have hosc := (oscillatory ν q).sub_const (∫ ξ, q ξ)
  rw [zero_sub] at hosc
  apply hosc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [← integral_sub (hi T) hq,← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map (sharp ν T) g,
      L2.inner_def]
  have hF' := FourierBridge.fourier_ae_eq_toLp (memLp_one_iff_integrable.mp (sharp_memLp ν T 1))
      (sharp_memLp ν T 2)
  apply integral_congr_ae
  filter_upwards [hF,hF'] with ξ hg hh
  change 𝓕 (sharpFn ν T) ξ = ((𝓕 (sharp ν T) : LogSpace):ℝ→ℂ) ξ at hh
  change _ = ⟪((𝓕 (sharp ν T) : LogSpace):ℝ→ℂ) ξ,((𝓕 g : LogSpace):ℝ→ℂ) ξ⟫
  rw [hg,←hh,RCLike.inner_apply']
  linear_combination -(q ξ) * conj_sharp_atom ν T ξ hT


open CriticalSymbols AbelPacket

theorem sharp_eq_window (ν T : ℝ) : sharp ν T = window T ν 0 le_rfl := by
  apply Lp.ext
  filter_upwards [(sharp_memLp ν T 2).coeFn_toLp,(window_mem T ν (δ:=0) le_rfl).coeFn_toLp]
      with y hx hy
  change (sharp ν T) y = _ at hx; change (window T ν 0 le_rfl) y = _ at hy
  rw [hx,hy]; simp [sharpFn,windowFn]

/-- The real time cut converges strongly to the identity on the logarithmic Hilbert space. -/
theorem truncate_atTop (g : LogSpace) : Tendsto (fun T ↦ truncate T g) atTop (𝓝 g) := by
  have ht := tendsto_integral_Ioi_zero (μ := volume) (f := fun y : ℝ ↦ ‖g y‖^2)
    (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop)
  have he (T : ℝ) : ‖truncate T g-g‖^2 = ∫ y in Ioi T, ‖g y‖^2 := by
    rw [FourierBridge.L2_norm_sq_eq_integral,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (truncate T g) g, truncate_rep T g] with y h₁ h₂
    rw [h₁]; change ‖truncate T g y - g y‖^2 = _
    rw [h₂]; by_cases hy : y ≤ T
    · simp [hy,not_lt_of_ge hy]
    · simp [hy,lt_of_not_ge hy]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,Real.sqrt_zero] at hh
  apply hh.congr
  intro T; change Real.sqrt (∫ y in Ioi T, ‖g y‖^2) = _; rw [←he T, Real.sqrt_sq (norm_nonneg _)]

private theorem regular_formula (ν ξ : ℝ) :
    regularFn ν 0 ξ = (v ξ-v ν)/d ν ξ := by
  have hp : 2*Real.pi ≠ 0 := by positivity
  have hξ : ν+(2*Real.pi*(ξ-ν))/(2*Real.pi) = ξ := by field_simp; ring
  change (v (ν+2*Real.pi*(ξ-ν)/(2*Real.pi))-v (ν+0/(2*Real.pi)))/((0:ℂ)+↑(2*Real.pi*(ξ-ν))*I) = _
  rw [hξ]; simp [d]

private def defectDensity (ν : ℝ) (t : LogSpace) (ξ : ℝ) : ℂ :=
  regularFn ν 0 ξ*((𝓕 t : LogSpace):ℝ→ℂ) ξ

private lemma integrable_defectDensity (ν : ℝ) (t : LogSpace) : Integrable (defectDensity ν t) :=
  (regular_memLp ν 0).integrable_mul (Lp.memLp (𝓕 t : LogSpace))

private theorem unit_conj (ξ : ℝ) : conj (v ξ)*v ξ = 1 := by
  rw [Complex.conj_mul',v_norm]; norm_num

private theorem imaginary_conj (ν ξ : ℝ) : conj (d ν ξ) = -d ν ξ := by
  unfold d; rw [map_mul,Complex.conj_ofReal,Complex.conj_I]; ring

private lemma regular_phase (ν ξ : ℝ) :
    conj (regularFn ν 0 ξ)*v ξ = conj (v ν)*regularFn ν 0 ξ := by
  rw [regular_formula,map_div₀,map_sub,imaginary_conj]
  by_cases hd : d ν ξ = 0
  · simp [hd]
  · field_simp [hd]
    linear_combination -(unit_conj ξ) + unit_conj ν

/-- Exact cancellation of the regular part of the ξ-dependent unitary symbol in the target. -/
theorem regular_pairing (ν : ℝ) (t : LogSpace) :
    ⟪regular ν 0,V t⟫ = conj (v ν)*(∫ ξ, defectDensity ν t ξ) := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  have hr : FT (regular ν 0) = (regular_memLp ν 0).toLp _ := FT.apply_symm_apply _
  rw [←FT.inner_map_map,hr,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(regular_memLp ν 0).coeFn_toLp, fourier_unitaryMultiplier v
      v_continuous.measurable v_norm t] with ξ hx hv
  change FT (V t) ξ = v ξ * FT t ξ at hv
  rw [hx,hv,RCLike.inner_apply']; change _ = conj (v ν)*(regularFn ν 0 ξ * FT t ξ)
  linear_combination (FT t ξ)*regular_phase ν ξ

private theorem residual_spectrum (ν : ℝ) (t : LogSpace) :
    ⇑(𝓕 (V t-v ν • t) : LogSpace) =ᵐ[volume] fun ξ ↦ d ν ξ*defectDensity ν t ξ := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  change ⇑(FT (V t-v ν • t)) =ᵐ[volume] _
  rw [map_sub,map_smul]
  filter_upwards [Lp.coeFn_sub (FT (V t)) (v ν • FT t), Lp.coeFn_smul (v ν) (FT t),
    fourier_unitaryMultiplier v v_continuous.measurable v_norm t, (show ∀ᵐ ξ : ℝ, ξ ≠ ν by simp
        [ae_iff])] with ξ hs hm hv hξ
  change FT (V t) ξ = v ξ * FT t ξ at hv
  rw [hs]; change FT (V t) ξ-(v ν • FT t) ξ = _
  rw [hv,hm]; change _ - v ν * FT t ξ = d ν ξ*(regularFn ν 0 ξ * FT t ξ)
  rw [regular_formula]
  have hd : d ν ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (by positivity) (sub_ne_zero.mpr hξ))) I_ne_zero
  field_simp

/-- The unitary V preserves existence of the sharp scalar limit at a carrier. -/
theorem V_target_limit_exists (ν : ℝ) (t : LogSpace) {a : ℂ}
    (ht : Tendsto (fun T ↦ ⟪sharp ν T, t⟫) atTop (𝓝 a)) :
    ∃ b : ℂ, Tendsto (fun T ↦ ⟪sharp ν T,V t⟫) atTop (𝓝 b) := by
  have h₁ := regular_sharp ν (V t-v ν • t) _ (integrable_defectDensity ν t) (residual_spectrum ν t)
  refine ⟨_, (h₁.add (ht.const_mul (v ν))).congr fun T ↦ ?_⟩
  simp [inner_sub_right,inner_smul_right]

/-- The limiting k=0 packet Y has the same limiting scalar observation as its original
time wave, for every test vector whose time-wave pairing converges. This uses the
project's true V and its true strong-cut limit packet. -/
theorem limitPacket_target (ν : ℝ) (t : LogSpace) {a : ℂ}
    (ht : Tendsto (fun T ↦ ⟪sharp ν T, t⟫) atTop (𝓝 a)) :
    Tendsto (fun T ↦ ⟪limitPacket T ν,t⟫) atTop (𝓝 a) := by
  let q := defectDensity ν t
  have h₁ := regular_sharp ν (V t-v ν • t) q (integrable_defectDensity ν t) (residual_spectrum ν t)
  have h₂ := (truncate_atTop (regular ν 0)).inner (𝕜:=ℂ) (tendsto_const_nhds (x := V t))
  have h₃ := ((h₁.add (ht.const_mul (v ν))).const_mul (conj (v ν))).add h₂
  have hlim : conj (v ν)*(-(∫ ξ, q ξ)+v ν*a)+⟪regular ν 0,V t⟫ = a := by
    rw [regular_pairing]; dsimp [q]; linear_combination a * unit_conj ν
  rw [hlim] at h₃
  apply h₃.congr; intro T
  rw [limitPacket,← V.inner_map_map (V.symm _) t,V.apply_symm_apply,inner_add_left,inner_smul_left,
    inner_sub_right,inner_smul_right,sharp_eq_window]
  ring

end
end ArithmeticHeight.TargetFourier
