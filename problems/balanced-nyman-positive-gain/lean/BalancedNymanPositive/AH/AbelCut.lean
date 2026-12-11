import BalancedNymanPositive.AH.AbelLimit

/-! Strong existence of the sharply truncated order-zero Abel test at each
frequency on an actual normal approach to the critical line. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology CriticalSymbols
open PacketLocalization (LogSpace)
noncomputable section

private def cutRaw (T : ℝ) (g : LogSpace) : LogSpace :=
  ((Lp.memLp g).indicator measurableSet_Iic).toLp ((Iic T).indicator g)

private theorem cutRaw_rep (T : ℝ) (g : LogSpace) :
    ⇑(cutRaw T g) =ᵐ[volume] (Iic T).indicator g := MemLp.coeFn_toLp _

private theorem cutRaw_norm (T : ℝ) (g : LogSpace) : ‖cutRaw T g‖ ≤ ‖g‖ := by
  rw [cutRaw,Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_indicator_le _)

def truncate (T : ℝ) : LogSpace →L[ℂ] LogSpace :=
  LinearMap.mkContinuous
    { toFun := cutRaw T
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [cutRaw_rep T (f+g),cutRaw_rep T f,cutRaw_rep T g,Lp.coeFn_add f g,
          Lp.coeFn_add (cutRaw T f) (cutRaw T g)] with x h a b c d
        rw [h,d]
        change (Iic T).indicator _ x = cutRaw T f x + cutRaw T g x
        rw [a,b]
        by_cases hx : x ∈ Iic T
        · simp only [indicator_of_mem hx]; exact c
        · simp [hx]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [cutRaw_rep T (c • f),cutRaw_rep T f,Lp.coeFn_smul c f,
          Lp.coeFn_smul c (cutRaw T f)] with x h a b d
        change cutRaw T (c • f) x = (c • cutRaw T f) x
        rw [h,d]
        change (Iic T).indicator _ x = c * cutRaw T f x
        rw [a]
        by_cases hx : x ∈ Iic T
        · simp only [indicator_of_mem hx]; exact b
        · simp [hx] } 1 (fun f => by simpa using cutRaw_norm T f)

theorem truncate_norm (T : ℝ) (g : LogSpace) : ‖truncate T g‖ ≤ ‖g‖ := cutRaw_norm T g

theorem truncate_rep (T : ℝ) (g : LogSpace) : ⇑(truncate T g) =ᵐ[volume] (Iic T).indicator g :=
  cutRaw_rep _ _

def windowFn (T ν δ : ℝ) (y : ℝ) : ℂ :=
  (Ioc (0:ℝ) T).indicator (fun x : ℝ => exp ((-(δ:ℂ)+↑(2*Real.pi*ν)*I)*x)) y

private theorem window_meas (T ν δ : ℝ) : Measurable (windowFn T ν δ) := by
  unfold windowFn; apply Measurable.indicator _ measurableSet_Ioc; fun_prop

private theorem window_norm (T ν : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) :
    ‖windowFn T ν δ y‖ ≤ (Ioc (0:ℝ) T).indicator (fun _ : ℝ => (1:ℝ)) y := by
  by_cases hy : y ∈ Ioc (0:ℝ) T
  · simp only [windowFn, indicator_of_mem hy, norm_exp, Real.exp_le_one_iff]
    simp only [mul_re,ofReal_re,ofReal_im,Complex.I_re,Complex.I_im,add_re,neg_re,zero_mul,
      sub_zero,mul_zero,add_zero]
    nlinarith [mul_nonneg hδ hy.1.le]
  · simp [windowFn,hy]

theorem window_mem (T ν : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : MemLp (windowFn T ν δ) 2 volume := by
  have hm := memLp_indicator_const (μ:=volume) (s:= Ioc (0:ℝ) T) 2 measurableSet_Ioc (1:ℝ) (Or.inr
      (by simp))
  exact hm.mono' (window_meas ..).aestronglyMeasurable (ae_of_all _ (window_norm T ν hδ))

def window (T ν δ : ℝ) (hδ : 0 ≤ δ) : LogSpace := (window_mem T ν hδ).toLp _

private theorem truncate_initial (T ν δ : ℝ) (hδ : 0 < δ) :
    truncate T (initialL2 ν δ hδ) = window T ν δ hδ.le := by
  apply Lp.ext
  filter_upwards [truncate_rep T (initialL2 ν δ hδ),(initial_memLp ν δ hδ).coeFn_toLp,
    (window_mem T ν hδ.le).coeFn_toLp] with y ht hi hw
  change initialL2 ν δ hδ y = _ at hi
  change window T ν δ hδ.le y = _ at hw
  rw [ht,hw]
  by_cases hy : y ≤ T <;> by_cases hpos : 0 < y <;> simp [initial,hi,windowFn,hy,hpos,mem_Iic,
      mem_Ioi,mem_Ioc]

theorem window_converges {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T ν : ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hz : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => window T ν (d i) (hd i).le) l (𝓝 (window T ν 0 le_rfl)) := by
  let B := (Ioc (0:ℝ) T).indicator (fun _ : ℝ => (1:ℝ))
  have hB : Integrable B := (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const
      (by simp))
  have ht : Tendsto (fun i => ∫ y : ℝ, ‖windowFn T ν (d i) y-windowFn T ν 0 y‖^2) l
      (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => 4 * B y)
    · exact .of_forall fun i => (((window_meas ..).sub (window_meas ..)).norm.pow_const
        2).aestronglyMeasurable
    · apply Eventually.of_forall; intro i; apply ae_of_all; intro y
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      by_cases h : y ∈ Ioc (0:ℝ) T
      · have h1 := window_norm T ν (hd i).le y
        have h2 := window_norm T ν (δ:=0) le_rfl y
        simp [h,B] at h1 h2 ⊢
        have hs := norm_sub_le (windowFn T ν (d i) y) (windowFn T ν 0 y)
        nlinarith [sq_nonneg (‖windowFn T ν (d i) y-windowFn T ν 0 y‖-2),
          mul_nonneg (sub_nonneg.mpr (show ‖windowFn T ν (d i) y-windowFn T ν 0 y‖ ≤ 2 by linarith))
            (add_nonneg (norm_nonneg (windowFn T ν (d i) y-windowFn T ν 0 y)) (show (0:ℝ) ≤ 2
                by norm_num))]
      · simp [windowFn,h,B]
    · exact hB.const_mul 4
    · apply ae_of_all; intro y
      have hc : Continuous (fun δ => windowFn T ν δ y) := by
        by_cases h : y ∈ Ioc (0:ℝ) T
        · simp only [windowFn, h, indicator_of_mem]
          fun_prop
        · simp only [windowFn, h, not_false_eq_true, indicator_of_notMem]
          fun_prop
      simpa using (((hc.continuousAt.tendsto.comp hz).sub_const (windowFn T ν 0 y)).norm.pow 2)
  simp only [integral_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e (i : ι) : ‖window T ν (d i) (hd i).le-window T ν 0 le_rfl‖^2 =
      ∫ y : ℝ, ‖windowFn T ν (d i) y-windowFn T ν 0 y‖^2 := by
    rw [FourierBridge.L2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (window T ν (d i) (hd i).le) (window T ν 0 le_rfl),
      (window_mem T ν (hd i).le).coeFn_toLp,(window_mem T ν (δ:=0) le_rfl).coeFn_toLp] with y h a b
    change window T ν (d i) (hd i).le y = _ at a; change window T ν 0 le_rfl y = _ at b
    rw [h]; change ‖window T ν (d i) (hd i).le y-window T ν 0 le_rfl y‖^2 = _; rw [a,b]
  simp_rw [←e] at ht
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp ht)

def limitPacket (T ν : ℝ) : LogSpace :=
  V.symm (v ν • window T ν 0 le_rfl + truncate T (regular ν 0))

/-- Every normal Abel approach yields the same strong cut limit. -/
theorem normal_abel_cut {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T ν : ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hz : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => V.symm (truncate T (V (initialL2 ν (d i) (hd i))))) l (𝓝 (limitPacket T ν))
        := by
  unfold limitPacket
  apply V.symm.continuous.continuousAt.tendsto.comp
  simp_rw [V_initialL2, map_add, map_smul,truncate_initial]
  exact ((window_converges T ν d hd hz).const_smul (v ν)).add
    ((truncate T).continuous.continuousAt.tendsto.comp ((regular_limit ν).comp hz))

end
end ArithmeticHeight.AbelPacket
