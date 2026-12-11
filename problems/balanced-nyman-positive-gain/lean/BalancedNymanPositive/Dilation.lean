import BalancedNymanPositive.AH.JetGrid

/-!
# Exact orthogonality to the continuum of dilations

For every real `theta in (0,1]` the dilate `t ↦ {theta/t}` lies in `L^2(0,inf)`, its unitary
logarithmic image is the shift of the image of `{1/t}` by `log theta` (scaled by
`theta^{1/2}`), and every arithmetic jet test of the reciprocal-integer construction with
cutoff `T >= -log theta` is orthogonal to it. The integer grid `theta = 1/n` is the case of the
copied construction; here `theta` is an arbitrary real number, as the item's class requires
(see the note).
-/

set_option autoImplicit false

namespace BalancedNymanPositive
open MeasureTheory Complex Set Filter
open ArithmeticHeight.CriticalSymbols ArithmeticHeight.CompactGenerator
  ArithmeticHeight.LogCoordinate ArithmeticHeight.AbelPacket
open scoped ComplexConjugate ComplexInnerProductSpace
open ArithmeticHeight.PacketLocalization (LogSpace)
noncomputable section

/-- The real dilate `t ↦ {theta/t}`. -/
def dilFn (θ : ℝ) (t : ℝ) : ℝ := Int.fract (θ / t)

theorem dil_memLp {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    MemLp (dilFn θ) 2 ArithmeticHeight.Cutoff.μ := by
  have hm : Measurable (dilFn θ) := measurable_fract.comp (measurable_const.div measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  change IntegrableOn (fun t => dilFn θ t ^ 2) (Ioi 0)
  have hu : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext; simp only [mem_Ioi, mem_union, mem_Ioc]; grind
  rw [hu, integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
    refine hi.mono' ((hm.pow_const 2).aestronglyMeasurable) (ae_of_all _ (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h₁ := Int.fract_nonneg (θ / t)
    have h₂ := Int.fract_lt_one (θ / t)
    dsimp [dilFn]
    nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂.le)]
  · have hi : IntegrableOn (fun t : ℝ => θ ^ 2 * t ^ (-2 : ℝ)) (Ioi 1)
      := (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (c := 1)
      (by norm_num) (by norm_num)).const_mul (θ ^ 2)
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : 1 < t := ht
    have hh : 0 ≤ θ / t := div_nonneg hθ.le (by linarith)
    have hh' : θ / t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hr : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith)]
      norm_cast
    change θ ^ 2 * t ^ (-2 : ℝ) = dilFn θ t ^ 2
    rw [dilFn, Int.fract_eq_self.mpr ⟨hh,hh'⟩, hr, div_pow, div_eq_mul_inv]

/-- The complex dilate. -/
def dilRaw (θ : ℝ) (t : ℝ) : ℂ := dilFn θ t

theorem dilMem {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    MemLp (dilRaw θ) 2 ArithmeticHeight.Cutoff.μ :=
  Complex.ofRealCLM.comp_memLp' (dil_memLp hθ hθ1)

/-- The logarithmic image of a real dilate is a scaled shift of the image of `{1/t}`. -/
theorem dil_shift {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    logarithmic (dilMem hθ hθ1) = (Real.exp (Real.log θ / 2) : ℂ) •
      shift (Real.log θ) logFr := by
  let h := Real.log θ
  have hs : ((memLp_lg rawFr_memLp).comp_measurePreserving (measurePreserving_add_right volume
      h)).toLp _ =
      shift h logFr := Lp.toLp_compMeasurePreserving (memLp_lg rawFr_memLp)
          (measurePreserving_add_right volume h)
  rw [←hs]
  apply Lp.ext
  filter_upwards [(memLp_lg (dilMem hθ hθ1)).coeFn_toLp,
    Lp.coeFn_smul (↑(Real.exp (h/2)):ℂ) (((memLp_lg rawFr_memLp).comp_measurePreserving
      (measurePreserving_add_right volume h)).toLp _),
    ((memLp_lg rawFr_memLp).comp_measurePreserving (measurePreserving_add_right volume
        h)).coeFn_toLp] with y ha hb hc
  change logarithmic (dilMem hθ hθ1) y = _ at ha
  rw [ha,hb]
  change lg (dilRaw θ) y = (Real.exp (h/2):ℂ) * _
  rw [hc]
  have e : Real.exp (-(y+h)) = Real.exp (-y)/θ := by
    rw [neg_add,Real.exp_add,Real.exp_neg h,Real.exp_log hθ,div_eq_mul_inv]
  have eg : (Real.exp (-(y+h)))⁻¹ = θ / Real.exp (-y) := by rw [e,inv_div]
  have eq : rawFr (Real.exp (-(y+h))) = dilRaw θ (Real.exp (-y)) := by
    change ((Int.fract ((Real.exp (-(y+h)))⁻¹) : ℝ):ℂ) = ((Int.fract (θ/Real.exp (-y)) : ℝ):ℂ)
    rw [eg]
  simp only [Function.comp_apply,lg,eq,Complex.real_smul]
  rw [←mul_assoc,← Complex.ofReal_mul,←Real.exp_add]
  congr 3; ring

/-- Every arithmetic jet test annihilates every real dilate `{theta/t}` with
`e^{-T} <= theta <= 1`, at every order below the zero multiplicity. -/
theorem arithmeticTest_dilate (T ν θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hT : -Real.log θ ≤ T)
    {m k : ℕ} (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta (coordinate ν)) (hk : k < m) :
    ⟪arithmeticTest T ν k, logarithmic (dilMem hθ hθ1)⟫ = 0 := by
  have h := limitJet_annihilates_dilate T ν θ hθ hθ1 hT hm hk
  have e := W.inner_map_map (limitJet T ν k) (shift (Real.log θ) logA)
  rw [W_shift_logA,inner_neg_right,h] at e
  simp only [arithmeticTest,dil_shift hθ hθ1,inner_smul_left,inner_smul_right,
    neg_eq_zero.mp e,mul_zero]

end
end BalancedNymanPositive
