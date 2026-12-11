import BalancedNymanPositive.Statement

/-!
# The dual inequality of the item

Logarithmic coordinate `y = log t` for the item's variable `t >= 1`, the full-line coordinate
`x = e^{-y}` of the dilates `{theta/x}`, `theta = 1/a`. With the unitary
`U f(y) = e^{-y/2} f(e^{-y})`:

* `chiR = U 1_(0,1) = e^{-y/2} 1_(y>0)`, `etaR = U(x^{-1} 1_(x>1)) = e^{y/2} 1_(y<0)`;
* `dilR a = U {1/(a x)} = e^{-y/2} {e^y/a}`;
* `posG = e^{-y/2} q_alpha(e^y) 1_(y>=0)`, the item's residual in this coordinate.

`pair_posG` (Fubini over `alpha`): if `v` annihilates every `dilR a`, `a in [1,N]`, then
`<posG, v> = <chiR + etaR, v>` for every balanced `alpha` on `[1,N]`; it uses the balance
`int a^{-1} d alpha = 1` on `y < 0`, where `{e^y/a} = e^y/a`.

`energy_eq`: `E(alpha) = int posG^2` (substitution `t = e^y`).

`dual_signed`, `dual_pos`: `P(v)^2 <= E(alpha) ||v||^2`, and for admissible `alpha`
(`q_alpha >= 0`) `P(v) <= sqrt(E(alpha)) ||v_+||`.
-/

set_option autoImplicit false

namespace BalancedNymanPositive
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

/-- Real `L^2(R)`. -/
abbrev LogR := Lp ℝ 2 (volume : Measure ℝ)

/-- The majorant `e^{-|y|/2}`. -/
def envR (y : ℝ) : ℝ := Real.exp (-(1/2) * |y|)

/-- `U 1_(0,1)`. -/
def chiR (y : ℝ) : ℝ := (Ioi 0).indicator (fun y => Real.exp (-(1/2) * y)) y

/-- `U (x^{-1} 1_(x>1))`. -/
def etaR (y : ℝ) : ℝ := (Iio 0).indicator (fun y => Real.exp ((1/2) * y)) y

/-- `U {1/(a x)}`, written as the copied logarithmic map writes it. -/
def dilR (a y : ℝ) : ℝ := Real.exp (-(1/2) * y) * Int.fract (a⁻¹ / Real.exp (-y))

/-- The item's residual in the logarithmic coordinate. -/
def posG (μp μn : Measure ℝ) (y : ℝ) : ℝ :=
  (Ici 0).indicator (fun y => Real.exp (-(1/2) * y) * residual μp μn (Real.exp y)) y

/-- The dilation side `e^{-y/2} int {e^y/a} d alpha(a)`. -/
def sideD (μp μn : Measure ℝ) (y : ℝ) : ℝ :=
  Real.exp (-(1/2) * y) * ((∫ a, Int.fract (a⁻¹ / Real.exp (-y)) ∂μp) -
    ∫ a, Int.fract (a⁻¹ / Real.exp (-y)) ∂μn)

/-! ## Square integrability -/

theorem envR_continuous : Continuous envR := by unfold envR; fun_prop

theorem envR_nonneg (y : ℝ) : 0 ≤ envR y := (Real.exp_pos _).le

theorem envR_memLp : MemLp envR 2 volume := by
  refine (memLp_two_iff_integrable_sq envR_continuous.aestronglyMeasurable).mpr ?_
  have e : ∀ y, envR y ^ 2 = Real.exp (-|y|) := fun y => by
    rw [envR, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [e]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_Iic 0).congr_fun (fun y hy => ?_) measurableSet_Iic
    simp [abs_of_nonpos (show y ≤ 0 from hy)]
  · refine (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0).congr_fun
      (fun y hy => ?_) measurableSet_Ioi
    simp [abs_of_pos (show 0 < y from hy)]

theorem chiR_le (y : ℝ) : |chiR y| ≤ envR y := by
  unfold chiR envR
  by_cases h : y ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem h, abs_of_pos (Real.exp_pos _), abs_of_pos (show 0 < y from h)]
  · rw [indicator_of_notMem h, abs_zero]; exact (Real.exp_pos _).le

theorem etaR_le (y : ℝ) : |etaR y| ≤ envR y := by
  unfold etaR envR
  by_cases h : y ∈ Iio (0:ℝ)
  · rw [indicator_of_mem h, abs_of_pos (Real.exp_pos _), abs_of_neg (show y < 0 from h)]
    ring_nf; rfl
  · rw [indicator_of_notMem h, abs_zero]; exact (Real.exp_pos _).le

theorem dilR_le {a : ℝ} (ha : 1 ≤ a) (y : ℝ) : |dilR a y| ≤ envR y := by
  unfold dilR envR
  have hf0 := Int.fract_nonneg (a⁻¹ / Real.exp (-y))
  have hf1 := Int.fract_lt_one (a⁻¹ / Real.exp (-y))
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hf0]
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hf1.le
  · have hx : a⁻¹ / Real.exp (-y) = a⁻¹ * Real.exp y := by
      rw [Real.exp_neg, div_inv_eq_mul]
    have ha0 : 0 < a⁻¹ := inv_pos.mpr (by linarith)
    have ha1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
    have he1 : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy
    have hfr : Int.fract (a⁻¹ / Real.exp (-y)) = a⁻¹ * Real.exp y := by
      rw [hx, Int.fract_eq_self]
      exact ⟨by positivity, by nlinarith [Real.exp_pos y]⟩
    rw [hfr, abs_of_neg hy]
    calc Real.exp (-(1/2) * y) * (a⁻¹ * Real.exp y)
        ≤ Real.exp (-(1/2) * y) * Real.exp y :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le ha1)
            (Real.exp_pos _).le
      _ = Real.exp (-(1/2) * -y) := by rw [← Real.exp_add]; ring_nf

private theorem memLp_of_env {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (h : ∀ y, |f y| ≤ C * envR y) : MemLp f 2 volume := by
  refine (envR_memLp.const_mul C).of_le hf (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (h y).trans (le_abs_self _)

theorem chiR_memLp : MemLp chiR 2 volume :=
  memLp_of_env (((by fun_prop : Measurable fun y : ℝ => Real.exp (-(1/2) * y)).indicator
    measurableSet_Ioi).aestronglyMeasurable) (C := 1) (fun y => by rw [one_mul]; exact chiR_le y)

theorem etaR_memLp : MemLp etaR 2 volume :=
  memLp_of_env (((by fun_prop : Measurable fun y : ℝ => Real.exp ((1/2) * y)).indicator
    measurableSet_Iio).aestronglyMeasurable) (C := 1) (fun y => by rw [one_mul]; exact etaR_le y)

theorem dilR_measurable : Measurable (Function.uncurry dilR) := by
  unfold Function.uncurry dilR
  exact (by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (-(1/2) * p.2)).mul
    (measurable_fract.comp (by fun_prop))

theorem dilR_memLp {a : ℝ} (ha : 1 ≤ a) : MemLp (dilR a) 2 volume :=
  memLp_of_env ((dilR_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (C := 1) (fun y => by rw [one_mul]; exact dilR_le ha y)

/-- `L^2 x L^2 -> L^1`. -/
theorem integrable_mul_of_memLp {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun y => f y * g y) := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine h.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
  rw [h1, h2]
  simp [mul_comm]

private theorem residual_abs_le (μp μn : Measure ℝ) [IsFiniteMeasure μp] [IsFiniteMeasure μn]
    (t : ℝ) : |residual μp μn t| ≤ 1 + μp.real univ + μn.real univ := by
  have hb : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], |∫ a, Int.fract (t / a) ∂μ| ≤ μ.real univ := by
    intro μ _
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun a => Int.fract (t / a))
      (C := 1) (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le)
    rwa [one_mul, Real.norm_eq_abs] at h
  unfold residual
  have h1 := abs_le.mp (hb μp)
  have h2 := abs_le.mp (hb μn)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem residual_measurable (μp μn : Measure ℝ) [SFinite μp] [SFinite μn] :
    Measurable (residual μp μn) := by
  unfold residual
  have hm : ∀ (μ : Measure ℝ) [SFinite μ], Measurable fun t => ∫ a, Int.fract (t / a) ∂μ :=
    fun μ _ =>
    (measurable_fract.comp (measurable_fst.div measurable_snd)).stronglyMeasurable
      |>.integral_prod_right'
      |>.measurable
  exact measurable_const.sub ((hm μp).sub (hm μn))

theorem posG_memLp {N : ℝ} {μp μn : Measure ℝ} (hB : Balanced N μp μn) :
    MemLp (posG μp μn) 2 volume := by
  have := hB.finite_pos; have := hB.finite_neg
  refine memLp_of_env ?_ (C := 1 + μp.real univ + μn.real univ) (fun y => ?_)
  · exact (((by fun_prop : Measurable fun y : ℝ => Real.exp (-(1/2) * y)).mul
      ((residual_measurable μp μn).comp Real.measurable_exp)).indicator
        measurableSet_Ici).aestronglyMeasurable
  · unfold posG envR
    by_cases h : y ∈ Ici (0:ℝ)
    · rw [indicator_of_mem h, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (show 0 ≤ y from h), mul_comm]
      exact mul_le_mul_of_nonneg_right (residual_abs_le μp μn _) (Real.exp_pos _).le
    · rw [indicator_of_notMem h, abs_zero]
      have := residual_abs_le μp μn 0
      exact mul_nonneg ((abs_nonneg _).trans this) (Real.exp_pos _).le

/-! ## The energy in the logarithmic coordinate -/

theorem energy_eq {N : ℝ} {μp μn : Measure ℝ} (hB : Balanced N μp μn) :
    energy μp μn = ENNReal.ofReal (∫ y, posG μp μn y ^ 2) := by
  have hint : Integrable (fun y => posG μp μn y ^ 2) := (posG_memLp hB).integrable_sq
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => sq_nonneg _)]
  unfold energy
  have him : Real.exp '' Ici 0 = Ici 1 := by rw [Real.image_exp_Ici, Real.exp_zero]
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun y => ?_
  unfold posG
  by_cases h : y ∈ Ici (0:ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [abs_of_pos (Real.exp_pos _), mul_pow]
    have e : Real.exp (-(1/2) * y) ^ 2 = (Real.exp y)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [e]
    field_simp
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

/-! ## Fubini over the measure -/

private theorem fract_neg_side {a y : ℝ} (ha : 1 ≤ a) (hy : y < 0) :
    Int.fract (a⁻¹ / Real.exp (-y)) = a⁻¹ * Real.exp y := by
  have hx : a⁻¹ / Real.exp (-y) = a⁻¹ * Real.exp y := by rw [Real.exp_neg, div_inv_eq_mul]
  have ha0 : 0 < a⁻¹ := inv_pos.mpr (by linarith)
  have ha1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have he1 : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy
  rw [hx, Int.fract_eq_self]
  exact ⟨by positivity, by nlinarith [Real.exp_pos y]⟩

/-- Pointwise decomposition `posG = chiR + etaR - sideD` off `y = 0`. -/
theorem posG_decomp {N : ℝ} {μp μn : Measure ℝ} (hB : Balanced N μp μn) {y : ℝ} (hy : y ≠ 0) :
    posG μp μn y = chiR y + etaR y - sideD μp μn y := by
  have hp : ∀ᵐ a ∂μp, a ∈ Icc 1 N := mem_ae_iff.mpr hB.support_pos
  have hn : ∀ᵐ a ∂μn, a ∈ Icc 1 N := mem_ae_iff.mpr hB.support_neg
  rcases lt_or_gt_of_ne hy with hy | hy
  · have h1 : y ∉ Ici (0:ℝ) := fun h => absurd (show (0:ℝ) ≤ y from h) (not_le.mpr hy)
    have h2 : y ∉ Ioi (0:ℝ) := fun h => absurd (show (0:ℝ) < y from h) (not_lt.mpr hy.le)
    have h3 : y ∈ Iio (0:ℝ) := hy
    have hint : ∀ (μ : Measure ℝ), (∀ᵐ a ∂μ, a ∈ Icc 1 N) →
        (∫ a, Int.fract (a⁻¹ / Real.exp (-y)) ∂μ) = (∫ a, a⁻¹ ∂μ) * Real.exp y := by
      intro μ hμ
      rw [← integral_mul_const]
      refine integral_congr_ae (hμ.mono fun a ha => ?_)
      exact fract_neg_side ha.1 hy
    simp only [posG, chiR, etaR, sideD, indicator_of_notMem h1, indicator_of_notMem h2,
      indicator_of_mem h3]
    rw [hint μp hp, hint μn hn, ← sub_mul, hB.balance, one_mul, ← Real.exp_add]
    ring_nf
  · have h1 : y ∈ Ici (0:ℝ) := hy.le
    have h2 : y ∈ Ioi (0:ℝ) := hy
    have h3 : y ∉ Iio (0:ℝ) := fun h => absurd (show y < 0 from h) (not_lt.mpr hy.le)
    have e : ∀ a : ℝ, a⁻¹ / Real.exp (-y) = Real.exp y / a := fun a => by
      rw [Real.exp_neg, div_inv_eq_mul, inv_mul_eq_div]
    simp only [posG, chiR, etaR, sideD, indicator_of_mem h1, indicator_of_mem h2,
      indicator_of_notMem h3, residual, e]
    ring

/-- The dilation side pairs to zero with an annihilating test. -/
theorem sideD_pair {N : ℝ} {μp μn : Measure ℝ} (hB : Balanced N μp μn) (v : LogR)
    (hann : ∀ a ∈ Icc 1 N, ∫ y, dilR a y * v y = 0) :
    Integrable (fun y => sideD μp μn y * v y) ∧ ∫ y, sideD μp μn y * v y = 0 := by
  have := hB.finite_pos; have := hB.finite_neg
  have hp : ∀ᵐ a ∂μp, a ∈ Icc 1 N := mem_ae_iff.mpr hB.support_pos
  have hn : ∀ᵐ a ∂μn, a ∈ Icc 1 N := mem_ae_iff.mpr hB.support_neg
  set f : ℝ → ℝ → ℝ := fun y a => dilR a y * v y
  have hev : Integrable (fun y => envR y * v y) :=
    integrable_mul_of_memLp envR_memLp (Lp.memLp v)
  have hfi : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ a ∂μ, a ∈ Icc 1 N) →
      Integrable (Function.uncurry f) (volume.prod μ) := by
    intro μ _ hμ
    have hmaj : Integrable (fun p : ℝ × ℝ => envR p.1 * v p.1) (volume.prod μ) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hev).comp_fst μ)
    refine hmaj.norm.mono' ?_ ?_
    · exact (dilR_measurable.comp measurable_swap).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v).comp_fst
    · have hs : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μ), p.2 ∈ Icc 1 N :=
        (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := μ)).ae hμ
      filter_upwards [hs] with p hp2
      simp only [Function.uncurry, f, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (envR_nonneg _)]
      exact mul_le_mul_of_nonneg_right (dilR_le hp2.1 _) (abs_nonneg _)
  have hzero : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ a ∂μ, a ∈ Icc 1 N) →
      ∫ y, (∫ a, f y a ∂μ) = 0 := by
    intro μ _ hμ
    rw [integral_integral_swap (hfi μ hμ)]
    refine integral_eq_zero_of_ae (hμ.mono fun a ha => ?_)
    exact hann a ha
  have hrep : ∀ (μ : Measure ℝ) (y : ℝ), (∫ a, f y a ∂μ) =
      Real.exp (-(1/2) * y) * (∫ a, Int.fract (a⁻¹ / Real.exp (-y)) ∂μ) * v y := by
    intro μ y
    simp only [f, dilR]
    rw [integral_mul_const, integral_const_mul]
  have he : (fun y => sideD μp μn y * v y) =
      fun y => (∫ a, f y a ∂μp) - ∫ a, f y a ∂μn := by
    funext y; rw [hrep, hrep, sideD]; ring
  have ip : Integrable (fun y => ∫ a, f y a ∂μp) := (hfi μp hp).integral_prod_left
  have inn : Integrable (fun y => ∫ a, f y a ∂μn) := (hfi μn hn).integral_prod_left
  rw [he]
  refine ⟨ip.sub inn, ?_⟩
  rw [integral_sub ip inn, hzero μp hp, hzero μn hn, sub_zero]

/-- Assembled: `<posG, v> = <chiR + etaR, v>`. -/
theorem pair_posG {N : ℝ} {μp μn : Measure ℝ} (hB : Balanced N μp μn) (v : LogR)
    (hann : ∀ a ∈ Icc 1 N, ∫ y, dilR a y * v y = 0) :
    ∫ y, posG μp μn y * v y = ∫ y, (chiR y + etaR y) * v y := by
  obtain ⟨hDi, hD0⟩ := sideD_pair hB v hann
  have hc := integrable_mul_of_memLp chiR_memLp (Lp.memLp v)
  have he := integrable_mul_of_memLp etaR_memLp (Lp.memLp v)
  have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by
    have : ({0}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
    exact this
  have hae : (fun y => posG μp μn y * v y) =ᵐ[volume]
      fun y => (chiR y * v y + etaR y * v y) - sideD μp μn y * v y := by
    filter_upwards [h0] with y hy
    rw [posG_decomp hB hy]; ring
  have hce : Integrable (fun y => chiR y * v y + etaR y * v y) := hc.add he
  rw [integral_congr_ae hae, integral_sub hce hDi, hD0, sub_zero, integral_add hc he,
    ← integral_add hc he]
  congr 1; funext y; ring

/-! ## The dual inequality -/

/-- `P(v) = <chiR + etaR, v>`. -/
def pairP (v : LogR) : ℝ := ∫ y, (chiR y + etaR y) * v y

theorem posG_nonneg {N : ℝ} {μp μn : Measure ℝ} (hA : Admissible N μp μn) (y : ℝ) :
    0 ≤ posG μp μn y := by
  unfold posG
  by_cases h : y ∈ Ici (0:ℝ)
  · rw [indicator_of_mem h]
    exact mul_nonneg (Real.exp_pos _).le (hA.positive _ (Real.one_le_exp h))
  · rw [indicator_of_notMem h]

theorem inner_toLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) (v : LogR) :
    inner ℝ (hf.toLp f) v = ∫ y, f y * v y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y h
  rw [h]; simp [mul_comm]

theorem norm_toLp_sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ y, f y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y h
  rw [h, sq]

/-- Without positivity: `P(v)^2 <= E ||v||^2`. -/
theorem dual_signed {N : ℝ} {μp μn : Measure ℝ} (hB : Balanced N μp μn) (v : LogR)
    (hann : ∀ a ∈ Icc 1 N, ∫ y, dilR a y * v y = 0) :
    pairP v ^ 2 ≤ (∫ y, posG μp μn y ^ 2) * ‖v‖ ^ 2 := by
  have hG := posG_memLp hB
  have h := real_inner_le_norm (hG.toLp _) v
  have habs := abs_real_inner_le_norm (hG.toLp _) v
  rw [inner_toLp, pair_posG hB v hann] at habs
  rw [← norm_toLp_sq hG, ← mul_pow]
  exact sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)

/-- With positivity: `P(v) <= sqrt(E) ||v_+||`, squared. -/
theorem dual_pos {N : ℝ} {μp μn : Measure ℝ} (hA : Admissible N μp μn) (v : LogR)
    (hann : ∀ a ∈ Icc 1 N, ∫ y, dilR a y * v y = 0) (hP : 0 < pairP v) :
    pairP v ^ 2 ≤ (∫ y, posG μp μn y ^ 2) * ‖Lp.posPart v‖ ^ 2 := by
  have hG := posG_memLp hA.balanced
  have h1 : pairP v ≤ inner ℝ (hG.toLp _) (Lp.posPart v) := by
    rw [pairP, ← pair_posG hA.balanced v hann, ← inner_toLp hG, L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ v)
      (L2.integrable_inner (𝕜 := ℝ) _ (Lp.posPart v))
    filter_upwards [hG.coeFn_toLp, Lp.coeFn_posPart v] with y hy hv
    rw [hy, hv]
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (posG_nonneg hA y)
  have h2 := real_inner_le_norm (hG.toLp _) (Lp.posPart v)
  rw [← norm_toLp_sq hG, ← mul_pow]
  exact pow_le_pow_left₀ hP.le (h1.trans h2) 2

end
end BalancedNymanPositive
