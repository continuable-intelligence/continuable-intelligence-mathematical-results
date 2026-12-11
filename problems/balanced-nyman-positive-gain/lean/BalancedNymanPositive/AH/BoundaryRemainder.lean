import BalancedNymanPositive.AH.CriticalSymbols
import BalancedNymanPositive.AH.FourierBridge

/-! Boundary regularization for the first (k=0) pole of a translated
one-sided packet. Frequency differences are in angular units. -/
namespace ArithmeticHeight.BoundaryRemainder
open MeasureTheory Set Filter Complex Topology Asymptotics
open PacketLocalization (LogSpace)
noncomputable section

def quotient (b : ℝ → ℂ) (δ x : ℝ) : ℂ :=
  (b x - b 0) / ((δ : ℂ) + (x : ℂ)*I)

private theorem quotient_bound {b : ℝ → ℂ} {δ x : ℝ} (hx : x ≠ 0) :
    ‖quotient b δ x‖ ≤ ‖b x - b 0‖ / |x| := by
  rw [quotient,norm_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr hx)
  simpa using (Complex.abs_im_le_norm ((δ:ℂ) + (x:ℂ)*I))

private def bound (L C r x : ℝ) : ℝ :=
  (Icc (-r) r).indicator (fun _ => L^2) x + (2*C)^2 * (1 + r⁻¹^2) * (1 + x^2)⁻¹

private theorem bound_integrable (L C r : ℝ) : Integrable (bound L C r) := by
  apply Integrable.add
  · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  · exact integrable_inv_one_add_sq.const_mul _

private theorem bound_nonneg (L C r x : ℝ) : 0 ≤ bound L C r x :=
  add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg L) _) (by positivity)

private theorem dominated (b : ℝ → ℂ) (C L r : ℝ) (hC : ∀ x, ‖b x‖ ≤ C) (_hL : 0 ≤ L)
    (hr : 0 < r) (hd : ∀ x, |x| < r → ‖b x - b 0‖ ≤ L * |x|) (δ x : ℝ) :
    ‖quotient b δ x‖^2 ≤ bound L C r x := by
  by_cases hz : x = 0
  · subst x; simpa [quotient] using bound_nonneg L C r 0
  have hx := abs_pos.mpr hz
  have hq := quotient_bound (b:=b) (δ:=δ) hz
  by_cases hin : |x| < r
  · have h₁ : ‖quotient b δ x‖ ≤ L := hq.trans ((div_le_iff₀ hx).mpr (hd x hin))
    have hs : x ∈ Icc (-r) r := abs_le.mp hin.le
    rw [bound,indicator_of_mem hs]
    apply (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    apply le_add_of_nonneg_right
    positivity
  · have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hb : ‖quotient b δ x‖ ≤ (2*C)/|x| := hq.trans
      (div_le_div_of_nonneg_right (by linarith [norm_sub_le (b x) (b 0),hC x,hC 0]) hx.le)
    have hs : x^2 ≥ r^2 := by simpa using pow_le_pow_left₀ hr.le (not_lt.mp hin) 2
    have hratio : 1 ≤ r⁻¹^2 * x^2 := by
      rw [inv_pow, ← div_eq_inv_mul]
      exact (one_le_div (sq_pos_of_pos hr)).mpr hs
    rw [bound]
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    apply le_trans _ (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => sq_nonneg L) _))
    rw [div_pow, sq_abs, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_ne_zero hz) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (2*C)) (sub_nonneg.mpr hratio)]

private theorem quotient_measurable (b : ℝ → ℂ) (hb : Measurable b) (δ : ℝ) : Measurable
    (quotient b δ) :=
  (hb.sub measurable_const).div (measurable_const.add (Complex.measurable_ofReal.mul_const _))

private theorem tendsto_quotient (b : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun δ : ℝ => quotient b δ x) (𝓝 0) (𝓝 (quotient b 0 x)) := by
  apply ContinuousAt.tendsto
  unfold quotient
  fun_prop (disch := simp [hx])

/-- One integrable majorant controls the actual squared norm of every
regularized divided difference, including the limit. -/
theorem common_majorant (b : ℝ → ℂ) (hb : DifferentiableAt ℝ b 0) (C : ℝ)
    (hC : ∀ x, ‖b x‖ ≤ C) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ δ x, ‖quotient b δ x‖^2 ≤ B x := by
  obtain ⟨L,hL,h⟩ := hb.isBigO_sub.exists_pos
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp h.bound
  refine ⟨bound L C r,bound_integrable _ _ _,dominated b C L r hC hL.le hr ?_⟩
  intro x hx
  have hx' : x ∈ Metric.ball (0:ℝ) r := by simpa [Real.dist_eq] using hx
  simpa [Real.norm_eq_abs] using hm hx'

/-- Strong L² boundary convergence is quantitative in the norm itself.
No estimate on any derivative of the symbol outside the carrier is required. -/
theorem squared_error_tends_to_zero (b : ℝ → ℂ) (hm : Measurable b) (hb : DifferentiableAt ℝ b 0)
    (C : ℝ) (hC : ∀ x, ‖b x‖ ≤ C) :
    Tendsto (fun δ : ℝ => ∫ x : ℝ, ‖quotient b δ x - quotient b 0 x‖^2) (𝓝 0) (𝓝 0) := by
  obtain ⟨B,hB,hbound⟩ := common_majorant b hb C hC
  have h : Tendsto (fun δ : ℝ => ∫ x : ℝ, ‖quotient b δ x - quotient b 0 x‖^2) (𝓝 0)
      (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4 * B x)
    · exact .of_forall fun δ => (((quotient_measurable b hm δ).sub (quotient_measurable b hm
        0)).norm.pow_const 2).aestronglyMeasurable
    · apply Eventually.of_forall; intro δ; apply ae_of_all; intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (quotient b δ x) (quotient b 0 x)) 2
      nlinarith [hbound δ x, hbound 0 x,sq_nonneg (‖quotient b δ x‖-‖quotient b 0 x‖)]
    · exact hB.const_mul _
    · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
      simpa using (((tendsto_quotient b hx).sub_const (quotient b 0 x)).norm.pow 2)
  simpa only [integral_zero] using h

end
end ArithmeticHeight.BoundaryRemainder
