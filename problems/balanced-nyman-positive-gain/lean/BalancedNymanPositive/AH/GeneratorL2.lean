import BalancedNymanPositive.AH.CompactGenerator

/-! The original compact generator belongs to L² on the positive half-line. -/
namespace ArithmeticHeight.CompactGenerator
open MeasureTheory Set Filter
noncomputable section

private theorem fr_minor {u : ℝ} (hu : 0 < u) : Cutoff.fr u ≤ u ^ (-(1/4):ℝ) := by
  by_cases h : u ≤ 1
  · apply (Cutoff.fr_le_one _).trans
    simpa using (Real.rpow_le_rpow_of_exponent_ge hu h (show -(1/4:ℝ) ≤ 0 by norm_num))
  · apply (Cutoff.fr_le_inv hu).trans
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (not_le.mp h).le (by norm_num)

theorem generator_measurable : Measurable generator := by
  let K := fun (p : ℝ × ℝ) => if p.1 < p.2 then Cutoff.fr p.2 / p.2 else 0
  have hk : Measurable K := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    ((Cutoff.measurable_fr.comp measurable_snd).div measurable_snd) measurable_const
  have hi : Measurable (fun t : ℝ => ∫ u, K (t,u))
      := hk.stronglyMeasurable.integral_prod_right'.measurable
  have eq (t : ℝ) : (∫ u, K (t,u)) = ∫ u in Ioi t, Cutoff.fr u / u :=
    integral_indicator measurableSet_Ioi
  rw [show (fun t : ℝ => ∫ u, K (t,u)) = (fun t : ℝ => ∫ u in Ioi t, Cutoff.fr u / u) from funext
      eq] at hi
  exact hi.sub Cutoff.measurable_fr

theorem raw_bound {t : ℝ} (ht : 0 < t) :
    ‖generator t‖ ≤ 5 * t ^ (-(1/4):ℝ) := by
  have hI : IntegrableOn (fun u : ℝ => u ^ (-(5/4):ℝ)) (Ioi t) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ht
  have hk : ‖∫ u in Ioi t, Cutoff.fr u / u‖ ≤ ∫ u in Ioi t, u ^ (-(5/4):ℝ) := by
    apply norm_integral_le_of_norm_le hI
    filter_upwards [ae_restrict_mem (μ := volume) (s:=Ioi t) measurableSet_Ioi] with u hu
    have hu0 : 0 < u := ht.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Cutoff.fr_nonneg _) hu0.le),
      show -(5/4:ℝ) = -(1/4:ℝ)-1 by ring, Real.rpow_sub hu0, Real.rpow_one]
    exact div_le_div_of_nonneg_right (fr_minor hu0) hu0.le
  rw [integral_Ioi_rpow_of_lt (by norm_num) ht, show -(5/4:ℝ)+1 = -(1/4:ℝ) by norm_num] at hk
  have hf : ‖Cutoff.fr t‖ ≤ t ^ (-(1/4):ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Cutoff.fr_nonneg t)]; exact fr_minor ht
  exact (norm_sub_le _ _).trans (by linarith)

theorem generator_memLp : MemLp generator 2 Cutoff.μ := by
  apply (memLp_two_iff_integrable_sq_norm generator_measurable.aestronglyMeasurable).mpr
  change IntegrableOn _ (Ioi (0:ℝ))
  have hu : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext; simp only [mem_Ioi,mem_union,mem_Ioc]; grind
  rw [hu,integrableOn_union]
  constructor
  · have hr : IntegrableOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine (hr.const_mul 25).mono' (generator_measurable.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have e := pow_le_pow_left₀ (norm_nonneg _) (raw_bound ht.1) 2
    rw [mul_pow, ← Real.rpow_two (t ^ (-(1/4):ℝ)), ← Real.rpow_mul ht.1.le] at e
    norm_num at e
    simpa only [Real.norm_eq_abs, sq_abs] using e
  · have hz : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioi (1:ℝ)) volume := integrable_const_iff.mpr
      (Or.inl rfl)
    exact hz.congr_fun (fun t ht => by simp [vanishes ht]) measurableSet_Ioi

end
end ArithmeticHeight.CompactGenerator
