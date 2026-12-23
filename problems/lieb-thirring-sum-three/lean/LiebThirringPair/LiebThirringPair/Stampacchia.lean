import LiebThirringPair.ChainRule

/-!
# Stampacchia's lemma for `IsWeakPartialDeriv`: the positive part

For `u ∈ H¹(ℝ³)` with weak gradient `G`, the function `u⁺ = max (Re u) 0` lies in `H¹(ℝ³)`
with weak gradient `1_{Re u > 0} · Re G`. The proof passes to the limit in the chain rule
(`isWeakPartialDeriv_comp_re`) along the family
`F_ε(t) = (t + √(t² + ε²) - ε)/2 - (ε/2) arctan (t/ε)`, `ε = 1/(k+1)`, whose derivative
`F_ε'(t) = (1 + t/√(t² + ε²))/2 - ε²/(2(ε² + t²))` lies in `[-1/2, 1]`, vanishes at `0`,
and tends to
`1_{t > 0}` at every `t`, while `F_ε(t) → max t 0`.
-/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff

namespace LiebThirringPair

/-- `Integrable (‖a‖ ‖b‖)` for `a, b ∈ L²`. -/
theorem integrable_norm_mul_norm {a b : E3 → ℂ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    Integrable (fun x => ‖a x‖ * ‖b x‖) volume := by
  refine ⟨ha.aestronglyMeasurable.norm.mul hb.aestronglyMeasurable.norm, ?_⟩
  have h := lintegral_enorm_mul_le_eLpNorm ha.aestronglyMeasurable hb.aestronglyMeasurable
  have e : ∀ x, ‖‖a x‖ * ‖b x‖‖ₑ = ‖a x‖ₑ * ‖b x‖ₑ := fun x => by
    rw [enorm_mul, enorm_norm, enorm_norm]
  change ∫⁻ x, ‖‖a x‖ * ‖b x‖‖ₑ < ⊤
  simp_rw [e]
  exact h.trans_lt (ENNReal.mul_lt_top ha.eLpNorm_lt_top hb.eLpNorm_lt_top)

/-- **Limit form of the chain rule.** If `F k (0) = 0`, `F k` has derivative `F' k`
continuous and
bounded by `M`, `F k → Φ` and `F' k → H` pointwise, then `Φ (Re u)` has weak
partial derivative `H (Re u) · Re g`. -/
theorem isWeakPartialDeriv_comp_re_of_tendsto {u g : E3 → ℂ} {i : Fin 3}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i)
    {F F' : ℕ → ℝ → ℝ} {Φ H : ℝ → ℝ} {M : ℝ}
    (hF : ∀ k t, HasDerivAt (F k) (F' k t) t) (hF'c : ∀ k, Continuous (F' k))
    (hF'b : ∀ k t, |F' k t| ≤ M) (hF0 : ∀ k, F k 0 = 0)
    (hFl : ∀ t, Tendsto (fun k => F k t) atTop (𝓝 (Φ t)))
    (hF'l : ∀ t, Tendsto (fun k => F' k t) atTop (𝓝 (H t))) :
    IsWeakPartialDeriv (fun x => ((Φ (u x).re : ℝ) : ℂ))
      (fun x => ((H (u x).re * (g x).re : ℝ) : ℂ)) i := by
  intro ψ hψd hψc
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF'b 0 0)
  have hW := fun k => isWeakPartialDeriv_comp_re hu hg h (hF k) (hF'c k) (hF'b k) ψ hψd hψc
  set χ : E3 → ℂ := fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) with hχ_def
  have hψcont : Continuous ψ := hψd.continuous
  have hχc : Continuous χ := (hψd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport χ :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) (by simp)
  have hχL : MemLp χ 2 volume := hχc.memLp_of_hasCompactSupport hχs
  have hψL : MemLp ψ 2 volume := hψcont.memLp_of_hasCompactSupport hψc
  have hre : AEMeasurable (fun x => (u x).re) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hu.aestronglyMeasurable).aemeasurable
  have hgre : AEStronglyMeasurable (fun x => (g x).re) volume :=
    Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hFc : ∀ k, Continuous (F k) := fun k =>
    continuous_iff_continuousAt.2 fun t => (hF k t).continuousAt
  have hFb : ∀ k t, ‖F k t‖ ≤ M * ‖t‖ := fun k t => by
    have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := F k)
      (fun x _ => (hF k x).differentiableAt)
      (fun x _ => by rw [(hF k x).deriv, Real.norm_eq_abs]; exact hF'b k x)
      (mem_univ 0) (mem_univ t)
    simpa [hF0 k] using this
  have hreb : ∀ z : ℂ, ‖z.re‖ ≤ ‖z‖ := fun z => by
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z
  -- left side
  have hL : Tendsto (fun k => ∫ x, ((F k (u x).re : ℝ) : ℂ) * χ x) atTop
      (𝓝 (∫ x, ((Φ (u x).re : ℝ) : ℂ) * χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * (‖u x‖ * ‖χ x‖))
      (fun k => ?_) ((integrable_norm_mul_norm hu hχL).const_mul M)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_ofReal.comp ((hFc k).comp Complex.continuous_re)
        ).comp_aestronglyMeasurable hu.aestronglyMeasurable |>.mul hχc.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, ← mul_assoc]
      gcongr
      exact (hFb k _).trans (mul_le_mul_of_nonneg_left (hreb _) hM)
    · exact ((Complex.continuous_ofReal.tendsto _).comp (hFl (u x).re)).mul_const _
  -- right side
  have hR : Tendsto (fun k => ∫ x, ((F' k (u x).re * (g x).re : ℝ) : ℂ) * ψ x) atTop
      (𝓝 (∫ x, ((H (u x).re * (g x).re : ℝ) : ℂ) * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * (‖g x‖ * ‖ψ x‖))
      (fun k => ?_) ((integrable_norm_mul_norm hg hψL).const_mul M)
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_ |>.mul
        hψcont.aestronglyMeasurable
      exact ((hF'c k).comp Complex.continuous_re).comp_aestronglyMeasurable
        hu.aestronglyMeasurable |>.mul hgre
    · rw [norm_mul, Complex.norm_real, norm_mul, ← mul_assoc]
      gcongr
      · rw [Real.norm_eq_abs]
        exact hF'b k _
      · exact hreb _
    · exact ((Complex.continuous_ofReal.tendsto _).comp
        ((hF'l (u x).re).mul_const _)).mul_const _
  exact tendsto_nhds_unique (hL.congr hW) hR.neg

/-- The smoothing family of the positive part. -/
noncomputable def posApprox (ε t : ℝ) : ℝ :=
  (t + Real.sqrt (t ^ 2 + ε ^ 2) - ε) / 2 - ε / 2 * Real.arctan (t / ε)

/-- The derivative of `posApprox ε`. -/
noncomputable def posApprox' (ε t : ℝ) : ℝ :=
  (1 + t / Real.sqrt (t ^ 2 + ε ^ 2)) / 2 - ε ^ 2 / (2 * (ε ^ 2 + t ^ 2))

theorem hasDerivAt_posApprox {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (posApprox ε) (posApprox' ε t) t := by
  have hs : 0 < t ^ 2 + ε ^ 2 := by positivity
  have hsq : Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (ε ^ 2)
  have h2 := h1.sqrt hs.ne'
  have h3 : HasDerivAt (fun t : ℝ => Real.arctan (t / ε)) (1 / (1 + (t / ε) ^ 2) * (1 / ε)) t :=
    ((hasDerivAt_id t).div_const ε).arctan
  have h := ((((hasDerivAt_id t).add h2).sub_const ε).div_const 2).sub (h3.const_mul (ε / 2))
  have hε' : ε ≠ 0 := hε.ne'
  have hd : ε ^ 2 + t ^ 2 ≠ 0 := by positivity
  refine HasDerivAt.congr_deriv (f := posApprox ε) h ?_
  unfold posApprox'
  field_simp

theorem continuous_posApprox' {ε : ℝ} (hε : 0 < ε) : Continuous (posApprox' ε) := by
  have hs : ∀ t : ℝ, Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := fun t =>
    (Real.sqrt_pos.2 (by positivity)).ne'
  unfold posApprox'
  exact ((continuous_const.add (continuous_id.div (by fun_prop) hs)).div_const 2).sub
    (continuous_const.div (by fun_prop) fun t => by positivity)

theorem abs_posApprox'_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |posApprox' ε t| ≤ 1 := by
  have hs : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ha : |t / Real.sqrt (t ^ 2 + ε ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact Real.abs_le_sqrt (by nlinarith)
  have hb0 : 0 ≤ ε ^ 2 / (2 * (ε ^ 2 + t ^ 2)) := by positivity
  have hb1 : ε ^ 2 / (2 * (ε ^ 2 + t ^ 2)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have ha' := abs_le.1 ha
  unfold posApprox'
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem posApprox_zero {ε : ℝ} (hε : 0 < ε) : posApprox ε 0 = 0 := by
  simp [posApprox, Real.sqrt_sq hε.le]

theorem tendsto_posApprox (t : ℝ) :
    Tendsto (fun k : ℕ => posApprox (1 / ((k : ℝ) + 1)) t) atTop (𝓝 (max t 0)) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun k : ℕ => (t + Real.sqrt (t ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
      - 1 / ((k : ℝ) + 1)) / 2) atTop (𝓝 ((t + Real.sqrt (t ^ 2 + 0 ^ 2) - 0) / 2)) := by
    have hc : Continuous fun ε : ℝ => (t + Real.sqrt (t ^ 2 + ε ^ 2) - ε) / 2 := by fun_prop
    exact (hc.tendsto 0).comp hε
  have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) / 2 * Real.arctan (t / (1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ => 1 / ((k : ℝ) + 1) / 2 * (Real.pi / 2))
      (fun k => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    · simpa using ((hε.div_const 2).mul_const (Real.pi / 2))
  have hv : (t + Real.sqrt (t ^ 2 + 0 ^ 2) - 0) / 2 - 0 = max t 0 := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, sub_zero, sub_zero]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_left ht]
      ring
    · rw [abs_of_nonpos ht, max_eq_right ht]
      ring
  rw [← hv]
  exact h1.sub h2

theorem tendsto_posApprox' (t : ℝ) :
    Tendsto (fun k : ℕ => posApprox' (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases eq_or_ne t 0 with rfl | ht
  · have hz : ∀ k : ℕ, posApprox' (1 / ((k : ℝ) + 1)) 0 = 0 := fun k => by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp only [posApprox']
      field_simp
      ring
    simp only [hz, lt_irrefl, if_false]
    exact tendsto_const_nhds
  · have ht2 : 0 < t ^ 2 := by positivity
    have hc : Continuous fun ε : ℝ => posApprox' ε t := by
      have hs : ∀ ε : ℝ, Real.sqrt (t ^ 2 + ε ^ 2) ≠ 0 := fun ε =>
        (Real.sqrt_pos.2 (by positivity)).ne'
      unfold posApprox'
      exact ((continuous_const.add (continuous_const.div (by fun_prop) hs)).div_const 2).sub
        ((continuous_pow 2).div (by fun_prop) fun ε => by positivity)
    have h := (hc.tendsto 0).comp hε
    have hv : posApprox' 0 t = if 0 < t then 1 else 0 := by
      simp only [posApprox']
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, zero_div, sub_zero]
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · rw [abs_of_neg hneg, if_neg (not_lt.2 hneg.le), div_neg, div_self ht]
        ring
      · rw [abs_of_pos hpos, if_pos hpos, div_self ht]
        ring
    rw [← hv]
    exact h

/-- **Stampacchia, weak-derivative form.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`, the
weak partial derivative of `max (Re u) 0` is `1_{Re u > 0} · Re g`. -/
theorem isWeakPartialDeriv_posPart {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x => ((max (u x).re 0 : ℝ) : ℂ))
      (fun x => (((if 0 < (u x).re then 1 else 0) * (g x).re : ℝ) : ℂ)) i :=
  isWeakPartialDeriv_comp_re_of_tendsto hu hg h (M := 1)
    (F := fun k => posApprox (1 / ((k : ℝ) + 1))) (F' := fun k => posApprox' (1 / ((k : ℝ) + 1)))
    (fun k t => hasDerivAt_posApprox (by positivity) t)
    (fun k => continuous_posApprox' (by positivity))
    (fun k t => abs_posApprox'_le (by positivity) t)
    (fun k => posApprox_zero (by positivity)) tendsto_posApprox tendsto_posApprox'

/-- **Stampacchia, `H¹` form.** For `u ∈ H¹(ℝ³)` with weak gradient `G`,
`u⁺ = max (Re u) 0 ∈ H¹(ℝ³)`
with weak gradient `1_{Re u > 0} · Re G`. -/
theorem isH1_posPart {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => ((max (u x).re 0 : ℝ) : ℂ))
      (fun i x => (((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) := by
  have hind : Measurable fun t : ℝ => if 0 < t then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hre : AEMeasurable (fun x => (u x).re) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).aemeasurable
  refine ⟨?_, fun i => ⟨?_, isWeakPartialDeriv_posPart hu.1 (hu.2 i).1 (hu.2 i).2⟩⟩
  · refine hu.1.of_le ((Complex.continuous_ofReal.comp (Complex.continuous_re.max
      continuous_const)).comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  · refine (hu.2 i).1.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hind.comp_aemeasurable hre).aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable (hu.2 i).1.aestronglyMeasurable)))
      (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs
    · rw [abs_one, one_mul]
      exact Complex.abs_re_le_norm _
    · rw [abs_zero, zero_mul]
      exact norm_nonneg _

end LiebThirringPair
