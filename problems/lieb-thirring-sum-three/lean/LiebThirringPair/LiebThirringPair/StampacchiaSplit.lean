import LiebThirringPair.Stampacchia

/-!
# Stampacchia's lemma for `IsWeakPartialDeriv`: level set, negative part, kinetic split

Three consequences of the limit form of the chain rule
(`isWeakPartialDeriv_comp_re_of_tendsto`):

* **level set.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`,
  `1_{Re u = 0} · Re g = 0` almost everywhere. The family
  `G_ε(t) = ε arctan (t/ε)`, `ε = 1/(k+1)`, has `G_ε(0) = 0`,
  `G_ε' (t) = ε²/(ε² + t²) ∈ [0, 1]`, `G_ε → 0` and `G_ε' → 1_{t = 0}` at every `t`,
  so the zero function has weak partial derivative `1_{Re u = 0} · Re g`; a locally
  integrable function orthogonal to every smooth compactly supported test function vanishes
  almost everywhere (mathlib `ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* **negative part.** `u⁻ = max (-Re u) 0 ∈ H¹(ℝ³)` with weak gradient `-1_{Re u < 0} · Re G`
  (`isH1_posPart` applied to `-u`).
* **kinetic split.** For a real gradient (`Im G = 0`),
  `∫ |∇u|² = ∫ |∇u⁺|² + ∫ |∇u⁻|²`.
-/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff

namespace LiebThirringPair

/-- The smoothing family of the zero function whose derivative tends to `1_{t = 0}`:
`G_ε(t) = ε arctan (t/ε)`. -/
noncomputable def levelApprox (ε t : ℝ) : ℝ :=
  ε * Real.arctan (t / ε)

/-- The derivative of `levelApprox ε`. -/
noncomputable def levelApprox' (ε t : ℝ) : ℝ :=
  ε ^ 2 / (ε ^ 2 + t ^ 2)

theorem hasDerivAt_levelApprox {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (levelApprox ε) (levelApprox' ε t) t := by
  have h3 : HasDerivAt (fun t : ℝ => Real.arctan (t / ε)) (1 / (1 + (t / ε) ^ 2) * (1 / ε)) t :=
    ((hasDerivAt_id t).div_const ε).arctan
  have h := h3.const_mul ε
  have hε' : ε ≠ 0 := hε.ne'
  have hd : ε ^ 2 + t ^ 2 ≠ 0 := by positivity
  refine HasDerivAt.congr_deriv (f := levelApprox ε) h ?_
  unfold levelApprox'
  field_simp

theorem continuous_levelApprox' {ε : ℝ} (hε : 0 < ε) : Continuous (levelApprox' ε) := by
  unfold levelApprox'
  exact continuous_const.div (by fun_prop) fun t => by positivity

theorem abs_levelApprox'_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |levelApprox' ε t| ≤ 1 := by
  unfold levelApprox'
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg t]

theorem levelApprox_zero (ε : ℝ) : levelApprox ε 0 = 0 := by
  simp [levelApprox]

theorem tendsto_levelApprox (t : ℝ) :
    Tendsto (fun k : ℕ => levelApprox (1 / ((k : ℝ) + 1)) t) atTop (𝓝 0) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero_norm (a := fun k : ℕ => 1 / ((k : ℝ) + 1) * (Real.pi / 2))
    (fun k => ?_) ?_
  · rw [levelApprox, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  · simpa using hε.mul_const (Real.pi / 2)

theorem tendsto_levelApprox' (t : ℝ) :
    Tendsto (fun k : ℕ => levelApprox' (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 (if t = 0 then 1 else 0)) := by
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  rcases eq_or_ne t 0 with rfl | ht
  · have hz : ∀ k : ℕ, levelApprox' (1 / ((k : ℝ) + 1)) 0 = 1 := fun k => by
      have hk : (1 / ((k : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      simp only [levelApprox']
      rw [zero_pow two_ne_zero, add_zero, div_self hk]
    simp only [hz, if_true]
    exact tendsto_const_nhds
  · have ht2 : 0 < t ^ 2 := by positivity
    have hc : Continuous fun ε : ℝ => levelApprox' ε t := by
      unfold levelApprox'
      exact (continuous_pow 2).div (by fun_prop) fun ε => by positivity
    have h := (hc.tendsto 0).comp hε
    have hv : levelApprox' 0 t = if t = 0 then 1 else 0 := by
      simp [levelApprox', ht]
    rw [← hv]
    exact h

/-- **Level set, weak-derivative form.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`, the
zero function has weak partial derivative `1_{Re u = 0} · Re g`. -/
theorem isWeakPartialDeriv_zero_levelSet {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun _ => (0 : ℂ))
      (fun x => (((if (u x).re = 0 then 1 else 0) * (g x).re : ℝ) : ℂ)) i := by
  have hW := isWeakPartialDeriv_comp_re_of_tendsto hu hg h (M := 1)
    (F := fun k => levelApprox (1 / ((k : ℝ) + 1)))
    (F' := fun k => levelApprox' (1 / ((k : ℝ) + 1)))
    (Φ := fun _ => 0) (H := fun t => if t = 0 then 1 else 0)
    (fun k t => hasDerivAt_levelApprox (by positivity) t)
    (fun k => continuous_levelApprox' (by positivity))
    (fun k t => abs_levelApprox'_le (by positivity) t)
    (fun k => levelApprox_zero _) tendsto_levelApprox tendsto_levelApprox'
  intro ψ hψd hψc
  simpa only [Complex.ofReal_zero] using hW ψ hψd hψc

/-- **Stampacchia, level set, product form.** For `u, g ∈ L²(ℝ³)` with
`IsWeakPartialDeriv u g i`, `1_{Re u = 0} · Re g = 0` almost everywhere. -/
theorem ae_indicator_levelSet_mul_eq_zero {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    (fun x => (if (u x).re = 0 then 1 else 0) * (g x).re) =ᵐ[volume] 0 := by
  have hW := isWeakPartialDeriv_zero_levelSet hu hg h
  have hind : Measurable fun t : ℝ => if t = 0 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hre : AEMeasurable (fun x => (u x).re) volume :=
    (Complex.continuous_re.comp_aestronglyMeasurable hu.aestronglyMeasurable).aemeasurable
  have hL : MemLp (fun x => (if (u x).re = 0 then 1 else 0) * (g x).re) 2 volume := by
    refine hg.of_le ((hind.comp_aemeasurable hre).aestronglyMeasurable.mul
        (Complex.continuous_re.comp_aestronglyMeasurable hg.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs
    · rw [abs_one, one_mul]
      exact Complex.abs_re_le_norm _
    · rw [abs_zero, zero_mul]
      exact norm_nonneg _
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hL.locallyIntegrable (by norm_num))
    fun φ hφd hφc => ?_
  have hψd : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφd
  have hψc : HasCompactSupport (fun x => (φ x : ℂ)) := hφc.comp_left Complex.ofReal_zero
  have h1 := hW _ hψd hψc
  simp only [zero_mul, integral_zero, zero_eq_neg] at h1
  have h2 : ∫ x, (((if (u x).re = 0 then 1 else 0) * (g x).re * φ x : ℝ) : ℂ) = 0 := by
    simpa only [Complex.ofReal_mul] using h1
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h2
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans h2
  simp only [smul_eq_mul]
  ring

/-- **Stampacchia, level set.** For `u, g ∈ L²(ℝ³)` with `IsWeakPartialDeriv u g i`,
`Re g = 0` almost everywhere on `{Re u = 0}`. -/
theorem ae_levelSet_eq_zero {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (h : IsWeakPartialDeriv u g i) :
    (fun x => if (u x).re = 0 then (g x).re else 0) =ᵐ[volume] 0 := by
  refine (ae_indicator_levelSet_mul_eq_zero hu hg h).mono fun x hx => ?_
  simp only [Pi.zero_apply] at hx ⊢
  split_ifs at hx ⊢
  · simpa using hx
  · rfl

/-- Weak partial derivatives change sign with the function. -/
theorem isWeakPartialDeriv_neg {u g : E3 → ℂ} {i : Fin 3} (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x => -u x) (fun x => -g x) i := by
  intro φ hφd hφc
  simp only [neg_mul, integral_neg, h φ hφd hφc]

/-- `-u ∈ H¹(ℝ³)` with weak gradient `-G`. -/
theorem isH1_neg {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => -u x) (fun i x => -G i x) :=
  ⟨hu.1.neg, fun i => ⟨(hu.2 i).1.neg, isWeakPartialDeriv_neg (hu.2 i).2⟩⟩

/-- **Stampacchia, negative part.** For `u ∈ H¹(ℝ³)` with weak gradient `G`,
`u⁻ = max (-Re u) 0 ∈ H¹(ℝ³)` with weak gradient `-1_{Re u < 0} · Re G`. -/
theorem isH1_negPart {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => ((max (-(u x).re) 0 : ℝ) : ℂ))
      (fun i x => ((-((if (u x).re < 0 then 1 else 0) * (G i x).re) : ℝ) : ℂ)) := by
  simpa only [Complex.neg_re, neg_pos, mul_neg] using isH1_posPart (isH1_neg hu)

/-- **Kinetic split.** For `u ∈ H¹(ℝ³)` with a real weak gradient `G`,
`∫ |∇u|² = ∫ |∇u⁺|² + ∫ |∇u⁻|²`, where `∇u⁺ = 1_{Re u > 0} · Re G` and
`∇u⁻ = -1_{Re u < 0} · Re G` are the gradients of `isH1_posPart` and `isH1_negPart`. -/
theorem kinetic_eq_posPart_add_negPart {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) (hG : ∀ i x, (G i x).im = 0) :
    kinetic G =
      kinetic (fun i x => (((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) +
        kinetic (fun i x => ((-((if (u x).re < 0 then 1 else 0) * (G i x).re) : ℝ) : ℂ)) := by
  unfold kinetic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := ae_indicator_levelSet_mul_eq_zero hu.1 (hu.2 i).1 (hu.2 i).2
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal
      (‖(((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)‖ ^ 2)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((isH1_posPart hu).2 i).1.aestronglyMeasurable.norm.aemeasurable.pow_const 2))
  refine (lintegral_congr_ae (h0.mono fun x hx => ?_)).trans (lintegral_add_left' hmeas _)
  simp only [Pi.zero_apply] at hx
  have hn : ‖G i x‖ ^ 2 = (G i x).re ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hG i x]
    ring
  have key : (G i x).re ^ 2 = ((if 0 < (u x).re then 1 else 0) * (G i x).re) ^ 2 +
      (-((if (u x).re < 0 then 1 else 0) * (G i x).re)) ^ 2 := by
    rcases lt_trichotomy (u x).re 0 with ha | ha | ha
    · simp [ha, not_lt.2 ha.le]
    · simp only [ha, if_true, one_mul] at hx
      simp [ha, hx]
    · simp [ha, not_lt.2 ha.le]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    hn, key, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

end LiebThirringPair
