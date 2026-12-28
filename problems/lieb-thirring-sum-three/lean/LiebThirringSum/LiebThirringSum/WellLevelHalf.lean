import LiebThirringSum.WellLevelMoments

set_option autoImplicit false

/-!
# The level sum of the unit well at exponent one half

For `f(s) = √s` the derivative `1 / (2√s)` is unbounded at `s = 0`, that is at `k = √t`, so the
summation law is used in the form with the derivative inside `(0, √t)` and continuity on
`[0, √t]`. With `F(k) = κ = √(t - k²)` and `F'(k) = -k/κ`, the main term is
`(1/π) ∫₀^√t (k/κ) φ_t(k) dk = t/4 + (2/π) √t` (primitive `(t/2) A - (k/2) κ - 2κ A + 2k`,
`A = arcsin (k/√t)`), and the weight of the sawtooth remainder is `ω_{1/2}(k) = π k / (κ + 2)`,
nondecreasing on `[0, √t]` with `ω_{1/2}(√t) = π √t / 2`. Both the boundary term and the integral
term lie in `[-π √t / 16, 0]`, so

  `|∑_n √(d_n(t)) - (t/4 + (2/π - 1/2) √t)| ≤ π √t / 16`.

* `sum_eq_card_mul_sub_integral_of_Ioo`, `sum_wellRoot_eq_of_Ioo`;
* `integral_div_sqrt_mul_wellPhase`, `sum_sqrt_wellDepth_eq_sub_integral`;
* `wellOmegaHalf`, `integral_half_sawtooth_wellPhase_eq`, `abs_sum_sqrt_wellDepth_sub_le`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Summation against the counting function of finitely many points of `[0, K]`, for `F` continuous
on `[0, K]` with derivative `F'` inside `(0, K)`. -/
theorem sum_eq_card_mul_sub_integral_of_Ioo {s : Finset ℕ} {p : ℕ → ℝ} {F F' : ℝ → ℝ} {K : ℝ}
    (hp : ∀ n ∈ s, p n ∈ Icc 0 K) (hFc : ContinuousOn F (Icc 0 K))
    (hF : ∀ x ∈ Ioo 0 K, HasDerivAt F (F' x) x) (hF' : IntervalIntegrable F' volume 0 K) :
    ∑ n ∈ s, F (p n) = s.card * F K -
      ∫ x in (0 : ℝ)..K, F' x * ∑ n ∈ s, (if p n ≤ x then (1 : ℝ) else 0) := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun n _ => intervalIntegrable_mul_indicator hF']
  have key : ∀ n ∈ s, ∫ x in (0 : ℝ)..K, F' x * (if p n ≤ x then (1 : ℝ) else 0) =
      F K - F (p n) := by
    intro n hn
    obtain ⟨h0, hK⟩ := hp n hn
    have hsub1 : uIcc (0 : ℝ) (p n) ⊆ uIcc 0 K := by
      rw [uIcc_of_le h0, uIcc_of_le (h0.trans hK)]; exact Icc_subset_Icc le_rfl hK
    have hsub2 : uIcc (p n) K ⊆ uIcc 0 K := by
      rw [uIcc_of_le hK, uIcc_of_le (h0.trans hK)]; exact Icc_subset_Icc h0 le_rfl
    have hI := intervalIntegrable_mul_indicator (p := p n) hF'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI.mono_set hsub1)
      (hI.mono_set hsub2)]
    have e1 : ∫ x in (0 : ℝ)..p n, F' x * (if p n ≤ x then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [Measure.ae_ne volume (p n)] with x hx hxI
        rw [uIoc_of_le h0] at hxI
        have : ¬ p n ≤ x := fun h => hx (le_antisymm hxI.2 h)
        simp [this]
    have e2 : ∫ x in p n..K, F' x * (if p n ≤ x then (1 : ℝ) else 0) = ∫ x in p n..K, F' x := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hxI => ?_)
      rw [uIoc_of_le hK] at hxI
      simp [hxI.1.le]
    rw [e1, e2, zero_add]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hK
      (hFc.mono (Icc_subset_Icc h0 le_rfl)) (fun x hx => hF x ⟨h0.trans_lt hx.1, hx.2⟩)
      (hF'.mono_set hsub2)
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The level sum with the sawtooth remainder, for `F` continuous on `[0, √t]` with integrable
derivative inside `(0, √t)`. -/
theorem sum_wellRoot_eq_of_Ioo {t : ℝ} (ht : 0 < t) {F F' : ℝ → ℝ}
    (hFc : ContinuousOn F (Icc 0 √t)) (hF : ∀ k ∈ Ioo 0 √t, HasDerivAt F (F' k) k)
    (hF' : IntervalIntegrable F' volume 0 √t) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), F (wellRoot t n) =
      wellCount t * F √t + (F √t - F 0) / 2 -
        (∫ k in (0 : ℝ)..√t, F' k * wellPhase t k) / π +
        ∫ k in (0 : ℝ)..√t, F' k * sawtooth (wellPhase t k / π) := by
  have hs : 0 ≤ √t := sqrt_nonneg t
  have hp : ∀ n ∈ Finset.Icc 1 (wellCount t), wellRoot t n ∈ Icc 0 √t := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨_, h0, h1⟩ := wellRoot_spec ht hn.1 hn.2
    exact ⟨h0.le, h1.le⟩
  rw [sum_eq_card_mul_sub_integral_of_Ioo hp hFc hF hF', Nat.card_Icc, Nat.add_sub_cancel]
  have hcont : Continuous (wellPhase t) := continuous_wellPhase t
  have hcongr : ∫ x in (0 : ℝ)..√t,
      F' x * ∑ n ∈ Finset.Icc 1 (wellCount t), (if wellRoot t n ≤ x then (1 : ℝ) else 0) =
      ∫ x in (0 : ℝ)..√t, ((F' x * wellPhase t x) / π - F' x / 2 -
        F' x * sawtooth (wellPhase t x / π)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume √t] with x hx hxI
    rw [uIoc_of_le hs] at hxI
    have hxt : x ∈ Ico 0 √t := ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx⟩
    rw [card_wellRoot_le_eq_floor ht hxt]
    have hφ0 : 0 ≤ wellPhase t x / π := by
      refine div_nonneg ?_ pi_pos.le
      rw [← wellPhase_zero t]; exact (wellPhase_strictMono t).monotone hxt.1
    rw [natCast_floor_eq_sub_sawtooth hφ0]
    ring
  rw [hcongr]
  have hI1 : IntervalIntegrable (fun x => (F' x * wellPhase t x) / π) volume 0 √t :=
    (hF'.mul_continuousOn hcont.continuousOn).div_const π
  have hI2 : IntervalIntegrable (fun x => F' x / 2) volume 0 √t := hF'.div_const 2
  have hI3 : IntervalIntegrable (fun x => F' x * sawtooth (wellPhase t x / π)) volume 0 √t := by
    rw [intervalIntegrable_iff] at hF' ⊢
    exact Integrable.mul_bdd (c := 1 / 2) hF'
      ((measurable_sawtooth.comp (hcont.measurable.div_const π)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_sawtooth_le _)
  rw [intervalIntegral.integral_sub (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hFc hF hF']
  ring

theorem hasDerivAt_sqrt_sub_sq {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
  simpa using h

/-- `d/dk (-κ) = k / κ` inside `(0, √t)`. -/
theorem hasDerivAt_neg_sqrt_sub_sq {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    HasDerivAt (fun k : ℝ => -√(t - k ^ 2)) (k / √(t - k ^ 2)) k := by
  have hkt := sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩
  refine (hasDerivAt_sqrt_sub_sq hkt).neg.congr_deriv ?_
  rw [neg_div, neg_neg, mul_div_mul_left _ _ two_ne_zero]

/-- `k / κ` is integrable on `[0, √t]`: it is the derivative of the nondecreasing `-κ`. -/
theorem intervalIntegrable_div_sqrt_sub_sq {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun k => k / √(t - k ^ 2)) volume 0 √t := by
  have hs : 0 ≤ √t := sqrt_nonneg t
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun k => -√(t - k ^ 2))
    ?_ ?_ ?_
  · exact (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).neg.continuousOn
  · intro x hx
    rw [min_eq_left hs, max_eq_right hs] at hx
    exact hasDerivAt_neg_sqrt_sub_sq ht hx
  · intro x hx
    rw [min_eq_left hs, max_eq_right hs] at hx
    exact div_nonneg hx.1.le (sqrt_nonneg _)

/-- The main term at exponent one half: `∫₀^√t (k/κ) φ_t(k) dk = π t / 4 + 2 √t`. -/
theorem integral_div_sqrt_mul_wellPhase {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, k / √(t - k ^ 2) * wellPhase t k = π * t / 4 + 2 * √t := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hst : √t ^ 2 = t := sq_sqrt ht.le
  have hA : Continuous fun k : ℝ => arcsin (k / √t) :=
    continuous_arcsin.comp (continuous_id.div_const _)
  have hκc : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hGc : Continuous fun k : ℝ => t / 2 * arcsin (k / √t) - k / 2 * √(t - k ^ 2) -
      2 * √(t - k ^ 2) * arcsin (k / √t) + 2 * k :=
    (((continuous_const.mul hA).sub ((continuous_id.div_const 2).mul hκc)).sub
      ((continuous_const.mul hκc).mul hA)).add (continuous_const.mul continuous_id)
  have hderiv : ∀ k ∈ Ioo 0 √t, HasDerivAt (fun k : ℝ => t / 2 * arcsin (k / √t) -
      k / 2 * √(t - k ^ 2) - 2 * √(t - k ^ 2) * arcsin (k / √t) + 2 * k)
      (k / √(t - k ^ 2) * wellPhase t k) k := by
    intro k hk
    have hk' : k ∈ Ioo (-√t) √t := ⟨by linarith [hk.1], hk.2⟩
    have hkt := sq_lt_of_mem_Ioo ht hk'
    have hpos : 0 < t - k ^ 2 := by linarith
    have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
    have hsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
    have h3 := hasDerivAt_arcsin_div_sqrt ht hk'
    have h4 := hasDerivAt_sqrt_sub_sq hkt
    have h1 := h3.const_mul (t / 2)
    have h2 := ((hasDerivAt_id' k).div_const 2).mul h4
    have h5 := (h4.const_mul 2).mul h3
    have h6 := (hasDerivAt_id' k).const_mul 2
    have h := ((h1.sub h2).sub h5).add h6
    refine h.congr_deriv ?_
    rw [wellPhase]
    field_simp
    generalize √(t - k ^ 2) = κ at hsq ⊢
    have ht' : t = κ ^ 2 + k ^ 2 := by linarith
    subst ht'
    ring
  have hint : IntervalIntegrable (fun k => k / √(t - k ^ 2) * wellPhase t k) volume 0 √t :=
    (intervalIntegrable_div_sqrt_sub_sq ht).mul_continuousOn (continuous_wellPhase t).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hGc.continuousOn hderiv hint]
  simp only [div_self hs.ne', arcsin_one, hst, sub_self, sqrt_zero, zero_div, arcsin_zero]
  ring

/-- The half-power level sum: `∑_n √(d_n(t)) = t/4 + (2/π - 1/2) √t - ∫₀^√t (k/κ) ψ(φ_t(k)/π) dk`
for `t > 0`. -/
theorem sum_sqrt_wellDepth_eq_sub_integral {t : ℝ} (ht : 0 < t) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), √(wellDepth t n) =
      t / 4 + (2 / π - 1 / 2) * √t -
        ∫ k in (0 : ℝ)..√t, k / √(t - k ^ 2) * sawtooth (wellPhase t k / π) := by
  have hFc : ContinuousOn (fun k : ℝ => √(t - k ^ 2)) (Icc 0 √t) :=
    (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  have hF : ∀ k ∈ Ioo 0 √t, HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(k / √(t - k ^ 2))) k := by
    intro k hk
    have hkt := sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩
    refine (hasDerivAt_sqrt_sub_sq hkt).congr_deriv ?_
    rw [neg_div, mul_div_mul_left _ _ two_ne_zero]
  have hF' : IntervalIntegrable (fun k => -(k / √(t - k ^ 2))) volume 0 √t :=
    (intervalIntegrable_div_sqrt_sub_sq ht).neg
  have h := sum_wellRoot_eq_of_Ioo ht hFc hF hF'
  have hdepth : ∀ n ∈ Finset.Icc 1 (wellCount t), √(wellDepth t n) =
      √(t - wellRoot t n ^ 2) := fun n _ => rfl
  rw [Finset.sum_congr rfl hdepth, h]
  simp only [neg_mul, intervalIntegral.integral_neg, sq_sqrt ht.le, sub_self, sqrt_zero,
    mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [integral_div_sqrt_mul_wellPhase ht]
  generalize (∫ k in (0 : ℝ)..√t, k / √(t - k ^ 2) * sawtooth (wellPhase t k / π)) = R
  field_simp
  ring

/-- The weight `ω_{1/2}(k) = π k / (κ + 2)`, `κ = √(t - k²)`, of the sawtooth remainder of
`∑_n √(d_n(t))`. -/
noncomputable def wellOmegaHalf (t k : ℝ) : ℝ := π * k / (√(t - k ^ 2) + 2)

/-- The derivative `ω_{1/2}'(k) = π (κ (κ + 2) + k²) / (κ (κ + 2)²)` of the weight inside
`(0, √t)`. -/
noncomputable def wellOmegaHalfDeriv (t k : ℝ) : ℝ :=
  π * (√(t - k ^ 2) * (√(t - k ^ 2) + 2) + k ^ 2) / (√(t - k ^ 2) * (√(t - k ^ 2) + 2) ^ 2)

theorem continuous_wellOmegaHalf (t : ℝ) : Continuous (wellOmegaHalf t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (continuous_const.mul continuous_id).div (hκ.add continuous_const) fun k => by positivity

theorem wellOmegaHalf_zero (t : ℝ) : wellOmegaHalf t 0 = 0 := by simp [wellOmegaHalf]

theorem wellOmegaHalf_sqrt {t : ℝ} (ht : 0 ≤ t) : wellOmegaHalf t √t = π * √t / 2 := by
  simp [wellOmegaHalf, sq_sqrt ht]

theorem wellOmegaHalfDeriv_nonneg (t k : ℝ) : 0 ≤ wellOmegaHalfDeriv t k := by
  rw [wellOmegaHalfDeriv]
  positivity

theorem hasDerivAt_wellOmegaHalf {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (wellOmegaHalf t) (wellOmegaHalfDeriv t k) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hκ2 : √(t - k ^ 2) + 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id' k).const_mul π).div ((hasDerivAt_sqrt_sub_sq hk).add_const 2) hκ2
  refine h.congr_deriv ?_
  rw [wellOmegaHalfDeriv]
  field_simp
  ring

theorem hasDerivAt_wellOmegaHalf_of_mem {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    HasDerivAt (wellOmegaHalf t) (wellOmegaHalfDeriv t k) k :=
  hasDerivAt_wellOmegaHalf (sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩)

theorem intervalIntegrable_wellOmegaHalfDeriv {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (wellOmegaHalfDeriv t) volume 0 √t := by
  have hs : 0 ≤ √t := sqrt_nonneg t
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := wellOmegaHalf t)
    (continuous_wellOmegaHalf t).continuousOn ?_ ?_
  · intro x hx
    rw [min_eq_left hs, max_eq_right hs] at hx
    exact hasDerivAt_wellOmegaHalf_of_mem ht hx
  · intro x _
    exact wellOmegaHalfDeriv_nonneg t x

/-- The sawtooth remainder at exponent one half, with the boundary term of the monotone weight:
`∫₀^√t (k/κ) ψ(φ_t/π) = Ψ(φ_t(√t)/π) π √t / 2 - ∫₀^√t Ψ(φ_t/π) ω_{1/2}'`. -/
theorem integral_half_sawtooth_wellPhase_eq {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, k / √(t - k ^ 2) * sawtooth (wellPhase t k / π) =
      sawtoothPrimitive (wellPhase t √t / π) * (π * √t / 2) -
        ∫ k in (0 : ℝ)..√t, sawtoothPrimitive (wellPhase t k / π) * wellOmegaHalfDeriv t k := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hcomm : ∫ k in (0 : ℝ)..√t, k / √(t - k ^ 2) * sawtooth (wellPhase t k / π) =
      ∫ k in (0 : ℝ)..√t, sawtooth (wellPhase t k / π) * (k / √(t - k ^ 2)) :=
    intervalIntegral.integral_congr fun k _ => mul_comm _ _
  have hφ : StrictMono fun k => wellPhase t k / π :=
    fun a b h => div_lt_div_of_pos_right (wellPhase_strictMono t h) pi_pos
  have hφd : ∀ x ∈ Ioo 0 √t, HasDerivAt (fun k => wellPhase t k / π)
      ((1 + 2 * (1 / √(t - x ^ 2))) / π) x := fun x hx =>
    (hasDerivAt_wellPhase ht ⟨by linarith [hx.1], hx.2⟩).div_const π
  have hg : ∀ x ∈ Ioo 0 √t, (1 + 2 * (1 / √(t - x ^ 2))) / π * wellOmegaHalf t x =
      x / √(t - x ^ 2) := by
    intro x hx
    have hxt := sq_lt_of_mem_Ioo ht ⟨by linarith [hx.1], hx.2⟩
    have hκ : 0 < √(t - x ^ 2) := sqrt_pos.2 (by linarith)
    have hκ2 : √(t - x ^ 2) + 2 ≠ 0 := by positivity
    rw [wellOmegaHalf]
    field_simp
  rw [hcomm, integral_sawtooth_comp_mul_eq hs.le hφ ((continuous_wellPhase t).div_const π)
    (continuous_wellOmegaHalf t).continuousOn hφd
    (fun x hx => hasDerivAt_wellOmegaHalf_of_mem ht hx) hg (intervalIntegrable_div_sqrt_sub_sq ht)
    (intervalIntegrable_wellOmegaHalfDeriv ht), wellOmegaHalf_sqrt ht.le, wellOmegaHalf_zero]
  ring

/-- The level sum at exponent one half:
`|∑_n √(d_n(t)) - (t/4 + (2/π - 1/2) √t)| ≤ π √t / 16` for every `t > 0`. -/
theorem abs_sum_sqrt_wellDepth_sub_le {t : ℝ} (ht : 0 < t) :
    |∑ n ∈ Finset.Icc 1 (wellCount t), √(wellDepth t n) - (t / 4 + (2 / π - 1 / 2) * √t)| ≤
      π * √t / 16 := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hI := integral_sawtoothPrimitive_comp_mul_mem_of_nonneg (φ := fun k => wellPhase t k / π)
    hs.le ((continuous_wellPhase t).div_const π) (continuous_wellOmegaHalf t).continuousOn
    (fun x hx => hasDerivAt_wellOmegaHalf_of_mem ht hx) (intervalIntegrable_wellOmegaHalfDeriv ht)
    (fun x _ => wellOmegaHalfDeriv_nonneg t x)
  rw [wellOmegaHalf_sqrt ht.le, wellOmegaHalf_zero] at hI
  obtain ⟨h1, h2⟩ := hI
  obtain ⟨h3, h4⟩ := sawtoothPrimitive_mem (wellPhase t √t / π)
  have hp : 0 < π * √t := mul_pos pi_pos hs
  rw [sum_sqrt_wellDepth_eq_sub_integral ht, sub_sub_cancel_left, abs_neg,
    integral_half_sawtooth_wellPhase_eq ht, abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ sawtoothPrimitive (wellPhase t √t / π) + 1 / 8)
      hp.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -sawtoothPrimitive (wellPhase t √t / π))
      hp.le]

end LiebThirringSum
