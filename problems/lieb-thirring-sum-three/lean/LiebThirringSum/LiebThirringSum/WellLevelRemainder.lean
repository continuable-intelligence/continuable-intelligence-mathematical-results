import LiebThirringSum.WellLevelSum

set_option autoImplicit false

/-!
# The sawtooth remainder of the level sum of the unit well at exponent one

Along a strictly increasing continuous phase `φ` with `φ' ω = g`, the sawtooth remainder
integrates by parts against the primitive:

  `∫ₐᵇ ψ(φ) g = Ψ(φ b) ω(b) - Ψ(φ a) ω(a) - ∫ₐᵇ Ψ(φ) ω'`.

On a piece of one sign of `ω'` the last integral is fixed up to `1/8` of the variation of `ω`,
so for `ω` vanishing at both ends, nondecreasing up to `c` and nonincreasing after it, the
remainder is at most `ω(c) / 8` in absolute value.

For the unit well of depth `t` and `f(s) = s` the weight is `ω(k) = 2π k κ / (κ + 2)` with
`κ = √(t - k²)`; its derivative has the sign of `κ³ + 4κ² - 2t`, so `ω` rises and then falls,
and the main term is `(1/π) ∫₀^√t 2k φ_t(k) dk = (2/(3π)) t √t + t / 2`. Hence

  `|∑_n d_n(t) - (2/(3π)) t √t| ≤ ω_max / 8 < (π/4) √t`.

* `integral_sawtooth_comp_mul_eq`: the integration by parts along the phase;
* `integral_sawtoothPrimitive_comp_mul_mem_of_nonneg`, `..._of_nonpos`: pieces of one sign;
* `abs_integral_sawtoothPrimitive_comp_mul_le`, `le_of_rise_fall`: the unimodal bound, the peak;
* `hasDerivAt_wellPhase`: `φ_t' = 1 + 2 / √(t - k²)` on `(-√t, √t)`;
* `integral_mul_wellPhase`: `∫₀^√t 2k φ_t(k) dk = (2/3) t √t + π t / 2`;
* `sum_wellDepth_eq_sub_integral`: `∑_n d_n(t) = (2/(3π)) t √t - ∫₀^√t 2k ψ(φ_t(k)/π) dk`;
* `wellOmega`, `wellOmegaDeriv`, `hasDerivAt_wellOmega`, `exists_wellOmega_peak`;
* `integral_sawtooth_wellPhase_eq`: `∫₀^√t 2k ψ(φ_t/π) = -∫₀^√t Ψ(φ_t/π) ω'`;
* `abs_sum_wellDepth_sub_le`, `abs_sum_wellDepth_sub_lt`: the two-sided law above.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Integration by parts of the sawtooth along a strictly increasing phase `φ`, for a weight `ω`
with `φ' ω = g` inside `(a, b)`. -/
theorem integral_sawtooth_comp_mul_eq {φ φ' ω ω' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : StrictMono φ) (hφc : Continuous φ) (hωc : ContinuousOn ω (Icc a b))
    (hφd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x) (hωd : ∀ x ∈ Ioo a b, HasDerivAt ω (ω' x) x)
    (hg : ∀ x ∈ Ioo a b, φ' x * ω x = g x) (hgi : IntervalIntegrable g volume a b)
    (hω' : IntervalIntegrable ω' volume a b) :
    ∫ x in a..b, sawtooth (φ x) * g x =
      sawtoothPrimitive (φ b) * ω b - sawtoothPrimitive (φ a) * ω a -
        ∫ x in a..b, sawtoothPrimitive (φ x) * ω' x := by
  have hI1 : IntervalIntegrable (fun x => sawtooth (φ x) * g x) volume a b := by
    rw [intervalIntegrable_iff] at hgi ⊢
    exact Integrable.bdd_mul (c := 1 / 2) hgi
      (measurable_sawtooth.comp hφc.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_sawtooth_le _)
  have hI2 : IntervalIntegrable (fun x => sawtoothPrimitive (φ x) * ω' x) volume a b :=
    hω'.continuousOn_mul (continuous_sawtoothPrimitive.comp hφc).continuousOn
  have hs : (φ ⁻¹' range ((↑) : ℤ → ℝ)).Countable :=
    (countable_range _).preimage hφ.injective
  have hF := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun x => sawtoothPrimitive (φ x) * ω x)
    (fun x => sawtooth (φ x) * g x + sawtoothPrimitive (φ x) * ω' x) hab hs
    ((continuous_sawtoothPrimitive.comp hφc).continuousOn.mul hωc)
    (fun x hx => by
      have h1 := ((hasDerivAt_sawtoothPrimitive (y := φ x) hx.2).comp x
        (hφd x hx.1)).mul (hωd x hx.1)
      refine h1.congr_deriv ?_
      simp only [Function.comp_apply]
      rw [← hg x hx.1]
      ring)
    (hI1.add hI2)
  rw [intervalIntegral.integral_add hI1 hI2] at hF
  linarith

/-- Where `ω' ≥ 0`, the integral of `Ψ(φ) ω'` lies in `[-(ω(b) - ω(a)) / 8, 0]`. -/
theorem integral_sawtoothPrimitive_comp_mul_mem_of_nonneg {φ ω ω' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφc : Continuous φ) (hωc : ContinuousOn ω (Icc a b))
    (hωd : ∀ x ∈ Ioo a b, HasDerivAt ω (ω' x) x) (hω' : IntervalIntegrable ω' volume a b)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ ω' x) :
    ∫ x in a..b, sawtoothPrimitive (φ x) * ω' x ∈ Icc (-(ω b - ω a) / 8) 0 := by
  have hI : IntervalIntegrable (fun x => sawtoothPrimitive (φ x) * ω' x) volume a b :=
    hω'.continuousOn_mul (continuous_sawtoothPrimitive.comp hφc).continuousOn
  have hftc : ∫ x in a..b, ω' x = ω b - ω a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hωc hωd hω'
  have hlow : ∫ x in a..b, -(ω' x / 8) ≤ ∫ x in a..b, sawtoothPrimitive (φ x) * ω' x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hab (hω'.div_const 8).neg hI fun x hx => by
      have h1 := (sawtoothPrimitive_mem (φ x)).1
      have h2 := hpos x hx
      nlinarith
  have hup : ∫ x in a..b, sawtoothPrimitive (φ x) * ω' x ≤ ∫ _ in a..b, (0 : ℝ) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hab hI intervalIntegrable_const fun x hx => by
      have h1 := (sawtoothPrimitive_mem (φ x)).2
      have h2 := hpos x hx
      nlinarith
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_div, hftc] at hlow
  rw [intervalIntegral.integral_zero] at hup
  constructor <;> linarith

/-- Where `ω' ≤ 0`, the integral of `Ψ(φ) ω'` lies in `[0, (ω(a) - ω(b)) / 8]`. -/
theorem integral_sawtoothPrimitive_comp_mul_mem_of_nonpos {φ ω ω' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφc : Continuous φ) (hωc : ContinuousOn ω (Icc a b))
    (hωd : ∀ x ∈ Ioo a b, HasDerivAt ω (ω' x) x) (hω' : IntervalIntegrable ω' volume a b)
    (hneg : ∀ x ∈ Ioo a b, ω' x ≤ 0) :
    ∫ x in a..b, sawtoothPrimitive (φ x) * ω' x ∈ Icc 0 ((ω a - ω b) / 8) := by
  have h := integral_sawtoothPrimitive_comp_mul_mem_of_nonneg (φ := φ) (ω := fun x => -ω x)
    (ω' := fun x => -ω' x) hab hφc hωc.neg (fun x hx => (hωd x hx).neg) hω'.neg
    (fun x hx => neg_nonneg.2 (hneg x hx))
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

/-- For `ω` vanishing at `a` and `b`, nondecreasing on `[a, c]` and nonincreasing on `[c, b]`,
the integral of `Ψ(φ) ω'` over `[a, b]` is at most `ω(c) / 8` in absolute value. -/
theorem abs_integral_sawtoothPrimitive_comp_mul_le {φ ω ω' : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) (hφc : Continuous φ) (hωc : ContinuousOn ω (Icc a b))
    (hωd : ∀ x ∈ Ioo a b, HasDerivAt ω (ω' x) x) (hω' : IntervalIntegrable ω' volume a b)
    (hrise : ∀ x ∈ Ioo a c, 0 ≤ ω' x) (hfall : ∀ x ∈ Ioo c b, ω' x ≤ 0) (ha : ω a = 0)
    (hb : ω b = 0) :
    |∫ x in a..b, sawtoothPrimitive (φ x) * ω' x| ≤ ω c / 8 := by
  have hab := hac.trans hcb
  have hsub1 : uIcc a c ⊆ uIcc a b := by
    rw [uIcc_of_le hac, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hcb
  have hsub2 : uIcc c b ⊆ uIcc a b := by
    rw [uIcc_of_le hcb, uIcc_of_le hab]; exact Icc_subset_Icc hac le_rfl
  have hI : IntervalIntegrable (fun x => sawtoothPrimitive (φ x) * ω' x) volume a b :=
    hω'.continuousOn_mul (continuous_sawtoothPrimitive.comp hφc).continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI.mono_set hsub1)
    (hI.mono_set hsub2)]
  have h1 := integral_sawtoothPrimitive_comp_mul_mem_of_nonneg hac hφc
    (hωc.mono (Icc_subset_Icc le_rfl hcb)) (fun x hx => hωd x ⟨hx.1, hx.2.trans_le hcb⟩)
    (hω'.mono_set hsub1) hrise
  have h2 := integral_sawtoothPrimitive_comp_mul_mem_of_nonpos hcb hφc
    (hωc.mono (Icc_subset_Icc hac le_rfl)) (fun x hx => hωd x ⟨hac.trans_lt hx.1, hx.2⟩)
    (hω'.mono_set hsub2) hfall
  rw [ha] at h1
  rw [hb] at h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rw [abs_le]
  constructor <;> linarith

/-- A function nondecreasing on `[a, c]` and nonincreasing on `[c, b]` peaks at `c`. -/
theorem le_of_rise_fall {ω ω' : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hωc : ContinuousOn ω (Icc a b)) (hωd : ∀ x ∈ Ioo a b, HasDerivAt ω (ω' x) x)
    (hrise : ∀ x ∈ Ioo a c, 0 ≤ ω' x) (hfall : ∀ x ∈ Ioo c b, ω' x ≤ 0) :
    ∀ x ∈ Icc a b, ω x ≤ ω c := by
  have hm : MonotoneOn ω (Icc a c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ω') (convex_Icc a c)
      (hωc.mono (Icc_subset_Icc le_rfl hcb)) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      exact (hωd x ⟨hx.1, hx.2.trans_le hcb⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact hrise x hx
  have hn : AntitoneOn ω (Icc c b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := ω') (convex_Icc c b)
      (hωc.mono (Icc_subset_Icc hac le_rfl)) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      exact (hωd x ⟨hac.trans_lt hx.1, hx.2⟩).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact hfall x hx
  intro x hx
  rcases le_total x c with h | h
  · exact hm ⟨hx.1, h⟩ ⟨hac, le_rfl⟩ h
  · exact hn ⟨le_rfl, hcb⟩ ⟨h, hx.2⟩ h

theorem sq_lt_of_mem_Ioo {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo (-√t) √t) : k ^ 2 < t := by
  have h := sq_lt_sq' hk.1 hk.2
  rwa [sq_sqrt ht.le] at h

/-- `d/dk arcsin (k / √t) = 1 / √(t - k²)` on `(-√t, √t)`. -/
theorem hasDerivAt_arcsin_div_sqrt {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo (-√t) √t) :
    HasDerivAt (fun k => arcsin (k / √t)) (1 / √(t - k ^ 2)) k := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hkt := sq_lt_of_mem_Ioo ht hk
  have h1 : k / √t ≠ -1 := by
    intro h
    rw [div_eq_iff hs.ne'] at h
    linarith [hk.1]
  have h2 : k / √t ≠ 1 := by
    intro h
    rw [div_eq_iff hs.ne'] at h
    linarith [hk.2]
  have hd := (hasDerivAt_arcsin h1 h2).comp k ((hasDerivAt_id' k).div_const √t)
  have h0 : 0 ≤ 1 - (k / √t) ^ 2 := by
    rw [div_pow, sq_sqrt ht.le, sub_nonneg, div_le_one ht]
    exact hkt.le
  have he : √(1 - (k / √t) ^ 2) * √t = √(t - k ^ 2) := by
    rw [← sqrt_mul h0]
    congr 1
    rw [div_pow, sq_sqrt ht.le]
    field_simp
  refine hd.congr_deriv ?_
  rw [← he]
  simp only [one_div, mul_inv]

/-- The phase derivative `φ_t'(k) = 1 + 2 / √(t - k²)` on `(-√t, √t)`. -/
theorem hasDerivAt_wellPhase {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo (-√t) √t) :
    HasDerivAt (wellPhase t) (1 + 2 * (1 / √(t - k ^ 2))) k := by
  change HasDerivAt (fun k => k + 2 * arcsin (k / √t)) _ k
  exact (hasDerivAt_id' k).add ((hasDerivAt_arcsin_div_sqrt ht hk).const_mul 2)

/-- The main term at exponent one: `∫₀^√t 2k φ_t(k) dk = (2/3) t √t + π t / 2`. -/
theorem integral_mul_wellPhase {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, 2 * k * wellPhase t k = 2 / 3 * (t * √t) + π * t / 2 := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hGc : Continuous fun k : ℝ => 2 / 3 * k ^ 3 + (2 * k ^ 2 - t) * arcsin (k / √t) +
      k * √(t - k ^ 2) :=
    ((continuous_const.mul (continuous_pow 3)).add
      (((continuous_const.mul (continuous_pow 2)).sub continuous_const).mul
        (continuous_arcsin.comp (continuous_id.div_const _)))).add
      (continuous_id.mul (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))
  have hderiv : ∀ k ∈ Ioo 0 √t, HasDerivAt (fun k : ℝ => 2 / 3 * k ^ 3 +
      (2 * k ^ 2 - t) * arcsin (k / √t) + k * √(t - k ^ 2)) (2 * k * wellPhase t k) k := by
    intro k hk
    have hk' : k ∈ Ioo (-√t) √t := ⟨by linarith [hk.1], hk.2⟩
    have hkt := sq_lt_of_mem_Ioo ht hk'
    have hpos : 0 < t - k ^ 2 := by linarith
    have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
    have hsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
    have h1 : HasDerivAt (fun k : ℝ => 2 / 3 * k ^ 3) (2 / 3 * (3 * k ^ 2)) k := by
      simpa using (hasDerivAt_pow 3 k).const_mul (2 / 3 : ℝ)
    have h2 : HasDerivAt (fun k : ℝ => 2 * k ^ 2 - t) (2 * (2 * k)) k := by
      simpa using ((hasDerivAt_pow 2 k).const_mul (2 : ℝ)).sub_const t
    have h3 := hasDerivAt_arcsin_div_sqrt ht hk'
    have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
      have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
      simpa using h
    have h := (h1.add (h2.mul h3)).add ((hasDerivAt_id' k).mul h4)
    refine h.congr_deriv ?_
    rw [wellPhase]
    field_simp
    linear_combination hsq
  have hint : IntervalIntegrable (fun k => 2 * k * wellPhase t k) volume 0 √t :=
    ((continuous_const.mul continuous_id).mul (continuous_wellPhase t)).intervalIntegrable 0 √t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hGc.continuousOn hderiv hint]
  have h3 : √t ^ 3 = t * √t := by rw [pow_succ, sq_sqrt ht.le]
  simp only [div_self hs.ne', arcsin_one, sq_sqrt ht.le, sub_self, sqrt_zero, mul_zero,
    add_zero, zero_div, arcsin_zero, h3]
  ring

/-- The level sum: `∑_n d_n(t) = (2/(3π)) t √t - ∫₀^√t 2k ψ(φ_t(k)/π) dk` for `t > 0`. -/
theorem sum_wellDepth_eq_sub_integral {t : ℝ} (ht : 0 < t) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n =
      2 / (3 * π) * (t * √t) - ∫ k in (0 : ℝ)..√t, 2 * k * sawtooth (wellPhase t k / π) := by
  have h := sum_wellDepth_eq ht (f := fun s => s) (f' := fun _ => 1)
    (fun s _ => hasDerivAt_id' s) continuousOn_const
  simp only [mul_one, mul_zero, zero_add, zero_sub] at h
  rw [h, integral_mul_wellPhase ht]
  field_simp
  ring

/-- The weight `ω(k) = 2π k κ / (κ + 2)`, `κ = √(t - k²)`, of the sawtooth remainder at exponent
one. -/
noncomputable def wellOmega (t k : ℝ) : ℝ := 2 * π * k * √(t - k ^ 2) / (√(t - k ^ 2) + 2)

/-- The derivative `ω'(k) = 2π (κ³ + 2κ² - 2k²) / (κ (κ + 2)²)` of the weight. -/
noncomputable def wellOmegaDeriv (t k : ℝ) : ℝ :=
  2 * π * (√(t - k ^ 2) ^ 3 + 2 * √(t - k ^ 2) ^ 2 - 2 * k ^ 2) /
    (√(t - k ^ 2) * (√(t - k ^ 2) + 2) ^ 2)

theorem continuous_wellOmega (t : ℝ) : Continuous (wellOmega t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact ((continuous_const.mul continuous_id).mul hκ).div (hκ.add continuous_const)
    fun k => by positivity

theorem wellOmega_zero (t : ℝ) : wellOmega t 0 = 0 := by simp [wellOmega]

theorem wellOmega_sqrt {t : ℝ} (ht : 0 ≤ t) : wellOmega t √t = 0 := by
  simp [wellOmega, sq_sqrt ht]

theorem hasDerivAt_wellOmega {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (wellOmega t) (wellOmegaDeriv t k) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hκ0 : √(t - k ^ 2) ≠ 0 := hκ.ne'
  have hκ2 : √(t - k ^ 2) + 2 ≠ 0 := by positivity
  have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
    have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
    simpa using h
  have hnum := ((hasDerivAt_id' k).const_mul (2 * π)).mul h4
  have h := hnum.div (h4.add_const 2) hκ2
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [wellOmegaDeriv]
  field_simp
  ring

/-- The weight rises on `(0, c)` and falls on `(c, √t)`, with `c = √(t - κ_p²)` and `κ_p` the
root of `κ³ + 4κ² = 2t`. -/
theorem exists_wellOmega_peak {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Ioo 0 c, 0 ≤ wellOmegaDeriv t k) ∧
      ∀ k ∈ Ioo c √t, wellOmegaDeriv t k ≤ 0 := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hst : √t ^ 2 = t := sq_sqrt ht.le
  have hcont : ContinuousOn (fun κ : ℝ => κ ^ 3 + 4 * κ ^ 2) (Icc 0 √t) :=
    ((continuous_pow 3).add (continuous_const.mul (continuous_pow 2))).continuousOn
  have hmem : 2 * t ∈ Icc ((fun κ : ℝ => κ ^ 3 + 4 * κ ^ 2) 0)
      ((fun κ : ℝ => κ ^ 3 + 4 * κ ^ 2) √t) := by
    simp only
    rw [hst]
    constructor
    · nlinarith
    · nlinarith [pow_pos hs 3]
  obtain ⟨p, hp, hpeq⟩ := intermediate_value_Icc hs.le hcont hmem
  simp only at hpeq
  have hp0 : 0 < p := by
    rcases hp.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpeq; norm_num at hpeq; linarith
  have hpt : p < √t := by
    rcases hp.2.lt_or_eq with h | h
    · exact h
    · rw [h, hst] at hpeq; nlinarith [pow_pos hs 3]
  have hp2 : p ^ 2 < t := by nlinarith
  have hc2 : √(t - p ^ 2) ^ 2 = t - p ^ 2 := sq_sqrt (by linarith)
  refine ⟨√(t - p ^ 2), ⟨sqrt_pos.2 (by linarith), ?_⟩, ?_, ?_⟩
  · exact sqrt_lt_sqrt (by linarith) (by linarith [pow_pos hp0 2])
  · intro k hk
    have hk2 : k ^ 2 < t - p ^ 2 := by
      have h := sq_lt_sq' (by linarith [hk.1, sqrt_nonneg (t - p ^ 2)]) hk.2
      rwa [hc2] at h
    have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt (by nlinarith)
    have hκp : p < √(t - k ^ 2) := (lt_sqrt hp0.le).2 (by linarith)
    have hκ : 0 < √(t - k ^ 2) := hp0.trans hκp
    have hcube : p ^ 3 + 4 * p ^ 2 < √(t - k ^ 2) ^ 3 + 4 * √(t - k ^ 2) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hκp) (by positivity : (0 : ℝ) < √(t - k ^ 2) ^ 2 +
        √(t - k ^ 2) * p + p ^ 2), mul_pos (sub_pos.2 hκp) (add_pos hκ hp0)]
    have hnum : 0 < √(t - k ^ 2) ^ 3 + 2 * √(t - k ^ 2) ^ 2 - 2 * k ^ 2 := by
      nlinarith
    rw [wellOmegaDeriv]
    exact div_nonneg (mul_nonneg (by positivity) hnum.le) (by positivity)
  · intro k hk
    have hc0 : 0 ≤ √(t - p ^ 2) := sqrt_nonneg _
    have hk2 : t - p ^ 2 < k ^ 2 := by
      have h := mul_self_lt_mul_self hc0 hk.1
      rw [← sq, ← sq, hc2] at h
      exact h
    have hkt : k ^ 2 < t := sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1], hk.2⟩
    have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt (by linarith)
    have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 (by linarith)
    have hκp : √(t - k ^ 2) < p := by
      rw [show p = √(p ^ 2) from (sqrt_sq hp0.le).symm]
      exact sqrt_lt_sqrt (by linarith) (by linarith)
    have hcube : √(t - k ^ 2) ^ 3 + 4 * √(t - k ^ 2) ^ 2 < p ^ 3 + 4 * p ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hκp) (by positivity : (0 : ℝ) < √(t - k ^ 2) ^ 2 +
        √(t - k ^ 2) * p + p ^ 2), mul_pos (sub_pos.2 hκp) (add_pos hκ hp0)]
    have hnum : √(t - k ^ 2) ^ 3 + 2 * √(t - k ^ 2) ^ 2 - 2 * k ^ 2 < 0 := by
      nlinarith
    rw [wellOmegaDeriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum.le) (by positivity)

theorem hasDerivAt_wellOmega_of_mem {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    HasDerivAt (wellOmega t) (wellOmegaDeriv t k) k :=
  hasDerivAt_wellOmega (sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩)

/-- The derivative of the weight is integrable on `[0, √t]`: it has one sign on each side of
the peak. -/
theorem intervalIntegrable_wellOmegaDeriv {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (wellOmegaDeriv t) volume 0 √t := by
  obtain ⟨c, hc, hrise, hfall⟩ := exists_wellOmega_peak ht
  have h1 : IntervalIntegrable (wellOmegaDeriv t) volume 0 c := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := wellOmega t)
      (continuous_wellOmega t).continuousOn (fun x hx => ?_) (fun x hx => ?_)
    · rw [min_eq_left hc.1.le, max_eq_right hc.1.le] at hx
      exact hasDerivAt_wellOmega_of_mem ht ⟨hx.1, hx.2.trans hc.2⟩
    · rw [min_eq_left hc.1.le, max_eq_right hc.1.le] at hx
      exact hrise x hx
  have h2 : IntervalIntegrable (fun x => -wellOmegaDeriv t x) volume c √t := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun x => -wellOmega t x)
      (continuous_wellOmega t).neg.continuousOn (fun x hx => ?_) (fun x hx => ?_)
    · rw [min_eq_left hc.2.le, max_eq_right hc.2.le] at hx
      exact (hasDerivAt_wellOmega_of_mem ht ⟨hc.1.trans hx.1, hx.2⟩).neg
    · rw [min_eq_left hc.2.le, max_eq_right hc.2.le] at hx
      exact neg_nonneg.2 (hfall x hx)
  have h2' : IntervalIntegrable (wellOmegaDeriv t) volume c √t := by
    simpa [Pi.neg_def] using h2.neg
  exact h1.trans h2'

/-- The sawtooth remainder at exponent one:
`∫₀^√t 2k ψ(φ_t(k)/π) dk = -∫₀^√t Ψ(φ_t(k)/π) ω'(k) dk`. -/
theorem integral_sawtooth_wellPhase_eq {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, 2 * k * sawtooth (wellPhase t k / π) =
      -∫ k in (0 : ℝ)..√t, sawtoothPrimitive (wellPhase t k / π) * wellOmegaDeriv t k := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hcomm : ∫ k in (0 : ℝ)..√t, 2 * k * sawtooth (wellPhase t k / π) =
      ∫ k in (0 : ℝ)..√t, sawtooth (wellPhase t k / π) * (2 * k) :=
    intervalIntegral.integral_congr fun k _ => mul_comm _ _
  have hφ : StrictMono fun k => wellPhase t k / π :=
    fun a b h => div_lt_div_of_pos_right (wellPhase_strictMono t h) pi_pos
  have hφd : ∀ x ∈ Ioo 0 √t, HasDerivAt (fun k => wellPhase t k / π)
      ((1 + 2 * (1 / √(t - x ^ 2))) / π) x := fun x hx =>
    (hasDerivAt_wellPhase ht ⟨by linarith [hx.1], hx.2⟩).div_const π
  have hg : ∀ x ∈ Ioo 0 √t, (1 + 2 * (1 / √(t - x ^ 2))) / π * wellOmega t x = 2 * x := by
    intro x hx
    have hκ : 0 < √(t - x ^ 2) :=
      sqrt_pos.2 (by linarith [sq_lt_of_mem_Ioo ht ⟨by linarith [hx.1], hx.2⟩])
    have hκ2 : √(t - x ^ 2) + 2 ≠ 0 := by positivity
    rw [wellOmega]
    field_simp
  rw [hcomm, integral_sawtooth_comp_mul_eq hs.le hφ ((continuous_wellPhase t).div_const π)
    (continuous_wellOmega t).continuousOn hφd (fun x hx => hasDerivAt_wellOmega_of_mem ht hx) hg
    ((continuous_const.mul continuous_id).intervalIntegrable 0 √t)
    (intervalIntegrable_wellOmegaDeriv ht), wellOmega_sqrt ht.le, wellOmega_zero]
  ring

/-- The sawtooth remainder at exponent one is at most `ω_max / 8`, the maximum being taken at the
peak `c` of the weight. -/
theorem abs_integral_sawtooth_wellPhase_le {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Icc 0 √t, wellOmega t k ≤ wellOmega t c) ∧
      |∫ k in (0 : ℝ)..√t, 2 * k * sawtooth (wellPhase t k / π)| ≤ wellOmega t c / 8 := by
  obtain ⟨c, hc, hrise, hfall⟩ := exists_wellOmega_peak ht
  have hωd : ∀ x ∈ Ioo 0 √t, HasDerivAt (wellOmega t) (wellOmegaDeriv t x) x :=
    fun x hx => hasDerivAt_wellOmega_of_mem ht hx
  refine ⟨c, hc, le_of_rise_fall hc.1.le hc.2.le (continuous_wellOmega t).continuousOn hωd
    hrise hfall, ?_⟩
  rw [integral_sawtooth_wellPhase_eq ht, abs_neg]
  exact abs_integral_sawtoothPrimitive_comp_mul_le hc.1.le hc.2.le
    ((continuous_wellPhase t).div_const π) (continuous_wellOmega t).continuousOn hωd
    (intervalIntegrable_wellOmegaDeriv ht) hrise hfall (wellOmega_zero t)
    (wellOmega_sqrt ht.le)

/-- The weight stays below `2π √t` on `[0, √t]`. -/
theorem wellOmega_lt {t k : ℝ} (ht : 0 < t) (hk : k ∈ Icc 0 √t) :
    wellOmega t k < 2 * π * √t := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hκ : 0 ≤ √(t - k ^ 2) := sqrt_nonneg _
  rw [wellOmega, div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hk.2 (mul_nonneg pi_pos.le hκ), mul_pos pi_pos hs]

/-- The level sum at exponent one: `|∑_n d_n(t) - (2/(3π)) t √t| ≤ ω_max / 8 < (π/4) √t`. -/
theorem abs_sum_wellDepth_sub_le {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Icc 0 √t, wellOmega t k ≤ wellOmega t c) ∧
      |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n - 2 / (3 * π) * (t * √t)| ≤
        wellOmega t c / 8 ∧ wellOmega t c / 8 < π / 4 * √t := by
  obtain ⟨c, hc, hmax, hR⟩ := abs_integral_sawtooth_wellPhase_le ht
  refine ⟨c, hc, hmax, ?_, ?_⟩
  · rw [sum_wellDepth_eq_sub_integral ht, sub_sub_cancel_left, abs_neg]
    exact hR
  · have h := wellOmega_lt ht ⟨hc.1.le, hc.2.le⟩
    linarith

theorem abs_sum_wellDepth_sub_lt {t : ℝ} (ht : 0 < t) :
    |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n - 2 / (3 * π) * (t * √t)| <
      π / 4 * √t := by
  obtain ⟨c, _, _, h1, h2⟩ := abs_sum_wellDepth_sub_le ht
  exact h1.trans_lt h2

end LiebThirringSum
