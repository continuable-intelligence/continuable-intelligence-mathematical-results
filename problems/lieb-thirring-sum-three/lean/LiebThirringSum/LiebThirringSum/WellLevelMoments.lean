import LiebThirringSum.WellLevelRemainder

set_option autoImplicit false

/-!
# The sawtooth remainder of the level sums of the unit well at exponents two and three halves

For `f(s) = s²` the weight of the sawtooth remainder of `∑_n f(d_n(t))` is
`ω₂(k) = 4π k κ³ / (κ + 2)`, `κ = √(t - k²)`. Its derivative is `4π κ q₂(κ) / (κ + 2)²` with
`q₂(κ) = 3κ³ + 8κ² - 2tκ - 6t`, and at the root `p` of `q₂` the identity
`p q₂(κ) - κ q₂(p) = (κ - p)(κ p (3κ + 3p + 8) + 6t)` leaves one sign change, so `ω₂` rises and
then falls. The main term is `(1/π) ∫₀^√t 4k (t - k²) φ_t(k) dk = (8/(15π)) t² √t + 3t²/8`, so

  `|∑_n d_n(t)² - ((8/(15π)) t² √t - t²/8)| ≤ ω₂(c) / 8 < (π/(3√3)) t √t`.

* `wellOmegaSq`, `wellOmegaSqDeriv`, `hasDerivAt_wellOmegaSq`, `exists_wellOmegaSq_peak`;
* `integral_mul_sq_wellPhase`, `sum_sq_wellDepth_eq_sub_integral`;
For `f(s) = s^(3/2)` the weight is `ω_{3/2}(k) = 3π k κ² / (κ + 2)` with sign polynomial
`2κ³ + 6κ² - tκ - 4t`, the main term is `3t²/16 + (4/(3π)) t √t`, and

  `|∑_n d_n(t)^(3/2) - (3t²/16 + (4/(3π) - 1/2) t √t)| ≤ ω_{3/2}(c) / 8 < 3π t / 16`.

* `integral_sq_sawtooth_wellPhase_eq`, `abs_sum_sq_wellDepth_sub_le`;
* `hasDerivAt_rpow_three_halves`: `s^(3/2)` has derivative `(3/2) √s` at every `s`;
* `wellOmegaThreeHalves`, `exists_wellOmegaThreeHalves_peak`;
* `integral_mul_threeHalves_wellPhase`, `sum_rpow_wellDepth_eq_sub_integral`;
* `integral_threeHalves_sawtooth_wellPhase_eq`, `abs_sum_rpow_wellDepth_sub_le`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The weight `ω₂(k) = 4π k κ³ / (κ + 2)`, `κ = √(t - k²)`, of the sawtooth remainder of the sum
of squared depths. -/
noncomputable def wellOmegaSq (t k : ℝ) : ℝ :=
  4 * π * k * √(t - k ^ 2) ^ 3 / (√(t - k ^ 2) + 2)

/-- The derivative `ω₂'(k) = 4π κ (κ² (κ + 2) - k² (2κ + 6)) / (κ + 2)²` of the weight. -/
noncomputable def wellOmegaSqDeriv (t k : ℝ) : ℝ :=
  4 * π * √(t - k ^ 2) *
      (√(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) - k ^ 2 * (2 * √(t - k ^ 2) + 6)) /
    (√(t - k ^ 2) + 2) ^ 2

theorem continuous_wellOmegaSq (t : ℝ) : Continuous (wellOmegaSq t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact ((continuous_const.mul continuous_id).mul (hκ.pow 3)).div (hκ.add continuous_const)
    fun k => by positivity

theorem continuous_wellOmegaSqDeriv (t : ℝ) : Continuous (wellOmegaSqDeriv t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact ((continuous_const.mul hκ).mul (((hκ.pow 2).mul (hκ.add continuous_const)).sub
    ((continuous_pow 2).mul ((continuous_const.mul hκ).add continuous_const)))).div
    ((hκ.add continuous_const).pow 2) fun k => by positivity

theorem wellOmegaSq_zero (t : ℝ) : wellOmegaSq t 0 = 0 := by simp [wellOmegaSq]

theorem wellOmegaSq_sqrt {t : ℝ} (ht : 0 ≤ t) : wellOmegaSq t √t = 0 := by
  simp [wellOmegaSq, sq_sqrt ht]

theorem hasDerivAt_wellOmegaSq {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (wellOmegaSq t) (wellOmegaSqDeriv t k) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hκ0 : √(t - k ^ 2) ≠ 0 := hκ.ne'
  have hκ2 : √(t - k ^ 2) + 2 ≠ 0 := by positivity
  have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
    have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
    simpa using h
  have hnum := ((hasDerivAt_id' k).const_mul (4 * π)).mul (h4.pow 3)
  have h := hnum.div (h4.add_const 2) hκ2
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [wellOmegaSqDeriv]
  field_simp
  ring

theorem hasDerivAt_wellOmegaSq_of_mem {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    HasDerivAt (wellOmegaSq t) (wellOmegaSqDeriv t k) k :=
  hasDerivAt_wellOmegaSq (sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩)

/-- At a root `p` of `q₂(κ) = 3κ³ + 8κ² - 2tκ - 6t` and with `κ² = t - k²`, the numerator of
`ω₂'` satisfies `p (κ² (κ + 2) - k² (2κ + 6)) = (κ - p)(κ p (3κ + 3p + 8) + 6t)`. -/
theorem mul_wellOmegaSq_num_eq {t k p κ : ℝ} (hκ : κ ^ 2 = t - k ^ 2)
    (hp : 3 * p ^ 3 + 8 * p ^ 2 - 2 * t * p - 6 * t = 0) :
    p * (κ ^ 2 * (κ + 2) - k ^ 2 * (2 * κ + 6)) =
      (κ - p) * (κ * p * (3 * κ + 3 * p + 8) + 6 * t) := by
  linear_combination κ * hp - p * (2 * κ + 6) * hκ

/-- The weight `ω₂` rises on `(0, c)` and falls on `(c, √t)`, with `c = √(t - p²)` and `p` the
root of `q₂`. -/
theorem exists_wellOmegaSq_peak {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Ioo 0 c, 0 ≤ wellOmegaSqDeriv t k) ∧
      ∀ k ∈ Ioo c √t, wellOmegaSqDeriv t k ≤ 0 := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hst : √t ^ 2 = t := sq_sqrt ht.le
  have hs3 : √t ^ 3 = t * √t := by rw [pow_succ, hst]
  have hcont : ContinuousOn (fun κ : ℝ => 3 * κ ^ 3 + 8 * κ ^ 2 - 2 * t * κ - 6 * t)
      (Icc 0 √t) := by fun_prop
  have hmem : (0 : ℝ) ∈ Icc ((fun κ : ℝ => 3 * κ ^ 3 + 8 * κ ^ 2 - 2 * t * κ - 6 * t) 0)
      ((fun κ : ℝ => 3 * κ ^ 3 + 8 * κ ^ 2 - 2 * t * κ - 6 * t) √t) := by
    simp only
    rw [hs3, hst]
    constructor
    · nlinarith
    · nlinarith [mul_pos ht hs]
  obtain ⟨p, hp, hpeq⟩ := intermediate_value_Icc hs.le hcont hmem
  simp only at hpeq
  have hp0 : 0 < p := by
    rcases hp.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpeq; norm_num at hpeq; linarith
  have hpt : p < √t := by
    rcases hp.2.lt_or_eq with h | h
    · exact h
    · rw [h, hs3, hst] at hpeq; nlinarith [mul_pos ht hs]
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
    have hid := mul_wellOmegaSq_num_eq hκsq hpeq
    have hpos : 0 < p * (√(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) -
        k ^ 2 * (2 * √(t - k ^ 2) + 6)) := by
      rw [hid]
      exact mul_pos (sub_pos.2 hκp) (by positivity)
    have hnum : 0 < √(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) - k ^ 2 * (2 * √(t - k ^ 2) + 6) :=
      pos_of_mul_pos_right hpos hp0.le
    rw [wellOmegaSqDeriv]
    exact div_nonneg (mul_nonneg (by positivity) hnum.le) (by positivity)
  · intro k hk
    have hc0 : 0 ≤ √(t - p ^ 2) := sqrt_nonneg _
    have hk2 : t - p ^ 2 < k ^ 2 := by
      have h := mul_self_lt_mul_self hc0 hk.1
      rw [← sq, ← sq, hc2] at h
      exact h
    have hkt : k ^ 2 < t := sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1], hk.2⟩
    have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt (by linarith)
    have hκp : √(t - k ^ 2) < p := by
      rw [show p = √(p ^ 2) from (sqrt_sq hp0.le).symm]
      exact sqrt_lt_sqrt (by linarith) (by linarith)
    have hid := mul_wellOmegaSq_num_eq hκsq hpeq
    have hneg : p * (√(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) -
        k ^ 2 * (2 * √(t - k ^ 2) + 6)) < 0 := by
      rw [hid]
      exact mul_neg_of_neg_of_pos (sub_neg.2 hκp) (by positivity)
    have hnum : √(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) - k ^ 2 * (2 * √(t - k ^ 2) + 6) < 0 := by
      nlinarith
    rw [wellOmegaSqDeriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum.le) (by positivity)

/-- The main term at exponent two:
`∫₀^√t 4k (t - k²) φ_t(k) dk = (8/15) t² √t + 3π t² / 8`. -/
theorem integral_mul_sq_wellPhase {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, 2 * k * (2 * (t - k ^ 2)) * wellPhase t k =
      8 / 15 * (t ^ 2 * √t) + 3 * π * t ^ 2 / 8 := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hst : √t ^ 2 = t := sq_sqrt ht.le
  have hA : Continuous fun k : ℝ => arcsin (k / √t) :=
    continuous_arcsin.comp (continuous_id.div_const _)
  have hκc : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hGc : Continuous fun k : ℝ => 4 / 3 * t * k ^ 3 - 4 / 5 * k ^ 5 -
      2 * (t - k ^ 2) ^ 2 * arcsin (k / √t) + k / 4 * (5 * t - 2 * k ^ 2) * √(t - k ^ 2) +
      3 * t ^ 2 / 4 * arcsin (k / √t) :=
    ((((continuous_const.mul (continuous_pow 3)).sub
      (continuous_const.mul (continuous_pow 5))).sub
      ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).pow 2)).mul hA)).add
      (((continuous_id.div_const 4).mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).mul hκc)).add
      (continuous_const.mul hA)
  have hderiv : ∀ k ∈ Ioo 0 √t, HasDerivAt (fun k : ℝ => 4 / 3 * t * k ^ 3 - 4 / 5 * k ^ 5 -
      2 * (t - k ^ 2) ^ 2 * arcsin (k / √t) + k / 4 * (5 * t - 2 * k ^ 2) * √(t - k ^ 2) +
      3 * t ^ 2 / 4 * arcsin (k / √t)) (2 * k * (2 * (t - k ^ 2)) * wellPhase t k) k := by
    intro k hk
    have hk' : k ∈ Ioo (-√t) √t := ⟨by linarith [hk.1], hk.2⟩
    have hkt := sq_lt_of_mem_Ioo ht hk'
    have hpos : 0 < t - k ^ 2 := by linarith
    have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
    have hsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
    have h3 := hasDerivAt_arcsin_div_sqrt ht hk'
    have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
      have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
      simpa using h
    have h1 := (hasDerivAt_pow 3 k).const_mul (4 / 3 * t)
    have h2 := (hasDerivAt_pow 5 k).const_mul (4 / 5 : ℝ)
    have h5 := ((((hasDerivAt_pow 2 k).const_sub t).pow 2).const_mul (2 : ℝ)).mul h3
    have h6 := (((hasDerivAt_id' k).div_const 4).mul
      (((hasDerivAt_pow 2 k).const_mul (2 : ℝ)).const_sub (5 * t))).mul h4
    have h := (((h1.sub h2).sub h5).add h6).add (h3.const_mul (3 * t ^ 2 / 4))
    refine h.congr_deriv ?_
    rw [wellPhase]
    simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.mul_apply, Pi.pow_apply]
    field_simp
    generalize √(t - k ^ 2) = κ at hsq ⊢
    have ht' : t = κ ^ 2 + k ^ 2 := by linarith
    subst ht'
    ring
  have hint : IntervalIntegrable (fun k => 2 * k * (2 * (t - k ^ 2)) * wellPhase t k)
      volume 0 √t :=
    (((continuous_const.mul continuous_id).mul (continuous_const.mul
      (continuous_const.sub (continuous_pow 2)))).mul (continuous_wellPhase t)).intervalIntegrable
      0 √t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hGc.continuousOn hderiv hint]
  have h3 : √t ^ 3 = t * √t := by rw [pow_succ, hst]
  have h5 : √t ^ 5 = t ^ 2 * √t := by
    rw [show √t ^ 5 = (√t ^ 2) ^ 2 * √t by ring, hst]
  simp only [div_self hs.ne', arcsin_one, hst, sub_self, sqrt_zero, zero_div, arcsin_zero, h3, h5]
  ring

/-- The level sum at exponent two:
`∑_n d_n(t)² = (8/(15π)) t² √t - t²/8 - ∫₀^√t 4k (t - k²) ψ(φ_t(k)/π) dk` for `t > 0`. -/
theorem sum_sq_wellDepth_eq_sub_integral {t : ℝ} (ht : 0 < t) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ 2 =
      8 / (15 * π) * (t ^ 2 * √t) - t ^ 2 / 8 -
        ∫ k in (0 : ℝ)..√t, 2 * k * (2 * (t - k ^ 2)) * sawtooth (wellPhase t k / π) := by
  have h := sum_wellDepth_eq ht (f := fun s => s ^ 2) (f' := fun s => 2 * s)
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (continuous_const.mul continuous_id).continuousOn
  rw [h, integral_mul_sq_wellPhase ht]
  field_simp
  ring

/-- The sawtooth remainder at exponent two:
`∫₀^√t 4k (t - k²) ψ(φ_t(k)/π) dk = -∫₀^√t Ψ(φ_t(k)/π) ω₂'(k) dk`. -/
theorem integral_sq_sawtooth_wellPhase_eq {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, 2 * k * (2 * (t - k ^ 2)) * sawtooth (wellPhase t k / π) =
      -∫ k in (0 : ℝ)..√t, sawtoothPrimitive (wellPhase t k / π) * wellOmegaSqDeriv t k := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hcomm : ∫ k in (0 : ℝ)..√t, 2 * k * (2 * (t - k ^ 2)) * sawtooth (wellPhase t k / π) =
      ∫ k in (0 : ℝ)..√t, sawtooth (wellPhase t k / π) * (2 * k * (2 * (t - k ^ 2))) :=
    intervalIntegral.integral_congr fun k _ => mul_comm _ _
  have hφ : StrictMono fun k => wellPhase t k / π :=
    fun a b h => div_lt_div_of_pos_right (wellPhase_strictMono t h) pi_pos
  have hφd : ∀ x ∈ Ioo 0 √t, HasDerivAt (fun k => wellPhase t k / π)
      ((1 + 2 * (1 / √(t - x ^ 2))) / π) x := fun x hx =>
    (hasDerivAt_wellPhase ht ⟨by linarith [hx.1], hx.2⟩).div_const π
  have hg : ∀ x ∈ Ioo 0 √t,
      (1 + 2 * (1 / √(t - x ^ 2))) / π * wellOmegaSq t x = 2 * x * (2 * (t - x ^ 2)) := by
    intro x hx
    have hxt := sq_lt_of_mem_Ioo ht ⟨by linarith [hx.1], hx.2⟩
    have hκ : 0 < √(t - x ^ 2) := sqrt_pos.2 (by linarith)
    have hκsq : √(t - x ^ 2) ^ 2 = t - x ^ 2 := sq_sqrt (by linarith)
    have hκ2 : √(t - x ^ 2) + 2 ≠ 0 := by positivity
    rw [wellOmegaSq, show √(t - x ^ 2) ^ 3 = (t - x ^ 2) * √(t - x ^ 2) by
      rw [pow_succ, hκsq]]
    field_simp
    ring
  have hgc : Continuous fun k : ℝ => 2 * k * (2 * (t - k ^ 2)) :=
    (continuous_const.mul continuous_id).mul
      (continuous_const.mul (continuous_const.sub (continuous_pow 2)))
  rw [hcomm, integral_sawtooth_comp_mul_eq hs.le hφ ((continuous_wellPhase t).div_const π)
    (continuous_wellOmegaSq t).continuousOn hφd
    (fun x hx => hasDerivAt_wellOmegaSq_of_mem ht hx) hg (hgc.intervalIntegrable 0 √t)
    ((continuous_wellOmegaSqDeriv t).intervalIntegrable 0 √t), wellOmegaSq_sqrt ht.le,
    wellOmegaSq_zero]
  ring

/-- The sawtooth remainder at exponent two is at most `ω₂(c) / 8`, `c` the peak of the weight. -/
theorem abs_integral_sq_sawtooth_wellPhase_le {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Icc 0 √t, wellOmegaSq t k ≤ wellOmegaSq t c) ∧
      |∫ k in (0 : ℝ)..√t, 2 * k * (2 * (t - k ^ 2)) * sawtooth (wellPhase t k / π)| ≤
        wellOmegaSq t c / 8 := by
  obtain ⟨c, hc, hrise, hfall⟩ := exists_wellOmegaSq_peak ht
  have hωd : ∀ x ∈ Ioo 0 √t, HasDerivAt (wellOmegaSq t) (wellOmegaSqDeriv t x) x :=
    fun x hx => hasDerivAt_wellOmegaSq_of_mem ht hx
  refine ⟨c, hc, le_of_rise_fall hc.1.le hc.2.le (continuous_wellOmegaSq t).continuousOn hωd
    hrise hfall, ?_⟩
  rw [integral_sq_sawtooth_wellPhase_eq ht, abs_neg]
  exact abs_integral_sawtoothPrimitive_comp_mul_le hc.1.le hc.2.le
    ((continuous_wellPhase t).div_const π) (continuous_wellOmegaSq t).continuousOn hωd
    ((continuous_wellOmegaSqDeriv t).intervalIntegrable 0 √t) hrise hfall (wellOmegaSq_zero t)
    (wellOmegaSq_sqrt ht.le)

/-- Inside `(0, √t)` the weight at exponent two stays below `4π k κ² ≤ 8 (π/(3√3)) t √t`. -/
theorem wellOmegaSq_lt {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    wellOmegaSq t k < 8 * (π / (3 * √3) * (t * √t)) := by
  have hkt : k ^ 2 < t := sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 (by linarith)
  have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt (by linarith)
  have h3 : 0 < √3 := sqrt_pos.2 (by norm_num)
  have h33 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hk0 : 0 < k := hk.1
  have h1 : wellOmegaSq t k < 4 * π * k * √(t - k ^ 2) ^ 2 := by
    rw [wellOmegaSq, div_lt_iff₀ (by positivity)]
    have h8 : 0 < 8 * π * k * √(t - k ^ 2) ^ 2 :=
      mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) hk0) (pow_pos hκ 2)
    nlinarith
  have ha2 : (3 * √3 * (k * √(t - k ^ 2) ^ 2)) ^ 2 = 27 * (k ^ 2 * (t - k ^ 2) ^ 2) := by
    calc (3 * √3 * (k * √(t - k ^ 2) ^ 2)) ^ 2
        = 9 * √3 ^ 2 * (k ^ 2 * (√(t - k ^ 2) ^ 2) ^ 2) := by ring
      _ = 27 * (k ^ 2 * (t - k ^ 2) ^ 2) := by rw [h33, hκsq]; ring
  have hb2 : (2 * (t * √t)) ^ 2 = 4 * t ^ 3 := by
    calc (2 * (t * √t)) ^ 2 = 4 * t ^ 2 * √t ^ 2 := by ring
      _ = 4 * t ^ 3 := by rw [sq_sqrt ht.le]; ring
  have h2 : 3 * √3 * (k * √(t - k ^ 2) ^ 2) ≤ 2 * (t * √t) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [ha2, hb2]
    nlinarith [mul_nonneg (sq_nonneg (t - 3 * k ^ 2)) (by linarith : (0 : ℝ) ≤ 4 * t - 3 * k ^ 2)]
  have h4 : 4 * π * k * √(t - k ^ 2) ^ 2 ≤ 8 * (π / (3 * √3) * (t * √t)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * π)]
  linarith

/-- The level sum at exponent two:
`|∑_n d_n(t)² - ((8/(15π)) t² √t - t²/8)| ≤ ω₂(c) / 8 < (π/(3√3)) t √t`. -/
theorem abs_sum_sq_wellDepth_sub_le {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Icc 0 √t, wellOmegaSq t k ≤ wellOmegaSq t c) ∧
      |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ 2 -
          (8 / (15 * π) * (t ^ 2 * √t) - t ^ 2 / 8)| ≤ wellOmegaSq t c / 8 ∧
        wellOmegaSq t c / 8 < π / (3 * √3) * (t * √t) := by
  obtain ⟨c, hc, hmax, hR⟩ := abs_integral_sq_sawtooth_wellPhase_le ht
  refine ⟨c, hc, hmax, ?_, ?_⟩
  · rw [sum_sq_wellDepth_eq_sub_integral ht, sub_sub_cancel_left, abs_neg]
    exact hR
  · have h := wellOmegaSq_lt ht hc
    linarith

theorem abs_sum_sq_wellDepth_sub_lt {t : ℝ} (ht : 0 < t) :
    |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ 2 -
        (8 / (15 * π) * (t ^ 2 * √t) - t ^ 2 / 8)| < π / (3 * √3) * (t * √t) := by
  obtain ⟨c, _, _, h1, h2⟩ := abs_sum_sq_wellDepth_sub_le ht
  exact h1.trans_lt h2

/-- `s^(3/2)` has derivative `(3/2) √s` at every real `s`, including `s = 0`. -/
theorem hasDerivAt_rpow_three_halves (s : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ (3 / 2 : ℝ)) (3 / 2 * √s) s := by
  have h := Real.hasDerivAt_rpow_const (x := s) (p := 3 / 2) (Or.inr (by norm_num))
  convert h using 1
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- The weight `ω_{3/2}(k) = 3π k κ² / (κ + 2)`, `κ = √(t - k²)`, of the sawtooth remainder of
`∑_n d_n(t)^(3/2)`. -/
noncomputable def wellOmegaThreeHalves (t k : ℝ) : ℝ :=
  3 * π * k * √(t - k ^ 2) ^ 2 / (√(t - k ^ 2) + 2)

/-- The derivative `ω_{3/2}'(k) = 3π (κ² (κ + 2) - k² (κ + 4)) / (κ + 2)²` of the weight. -/
noncomputable def wellOmegaThreeHalvesDeriv (t k : ℝ) : ℝ :=
  3 * π * (√(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) - k ^ 2 * (√(t - k ^ 2) + 4)) /
    (√(t - k ^ 2) + 2) ^ 2

theorem continuous_wellOmegaThreeHalves (t : ℝ) : Continuous (wellOmegaThreeHalves t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact ((continuous_const.mul continuous_id).mul (hκ.pow 2)).div (hκ.add continuous_const)
    fun k => by positivity

theorem continuous_wellOmegaThreeHalvesDeriv (t : ℝ) :
    Continuous (wellOmegaThreeHalvesDeriv t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (continuous_const.mul (((hκ.pow 2).mul (hκ.add continuous_const)).sub
    ((continuous_pow 2).mul (hκ.add continuous_const)))).div
    ((hκ.add continuous_const).pow 2) fun k => by positivity

theorem wellOmegaThreeHalves_zero (t : ℝ) : wellOmegaThreeHalves t 0 = 0 := by
  simp [wellOmegaThreeHalves]

theorem wellOmegaThreeHalves_sqrt {t : ℝ} (ht : 0 ≤ t) : wellOmegaThreeHalves t √t = 0 := by
  simp [wellOmegaThreeHalves, sq_sqrt ht]

theorem hasDerivAt_wellOmegaThreeHalves {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (wellOmegaThreeHalves t) (wellOmegaThreeHalvesDeriv t k) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hκ0 : √(t - k ^ 2) ≠ 0 := hκ.ne'
  have hκ2 : √(t - k ^ 2) + 2 ≠ 0 := by positivity
  have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
    have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
    simpa using h
  have hnum := ((hasDerivAt_id' k).const_mul (3 * π)).mul (h4.pow 2)
  have h := hnum.div (h4.add_const 2) hκ2
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [wellOmegaThreeHalvesDeriv]
  field_simp
  ring

theorem hasDerivAt_wellOmegaThreeHalves_of_mem {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    HasDerivAt (wellOmegaThreeHalves t) (wellOmegaThreeHalvesDeriv t k) k :=
  hasDerivAt_wellOmegaThreeHalves
    (sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩)

/-- At a root `p` of `2κ³ + 6κ² - tκ - 4t` and with `κ² = t - k²`, the numerator of
`ω_{3/2}'` satisfies `p (κ² (κ + 2) - k² (κ + 4)) = (κ - p)(2κ p (κ + p) + 6κ p + 4t)`. -/
theorem mul_wellOmegaThreeHalves_num_eq {t k p κ : ℝ} (hκ : κ ^ 2 = t - k ^ 2)
    (hp : 2 * p ^ 3 + 6 * p ^ 2 - t * p - 4 * t = 0) :
    p * (κ ^ 2 * (κ + 2) - k ^ 2 * (κ + 4)) =
      (κ - p) * (2 * κ * p * (κ + p) + 6 * κ * p + 4 * t) := by
  linear_combination κ * hp - p * (κ + 4) * hκ

/-- The weight `ω_{3/2}` rises on `(0, c)` and falls on `(c, √t)`, with `c = √(t - p²)` and `p`
the root of `2κ³ + 6κ² - tκ - 4t`. -/
theorem exists_wellOmegaThreeHalves_peak {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Ioo 0 c, 0 ≤ wellOmegaThreeHalvesDeriv t k) ∧
      ∀ k ∈ Ioo c √t, wellOmegaThreeHalvesDeriv t k ≤ 0 := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hst : √t ^ 2 = t := sq_sqrt ht.le
  have hs3 : √t ^ 3 = t * √t := by rw [pow_succ, hst]
  have hcont : ContinuousOn (fun κ : ℝ => 2 * κ ^ 3 + 6 * κ ^ 2 - t * κ - 4 * t)
      (Icc 0 √t) := by fun_prop
  have hmem : (0 : ℝ) ∈ Icc ((fun κ : ℝ => 2 * κ ^ 3 + 6 * κ ^ 2 - t * κ - 4 * t) 0)
      ((fun κ : ℝ => 2 * κ ^ 3 + 6 * κ ^ 2 - t * κ - 4 * t) √t) := by
    simp only
    rw [hs3, hst]
    constructor
    · nlinarith
    · nlinarith [mul_pos ht hs]
  obtain ⟨p, hp, hpeq⟩ := intermediate_value_Icc hs.le hcont hmem
  simp only at hpeq
  have hp0 : 0 < p := by
    rcases hp.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hpeq; norm_num at hpeq; linarith
  have hpt : p < √t := by
    rcases hp.2.lt_or_eq with h | h
    · exact h
    · rw [h, hs3, hst] at hpeq; nlinarith [mul_pos ht hs]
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
    have hid := mul_wellOmegaThreeHalves_num_eq hκsq hpeq
    have hpos : 0 < p * (√(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) -
        k ^ 2 * (√(t - k ^ 2) + 4)) := by
      rw [hid]
      exact mul_pos (sub_pos.2 hκp) (by positivity)
    have hnum : 0 < √(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) - k ^ 2 * (√(t - k ^ 2) + 4) :=
      pos_of_mul_pos_right hpos hp0.le
    rw [wellOmegaThreeHalvesDeriv]
    exact div_nonneg (mul_nonneg (by positivity) hnum.le) (by positivity)
  · intro k hk
    have hc0 : 0 ≤ √(t - p ^ 2) := sqrt_nonneg _
    have hk2 : t - p ^ 2 < k ^ 2 := by
      have h := mul_self_lt_mul_self hc0 hk.1
      rw [← sq, ← sq, hc2] at h
      exact h
    have hkt : k ^ 2 < t := sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1], hk.2⟩
    have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt (by linarith)
    have hκp : √(t - k ^ 2) < p := by
      rw [show p = √(p ^ 2) from (sqrt_sq hp0.le).symm]
      exact sqrt_lt_sqrt (by linarith) (by linarith)
    have hid := mul_wellOmegaThreeHalves_num_eq hκsq hpeq
    have hneg : p * (√(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) -
        k ^ 2 * (√(t - k ^ 2) + 4)) < 0 := by
      rw [hid]
      exact mul_neg_of_neg_of_pos (sub_neg.2 hκp) (by positivity)
    have hnum : √(t - k ^ 2) ^ 2 * (√(t - k ^ 2) + 2) - k ^ 2 * (√(t - k ^ 2) + 4) < 0 := by
      nlinarith
    rw [wellOmegaThreeHalvesDeriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum.le) (by positivity)

/-- The main term at exponent three halves:
`∫₀^√t 3k κ φ_t(k) dk = 3π t² / 16 + (4/3) t √t`. -/
theorem integral_mul_threeHalves_wellPhase {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, 2 * k * (3 / 2 * √(t - k ^ 2)) * wellPhase t k =
      3 * π * t ^ 2 / 16 + 4 / 3 * (t * √t) := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hst : √t ^ 2 = t := sq_sqrt ht.le
  have hA : Continuous fun k : ℝ => arcsin (k / √t) :=
    continuous_arcsin.comp (continuous_id.div_const _)
  have hκc : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hGc : Continuous fun k : ℝ => 3 / 8 * (k * (2 * k ^ 2 - t) * √(t - k ^ 2) +
      t ^ 2 * arcsin (k / √t)) - 2 * √(t - k ^ 2) ^ 3 * arcsin (k / √t) + 2 * t * k -
      2 / 3 * k ^ 3 :=
    (((continuous_const.mul (((continuous_id.mul
      ((continuous_const.mul (continuous_pow 2)).sub continuous_const)).mul hκc).add
      (continuous_const.mul hA))).sub ((continuous_const.mul (hκc.pow 3)).mul hA)).add
      (continuous_const.mul continuous_id)).sub (continuous_const.mul (continuous_pow 3))
  have hderiv : ∀ k ∈ Ioo 0 √t, HasDerivAt (fun k : ℝ => 3 / 8 * (k * (2 * k ^ 2 - t) *
      √(t - k ^ 2) + t ^ 2 * arcsin (k / √t)) - 2 * √(t - k ^ 2) ^ 3 * arcsin (k / √t) +
      2 * t * k - 2 / 3 * k ^ 3) (2 * k * (3 / 2 * √(t - k ^ 2)) * wellPhase t k) k := by
    intro k hk
    have hk' : k ∈ Ioo (-√t) √t := ⟨by linarith [hk.1], hk.2⟩
    have hkt := sq_lt_of_mem_Ioo ht hk'
    have hpos : 0 < t - k ^ 2 := by linarith
    have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
    have hsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
    have h3 := hasDerivAt_arcsin_div_sqrt ht hk'
    have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
      have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
      simpa using h
    have h1 := ((((hasDerivAt_id' k).mul (((hasDerivAt_pow 2 k).const_mul (2 : ℝ)).sub_const
      t)).mul h4).add (h3.const_mul (t ^ 2))).const_mul (3 / 8 : ℝ)
    have h2 := ((h4.pow 3).const_mul (2 : ℝ)).mul h3
    have h5 := (hasDerivAt_id' k).const_mul (2 * t)
    have h6 := (hasDerivAt_pow 3 k).const_mul (2 / 3 : ℝ)
    have h := ((h1.sub h2).add h5).sub h6
    refine h.congr_deriv ?_
    rw [wellPhase]
    simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.mul_apply, Pi.pow_apply]
    field_simp
    generalize √(t - k ^ 2) = κ at hsq ⊢
    have ht' : t = κ ^ 2 + k ^ 2 := by linarith
    subst ht'
    ring
  have hint : IntervalIntegrable (fun k => 2 * k * (3 / 2 * √(t - k ^ 2)) * wellPhase t k)
      volume 0 √t :=
    (((continuous_const.mul continuous_id).mul (continuous_const.mul hκc)).mul
      (continuous_wellPhase t)).intervalIntegrable 0 √t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hGc.continuousOn hderiv hint]
  have h3 : √t ^ 3 = t * √t := by rw [pow_succ, hst]
  simp only [div_self hs.ne', arcsin_one, hst, sub_self, sqrt_zero, zero_div, arcsin_zero, h3]
  ring

/-- The level sum at exponent three halves:
`∑_n d_n(t)^(3/2) = 3t²/16 + (4/(3π) - 1/2) t √t - ∫₀^√t 3k κ ψ(φ_t(k)/π) dk` for `t > 0`. -/
theorem sum_rpow_wellDepth_eq_sub_integral {t : ℝ} (ht : 0 < t) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) =
      3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t) -
        ∫ k in (0 : ℝ)..√t, 2 * k * (3 / 2 * √(t - k ^ 2)) * sawtooth (wellPhase t k / π) := by
  have h := sum_wellDepth_eq ht (f := fun s => s ^ (3 / 2 : ℝ)) (f' := fun s => 3 / 2 * √s)
    (fun s _ => hasDerivAt_rpow_three_halves s)
    (continuous_const.mul continuous_sqrt).continuousOn
  have h0 : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have ht32 : t ^ (3 / 2 : ℝ) = t * √t := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  simp only [h0, ht32] at h
  rw [h, integral_mul_threeHalves_wellPhase ht]
  field_simp
  ring

/-- The sawtooth remainder at exponent three halves:
`∫₀^√t 3k κ ψ(φ_t(k)/π) dk = -∫₀^√t Ψ(φ_t(k)/π) ω_{3/2}'(k) dk`. -/
theorem integral_threeHalves_sawtooth_wellPhase_eq {t : ℝ} (ht : 0 < t) :
    ∫ k in (0 : ℝ)..√t, 2 * k * (3 / 2 * √(t - k ^ 2)) * sawtooth (wellPhase t k / π) =
      -∫ k in (0 : ℝ)..√t,
          sawtoothPrimitive (wellPhase t k / π) * wellOmegaThreeHalvesDeriv t k := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hcomm : ∫ k in (0 : ℝ)..√t,
      2 * k * (3 / 2 * √(t - k ^ 2)) * sawtooth (wellPhase t k / π) =
      ∫ k in (0 : ℝ)..√t, sawtooth (wellPhase t k / π) * (2 * k * (3 / 2 * √(t - k ^ 2))) :=
    intervalIntegral.integral_congr fun k _ => mul_comm _ _
  have hφ : StrictMono fun k => wellPhase t k / π :=
    fun a b h => div_lt_div_of_pos_right (wellPhase_strictMono t h) pi_pos
  have hφd : ∀ x ∈ Ioo 0 √t, HasDerivAt (fun k => wellPhase t k / π)
      ((1 + 2 * (1 / √(t - x ^ 2))) / π) x := fun x hx =>
    (hasDerivAt_wellPhase ht ⟨by linarith [hx.1], hx.2⟩).div_const π
  have hg : ∀ x ∈ Ioo 0 √t, (1 + 2 * (1 / √(t - x ^ 2))) / π * wellOmegaThreeHalves t x =
      2 * x * (3 / 2 * √(t - x ^ 2)) := by
    intro x hx
    have hxt := sq_lt_of_mem_Ioo ht ⟨by linarith [hx.1], hx.2⟩
    have hκ : 0 < √(t - x ^ 2) := sqrt_pos.2 (by linarith)
    have hκ2 : √(t - x ^ 2) + 2 ≠ 0 := by positivity
    rw [wellOmegaThreeHalves]
    field_simp
  have hgc : Continuous fun k : ℝ => 2 * k * (3 / 2 * √(t - k ^ 2)) :=
    (continuous_const.mul continuous_id).mul
      (continuous_const.mul (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))))
  rw [hcomm, integral_sawtooth_comp_mul_eq hs.le hφ ((continuous_wellPhase t).div_const π)
    (continuous_wellOmegaThreeHalves t).continuousOn hφd
    (fun x hx => hasDerivAt_wellOmegaThreeHalves_of_mem ht hx) hg (hgc.intervalIntegrable 0 √t)
    ((continuous_wellOmegaThreeHalvesDeriv t).intervalIntegrable 0 √t),
    wellOmegaThreeHalves_sqrt ht.le, wellOmegaThreeHalves_zero]
  ring

/-- The sawtooth remainder at exponent three halves is at most `ω_{3/2}(c) / 8`, `c` the peak of
the weight. -/
theorem abs_integral_threeHalves_sawtooth_wellPhase_le {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Icc 0 √t, wellOmegaThreeHalves t k ≤ wellOmegaThreeHalves t c) ∧
      |∫ k in (0 : ℝ)..√t, 2 * k * (3 / 2 * √(t - k ^ 2)) * sawtooth (wellPhase t k / π)| ≤
        wellOmegaThreeHalves t c / 8 := by
  obtain ⟨c, hc, hrise, hfall⟩ := exists_wellOmegaThreeHalves_peak ht
  have hωd : ∀ x ∈ Ioo 0 √t,
      HasDerivAt (wellOmegaThreeHalves t) (wellOmegaThreeHalvesDeriv t x) x :=
    fun x hx => hasDerivAt_wellOmegaThreeHalves_of_mem ht hx
  refine ⟨c, hc, le_of_rise_fall hc.1.le hc.2.le
    (continuous_wellOmegaThreeHalves t).continuousOn hωd hrise hfall, ?_⟩
  rw [integral_threeHalves_sawtooth_wellPhase_eq ht, abs_neg]
  exact abs_integral_sawtoothPrimitive_comp_mul_le hc.1.le hc.2.le
    ((continuous_wellPhase t).div_const π) (continuous_wellOmegaThreeHalves t).continuousOn hωd
    ((continuous_wellOmegaThreeHalvesDeriv t).intervalIntegrable 0 √t) hrise hfall
    (wellOmegaThreeHalves_zero t) (wellOmegaThreeHalves_sqrt ht.le)

/-- Inside `(0, √t)` the weight at exponent three halves stays below `3π k κ ≤ 8 (3π t / 16)`. -/
theorem wellOmegaThreeHalves_lt {t k : ℝ} (ht : 0 < t) (hk : k ∈ Ioo 0 √t) :
    wellOmegaThreeHalves t k < 8 * (3 * π * t / 16) := by
  have hkt : k ^ 2 < t := sq_lt_of_mem_Ioo ht ⟨by linarith [hk.1, sqrt_nonneg t], hk.2⟩
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 (by linarith)
  have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt (by linarith)
  have hk0 : 0 < k := hk.1
  have h1 : wellOmegaThreeHalves t k < 3 * π * k * √(t - k ^ 2) := by
    rw [wellOmegaThreeHalves, div_lt_iff₀ (by positivity)]
    have h6 : 0 < 6 * π * k * √(t - k ^ 2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) hk0) hκ
    nlinarith
  have h2 : 2 * (k * √(t - k ^ 2)) ≤ t := by nlinarith [sq_nonneg (k - √(t - k ^ 2))]
  have h4 : 3 * π * k * √(t - k ^ 2) ≤ 8 * (3 * π * t / 16) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * π)]
  linarith

/-- The level sum at exponent three halves:
`|∑_n d_n(t)^(3/2) - (3t²/16 + (4/(3π) - 1/2) t √t)| ≤ ω_{3/2}(c) / 8 < 3π t / 16`. -/
theorem abs_sum_rpow_wellDepth_sub_le {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 √t, (∀ k ∈ Icc 0 √t, wellOmegaThreeHalves t k ≤ wellOmegaThreeHalves t c) ∧
      |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) -
          (3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t))| ≤
        wellOmegaThreeHalves t c / 8 ∧ wellOmegaThreeHalves t c / 8 < 3 * π * t / 16 := by
  obtain ⟨c, hc, hmax, hR⟩ := abs_integral_threeHalves_sawtooth_wellPhase_le ht
  refine ⟨c, hc, hmax, ?_, ?_⟩
  · rw [sum_rpow_wellDepth_eq_sub_integral ht, sub_sub_cancel_left, abs_neg]
    exact hR
  · have h := wellOmegaThreeHalves_lt ht hc
    linarith

theorem abs_sum_rpow_wellDepth_sub_lt {t : ℝ} (ht : 0 < t) :
    |∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) -
        (3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t))| < 3 * π * t / 16 := by
  obtain ⟨c, _, _, h1, h2⟩ := abs_sum_rpow_wellDepth_sub_le ht
  exact h1.trans_lt h2

end LiebThirringSum
