import LiebThirringSum.PartitionChord

/-!
# Pinched densities: no partition beats the trivial one

For a `1`-periodic continuous `ρ` with `lo² ≤ ρ ≤ hi²` on `[0, 1]` and `N = ∫₀¹ ρ`, every
continuously differentiable partition `w₁² + w₂² = 1` of period `1` with `μ ≤ |w₁| ≤ M` on a period
has `m = ∫₀¹ w₁² ρ` and `A = ∫₀¹ w₁²` on the two lines `m ≤ μ² N + hi² (A - μ²)` and
`m ≤ M² N - lo² (M² - A)`.

* `cube_div_sq_le_two_level`: on these lines `m³/A² ≤ μ² N³ + (M² - μ²) C` for every
  `C ≥ max (N³, hi⁶ (N - lo²)/(hi² - lo²))`: the bathtub of the two-level density with the same `N`;
* `pinched_closing`: with the chord price `8 lo² (1 - M μ - √(1 - M²) √(1 - μ²))`, the localized
  branch stays below `π² N⁵` when `π² (C - N³) C ≤ 12 lo² N³`;
* `pinched_localized_le`: `3 N² LB_w(ρ) ≤ π² N⁵` for every partition `w`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The vertex law of the two-level bathtub: `m³/A² ≤ p N³ + (q - p) C` on the two lines
`m ≤ p N + hi² (A - p)` and `m ≤ q N - lo² (q - A)`. -/
theorem cube_div_sq_le_two_level {lo2 hi2 N C p q A m : ℝ} (hlo0 : 0 ≤ lo2) (hlh : lo2 < hi2)
    (hNlo : lo2 ≤ N) (hC1 : N ^ 3 ≤ C) (hC2 : hi2 ^ 3 * (N - lo2) ≤ C * (hi2 - lo2))
    (hp : 0 ≤ p) (hpA : p ≤ A) (hAq : A ≤ q) (hm0 : 0 ≤ m)
    (h1 : m ≤ p * N + hi2 * (A - p)) (h2 : m ≤ q * N - lo2 * (q - A)) :
    m ^ 3 / A ^ 2 ≤ p * N ^ 3 + (q - p) * C := by
  have hN : 0 ≤ N := hlo0.trans hNlo
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have hqp : 0 ≤ q - p := by linarith
  rcases (hp.trans hpA).eq_or_lt with hA | hA
  · rw [← hA]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    positivity
  · obtain ⟨l, hl⟩ : ∃ l, l = m / A := ⟨_, rfl⟩
    have hl0 : 0 ≤ l := hl ▸ div_nonneg hm0 hA.le
    have hl2 : 0 ≤ l ^ 2 := sq_nonneg l
    have key : m ^ 3 / A ^ 2 = 3 * l ^ 2 * m - 2 * l ^ 3 * A := by
      rw [hl]
      exact (tangent_cube_div_sq_self m hA).symm
    have cube : ∀ z : ℝ, 0 ≤ z → 3 * l ^ 2 * z - 2 * l ^ 3 ≤ z ^ 3 := fun z hz ↦ by
      nlinarith [mul_nonneg (sq_nonneg (z - l)) (by linarith : 0 ≤ z + 2 * l)]
    have e1 : p * (3 * l ^ 2 * N - 2 * l ^ 3) ≤ p * N ^ 3 :=
      mul_le_mul_of_nonneg_left (cube N hN) hp
    have e2 : 3 * l ^ 2 * (m - p * N) - 2 * l ^ 3 * (A - p) ≤ (q - p) * C := by
      obtain ⟨a, ha⟩ : ∃ a, a = A - p := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = m - p * N := ⟨_, rfl⟩
      rw [← ha, ← hy]
      have ha0 : 0 ≤ a := by linarith
      have haq : a ≤ q - p := by linarith
      have hy1 : y ≤ hi2 * a := by
        rw [ha, hy]
        linarith
      have hy2 : y ≤ (q - p) * N - lo2 * ((q - p) - a) := by
        rw [ha, hy]
        linarith
      rcases le_total (3 * hi2) (2 * l) with hb | hb
      · have t1 : 3 * l ^ 2 * y ≤ 3 * l ^ 2 * (hi2 * a) :=
          mul_le_mul_of_nonneg_left hy1 (by positivity)
        have t2 : l ^ 2 * a * (3 * hi2 - 2 * l) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl2 ha0) (by linarith)
        nlinarith [mul_nonneg hqp hC0]
      · rcases le_total (2 * l) (3 * lo2) with hc | hc
        · have t1 : 3 * l ^ 2 * y ≤ 3 * l ^ 2 * ((q - p) * N - lo2 * ((q - p) - a)) :=
            mul_le_mul_of_nonneg_left hy2 (by positivity)
          have t2 : a * (l ^ 2 * (3 * lo2 - 2 * l)) ≤ (q - p) * (l ^ 2 * (3 * lo2 - 2 * l)) :=
            mul_le_mul_of_nonneg_right haq (mul_nonneg hl2 (by linarith))
          have t4 : (q - p) * (3 * l ^ 2 * N - 2 * l ^ 3) ≤ (q - p) * C :=
            mul_le_mul_of_nonneg_left ((cube N hN).trans hC1) hqp
          nlinarith
        · have hd : 0 < hi2 - lo2 := by linarith
          have u1 : (2 * l - 3 * lo2) * y ≤ (2 * l - 3 * lo2) * (hi2 * a) :=
            mul_le_mul_of_nonneg_left hy1 (by linarith)
          have u2 : (3 * hi2 - 2 * l) * y
              ≤ (3 * hi2 - 2 * l) * ((q - p) * N - lo2 * ((q - p) - a)) :=
            mul_le_mul_of_nonneg_left hy2 (by linarith)
          have u3 : 3 * (hi2 - lo2) * y - 2 * l * (hi2 - lo2) * a
              ≤ (3 * hi2 - 2 * l) * ((q - p) * (N - lo2)) := by linarith [u1, u2]
          have u4 : l ^ 2 * (3 * (hi2 - lo2) * y - 2 * l * (hi2 - lo2) * a)
              ≤ l ^ 2 * ((3 * hi2 - 2 * l) * ((q - p) * (N - lo2))) :=
            mul_le_mul_of_nonneg_left u3 hl2
          have u5 : l ^ 2 * (3 * hi2 - 2 * l) ≤ hi2 ^ 3 := by
            nlinarith [mul_nonneg (sq_nonneg (hi2 - l)) (by linarith : 0 ≤ hi2 + 2 * l)]
          have u6 : l ^ 2 * (3 * hi2 - 2 * l) * ((q - p) * (N - lo2))
              ≤ hi2 ^ 3 * ((q - p) * (N - lo2)) :=
            mul_le_mul_of_nonneg_right u5 (mul_nonneg hqp (by linarith))
          have u7 : hi2 ^ 3 * ((q - p) * (N - lo2)) ≤ (q - p) * (C * (hi2 - lo2)) := by
            linarith [mul_le_mul_of_nonneg_left hC2 hqp]
          have u8 : (hi2 - lo2) * (3 * l ^ 2 * y - 2 * l ^ 3 * a)
              ≤ (hi2 - lo2) * ((q - p) * C) := by
            linarith [u4, u6, u7]
          exact le_of_mul_le_mul_left u8 hd
    have hsplit : 3 * l ^ 2 * m - 2 * l ^ 3 * A
        = p * (3 * l ^ 2 * N - 2 * l ^ 3) + (3 * l ^ 2 * (m - p * N) - 2 * l ^ 3 * (A - p)) := by
      ring
    rw [key, hsplit]
    linarith

/-- The closing step: the two-level gain against the chord price stays below `π² N⁵` when
`π² (C - N³) C ≤ 12 lo² N³`. -/
theorem pinched_closing {lo2 N C M μ G Pr : ℝ} (hN : 0 < N) (hμ : 0 ≤ μ)
    (hμM : μ ≤ M) (hM1 : M ≤ 1) (hlo : 0 ≤ lo2)
    (hcond : π ^ 2 * (C - N ^ 3) * C ≤ 12 * lo2 * N ^ 3)
    (hG : G ≤ μ ^ 2 * N ^ 3 + (M ^ 2 - μ ^ 2) * C)
    (hPr : 8 * lo2 * (1 - M * μ - √(1 - M ^ 2) * √(1 - μ ^ 2)) ≤ Pr) :
    π ^ 2 * N ^ 2 * G - 3 * N ^ 2 * Pr ≤ π ^ 2 * N ^ 5 := by
  have hM0 : 0 ≤ M := hμ.trans hμM
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - μ ^ 2) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = √(1 - M ^ 2) := ⟨_, rfl⟩
  rw [← hs, ← ht] at hPr
  have hs2 : s ^ 2 = 1 - μ ^ 2 := by
    rw [hs]
    exact Real.sq_sqrt (by nlinarith)
  have ht2 : t ^ 2 = 1 - M ^ 2 := by
    rw [ht]
    exact Real.sq_sqrt (by nlinarith)
  have hts : t ≤ s := by
    rw [hs, ht]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have hπ : 0 < π ^ 2 := by positivity
  have hN3 : 0 < N ^ 3 := by positivity
  have hc : 8 * lo2 * (1 - M * μ - t * s) = 4 * lo2 * (M - μ) ^ 2 + 4 * lo2 * (s - t) ^ 2 := by
    linear_combination (-4 * lo2) * hs2 - 4 * lo2 * ht2
  have hGe : μ ^ 2 * N ^ 3 + (M ^ 2 - μ ^ 2) * C
      = N ^ 3 + ((s - t) * ((s - t) + 2 * t) * (C - N ^ 3) - t ^ 2 * N ^ 3) := by
    linear_combination (N ^ 3 - C) * hs2 + C * ht2
  have hPr' : 12 * lo2 * (s - t) ^ 2 ≤ 3 * Pr := by
    linarith [mul_nonneg hlo (sq_nonneg (M - μ))]
  have hamgm : 2 * (C - N ^ 3) * N ^ 3 * (s - t) * t
      ≤ t ^ 2 * N ^ 6 + (C - N ^ 3) ^ 2 * (s - t) ^ 2 := by
    linarith [sq_nonneg (N ^ 3 * t - (C - N ^ 3) * (s - t))]
  have k1 : N ^ 3 * ((s - t) * ((s - t) + 2 * t) * (C - N ^ 3) - t ^ 2 * N ^ 3)
      ≤ (C - N ^ 3) * C * (s - t) ^ 2 := by
    linarith [hamgm]
  have k2 : π ^ 2 * (C - N ^ 3) * C * (s - t) ^ 2 ≤ 12 * lo2 * N ^ 3 * (s - t) ^ 2 :=
    mul_le_mul_of_nonneg_right hcond (sq_nonneg (s - t))
  have key : N ^ 3 * (π ^ 2 * ((s - t) * ((s - t) + 2 * t) * (C - N ^ 3) - t ^ 2 * N ^ 3))
      ≤ N ^ 3 * (12 * lo2 * (s - t) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left k1 hπ.le]
  have key' : π ^ 2 * ((s - t) * ((s - t) + 2 * t) * (C - N ^ 3) - t ^ 2 * N ^ 3)
      ≤ 12 * lo2 * (s - t) ^ 2 :=
    le_of_mul_le_mul_left key hN3
  rw [hGe] at hG
  have h1 := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ π ^ 2 * N ^ 2)
  have h2 := mul_le_mul_of_nonneg_left key' (sq_nonneg N)
  have h3 := mul_le_mul_of_nonneg_left hPr' (sq_nonneg N)
  linarith

/-- On a pinched density `lo² ≤ ρ ≤ hi²`, `3 N² LB_w(ρ) ≤ π² N⁵` for every continuously
differentiable partition `w₁² + w₂² = 1` of period `1`, as soon as `π² (C - N³) C ≤ 12 lo² N³`
for some `C ≥ max (N³, hi⁶ (N - lo²)/(hi² - lo²))`. -/
theorem pinched_localized_le {ρ w₁ w₂ : ℝ → ℝ} {lo2 hi2 C : ℝ} (hρ : Continuous ρ)
    (hlo : ∀ x ∈ Icc (0 : ℝ) 1, lo2 ≤ ρ x) (hhi : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ≤ hi2)
    (hlo0 : 0 < lo2) (hlh : lo2 < hi2)
    (hw₁ : ContDiff ℝ 1 w₁) (hw₂ : ContDiff ℝ 1 w₂)
    (hp₁ : Function.Periodic w₁ 1) (hp₂ : Function.Periodic w₂ 1)
    (hpart : ∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1)
    (hC1 : (∫ x in (0 : ℝ)..1, ρ x) ^ 3 ≤ C)
    (hC2 : hi2 ^ 3 * ((∫ x in (0 : ℝ)..1, ρ x) - lo2) ≤ C * (hi2 - lo2))
    (hcond : π ^ 2 * (C - (∫ x in (0 : ℝ)..1, ρ x) ^ 3) * C
      ≤ 12 * lo2 * (∫ x in (0 : ℝ)..1, ρ x) ^ 3) :
    3 * (∫ x in (0 : ℝ)..1, ρ x) ^ 2
        * (π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x) ^ 3
            / (∫ x in (0 : ℝ)..1, w₁ x ^ 2) ^ 2)
          - ∫ x in (0 : ℝ)..1, ρ x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2))
      ≤ π ^ 2 * (∫ x in (0 : ℝ)..1, ρ x) ^ 5 := by
  obtain ⟨M, μ, hμ, hμM, hM1, hrange, hprice⟩ := partition_chord_price hw₁ hw₂ hp₁ hp₂ hpart
  have hc₁ : Continuous w₁ := hw₁.continuous
  obtain ⟨-, hd₁⟩ := contDiff_one_iff_deriv.mp hw₁
  obtain ⟨-, hd₂⟩ := contDiff_one_iff_deriv.mp hw₂
  have i01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hsq : ∀ x ∈ Icc (0 : ℝ) 1, μ ^ 2 ≤ w₁ x ^ 2 ∧ w₁ x ^ 2 ≤ M ^ 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrange x hx
    rw [← sq_abs (w₁ x)]
    exact ⟨pow_le_pow_left₀ hμ h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2⟩
  have iρ : IntervalIntegrable ρ volume 0 1 := hρ.intervalIntegrable _ _
  have iw : IntervalIntegrable (fun x ↦ w₁ x ^ 2) volume 0 1 :=
    (hc₁.pow 2).intervalIntegrable _ _
  have iwρ : IntervalIntegrable (fun x ↦ w₁ x ^ 2 * ρ x) volume 0 1 :=
    ((hc₁.pow 2).mul hρ).intervalIntegrable _ _
  have idd : IntervalIntegrable (fun x ↦ deriv w₁ x ^ 2 + deriv w₂ x ^ 2) volume 0 1 :=
    ((hd₁.pow 2).add (hd₂.pow 2)).intervalIntegrable _ _
  have iρd : IntervalIntegrable (fun x ↦ ρ x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)) volume 0 1 :=
    (hρ.mul ((hd₁.pow 2).add (hd₂.pow 2))).intervalIntegrable _ _
  have ic : ∀ c : ℝ, IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 :=
    fun c ↦ intervalIntegrable_const
  have hNlo : lo2 ≤ ∫ x in (0 : ℝ)..1, ρ x := by
    have h := intervalIntegral.integral_mono_on i01 (ic lo2) iρ hlo
    simpa using h
  have hpA : μ ^ 2 ≤ ∫ x in (0 : ℝ)..1, w₁ x ^ 2 := by
    have h := intervalIntegral.integral_mono_on i01 (ic _) iw (fun x hx ↦ (hsq x hx).1)
    simpa using h
  have hAq : (∫ x in (0 : ℝ)..1, w₁ x ^ 2) ≤ M ^ 2 := by
    have h := intervalIntegral.integral_mono_on i01 iw (ic _) (fun x hx ↦ (hsq x hx).2)
    simpa using h
  have hm0 : 0 ≤ ∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x :=
    intervalIntegral.integral_nonneg i01 fun x hx ↦
      mul_nonneg (sq_nonneg _) (hlo0.le.trans (hlo x hx))
  have h1 : (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x)
      ≤ μ ^ 2 * (∫ x in (0 : ℝ)..1, ρ x) + hi2 * ((∫ x in (0 : ℝ)..1, w₁ x ^ 2) - μ ^ 2) := by
    have h : (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x)
        ≤ ∫ x in (0 : ℝ)..1, (μ ^ 2 * ρ x + hi2 * (w₁ x ^ 2 - μ ^ 2)) :=
      intervalIntegral.integral_mono_on i01 iwρ
        ((iρ.const_mul (μ ^ 2)).add ((iw.sub (ic (μ ^ 2))).const_mul hi2))
        (fun x hx ↦ by
          nlinarith [mul_nonneg (sub_nonneg.2 (hsq x hx).1) (sub_nonneg.2 (hhi x hx))])
    rw [intervalIntegral.integral_add (iρ.const_mul _) ((iw.sub (ic _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub iw (ic _)] at h
    simpa using h
  have h2 : (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x)
      ≤ M ^ 2 * (∫ x in (0 : ℝ)..1, ρ x) - lo2 * (M ^ 2 - ∫ x in (0 : ℝ)..1, w₁ x ^ 2) := by
    have h : (∫ x in (0 : ℝ)..1, w₁ x ^ 2 * ρ x)
        ≤ ∫ x in (0 : ℝ)..1, (M ^ 2 * ρ x - lo2 * (M ^ 2 - w₁ x ^ 2)) :=
      intervalIntegral.integral_mono_on i01 iwρ
        ((iρ.const_mul (M ^ 2)).sub (((ic (M ^ 2)).sub iw).const_mul lo2))
        (fun x hx ↦ by
          nlinarith [mul_nonneg (sub_nonneg.2 (hsq x hx).2) (sub_nonneg.2 (hlo x hx))])
    rw [intervalIntegral.integral_sub (iρ.const_mul _) (((ic _).sub iw).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (ic _) iw] at h
    simpa using h
  have hPr : 8 * lo2 * (1 - M * μ - √(1 - M ^ 2) * √(1 - μ ^ 2))
      ≤ ∫ x in (0 : ℝ)..1, ρ x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) := by
    have h : (∫ x in (0 : ℝ)..1, lo2 * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2))
        ≤ ∫ x in (0 : ℝ)..1, ρ x * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) :=
      intervalIntegral.integral_mono_on i01 (idd.const_mul lo2) iρd
        (fun x hx ↦ mul_le_mul_of_nonneg_right (hlo x hx) (by positivity))
    rw [intervalIntegral.integral_const_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left hprice hlo0.le]
  have hG := cube_div_sq_le_two_level hlo0.le hlh hNlo hC1 hC2 (sq_nonneg μ) hpA hAq hm0 h1 h2
  have hN : 0 < ∫ x in (0 : ℝ)..1, ρ x := hlo0.trans_le hNlo
  have hcl := pinched_closing hN hμ hμM hM1 hlo0.le hcond hG hPr
  linarith

end LiebThirringSum
