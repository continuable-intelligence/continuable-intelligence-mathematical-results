import LiebThirringSum.Kinetic

set_option autoImplicit false

/-!
# The exact defect of the Hölder inequality `X³ ≤ Y² N`

For a density `ρ ≥ 0` with `N = ∫ ρ`, `Y = ∫ ρ²` and `X = ∫ ρ^{5/3}`, the inequality
`X³ ≤ Y² N` comes from the pointwise weighted arithmetic-geometric step
`3 s^{5/3} ≤ s + 2 s²`. Its defect `f(s) = s + 2 s² - 3 s^{5/3}` factors as
`s (1 - s^{1/3})² (1 + 2 s^{1/3})`, so it vanishes exactly at `s ∈ {0, 1}`. At the scale
`c = Y/N` the defect mass `D = c ∫ f(ρ/c)` measures the density at values off `{0, c}`, and
the Hölder ratio is a function of `D/N` alone.

* `holderDefect_factor`, `holderDefect_nonneg`, `holderDefect_eq_zero_iff`: the pointwise law;
* `integral_holderDefect_div`: `∫ f(ρ/c) = N/c + 2 Y/c² - 3 X/c^{5/3}`;
* `defectMass_eq`: `D = 3 N - 3 X (N/Y)^{2/3}`;
* `holder_defect_cube`: `X³ = N Y² (1 - D/(3N))³`;
* `residual_first_iff_defectMass`: `9 N Y² < K₃^cl X³` iff `D < 3 N (1 - (9/K₃^cl)^{1/3})`.
-/

open MeasureTheory

namespace LiebThirringSum

/-- The pointwise defect of the step `3 s^{5/3} ≤ s + 2 s²`. -/
noncomputable def holderDefect (s : ℝ) : ℝ :=
  s + 2 * s ^ 2 - 3 * s ^ ((5 : ℝ) / 3)

theorem cube_rpow_one_third {s : ℝ} (hs : 0 ≤ s) : (s ^ ((1 : ℝ) / 3)) ^ 3 = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  norm_num

theorem rpow_five_thirds_eq_pow {s : ℝ} (hs : 0 ≤ s) :
    s ^ ((5 : ℝ) / 3) = (s ^ ((1 : ℝ) / 3)) ^ 5 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
  norm_num

/-- `s + 2 s² - 3 s^{5/3} = s (1 - s^{1/3})² (1 + 2 s^{1/3})`. -/
theorem holderDefect_factor {s : ℝ} (hs : 0 ≤ s) :
    holderDefect s = s * (1 - s ^ ((1 : ℝ) / 3)) ^ 2 * (1 + 2 * s ^ ((1 : ℝ) / 3)) := by
  have h3 := cube_rpow_one_third hs
  unfold holderDefect
  rw [rpow_five_thirds_eq_pow hs]
  linear_combination (-2 * s - 3 * (s ^ ((1 : ℝ) / 3)) ^ 2) * h3

theorem holderDefect_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ holderDefect s := by
  have hσ : 0 ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hs _
  rw [holderDefect_factor hs]
  exact mul_nonneg (mul_nonneg hs (sq_nonneg _)) (by linarith)

theorem holderDefect_eq_zero_iff {s : ℝ} (hs : 0 ≤ s) :
    holderDefect s = 0 ↔ s = 0 ∨ s = 1 := by
  have hσ : 0 ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hs _
  have h3 := cube_rpow_one_third hs
  rw [holderDefect_factor hs]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · right
        have h1 : s ^ ((1 : ℝ) / 3) = 1 := by
          have := (pow_eq_zero_iff two_ne_zero).1 h
          linarith
        rw [← h3, h1]
        norm_num
    · exfalso
      linarith
  · rintro (rfl | rfl)
    · simp
    · simp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integrable_rpow_five_thirds {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) :
    Integrable (fun x ↦ ρ x ^ ((5 : ℝ) / 3)) μ := by
  have hg : Integrable (fun x ↦ ρ x + 2 * ρ x ^ 2) μ := h1.add (h2.const_mul 2)
  refine hg.mono' (hm.pow_const _).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have h := holderDefect_nonneg (h0 x)
  have h5 : 0 ≤ ρ x ^ ((5 : ℝ) / 3) := Real.rpow_nonneg (h0 x) _
  unfold holderDefect at h
  rw [Real.norm_of_nonneg h5]
  linarith

/-- `∫ f(ρ/c) = N/c + 2 Y/c² - 3 X/c^{5/3}` for `c > 0`. -/
theorem integral_holderDefect_div {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) {c : ℝ} (hc : 0 < c) :
    ∫ x, holderDefect (ρ x / c) ∂μ =
      (∫ x, ρ x ∂μ) / c + 2 * (∫ x, ρ x ^ 2 ∂μ) / c ^ 2 -
        3 * (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) / c ^ ((5 : ℝ) / 3) := by
  have h53 := integrable_rpow_five_thirds h0 hm h1 h2
  have e : ∀ x, holderDefect (ρ x / c) = ρ x * c⁻¹ + 2 * (c ^ 2)⁻¹ * ρ x ^ 2 -
      3 * (c ^ ((5 : ℝ) / 3))⁻¹ * ρ x ^ ((5 : ℝ) / 3) := by
    intro x
    unfold holderDefect
    rw [Real.div_rpow (h0 x) hc.le]
    ring
  simp_rw [e]
  have i1 : Integrable (fun x ↦ ρ x * c⁻¹) μ := h1.mul_const _
  have i2 : Integrable (fun x ↦ 2 * (c ^ 2)⁻¹ * ρ x ^ 2) μ := h2.const_mul _
  have i3 : Integrable (fun x ↦ 3 * (c ^ ((5 : ℝ) / 3))⁻¹ * ρ x ^ ((5 : ℝ) / 3)) μ :=
    h53.const_mul _
  have i12 : Integrable (fun x ↦ ρ x * c⁻¹ + 2 * (c ^ 2)⁻¹ * ρ x ^ 2) μ := i1.add i2
  rw [integral_sub i12 i3, integral_add i1 i2, integral_mul_const, integral_const_mul,
    integral_const_mul]
  ring

/-- The defect mass at the scale `c = Y/N`: `D = 3 N - 3 X (N/Y)^{2/3}`. -/
theorem defectMass_eq {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) {N Y X : ℝ}
    (hN : ∫ x, ρ x ∂μ = N) (hY : ∫ x, ρ x ^ 2 ∂μ = Y) (hX : ∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ = X)
    (hN0 : 0 < N) (hY0 : 0 < Y) :
    Y / N * ∫ x, holderDefect (ρ x / (Y / N)) ∂μ = 3 * N - 3 * X * (N / Y) ^ ((2 : ℝ) / 3) := by
  have hc : 0 < Y / N := div_pos hY0 hN0
  rw [integral_holderDefect_div h0 hm h1 h2 hc, hN, hY, hX]
  have hq : 0 < (Y / N) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  have e5 : (Y / N) ^ ((5 : ℝ) / 3) = Y / N * (Y / N) ^ ((2 : ℝ) / 3) := by
    rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add hc, Real.rpow_one]
  have e2 : (N / Y) ^ ((2 : ℝ) / 3) = ((Y / N) ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [← Real.inv_rpow hc.le, inv_div]
  rw [e5, e2]
  field_simp
  ring

theorem defectMass_nonneg {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) {c : ℝ} (hc : 0 < c) :
    0 ≤ c * ∫ x, holderDefect (ρ x / c) ∂μ :=
  mul_nonneg hc.le (integral_nonneg fun x ↦ holderDefect_nonneg (div_nonneg (h0 x) hc.le))

/-- The Hölder ratio is a function of the defect mass: `X³ = N Y² (1 - D/(3N))³`. -/
theorem holder_defect_cube {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) {N Y X : ℝ}
    (hN : ∫ x, ρ x ∂μ = N) (hY : ∫ x, ρ x ^ 2 ∂μ = Y) (hX : ∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ = X)
    (hN0 : 0 < N) (hY0 : 0 < Y) :
    X ^ 3 = N * Y ^ 2 * (1 - (Y / N * ∫ x, holderDefect (ρ x / (Y / N)) ∂μ) / (3 * N)) ^ 3 := by
  have hD := defectMass_eq h0 hm h1 h2 hN hY hX hN0 hY0
  set D := Y / N * ∫ x, holderDefect (ρ x / (Y / N)) ∂μ with hDdef
  have hc : 0 < Y / N := div_pos hY0 hN0
  have hq : 0 < (Y / N) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hc _
  have e2 : (N / Y) ^ ((2 : ℝ) / 3) = ((Y / N) ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [← Real.inv_rpow hc.le, inv_div]
  have hq3 : ((Y / N) ^ ((2 : ℝ) / 3)) ^ 3 = (Y / N) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  rw [e2] at hD
  have hX' : X = (N - D / 3) * (Y / N) ^ ((2 : ℝ) / 3) := by
    field_simp at hD
    field_simp
    linarith
  rw [hX', mul_pow, hq3]
  field_simp

/-- The first condition of the residual class read on the defect mass:
`9 N Y² < K₃^cl X³` iff `D < 3 N (1 - (9/K₃^cl)^{1/3})`. -/
theorem residual_first_iff_defectMass {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) {N Y X : ℝ}
    (hN : ∫ x, ρ x ∂μ = N) (hY : ∫ x, ρ x ^ 2 ∂μ = Y) (hX : ∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ = X)
    (hN0 : 0 < N) (hY0 : 0 < Y) :
    9 * N * Y ^ 2 < Kcl3 * X ^ 3 ↔
      Y / N * ∫ x, holderDefect (ρ x / (Y / N)) ∂μ < 3 * N * (1 - (9 / Kcl3) ^ ((1 : ℝ) / 3)) := by
  have hcube := holder_defect_cube h0 hm h1 h2 hN hY hX hN0 hY0
  have hD := defectMass_eq h0 hm h1 h2 hN hY hX hN0 hY0
  set D := Y / N * ∫ x, holderDefect (ρ x / (Y / N)) ∂μ with hDdef
  have hK : 0 < Kcl3 := by
    unfold Kcl3
    positivity
  have hX0 : 0 ≤ X := by
    rw [← hX]
    exact integral_nonneg fun x ↦ Real.rpow_nonneg (h0 x) _
  have hu0 : 0 ≤ 1 - D / (3 * N) := by
    have hr : 0 ≤ 3 * X * (N / Y) ^ ((2 : ℝ) / 3) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg hN0.le hY0.le) _)
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  set u := 1 - D / (3 * N) with hu
  set k := (9 / Kcl3) ^ ((1 : ℝ) / 3) with hk
  have hk0 : 0 ≤ k := Real.rpow_nonneg (by positivity) _
  have hk3 : k ^ 3 = 9 / Kcl3 := cube_rpow_one_third (by positivity)
  have hP : 0 < N * Y ^ 2 := by positivity
  have s1 : 9 * N * Y ^ 2 < Kcl3 * X ^ 3 ↔ 9 < Kcl3 * u ^ 3 := by
    rw [hcube, show 9 * N * Y ^ 2 = 9 * (N * Y ^ 2) by ring,
      show Kcl3 * (N * Y ^ 2 * u ^ 3) = Kcl3 * u ^ 3 * (N * Y ^ 2) by ring]
    exact mul_lt_mul_iff_of_pos_right hP
  have s2 : 9 < Kcl3 * u ^ 3 ↔ k ^ 3 < u ^ 3 := by
    rw [hk3, div_lt_iff₀ hK, mul_comm]
  have s3 : k ^ 3 < u ^ 3 ↔ k < u := pow_lt_pow_iff_left₀ hk0 hu0 (by norm_num)
  have s4 : k < u ↔ D < 3 * N * (1 - k) := by
    rw [hu]
    constructor
    · intro h
      have h' : D / (3 * N) < 1 - k := by linarith
      rwa [div_lt_iff₀ (by positivity), mul_comm] at h'
    · intro h
      have h' : D / (3 * N) < 1 - k := by
        rw [div_lt_iff₀ (by positivity), mul_comm]
        exact h
      linarith
  exact s1.trans (s2.trans (s3.trans s4))

end LiebThirringSum
