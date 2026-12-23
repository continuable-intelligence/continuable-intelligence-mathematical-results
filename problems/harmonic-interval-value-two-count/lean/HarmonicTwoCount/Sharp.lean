import HarmonicIntervalTwo.Asymptotic

/-!
# The scaled error of a value-two solution to second order

Adapted from the value-one file `HarmonicSecondFloor/Sharp.lean` of the same authors: the base
`E = e` becomes `E = e²`, the value `1` becomes `2`. With `q = 2 a - 1`, `p = 2 b + 1`,
`p = q E u`, `u = exp η`, the window of `large_facts` gives `η = t² / 6 - w / 6 + O(t³)` for
`t = 1 / q`, `w = 1 / p²`, hence `q² (u - 1) = (1 - 1 / (E u)²) / 6 + O(t)`, and the identity
`err (E - 1) = N (p - q E)` with `2 N = p - q` gives `err = (E² - 1) / (12 E) + O(t)`.

The constant of `err_sharp` is derived along the chain: `515 = 512 + 3` in `main_term`
(`1 / k ≤ 512 t³` from `b³ < 512 k`, and `t³` from the cubic term of `exp`), then
`8 · 515 + 1 = 4121` in `product_close` (`|E u - 1| ≤ 8` for `E ≤ 8`), then the factor
`(E / 2) / (E - 1) ≤ 7 / 12` for `E ≥ 7` in `sharp_core`: `7 · 4121 / 12 = 2403.9… ≤ 2404`.
-/

set_option autoImplicit false

namespace HarmonicTwoCount

open HarmonicIntervalTwo

/-- The limit `sinh 2 / 6` of the scaled error, written with `E = e²`. -/
noncomputable def limitErr : ℝ := (Real.exp 2 ^ 2 - 1) / (12 * Real.exp 2)

theorem limitErr_eq : limitErr = Real.sinh 2 / 6 := by
  have h : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
  unfold limitErr
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp
  ring

theorem limitErr_bounds : 3 / 5 < limitErr ∧ limitErr < 61 / 100 := by
  have h1 := exp_two_gt
  have h2 := exp_two_lt
  unfold limitErr
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

theorem exp_quad {η t u : ℝ} (hu : u = Real.exp η) (h : |η| ≤ t ^ 2) (ht0 : 0 < t)
    (ht : t ≤ 1 / 1000) : 1 + η ≤ u ∧ u ≤ 1 + η + t ^ 3 := by
  have h1 := Real.add_one_le_exp η
  refine ⟨by linarith, ?_⟩
  have h2 := Real.add_one_le_exp (-η)
  have h3 : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : u * (1 - η) ≤ 1 := by
    rw [hu, ← h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos η).le
  have hb := abs_le.1 h
  have ht2 : t ^ 2 ≤ 1 / 1000 := by nlinarith
  have hη2 : η ^ 2 ≤ t ^ 4 := by
    have : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
    rw [this, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    gcongr
  have ht3 : 0 < t ^ 3 := by positivity
  have ht4 : t ^ 4 ≤ 1 / 1000 * t ^ 3 := by
    rw [show t ^ 4 = t * t ^ 3 by ring]
    gcongr
  have h5 : 1 ≤ (1 + η + t ^ 3) * (1 - η) := by
    have h6 : t ^ 3 * η ≤ t ^ 3 * (1 / 1000) :=
      mul_le_mul_of_nonneg_left (by linarith) ht3.le
    nlinarith
  exact le_of_mul_le_mul_right (h4.trans h5) (by linarith)

theorem eta_sharp {A B κ q p t w η l : ℝ} (hA : 8192 ≤ A) (hB : 2 * A ≤ B) (hκ0 : 0 < κ)
    (hκ : B ^ 3 < 512 * κ) (hq : q = 2 * A - 1) (hp : p = 2 * B + 1) (ht : t = 1 / q)
    (hw : w = 1 / p ^ 2) (hη : η = l - 2)
    (hl : 2 - 1 / κ + 1 / (24 * A ^ 2) - 1 / (24 * (B + 1) ^ 2) ≤ l)
    (hu : l ≤ 2 - 1 / κ + 1 / (6 * q ^ 2) - 1 / (6 * p ^ 2)) :
    t ^ 2 / 6 - w / 6 - 513 * t ^ 3 ≤ η ∧ η ≤ t ^ 2 / 6 - w / 6 := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have e1 : 1 / (6 * q ^ 2) = t ^ 2 / 6 := by rw [ht]; field_simp
  have e2 : 1 / (6 * p ^ 2) = w / 6 := by rw [hw]; field_simp
  have hkinv : 0 ≤ 1 / κ := by positivity
  refine ⟨?_, by linarith⟩
  have hklow : 1 / κ ≤ 512 * t ^ 3 := by
    have h1 : 1 / κ ≤ 512 / q ^ 3 := by
      rw [div_le_div_iff₀ hκ0 (by positivity)]
      have : q ^ 3 ≤ B ^ 3 := by
        gcongr
        linarith
      linarith
    have h2 : 512 / q ^ 3 = 512 * t ^ 3 := by rw [ht]; field_simp
    linarith
  have e3 : t ^ 2 / 6 - t ^ 3 / 3 ≤ 1 / (24 * A ^ 2) := by
    have hA2 : 24 * A ^ 2 = 6 * (q + 1) ^ 2 := by rw [hq]; ring
    have h1 : t ^ 2 / 6 - t ^ 3 / 3 = (q - 2) / (6 * q ^ 3) := by
      rw [ht]
      field_simp
      ring
    rw [h1, hA2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e4 : 1 / (24 * (B + 1) ^ 2) ≤ w / 6 := by
    rw [← e2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hp]
    nlinarith
  have : 0 ≤ t ^ 3 := by rw [ht]; positivity
  linarith

theorem inv_sq_close {E u t : ℝ} (hE : 2 ≤ E) (ht0 : 0 < t) (ht : t ≤ 1 / 1000)
    (hut : |u - 1| ≤ 2 * t ^ 2) : |1 / (E ^ 2 * u ^ 2) - 1 / E ^ 2| ≤ t := by
  have hub := abs_le.1 hut
  have ht2 : t ^ 2 ≤ t / 1000 := by nlinarith
  have hu9 : 9 / 10 ≤ u := by linarith
  have hu11 : u ≤ 11 / 10 := by linarith
  have hE0 : 0 < E := by linarith
  have hu0 : 0 < u := by linarith
  have h1 : 1 / (E ^ 2 * u ^ 2) - 1 / E ^ 2 = -((u - 1) * (u + 1) / (E ^ 2 * u ^ 2)) := by
    field_simp
    ring
  have hden : 1 ≤ E ^ 2 * u ^ 2 := by
    rw [← mul_pow]
    refine one_le_pow₀ ?_
    nlinarith
  rw [h1, abs_neg, abs_div, abs_mul, abs_of_pos (by linarith : 0 < u + 1),
    abs_of_pos (by linarith : 0 < E ^ 2 * u ^ 2), div_le_iff₀ (by linarith)]
  have h3 : |u - 1| * (u + 1) ≤ 2 * t ^ 2 * 3 :=
    mul_le_mul hut (by linarith) (by linarith) (by positivity)
  have h4 : t * 1 ≤ t * (E ^ 2 * u ^ 2) := mul_le_mul_of_nonneg_left hden ht0.le
  linarith

theorem main_term {q p E u η t w : ℝ} (hq : 0 < q) (hqt : q * t = 1) (hE : 2 ≤ E)
    (hu0 : 0 < u) (hpq : p = q * E * u) (hw : w = 1 / p ^ 2)
    (hlow : t ^ 2 / 6 - w / 6 - 513 * t ^ 3 ≤ η) (hup : η ≤ t ^ 2 / 6 - w / 6)
    (hu1 : 1 + η ≤ u) (hu3 : u ≤ 1 + η + t ^ 3)
    (hinv : |1 / (E ^ 2 * u ^ 2) - 1 / E ^ 2| ≤ t) :
    |q ^ 2 * (u - 1) - (1 - 1 / E ^ 2) / 6| ≤ 515 * t := by
  have hE0 : 0 < E := by linarith
  have hq2 : q ^ 2 * t ^ 2 = 1 := by rw [← mul_pow, hqt, one_pow]
  have hq3 : q ^ 2 * t ^ 3 = t := by
    rw [show q ^ 2 * t ^ 3 = q ^ 2 * t ^ 2 * t by ring, hq2, one_mul]
  have hq20 : 0 < q ^ 2 := by positivity
  have hqw : q ^ 2 * w = 1 / (E ^ 2 * u ^ 2) := by
    rw [hw, hpq]
    field_simp
  have hlow' : q ^ 2 * (t ^ 2 / 6 - w / 6 - 513 * t ^ 3) ≤ q ^ 2 * (u - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hq20.le
  have hup' : q ^ 2 * (u - 1) ≤ q ^ 2 * (t ^ 2 / 6 - w / 6 + t ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hq20.le
  have e5 : q ^ 2 * (t ^ 2 / 6 - w / 6 - 513 * t ^ 3)
      = (1 - 1 / (E ^ 2 * u ^ 2)) / 6 - 513 * t := by
    linear_combination (1 / 6) * hq2 - (1 / 6) * hqw - 513 * hq3
  have e6 : q ^ 2 * (t ^ 2 / 6 - w / 6 + t ^ 3) = (1 - 1 / (E ^ 2 * u ^ 2)) / 6 + t := by
    linear_combination (1 / 6) * hq2 - (1 / 6) * hqw + hq3
  rw [e5] at hlow'
  rw [e6] at hup'
  have h7 := abs_le.1 hinv
  have ht0 : 0 < t := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hq.le h
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The value-two form of `product_close`: the base `E = e²` is at most `8`, so
`|E u - 1| ≤ 8` and the constant is `8 · 515 + 1 = 4121`. -/
theorem product_close {E u t y y₀ : ℝ} (hE1 : 2 ≤ E) (hE2 : E ≤ 8) (ht0 : 0 < t)
    (ht : t ≤ 1 / 1000) (hut : |u - 1| ≤ 2 * t ^ 2) (hy : |y - y₀| ≤ 515 * t)
    (hy₀ : |y₀| ≤ 1) : |(E * u - 1) * y - (E - 1) * y₀| ≤ 4121 * t := by
  have ht2 : t ^ 2 ≤ t / 1000 := by nlinarith
  have hEu : |E * (u - 1)| ≤ t := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < E)]
    have : E * |u - 1| ≤ 8 * (2 * t ^ 2) :=
      mul_le_mul hE2 hut (abs_nonneg _) (by norm_num)
    linarith
  have hid : (E * u - 1) * y - (E - 1) * y₀
      = (E * u - 1) * (y - y₀) + E * (u - 1) * y₀ := by ring
  have hEub : |E * u - 1| ≤ 8 := by
    have := abs_le.1 hEu
    rw [abs_le]
    constructor <;> linarith
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (E * (u - 1))]
  have h1 : |E * u - 1| * |y - y₀| ≤ 8 * (515 * t) :=
    mul_le_mul hEub hy (abs_nonneg _) (by norm_num)
  have h2 : |E * (u - 1)| * |y₀| ≤ t * 1 := mul_le_mul hEu hy₀ (abs_nonneg _) ht0.le
  linarith

/-- The value-two form of `sharp_core`: for `7 ≤ E` the factor `(E / 2) / (E - 1)` is at most
`7 / 12`, and `7 · 4121 / 12 ≤ 2404`. -/
theorem sharp_core {e N q p E u t : ℝ} (hN : 2 * N = p - q) (hE1 : 7 ≤ E) (ht0 : 0 ≤ t)
    (hpq : p = q * E * u) (he : e * (E - 1) = N * (p - q * E))
    (hprod : |(E * u - 1) * (q ^ 2 * (u - 1)) - (E - 1) * ((1 - 1 / E ^ 2) / 6)| ≤ 4121 * t) :
    |e - (E ^ 2 - 1) / (12 * E)| ≤ 2404 * t := by
  have hE0 : 0 < E := by linarith
  have hN' : N = q * (E * u - 1) / 2 := by
    have : N = (p - q) / 2 := by linarith
    rw [this, hpq]
    ring
  have hmain : (e - (E ^ 2 - 1) / (12 * E)) * (E - 1)
      = E / 2 * ((E * u - 1) * (q ^ 2 * (u - 1)) - (E - 1) * ((1 - 1 / E ^ 2) / 6)) := by
    rw [sub_mul, he, hN', hpq]
    field_simp
    ring
  have hfin : |e - (E ^ 2 - 1) / (12 * E)| * (E - 1) ≤ E / 2 * (4121 * t) := by
    rw [← abs_of_pos (by linarith : 0 < E - 1), ← abs_mul, hmain, abs_mul,
      abs_of_pos (by linarith : 0 < E / 2)]
    exact mul_le_mul_of_nonneg_left hprod (by linarith)
  have hfac : E / 2 * (4121 * t) ≤ (E - 1) * (2404 * t) := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) (by linarith : 0 < E - 1)

/-- The scaled error of a value-two solution with large `a` is within `2404 / a` of
`sinh 2 / 6`. -/
theorem err_sharp {a b k : ℕ} (ha : bigA ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 2) :
    |err a b - limitErr| ≤ 2404 / a := by
  obtain ⟨hA, hB, hκ0, hκ, hl, hu⟩ := large_facts ha hab hk0 hk
  have herr := err_mul a b
  have hE1 := exp_two_gt
  have hE2 := exp_two_lt
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * (a : ℝ) - 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 * (b : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hq, ← hp] at hl hu herr
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hpq := exists_eta hp0 hq0
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.log p - Real.log q - 2 := ⟨_, rfl⟩
  rw [← hη] at hpq
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = Real.exp η := ⟨_, rfl⟩
  rw [← hu'] at hpq
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / q := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / p ^ 2 := ⟨_, rfl⟩
  obtain ⟨s1, s2⟩ := eta_sharp hA hB hκ0 hκ hq hp ht hw hη hl hu
  have hqt : q * t = 1 := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; positivity
  have htsmall : t ≤ 1 / 1000 := by
    rw [ht]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hw0 : 0 < w := by rw [hw]; positivity
  have hwt : w ≤ t ^ 2 / 4 := by
    have h1 : w ≤ 1 / (4 * q ^ 2) := by
      rw [hw]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h2 : (2 * q) ^ 2 ≤ p ^ 2 := by
        gcongr
        linarith
      linarith [show (2 * q) ^ 2 = 4 * q ^ 2 by ring]
    have h3 : 1 / (4 * q ^ 2) = t ^ 2 / 4 := by rw [ht]; field_simp
    linarith
  have ht3 : t ^ 3 ≤ 1 / 1000 * t ^ 2 := by
    rw [show t ^ 3 = t * t ^ 2 by ring]
    gcongr
  have ht2 : 0 < t ^ 2 := by positivity
  have habsη : |η| ≤ t ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨u1, u2⟩ := exp_quad hu' habsη ht0 htsmall
  have hηb := abs_le.1 habsη
  have hut : |u - 1| ≤ 2 * t ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hupos : 0 < u := by rw [hu']; exact Real.exp_pos η
  have hE : 2 ≤ Real.exp 2 := by linarith
  have hE' : Real.exp 2 ≤ 8 := by linarith
  have hE7 : 7 ≤ Real.exp 2 := by linarith
  have hinv := inv_sq_close hE ht0 htsmall hut
  have hy := main_term hq0 hqt hE hupos hpq hw s1 s2 u1 u2 hinv
  have hy₀ : |(1 - 1 / Real.exp 2 ^ 2) / 6| ≤ 1 := by
    have h1 : 0 < 1 / Real.exp 2 ^ 2 := by positivity
    have h2 : 1 / Real.exp 2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hprod := product_close hE hE' ht0 htsmall hut hy hy₀
  have hN : 2 * ((b : ℝ) + 1 - a) = p - q := by rw [hp, hq]; ring
  have hfin := sharp_core hN hE7 ht0.le hpq herr hprod
  refine hfin.trans ?_
  rw [ht, mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

end HarmonicTwoCount
