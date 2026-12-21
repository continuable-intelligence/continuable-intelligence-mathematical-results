import G1OddZamesFalb.Test.Witnesses

set_option autoImplicit false

/-!
# The odd test below `37/17`: one tap

For `M = 1 + a e^{-iω}` (the sequence `h = -a δ₁`), `z = e^{iω} = c + i s`,
`D(z) = z² + 1.8 z + 0.9`, `N(z) = 1.1 z + 0.6` and `1/κ = 17/37 + d`,

`Re {M (N - D/κ) conj D} = -((1 - c) R_a(c) / 3700 + d (1 + a c) |D|²)`,

`R_a(c) = 2760 a c² + (7264 a - 1680) c + (4403 a - 1579)`, `|D|² = 3.6 c² + 6.84 c + 3.25`.
The discriminant of `R_a` is `disc(a) = 4156576 a² - 6974880 a + 2822400`; where `disc(a) ≤ 0`,
`R_a ≥ 0` on `ℝ` and `0 < a < 1`. For `0 < κ < 37/17` (`d > 0`) the right side is negative at
every frequency. `disc` is smallest at `a* = 217965/259786` (its vertex), the multiplier of
`oddOZFTest_threshold`.
The identity was computed in exact rational arithmetic (not part of this project); the kernel
checks it by `linear_combination` with `s² + c² = 1`.
-/

namespace G1OddZamesFalb

open Complex

/-- The discriminant of `R_a` in `c`. -/
def disc (a : ℝ) : ℝ := 4156576 * a ^ 2 - 6974880 * a + 2822400

/-- The vertex of `disc`. -/
noncomputable def aStar : ℝ := 217965 / 259786

theorem disc_aStar : disc aStar < 0 := by
  rw [disc, aStar]
  norm_num

theorem bounds_of_disc {a : ℝ} (h : disc a ≤ 0) : 0 < a ∧ a < 1 := by
  rw [disc] at h
  constructor <;> nlinarith [sq_nonneg (a - 217965 / 259786)]

theorem oneTap_response (a ω : ℝ) :
    ZamesFalbFrequencies.multiplierResponse (oneTap a) ω = 1 + a * exp (-(ω * I)) := by
  rw [ZamesFalbFrequencies.multiplierResponse, tsum_eq_single 1 fun j hj => by simp [oneTap, hj]]
  simp [oneTap]

theorem exp_eq (ω : ℝ) : exp (ω * I) = ⟨Real.cos ω, Real.sin ω⟩ :=
  Complex.ext (by simp [exp_ofReal_mul_I_re]) (by simp [exp_ofReal_mul_I_im])

theorem exp_neg_eq (ω : ℝ) : exp (-(ω * I)) = ⟨Real.cos ω, -Real.sin ω⟩ := by
  have e : -((ω : ℂ) * I) = ((-ω : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, exp_eq, Real.cos_neg, Real.sin_neg]

/-- `|D(e^{iω})|² = 3.6 cos² ω + 6.84 cos ω + 3.25`. -/
theorem normSq_den (ω : ℝ) :
    normSq (exp (ω * I) ^ 2 + 9 / 5 * exp (ω * I) + 9 / 10) =
      18 / 5 * Real.cos ω ^ 2 + 171 / 25 * Real.cos ω + 13 / 4 := by
  have h := Real.sin_sq_add_cos_sq ω
  rw [exp_eq, normSq_apply]
  simp only [add_re, add_im, pow_two, mul_re, mul_im]
  norm_num
  linear_combination (Real.sin ω ^ 2 + Real.cos ω ^ 2 + 18 / 5 * Real.cos ω + 61 / 25) * h

theorem normSq_den_pos (ω : ℝ) :
    0 < normSq (exp (ω * I) ^ 2 + 9 / 5 * exp (ω * I) + 9 / 10) := by
  rw [normSq_den]
  nlinarith [sq_nonneg (Real.cos ω + 19 / 20)]

/-- The one-tap multiplier passes the odd test for `G₁` at every `0 < κ < 37/17` when
`disc a ≤ 0`. -/
theorem oneTap_test {a κ : ℝ} (ha : disc a ≤ 0) (hκ0 : 0 < κ) (hκ : κ < 37 / 17) (ω : ℝ) :
    (ZamesFalbFrequencies.multiplierResponse (oneTap a) ω *
      (ZamesFalbDiscrete.G1 (exp (ω * I)) - ((1 / κ : ℝ) : ℂ))).re < 0 := by
  obtain ⟨ha0, ha1⟩ := bounds_of_disc ha
  set z := exp (ω * I) with hz
  set Dz := z ^ 2 + 9 / 5 * z + 9 / 10 with hDz
  have hnsq := normSq_den_pos ω
  have hD : Dz ≠ 0 := fun h0 => by rw [← hDz, h0, map_zero] at hnsq; exact lt_irrefl 0 hnsq
  have hG : ZamesFalbDiscrete.G1 z * Dz = 11 / 10 * z + 3 / 5 := by
    rw [ZamesFalbDiscrete.G1]
    exact div_mul_cancel₀ _ hD
  set M := ZamesFalbFrequencies.multiplierResponse (oneTap a) ω with hM
  set P := M * (ZamesFalbDiscrete.G1 z - ((1 / κ : ℝ) : ℂ)) with hP
  have k1 : P * Dz * (starRingEnd ℂ) Dz =
      M * (11 / 10 * z + 3 / 5 - ((1 / κ : ℝ) : ℂ) * Dz) * (starRingEnd ℂ) Dz := by
    rw [← hG, hP]
    ring
  have k2 : (P * Dz * (starRingEnd ℂ) Dz).re = P.re * normSq Dz := by
    rw [mul_assoc, mul_conj, re_mul_ofReal]
  set d := 1 / κ - 17 / 37 with hd
  have hdpos : 0 < d := by
    rw [hd, sub_pos, lt_div_iff₀ hκ0]
    linarith
  have hinv : 1 / κ = 17 / 37 + d := by rw [hd]; ring
  set c := Real.cos ω with hc
  set s := Real.sin ω with hs
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
  have k3 : (M * (11 / 10 * z + 3 / 5 - ((1 / κ : ℝ) : ℂ) * Dz) * (starRingEnd ℂ) Dz).re =
      -((1 - c) * (2760 * a * c ^ 2 + (7264 * a - 1680) * c + (4403 * a - 1579)) / 3700 +
        d * (1 + a * c) * (18 / 5 * c ^ 2 + 171 / 25 * c + 13 / 4)) := by
    rw [hM, oneTap_response, exp_neg_eq, hDz, hz, exp_eq, hinv]
    simp only [add_re, add_im, sub_re, sub_im, pow_two, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im, one_re, one_im, re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im]
    norm_num
    linear_combination (479/1850 + (-61/25)*d + (-119/100)*a + (-17/37)*s^2 + (-1)*s^2*d +
      (-11/10)*s^2*a + (-41/74)*c + (-18/5)*c*d + (-1741/1850)*c*a + (-61/25)*c*a*d +
      (-17/37)*c*s^2*a + (-1)*c*s^2*a*d + (-17/37)*c^2 + (-1)*c^2*d + (-41/74)*c^2*a +
      (-18/5)*c^2*a*d + (-17/37)*c^3*a + (-1)*c^3*a*d) * hsc
  have hc1 : c ≤ 1 := Real.cos_le_one ω
  have hcm : -1 ≤ c := Real.neg_one_le_cos ω
  have hR : 0 ≤ 2760 * a * c ^ 2 + (7264 * a - 1680) * c + (4403 * a - 1579) := by
    rw [disc] at ha
    nlinarith [sq_nonneg (5520 * a * c + 7264 * a - 1680)]
  have hac : 0 < 1 + a * c := by nlinarith
  have hn : 0 < 18 / 5 * c ^ 2 + 171 / 25 * c + 13 / 4 := by nlinarith [sq_nonneg (c + 19 / 20)]
  have hneg : (P * Dz * (starRingEnd ℂ) Dz).re < 0 := by
    rw [k1, k3]
    have h1 : 0 ≤ (1 - c) * (2760 * a * c ^ 2 + (7264 * a - 1680) * c + (4403 * a - 1579)) :=
      mul_nonneg (by linarith) hR
    have h2 : 0 < d * (1 + a * c) * (18 / 5 * c ^ 2 + 171 / 25 * c + 13 / 4) :=
      mul_pos (mul_pos hdpos hac) hn
    linarith
  rw [k2] at hneg
  by_contra hcon
  exact absurd hneg (not_lt.2 (mul_nonneg (not_lt.1 hcon) hnsq.le))

/-- For every `a` with `disc a ≤ 0` and every `0 < κ < 37/17`, the multiplier `1 + a e^{-iω}`
passes the odd test for `G₁`. -/
theorem oneTap_explicit {a : ℝ} (ha : disc a ≤ 0) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 37 / 17) :
    ZamesFalbFrequencies.IsOddMultiplier (oneTap a) ∧ ∀ ω ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (ZamesFalbFrequencies.multiplierResponse (oneTap a) ω *
        (ZamesFalbDiscrete.G1 (exp (ω * I)) - ((1 / κ : ℝ) : ℂ))).re < 0 := by
  obtain ⟨ha0, ha1⟩ := bounds_of_disc ha
  exact ⟨isOddMultiplier_oneTap (abs_le.2 ⟨by linarith, ha1.le⟩),
    fun ω _ => oneTap_test ha hκ0 hκ ω⟩

/-- The threshold of the odd test: it certifies `G₁` for every slope bound `0 < κ < 37/17` and
for no slope bound `κ ≥ 37/17`. -/
theorem oddOZFTest_threshold :
    (∀ κ : ℝ, 0 < κ → κ < 37 / 17 → OddOZFTest ZamesFalbDiscrete.G1 κ) ∧
      ∀ κ : ℝ, 37 / 17 ≤ κ → ¬ OddOZFTest ZamesFalbDiscrete.G1 κ :=
  ⟨fun _ hκ0 hκ => ⟨oneTap aStar, oneTap_explicit disc_aStar.le hκ0 hκ⟩,
    fun _ hκ => not_oddOZFTest_G1 hκ⟩

/-- The odd test holds for `G₁` at `κ = 2`. -/
theorem rung_a1 : OddOZFTest ZamesFalbDiscrete.G1 2 :=
  oddOZFTest_threshold.1 2 (by norm_num) (by norm_num)

end G1OddZamesFalb
