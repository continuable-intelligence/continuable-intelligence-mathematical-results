import G1OddZamesFalb.Statement

set_option autoImplicit false

/-!
# The odd test at the frequency `ω = 0`

At `ω = 0` the multiplier `M(1) = 1 - ∑_j h_j` is real and, for an odd multiplier,
`∑_j h_j ≤ ∑_j |h_j| ≤ 1` makes it nonnegative. So `Re {M(1) (G(1) - 1/κ)} < 0` forces
`Re (G(1) - 1/κ) < 0`: the odd test fails whenever `Re G(1) ≥ 1/κ`. For `G₁`,
`G₁(1) = 17/37`, so the test fails for every `κ ≥ 37/17`.
-/

namespace G1OddZamesFalb

open Complex

/-- `M(1) = 1 - ∑_j h_j`. -/
theorem multiplierResponse_zero_freq (h : ℤ → ℝ) :
    ZamesFalbFrequencies.multiplierResponse h 0 = ((1 - ∑' i, h i : ℝ) : ℂ) := by
  rw [ZamesFalbFrequencies.multiplierResponse]
  simp [Complex.ofReal_tsum]

/-- `∑_j h_j ≤ 1` for an odd multiplier. -/
theorem tsum_le_one {h : ℤ → ℝ} (hh : ZamesFalbFrequencies.IsOddMultiplier h) :
    ∑' i, h i ≤ 1 := by
  obtain ⟨-, hs, hle⟩ := hh
  exact (Summable.tsum_le_tsum (fun i => le_abs_self (h i)) hs.of_abs hs).trans hle

/-- If `Re (G(1) - 1/κ) ≥ 0`, no odd multiplier passes the test at `ω = 0`. -/
theorem not_oddOZFTest_of_dc {G : ℂ → ℂ} {κ : ℝ}
    (hre : 0 ≤ (G 1 - ((1 / κ : ℝ) : ℂ)).re) : ¬ OddOZFTest G κ := by
  rintro ⟨h, hh, hM⟩
  have h0 := hM 0 ⟨le_rfl, by positivity⟩
  rw [multiplierResponse_zero_freq] at h0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h0
  rw [Complex.re_ofReal_mul] at h0
  have h1 := tsum_le_one hh
  have h2 : 0 ≤ (1 - ∑' i, h i) * (G 1 - ((1 / κ : ℝ) : ℂ)).re :=
    mul_nonneg (by linarith) hre
  linarith

/-- `G₁(1) = 17/37`. -/
theorem G1_one : ZamesFalbDiscrete.G1 1 = 17 / 37 := by
  rw [ZamesFalbDiscrete.G1]
  norm_num

/-- The odd test fails for `G₁` at every slope bound `κ ≥ 37/17`. -/
theorem not_oddOZFTest_G1 {κ : ℝ} (hκ : 37 / 17 ≤ κ) :
    ¬ OddOZFTest ZamesFalbDiscrete.G1 κ := by
  refine not_oddOZFTest_of_dc ?_
  have hpos : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have hinv : 1 / κ ≤ 17 / 37 := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [G1_one, sub_re, Complex.ofReal_re]
  have : ((17 / 37 : ℂ)).re = 17 / 37 := by norm_num
  rw [this]
  linarith

end G1OddZamesFalb
