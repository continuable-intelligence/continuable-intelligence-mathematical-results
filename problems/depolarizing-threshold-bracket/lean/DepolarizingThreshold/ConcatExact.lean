import DepolarizingThreshold.SoftHadamard

/-! Positive capacity at `p₀ = 7/100` by concatenation with exact level bounds. The level map
`concatLevel` is monotone in `x` and `z` on `[0, 1]` and in `y`
while `y ≤ z`, so two-sided rational bounds on the three Pauli eigenvalues pass through one level
(`concatLevel_step`). From `η = 68/75` (`p₀ = 7/100`) eight levels with the bounds of one fixed
table of denominators at most `10⁶` (checked by `norm_num`) reach the box of `δ = 1/15`, where two
levels square the box (`inBox_two`); the entanglement fidelity tends to `1` and the capacity of
`D_p` is positive for every `p ∈ [0, 7/100]`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- Two-sided bounds on the three Pauli eigenvalues `(x, y, z)`. -/
def InIntervalBox (xl xu yl yu zl zu : ℝ) (v : ℝ × ℝ × ℝ) : Prop :=
  xl ≤ v.1 ∧ v.1 ≤ xu ∧ yl ≤ v.2.1 ∧ v.2.1 ≤ yu ∧ zl ≤ v.2.2 ∧ v.2.2 ≤ zu

/-- One level carries two-sided bounds: `z³` and `(3x - x³)/2` are monotone on `[0, 1]`, and
`(3z²y - y³)/2` is monotone in `z` and, while `y ≤ z`, in `y`. -/
theorem concatLevel_step {v : ℝ × ℝ × ℝ} {xl xu yl yu zl zu xl' xu' yl' yu' zl' zu' : ℝ}
    (hv : InIntervalBox xl xu yl yu zl zu v) (h0 : 0 ≤ xl) (h1 : 0 ≤ yl) (h2 : 0 ≤ zl) (h3 : xu ≤ 1)
    (h5 : yu ≤ zl) (c1 : xl' ≤ zl ^ 3) (c2 : zu ^ 3 ≤ xu')
    (c3 : yl' ≤ (3 * zl ^ 2 * yl - yl ^ 3) / 2) (c4 : (3 * zu ^ 2 * yu - yu ^ 3) / 2 ≤ yu')
    (c5 : zl' ≤ (3 * xl - xl ^ 3) / 2) (c6 : (3 * xu - xu ^ 3) / 2 ≤ zu') :
    InIntervalBox xl' xu' yl' yu' zl' zu' (concatLevel v) := by
  obtain ⟨x, y, z⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := hv
  simp only at hx1 hx2 hy1 hy2 hz1 hz2
  simp only [InIntervalBox, concatLevel]
  have hx0 : 0 ≤ x := h0.trans hx1
  have hy0 : 0 ≤ y := h1.trans hy1
  have hz0 : 0 ≤ z := h2.trans hz1
  have hxu0 : 0 ≤ xu := hx0.trans hx2
  have hyu0 : 0 ≤ yu := hy0.trans hy2
  have hx1' : x ≤ 1 := hx2.trans h3
  have hxl1 : xl ≤ 1 := hx1.trans hx1'
  have hyz : y ≤ zl := hy2.trans h5
  have hylz : yl ≤ zl := hy1.trans hyz
  have hzzu : zl ≤ zu := hz1.trans hz2
  have hyuzu : yu ≤ zu := h5.trans hzzu
  have hyzu : y ≤ zu := hy2.trans hyuzu
  refine ⟨c1.trans (pow_le_pow_left₀ h2 hz1 3), (pow_le_pow_left₀ hz0 hz2 3).trans c2, ?_, ?_,
    ?_, ?_⟩
  · refine c3.trans ?_
    have hzz : zl ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ h2 hz1 2
    have q1 : y ^ 2 ≤ zl ^ 2 := pow_le_pow_left₀ hy0 hyz 2
    have q2 : y * yl ≤ zl ^ 2 := by
      rw [sq]
      exact mul_le_mul hyz hylz h1 h2
    have q3 : yl ^ 2 ≤ zl ^ 2 := pow_le_pow_left₀ h1 hylz 2
    have e1 : 0 ≤ 3 * y * (z ^ 2 - zl ^ 2) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (y - yl) * (3 * zl ^ 2 - (y ^ 2 + y * yl + yl ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    have key : (3 * z ^ 2 * y - y ^ 3) / 2 - (3 * zl ^ 2 * yl - yl ^ 3) / 2 =
        (3 * y * (z ^ 2 - zl ^ 2) + (y - yl) * (3 * zl ^ 2 - (y ^ 2 + y * yl + yl ^ 2))) / 2 := by
      ring
    linarith
  · refine le_trans ?_ c4
    have hzu0 : 0 ≤ zu := h2.trans hzzu
    have hzz : z ^ 2 ≤ zu ^ 2 := pow_le_pow_left₀ hz0 hz2 2
    have q1 : yu ^ 2 ≤ zu ^ 2 := pow_le_pow_left₀ hyu0 hyuzu 2
    have q2 : yu * y ≤ zu ^ 2 := by
      rw [sq]
      exact mul_le_mul hyuzu hyzu hy0 hzu0
    have q3 : y ^ 2 ≤ zu ^ 2 := pow_le_pow_left₀ hy0 hyzu 2
    have e1 : 0 ≤ 3 * y * (zu ^ 2 - z ^ 2) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ (yu - y) * (3 * zu ^ 2 - (yu ^ 2 + yu * y + y ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    have key : (3 * zu ^ 2 * yu - yu ^ 3) / 2 - (3 * z ^ 2 * y - y ^ 3) / 2 =
        (3 * y * (zu ^ 2 - z ^ 2) + (yu - y) * (3 * zu ^ 2 - (yu ^ 2 + yu * y + y ^ 2))) / 2 := by
      ring
    linarith
  · refine c5.trans ?_
    have q1 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1'
    have q2 : x * xl ≤ 1 := mul_le_one₀ hx1' h0 hxl1
    have q3 : xl ^ 2 ≤ 1 := pow_le_one₀ h0 hxl1
    have e : 0 ≤ (x - xl) * (3 - (x ^ 2 + x * xl + xl ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    have key : (3 * x - x ^ 3) / 2 - (3 * xl - xl ^ 3) / 2 =
        (x - xl) * (3 - (x ^ 2 + x * xl + xl ^ 2)) / 2 := by
      ring
    linarith
  · refine le_trans ?_ c6
    have q1 : xu ^ 2 ≤ 1 := pow_le_one₀ hxu0 h3
    have q2 : xu * x ≤ 1 := mul_le_one₀ h3 hx0 hx1'
    have q3 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1'
    have e : 0 ≤ (xu - x) * (3 - (xu ^ 2 + xu * x + x ^ 2)) :=
      mul_nonneg (by linarith) (by linarith)
    have key : (3 * xu - xu ^ 3) / 2 - (3 * x - x ^ 3) / 2 =
        (xu - x) * (3 - (xu ^ 2 + xu * x + x ^ 2)) / 2 := by
      ring
    linarith

/-- Eight levels from `η = 68/75` (the depolarizing channel at `p = 7/100`) stay inside one fixed
table of two-sided rational bounds (`norm_num` on its `8 × 12` inequalities). -/
theorem inIntervalBox_seven_eight :
    InIntervalBox (999997 / 1000000 : ℝ) (1 : ℝ) (236181 / 250000 : ℝ)
      (944739 / 1000000 : ℝ) (472363 / 500000 : ℝ) (944739 / 1000000 : ℝ)
      (concatLevel^[8] ((68 / 75 : ℝ), (68 / 75 : ℝ), (68 / 75 : ℝ))) := by
  set v0 : ℝ × ℝ × ℝ := ((68 / 75 : ℝ), (68 / 75 : ℝ), (68 / 75 : ℝ))
  have b0 : InIntervalBox (68 / 75) (68 / 75) (68 / 75) (68 / 75) (68 / 75) (68 / 75) v0 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have b1 : InIntervalBox
      (18633 / 25000 : ℝ) (745321 / 1000000 : ℝ) (18633 / 25000 : ℝ)
      (745321 / 1000000 : ℝ) (987339 / 1000000 : ℝ) (49367 / 50000 : ℝ) (concatLevel^[1] v0) := by
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply]
    exact concatLevel_step b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b2 : InIntervalBox
      (192499 / 200000 : ℝ) (962499 / 1000000 : ℝ) (220709 / 250000 : ℝ)
      (22071 / 25000 : ℝ) (455483 / 500000 : ℝ) (113871 / 125000 : ℝ) (concatLevel^[2] v0) := by
    rw [Function.iterate_succ_apply']
    exact concatLevel_step b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b3 : InIntervalBox
      (755973 / 1000000 : ℝ) (755979 / 1000000 : ℝ) (754903 / 1000000 : ℝ)
      (754909 / 1000000 : ℝ) (249479 / 250000 : ℝ) (997917 / 1000000 : ℝ) (concatLevel^[3] v0) := by
    rw [Function.iterate_succ_apply']
    exact concatLevel_step b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b4 : InIntervalBox
      (993761 / 1000000 : ℝ) (198753 / 200000 : ℝ) (456269 / 500000 : ℝ)
      (182509 / 200000 : ℝ) (458971 / 500000 : ℝ) (458973 / 500000 : ℝ) (concatLevel^[4] v0) := by
    rw [Function.iterate_succ_apply']
    exact concatLevel_step b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b5 : InIntervalBox
      (386737 / 500000 : ℝ) (154697 / 200000 : ℝ) (773433 / 1000000 : ℝ)
      (154689 / 200000 : ℝ) (999941 / 1000000 : ℝ) (499971 / 500000 : ℝ) (concatLevel^[5] v0) := by
    rw [Function.iterate_succ_apply']
    exact concatLevel_step b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b6 : InIntervalBox
      (999823 / 1000000 : ℝ) (999827 / 1000000 : ℝ) (928679 / 1000000 : ℝ)
      (928689 / 1000000 : ℝ) (23221 / 25000 : ℝ) (58053 / 62500 : ℝ) (concatLevel^[6] v0) := by
    rw [Function.iterate_succ_apply']
    exact concatLevel_step b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b7 : InIntervalBox
      (16027 / 20000 : ℝ) (200343 / 250000 : ℝ) (16027 / 20000 : ℝ)
      (200343 / 250000 : ℝ) (999999 / 1000000 : ℝ) (1 : ℝ) (concatLevel^[7] v0) := by
    rw [Function.iterate_succ_apply']
    exact concatLevel_step b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have b8 : InIntervalBox
      (999997 / 1000000 : ℝ) (1 : ℝ) (236181 / 250000 : ℝ)
      (944739 / 1000000 : ℝ) (472363 / 500000 : ℝ) (944739 / 1000000 : ℝ) (concatLevel^[8] v0) := by
    rw [Function.iterate_succ_apply']
    exact concatLevel_step b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact b8

/-- After eight levels at `p = 7/100` the eigenvalues lie in the box of `δ = 1/15`. -/
theorem inBox_seven_eight :
    InBox (1 / 15) (concatLevel^[8] ((68 / 75 : ℝ), (68 / 75 : ℝ), (68 / 75 : ℝ))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inIntervalBox_seven_eight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- From any point of the box of `δ ≤ 1/15`, `2k` further levels stay in the box of
`(9/10)^k δ`. -/
theorem inBox_iter_of_inBox {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 15) {v : ℝ × ℝ × ℝ}
    (hv : InBox δ v) (k : ℕ) : InBox ((9 / 10) ^ k * δ) (concatLevel^[2 * k] v) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    have hpow : (9 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ0 : 0 ≤ (9 / 10 : ℝ) ^ k * δ := by positivity
    have hδ1 : (9 / 10 : ℝ) ^ k * δ ≤ 1 / 15 := by nlinarith
    have h2 := inBox_two hδ0 hδ1 ih
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    refine inBox_mono ?_ h2
    have e : 27 / 2 * ((9 / 10 : ℝ) ^ k * δ) ^ 2 ≤ (9 / 10) * ((9 / 10) ^ k * δ) := by
      nlinarith
    calc 27 / 2 * ((9 / 10 : ℝ) ^ k * δ) ^ 2 ≤ (9 / 10) * ((9 / 10) ^ k * δ) := e
      _ = (9 / 10) ^ (k + 1) * δ := by ring

/-- The concatenated code of `k` levels over `D_{7/100}`. -/
theorem codeKer_iter_seven (k : ℕ) :
    CodeKer (depolarizing (7 / 100))
      (pauliKer (concatLevel^[k] ((68 / 75 : ℝ), (68 / 75 : ℝ), (68 / 75 : ℝ))).1
        (concatLevel^[k] ((68 / 75 : ℝ), (68 / 75 : ℝ), (68 / 75 : ℝ))).2.1
        (concatLevel^[k] ((68 / 75 : ℝ), (68 / 75 : ℝ), (68 / 75 : ℝ))).2.2) := by
  induction k with
  | zero =>
    have h := codeKer_self (depolarizing (7 / 100))
    rw [heisKernel_depolarizing_eq_pauliKer (by norm_num) (by norm_num)] at h
    convert h using 2 <;> norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact codeKer_concatLevel ih

/-- The capacity of `D_{7/100}` is positive. -/
theorem positiveCapacity_seven_hundredths : PositiveCapacity (7 / 100) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (9 / 10 : ℝ) < 1)
  obtain ⟨m, r, s, E, D, hE, hD, hχ⟩ := codeKer_iter_seven (2 * k + 8)
  refine ⟨m, r, s, E, D, hE, hD, ?_⟩
  rw [entanglementFidelity_of_pauliKer hχ]
  have hbox := inBox_iter_of_inBox (by norm_num) le_rfl inBox_seven_eight k
  rw [← Function.iterate_add_apply] at hbox
  obtain ⟨hx0, -, hy0, -, hz0, -⟩ := hbox
  have hp : 0 ≤ (9 / 10 : ℝ) ^ k := by positivity
  linarith

/-- The capacity of `D_p` is positive for every `p ∈ [0, 7/100]`. -/
theorem positiveCapacity_of_le_seven_hundredths {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 7 / 100) :
    PositiveCapacity p :=
  positiveCapacity_anti h0 h1 (by norm_num) positiveCapacity_seven_hundredths

end DepolarizingThreshold
