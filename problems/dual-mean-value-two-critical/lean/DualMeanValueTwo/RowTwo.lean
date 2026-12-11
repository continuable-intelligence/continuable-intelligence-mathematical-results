import DualMeanValueTwo.Shifted

set_option autoImplicit false

/-!
# The whole multiplicity row `k = 2`, `m ≥ 4`

Let the critical point `1` have multiplicity `2` and the other critical point `v` multiplicity `m`.
With the shift identity the two normalized critical values are
`p = 1 + S_{2,m}(1 - 1/v)` and `q = 1 + S_{m,2}(1 - v)`. The theorem `key_two` proves
`max(|p|, |q|) ≥ 1` for every `v` and every `m ≥ 4`; this is the shifted form of lemma K at `k = 2`.

Coordinates: `ν = v - 1`, `η = 1 - 1/v = ν/(1 + ν)`, `N = (m+1)(m+2)`. Then
`N S_{2,m}(η) = 2 ∑_{j=1}^m K_j(η) = m(m+1) ν - 2m ν² + 2ν³ (1 - η^m)` (`fejer2`, `fejer2_nu`) and
`N S_{m,2}(-ν) = -2(m+1) ν + 2 ν²`. Three cases:

* `Re ν ≥ 0`: `η` lies in the closed disk with diameter `[0, 1]`, where every Fejér kernel has
  nonnegative real part (the step of LA1), so `Re p ≥ 1`;
* `Re ν < 0`, `|q| ≥ 1`: nothing to prove;
* `Re ν < 0`, `|q| < 1`: then `ν` lies in a thin crescent (`crescent_real`), where `|η| ≤ 1`,
  `2|ν| ≤ m + 2` and `Re(m(m+1)ν - 2mν² + 2ν³) ≥ (m+2)|ν|²`, so `Re N(p - 1) ≥ 0`.
-/

namespace DualMeanValueTwo

open Finset Complex Metric

/-- `K_b(ζ) = b ν - ν² (1 - ζ^b)` with `ν = ζ/(1 - ζ)`. -/
lemma fejer_nu (b : ℕ) (ζ : ℂ) (h1 : ζ ≠ 1) :
    fejer b ζ = b * (ζ / (1 - ζ)) - (ζ / (1 - ζ)) ^ 2 * (1 - ζ ^ b) := by
  have hne : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  set ν := ζ / (1 - ζ) with hνdef
  have hν : ν * (1 - ζ) = ζ := div_mul_cancel₀ ζ hne
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  have hc := fejer_closed b ζ
  linear_combination hc + (-(b : ℂ) * (1 - ζ) + (ν * (1 - ζ) + ζ) * (1 - ζ ^ b)) * hν

/-- Every Fejér kernel has nonnegative real part on the closed disk with diameter `[0, 1]`. -/
lemma re_fejer_nonneg_disk (b : ℕ) (ζ : ℂ) (h : Complex.normSq ζ ≤ ζ.re) :
    0 ≤ (fejer b ζ).re := by
  have hd : Differentiable ℂ (fejer b) := by unfold fejer; fun_prop
  have hball := (mem_closedBall_iff 1 one_pos ζ).mpr (by simpa using h)
  refine re_nonneg_of_sphere (fejer b) hd _ _ (by norm_num) ?_ ζ hball
  intro w hw
  exact re_fejer_nonneg_of_sphere b w (by simpa using (mem_sphere_iff 1 one_pos w).mp hw)

/-- The second-order kernel `∑_{i<m} (m - i)(m + 1 - i) ζ^{i+1}`, so that
`S_{2,m} = fejer2 m / ((m+1)(m+2))`. -/
noncomputable def fejer2 (m : ℕ) (ζ : ℂ) : ℂ :=
  ∑ i ∈ range m, (((m : ℂ) - i) * ((m : ℂ) + 1 - i)) * ζ ^ (i + 1)

lemma fejer2_succ (m : ℕ) (ζ : ℂ) :
    fejer2 (m + 1) ζ = fejer2 m ζ + 2 * fejer (m + 1) ζ := by
  simp only [fejer2, fejer, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  push_cast
  have h : ∀ i ∈ range m, (((m : ℂ) + 1 - i) * ((m : ℂ) + 1 + 1 - i)) * ζ ^ (i + 1)
      = ((m : ℂ) - i) * ((m : ℂ) + 1 - i) * ζ ^ (i + 1)
        + 2 * (((m : ℂ) + 1 - i) * ζ ^ (i + 1)) := by
    intro i _; ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring

lemma coeff_two (m j : ℕ) (hj : j ≤ m) :
    ((m.choose j : ℂ) / ((2 + m).choose j : ℂ))
      = ((m : ℂ) + 2 - j) * ((m : ℂ) + 1 - j) / (((m : ℂ) + 1) * ((m : ℂ) + 2)) := by
  have h1 := Nat.choose_mul_succ_eq m j
  have h2 := Nat.choose_mul_succ_eq (m + 1) j
  have hpos : 0 < (m + 2).choose j := Nat.choose_pos (by omega)
  rw [add_comm 2 m]
  have e1 : ((m + 1 - j : ℕ) : ℂ) = (m : ℂ) + 1 - j := by
    rw [Nat.cast_sub (by omega : j ≤ m + 1)]; push_cast; ring
  have e2 : ((m + 1 + 1 - j : ℕ) : ℂ) = (m : ℂ) + 2 - j := by
    rw [Nat.cast_sub (by omega : j ≤ m + 1 + 1)]; push_cast; ring
  have c1 : (m.choose j : ℂ) * ((m : ℂ) + 1) = ((m + 1).choose j : ℂ) * ((m : ℂ) + 1 - j) := by
    rw [← e1]; exact_mod_cast h1
  have c2 : ((m + 1).choose j : ℂ) * ((m : ℂ) + 2)
      = ((m + 2).choose j : ℂ) * ((m : ℂ) + 2 - j) := by
    rw [← e2]
    have : ((m + 1 + 1 : ℕ) : ℂ) = (m : ℂ) + 2 := by push_cast; ring
    rw [← this]; exact_mod_cast h2
  have hne : ((m + 2).choose j : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hd : ((m : ℂ) + 1) * ((m : ℂ) + 2) ≠ 0 := by
    apply mul_ne_zero <;> norm_cast
  rw [div_eq_div_iff hne hd]
  linear_combination ((m : ℂ) + 2) * c1 + ((m : ℂ) + 1 - j) * c2

lemma shiftedS_two_left (m : ℕ) (ζ : ℂ) :
    shiftedS 2 m ζ = fejer2 m ζ / (((m : ℂ) + 1) * ((m : ℂ) + 2)) := by
  have hI : Icc 1 m = Ico 1 (m + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [shiftedS, fejer2, hI, Finset.sum_Ico_eq_sum_range, Finset.sum_div]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [coeff_two m (1 + i) (by omega)]
  push_cast
  rw [add_comm 1 i]
  ring

lemma re_fejer2_nonneg_disk (m : ℕ) (ζ : ℂ) (h : Complex.normSq ζ ≤ ζ.re) :
    0 ≤ (fejer2 m ζ).re := by
  induction m with
  | zero => simp [fejer2]
  | succ n ih =>
    rw [fejer2_succ, Complex.add_re]
    have h1 := re_fejer_nonneg_disk (n + 1) ζ h
    have e : (2 * fejer (n + 1) ζ).re = 2 * (fejer (n + 1) ζ).re := by
      simp [Complex.mul_re]
    rw [e]; linarith

/-- `fejer2 m ζ = m(m+1) ν - 2m ν² + 2 ν³ (1 - ζ^m)`, `ν = ζ/(1 - ζ)`. -/
lemma fejer2_nu (m : ℕ) (ζ : ℂ) (h1 : ζ ≠ 1) :
    fejer2 m ζ = (m : ℂ) * (m + 1) * (ζ / (1 - ζ)) - 2 * m * (ζ / (1 - ζ)) ^ 2
      + 2 * (ζ / (1 - ζ)) ^ 3 * (1 - ζ ^ m) := by
  have hne : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hν : ζ / (1 - ζ) * (1 - ζ) = ζ := div_mul_cancel₀ ζ hne
  induction m with
  | zero => simp [fejer2]
  | succ n ih =>
    rw [fejer2_succ, ih, fejer_nu (n + 1) ζ h1]
    push_cast
    linear_combination (-2 * (ζ / (1 - ζ)) ^ 2 * ζ ^ n) * hν

/-- `|q| < 1` in real coordinates gives `N s + (M + 1) s² < b²` and `M b² < (M + 1)²`. -/
lemma crescent_bounds (M s b : ℝ) (hM : 5 ≤ M) (hs : 0 < s)
    (h : (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) ^ 2 + (2 * b * (M + 2 * s)) ^ 2
      < (M * (M + 1)) ^ 2) :
    M * (M + 1) * s + (M + 1) * s ^ 2 < b ^ 2 ∧ M * b ^ 2 < (M + 1) ^ 2 := by
  have hMpos : 0 < M := by linarith
  have hNpos : 0 < M * (M + 1) := by positivity
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = b ^ 2 - M * s - s ^ 2 := ⟨_, rfl⟩
  have E : u ^ 2 + b ^ 2 * (M + 2 * s) ^ 2 < M * (M + 1) * u := by
    have e : (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) ^ 2 + (2 * b * (M + 2 * s)) ^ 2
        - (M * (M + 1)) ^ 2 = 4 * (u ^ 2 + b ^ 2 * (M + 2 * s) ^ 2 - M * (M + 1) * u) := by
      rw [hu]; ring
    linarith
  have hMs : M ^ 2 ≤ (M + 2 * s) ^ 2 := by
    have : 0 ≤ s * (M + s) := by positivity
    linarith
  have hb2 : b ^ 2 * M ^ 2 ≤ b ^ 2 * (M + 2 * s) ^ 2 :=
    mul_le_mul_of_nonneg_left hMs (sq_nonneg b)
  have F : u ^ 2 + b ^ 2 * M ^ 2 < M * (M + 1) * u := by linarith
  have hu_le : u ≤ b ^ 2 := by
    have : 0 ≤ M * s := by positivity
    rw [hu]; linarith [sq_nonneg s]
  have G : b ^ 2 * M < (M + 1) * u := by
    have h1 : M * (b ^ 2 * M) < M * ((M + 1) * u) := by linarith [sq_nonneg u]
    exact lt_of_mul_lt_mul_left h1 hMpos.le
  refine ⟨by rw [hu] at G; linarith, ?_⟩
  have hu2 : u ^ 2 < M * b ^ 2 := by
    have h3 : M * (M + 1) * u ≤ M * (M + 1) * b ^ 2 := mul_le_mul_of_nonneg_left hu_le hNpos.le
    linarith
  have hG0 : 0 ≤ b ^ 2 * M := by positivity
  have k1 : (b ^ 2 * M) ^ 2 < ((M + 1) * u) ^ 2 := pow_lt_pow_left₀ G hG0 (by norm_num)
  have k2 : ((M + 1) * u) ^ 2 < (M + 1) ^ 2 * (M * b ^ 2) := by
    have e : ((M + 1) * u) ^ 2 = (M + 1) ^ 2 * u ^ 2 := by ring
    rw [e]; exact mul_lt_mul_of_pos_left hu2 (by positivity)
  have hbpos : 0 < b ^ 2 * M := by
    rcases hG0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have : M * b ^ 2 = 0 := by linarith
      rw [this, mul_zero] at k2
      linarith [sq_nonneg ((M + 1) * u)]
  have k3 : (b ^ 2 * M) * (b ^ 2 * M) < (b ^ 2 * M) * (M + 1) ^ 2 := by
    have e1 : (b ^ 2 * M) ^ 2 = (b ^ 2 * M) * (b ^ 2 * M) := by ring
    have e2 : (M + 1) ^ 2 * (M * b ^ 2) = (b ^ 2 * M) * (M + 1) ^ 2 := by ring
    rw [← e1, ← e2]; exact lt_trans k1 k2
  have k4 := lt_of_mul_lt_mul_left k3 hbpos.le
  linarith

/-- In the crescent `s ≤ 6/25`. -/
lemma crescent_s (M s b : ℝ) (hM : 5 ≤ M) (hs : 0 < s)
    (H1 : M * (M + 1) * s + (M + 1) * s ^ 2 < b ^ 2) (H2 : M * b ^ 2 < (M + 1) ^ 2) :
    s ≤ 6 / 25 := by
  have hMpos : 0 < M := by linarith
  have h4 : M * (M * (M + 1) * s) < M * b ^ 2 := by
    have : M * (M + 1) * s < b ^ 2 := by
      have : 0 ≤ (M + 1) * s ^ 2 := by positivity
      linarith
    exact mul_lt_mul_of_pos_left this hMpos
  have h5 : (M + 1) * (M ^ 2 * s) < (M + 1) * (M + 1) := by
    have e : (M + 1) * (M ^ 2 * s) = M * (M * (M + 1) * s) := by ring
    rw [e]; nlinarith
  have hs1 : M ^ 2 * s < M + 1 := lt_of_mul_lt_mul_left h5 (by linarith)
  have h7 : 25 * (M + 1) ≤ 6 * M ^ 2 := by
    have : 0 ≤ (M - 5) * (6 * M + 5) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h8 : M ^ 2 * s < M ^ 2 * (6 / 25) := by linarith
  exact (lt_of_mul_lt_mul_left h8 (sq_nonneg M)).le

/-- The crescent in real coordinates: `ν = -s + i b`, `M = m + 1`. -/
lemma crescent_real (M s b : ℝ) (hM : 5 ≤ M) (hs : 0 < s)
    (h : (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) ^ 2 + (2 * b * (M + 2 * s)) ^ 2
      < (M * (M + 1)) ^ 2) :
    s ≤ 1 / 2 ∧ 4 * (s ^ 2 + b ^ 2) ≤ (M + 1) ^ 2 ∧
      (M + 1) * (s ^ 2 + b ^ 2) ≤ 2 * (M - 1) * b ^ 2 + 6 * s * b ^ 2 - (M - 1) * M * s
        - 2 * (M - 1) * s ^ 2 - 2 * s ^ 3 := by
  obtain ⟨H1, H2⟩ := crescent_bounds M s b hM hs h
  have hs2 := crescent_s M s b hM hs H1 H2
  have t8 : s ^ 2 ≤ 6 / 25 * s := by
    have e : s ^ 2 = s * s := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hs2 hs.le
  refine ⟨by linarith, ?_, ?_⟩
  · have hb : 5 * b ^ 2 ≤ M * b ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg b)
    have hM1 : 36 ≤ (M + 1) ^ 2 := by nlinarith
    linarith
  · have t1 : (M - 3) * (M * (M + 1) * s + (M + 1) * s ^ 2) ≤ (M - 3) * b ^ 2 :=
      mul_le_mul_of_nonneg_left H1.le (by linarith)
    have t2 : 0 ≤ s * b ^ 2 := by positivity
    have t3 : 1 ≤ M * (M ^ 2 - 3 * M - 2) := by
      have : 0 ≤ (M - 5) * (M ^ 2 + 2 * M + 8) := mul_nonneg (by linarith) (by positivity)
      linarith
    have t4 : -2 ≤ M ^ 2 - 5 * M - 2 := by
      have : 0 ≤ M * (M - 5) := mul_nonneg (by linarith) (by linarith)
      linarith
    have t5 : s * 1 ≤ s * (M * (M ^ 2 - 3 * M - 2)) := mul_le_mul_of_nonneg_left t3 hs.le
    have t6 : s ^ 2 * (-2) ≤ s ^ 2 * (M ^ 2 - 5 * M - 2) :=
      mul_le_mul_of_nonneg_left t4 (sq_nonneg s)
    have t7 : s ^ 3 ≤ 6 / 25 * s ^ 2 := by
      have e : s ^ 3 = s * s ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hs2 (sq_nonneg s)
    linarith

lemma re_cubic (m : ℕ) (ν : ℂ) :
    ((m : ℂ) * (m + 1) * ν - 2 * m * ν ^ 2 + 2 * ν ^ 3).re
      = m * (m + 1) * ν.re - 2 * m * (ν.re ^ 2 - ν.im ^ 2)
        + 2 * (ν.re ^ 3 - 3 * ν.re * ν.im ^ 2) := by
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

lemma one_le_norm_of_re_nonneg (z : ℂ) (hz : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ := by
  have h := Complex.re_le_norm (1 + z)
  rw [Complex.add_re, Complex.one_re] at h
  linarith

/-- The real part of `S_{2,m}` from that of `fejer2`. -/
lemma re_shiftedS_two_left_nonneg (m : ℕ) (ζ : ℂ) (h : 0 ≤ (fejer2 m ζ).re) :
    0 ≤ (shiftedS 2 m ζ).re := by
  rw [shiftedS_two_left]
  have e : ((m : ℂ) + 1) * ((m : ℂ) + 2) = ((((m : ℝ) + 1) * ((m : ℝ) + 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.div_ofReal_re]
  exact div_nonneg h (by positivity)

/-- Lemma K at `k = 2` in shifted form, uniformly in `m ≥ 4`: for every `v`, the two normalized
critical values `1 + S_{2,m}(1 - 1/v)` and `1 + S_{m,2}(1 - v)` are not both of modulus `< 1`. -/
theorem key_two (m : ℕ) (hm : 4 ≤ m) (v : ℂ) :
    1 ≤ ‖1 + shiftedS 2 m (1 - v⁻¹)‖ ∨ 1 ≤ ‖1 + shiftedS m 2 (1 - v)‖ := by
  by_cases hre : 1 ≤ v.re
  · -- `Re ν ≥ 0`: the disk with diameter `[0, 1]`
    left
    apply one_le_norm_of_re_nonneg
    apply re_shiftedS_two_left_nonneg
    apply re_fejer2_nonneg_disk
    have hn : 0 < Complex.normSq v := by
      rw [Complex.normSq_pos]; intro h; rw [h] at hre; simp at hre; linarith
    have hn' : Complex.normSq v = v.re * v.re + v.im * v.im := Complex.normSq_apply v
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im,
      Complex.one_re, Complex.one_im]
    set n := Complex.normSq v
    have e : (1 - v.re / n) * (1 - v.re / n) + (0 - -v.im / n) * (0 - -v.im / n)
        = 1 - 2 * (v.re / n) + (v.re * v.re + v.im * v.im) / (n * n) := by ring
    have e2 : (v.re * v.re + v.im * v.im) / (n * n) = 1 / n := by
      rw [← hn']; field_simp
    have e3 : 1 / n ≤ v.re / n := div_le_div_of_nonneg_right hre hn.le
    rw [e, e2]
    linarith
  · by_cases hq : 1 ≤ ‖1 + shiftedS m 2 (1 - v)‖
    · exact Or.inr hq
    left
    rw [not_le] at hre hq
    set s := 1 - v.re with hsdef
    set b := v.im with hbdef
    have hs : 0 < s := by rw [hsdef]; linarith
    set M : ℝ := (m : ℝ) + 1 with hMdef
    have hM : 5 ≤ M := by
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm
      rw [hMdef]; linarith
    -- `|q| < 1` in coordinates
    have hqre : (1 + shiftedS m 2 (1 - v)).re
        = (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) / (M * (M + 1)) := by
      rw [shiftedS_two]
      have e1 : 2 / ((m : ℂ) + 2) = ((2 / ((m : ℝ) + 2) : ℝ) : ℂ) := by push_cast; ring
      have e2 : 2 / (((m : ℂ) + 2) * ((m : ℂ) + 1))
          = ((2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        pow_two, Complex.mul_re, Complex.one_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      rw [hMdef, hsdef, hbdef]
      field_simp
      ring
    have hqim : (1 + shiftedS m 2 (1 - v)).im = -(2 * b * (M + 2 * s)) / (M * (M + 1)) := by
      rw [shiftedS_two]
      have e1 : 2 / ((m : ℂ) + 2) = ((2 / ((m : ℝ) + 2) : ℝ) : ℂ) := by push_cast; ring
      have e2 : 2 / (((m : ℂ) + 2) * ((m : ℂ) + 1))
          = ((2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        pow_two, Complex.mul_im, Complex.one_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im]
      rw [hMdef, hsdef, hbdef]
      field_simp
      ring
    have hNpos : 0 < M * (M + 1) := by positivity
    have hcres : (M * (M + 1) + 2 * (M * s + s ^ 2 - b ^ 2)) ^ 2 + (2 * b * (M + 2 * s)) ^ 2
        < (M * (M + 1)) ^ 2 := by
      have h1 : Complex.normSq (1 + shiftedS m 2 (1 - v)) < 1 := by
        rw [Complex.normSq_eq_norm_sq]
        have := norm_nonneg (1 + shiftedS m 2 (1 - v))
        nlinarith
      rw [Complex.normSq_apply, hqre, hqim] at h1
      have key : ∀ A B D : ℝ, 0 < D → A / D * (A / D) + B / D * (B / D) < 1 →
          A ^ 2 + B ^ 2 < D ^ 2 := by
        intro A B D hD hh
        have e : A / D * (A / D) + B / D * (B / D) = (A ^ 2 + B ^ 2) / D ^ 2 := by
          field_simp
        rw [e, div_lt_one (by positivity)] at hh
        exact hh
      have := key _ _ _ hNpos h1
      rw [neg_sq] at this
      exact this
    obtain ⟨hshalf, hnu, hmain⟩ := crescent_real M s b hM hs hcres
    -- `v ≠ 0` and the coordinates `ν`, `η`
    have hv : v ≠ 0 := by
      intro h; rw [h] at hsdef; simp at hsdef; linarith
    set ν := v - 1 with hνdef
    set η := 1 - v⁻¹ with hηdef
    have hη1 : η ≠ 1 := by
      rw [hηdef]; intro h
      have : v⁻¹ = 0 := by linear_combination -h
      exact hv (inv_eq_zero.mp this)
    have hην : η / (1 - η) = ν := by
      rw [hηdef, hνdef]
      have : (1 : ℂ) - (1 - v⁻¹) = v⁻¹ := by ring
      rw [this]
      field_simp
    have hνre : ν.re = -s := by rw [hνdef, hsdef]; simp
    have hνim : ν.im = b := by rw [hνdef, hbdef]; simp
    have hνn : Complex.normSq ν = s ^ 2 + b ^ 2 := by
      rw [Complex.normSq_apply, hνre, hνim]; ring
    -- `|η| ≤ 1`
    have hηle : ‖η‖ ≤ 1 := by
      have e : η = ν / v := by rw [hηdef, hνdef]; field_simp
      rw [e, norm_div, div_le_one (norm_pos_iff.mpr hv)]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, hνn, Complex.normSq_apply]
      have : v.re = 1 - s := by rw [hsdef]; ring
      rw [this, ← hbdef]
      nlinarith
    -- `2 |ν| ≤ M + 1`
    have hνle : 2 * ‖ν‖ ≤ M + 1 := by
      have h0 : 0 ≤ M + 1 := by linarith
      rw [← sq_le_sq₀ (by positivity) h0, mul_pow, ← Complex.normSq_eq_norm_sq, hνn]
      linarith
    -- the real part of `fejer2`
    apply one_le_norm_of_re_nonneg
    apply re_shiftedS_two_left_nonneg
    rw [fejer2_nu m η hη1, hην]
    have split : (m : ℂ) * (m + 1) * ν - 2 * m * ν ^ 2 + 2 * ν ^ 3 * (1 - η ^ m)
        = ((m : ℂ) * (m + 1) * ν - 2 * m * ν ^ 2 + 2 * ν ^ 3) - 2 * (ν ^ 3 * η ^ m) := by ring
    rw [split, Complex.sub_re, re_cubic, hνre, hνim]
    have hre2 : (2 * (ν ^ 3 * η ^ m)).re ≤ 2 * ‖ν‖ ^ 3 := by
      have e : (2 * (ν ^ 3 * η ^ m)).re = 2 * (ν ^ 3 * η ^ m).re := by simp [Complex.mul_re]
      rw [e]
      have h1 := Complex.re_le_norm (ν ^ 3 * η ^ m)
      rw [norm_mul, norm_pow, norm_pow] at h1
      have h2 : ‖η‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hηle
      have h3 : ‖ν‖ ^ 3 * ‖η‖ ^ m ≤ ‖ν‖ ^ 3 :=
        mul_le_of_le_one_right (by positivity) h2
      linarith
    have hcube : 2 * ‖ν‖ ^ 3 ≤ (M + 1) * (s ^ 2 + b ^ 2) := by
      have e : ‖ν‖ ^ 2 = s ^ 2 + b ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hνn]
      have : 2 * ‖ν‖ ^ 3 = (2 * ‖ν‖) * ‖ν‖ ^ 2 := by ring
      rw [this, e]
      exact mul_le_mul_of_nonneg_right hνle (by positivity)
    have hmR : (m : ℝ) = M - 1 := by rw [hMdef]; ring
    rw [hmR]
    linarith

end DualMeanValueTwo
