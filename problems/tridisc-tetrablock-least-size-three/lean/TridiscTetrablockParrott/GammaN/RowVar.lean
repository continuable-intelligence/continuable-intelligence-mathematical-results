import Mathlib

/-!
# The variance row on the closed polydisc, odd number of points

For `z` in the closed unit polydisc of `ℂⁿ` with `n` odd, mean `m = (∑ zᵢ)/n` and complex
variance `V = ∑ (zᵢ − m)²`:

  `|V|² ≤ (n² − 1)(1 − |m|²)`   (`rowv_odd`).

A rotation `z ↦ u z` with `u² V = |V|` makes `V` real and non-negative (`rowv_odd` from
`rowv_real`). With `X = Re z`, `a = Re m` and `D = 1 − |m|²`:
(B1) `V ≤ n D`, from `Xᵢ² + Yᵢ² ≤ 1` and `∑ Yᵢ² ≥ n (Im m)²`;
(B2) `V ≤ ∑ (Xᵢ − a)² ≤ ∑ |Xᵢ| − n a² ≤ n − 1 + n |a| − n a²`, by the parity law
`∑ |Xᵢ| ≤ n − 1 + |∑ Xᵢ|` for `Xᵢ ∈ [−1, 1]` and `n` odd (`sum_abs_le_of_odd`: the positive and
the negative coordinates are at most `p` and `q` in mass, `p + q ≤ n`, and `2 min(p, q) ≤ n − 1`).
If `n² |m|² ≥ 1` then `V² ≤ n² D² ≤ (n² − 1) D`; otherwise `n |a| < 1` and
`V² ≤ n D (n − 1 + n |a| − n a²) ≤ (n² − 1) D`, since `n t − t² − n + 1 = −(1 − t)(n − 1 − t)` for
`t = n |a|`. Equality holds at the two-point configurations with `|m| = 1/n`.
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott.GammaN

/-- **The parity law.** For `n` odd and `Xᵢ ∈ [−1, 1]`: `∑ |Xᵢ| ≤ n − 1 + |∑ Xᵢ|`. -/
theorem sum_abs_le_of_odd {n : ℕ} (hn : Odd n) (X : Fin n → ℝ) (hX : ∀ i, |X i| ≤ 1) :
    ∑ i, |X i| ≤ (n : ℝ) - 1 + |∑ i, X i| := by
  classical
  set P : ℝ := ∑ i, max (X i) 0 with hPdef
  set N : ℝ := ∑ i, max (-X i) 0 with hNdef
  have habs : ∑ i, |X i| = P + N := by
    rw [hPdef, hNdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (X i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]
      ring
  have hsum : ∑ i, X i = P - N := by
    rw [hPdef, hNdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (X i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  set p := (Finset.univ.filter fun i => 0 < X i).card with hp
  set q := (Finset.univ.filter fun i => X i < 0).card with hq
  have hP : P ≤ p := by
    rw [hPdef, hp, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact max_le (abs_le.1 (hX i)).2 zero_le_one
    · exact le_of_eq (max_eq_right (not_lt.1 h))
  have hN : N ≤ q := by
    rw [hNdef, hq, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact max_le (by linarith [(abs_le.1 (hX i)).1]) zero_le_one
    · exact le_of_eq (max_eq_right (by linarith [not_lt.1 h]))
  have hpq : p + q ≤ n := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => 0 < X i)
    have h2 : q ≤ (Finset.univ.filter fun i => ¬ 0 < X i).card := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      linarith
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hmin : 2 * min p q + 1 ≤ n := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hPN : P + N ≤ |P - N| + 2 * min P N := by
    rcases le_total P N with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]
      linarith
    · rw [abs_of_nonneg (by linarith), min_eq_right h]
      linarith
  have hmm : min P N ≤ ((min p q : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact min_le_min hP hN
  have hcast : 2 * ((min p q : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hmin
  rw [habs, hsum]
  linarith

/-- The arithmetic of the two cases: from `r ≤ n D` and `r ≤ n − 1 + n |a| − n a²` with
`D = 1 − a² − b²` follows `r² ≤ (n² − 1) D`. -/
theorem final_arith {n r a b : ℝ} (hn2 : 2 ≤ n) (hr0 : 0 ≤ r) (hB1 : r ≤ n * (1 - a ^ 2 - b ^ 2))
    (hB2 : r ≤ n - 1 + n * |a| - n * a ^ 2) : r ^ 2 ≤ (n ^ 2 - 1) * (1 - (a ^ 2 + b ^ 2)) := by
  set D : ℝ := 1 - a ^ 2 - b ^ 2 with hD
  have hD' : 1 - (a ^ 2 + b ^ 2) = D := by rw [hD]; ring
  rw [hD']
  have hnpos : 0 < n := by linarith
  have hD0 : 0 ≤ D := le_of_mul_le_mul_left (by linarith : n * 0 ≤ n * D) hnpos
  have hnD : 0 ≤ n * D := mul_nonneg hnpos.le hD0
  rcases le_or_gt 1 (n ^ 2 * (a ^ 2 + b ^ 2)) with hbig | hsmall
  · have h1 : r ^ 2 ≤ (n * D) ^ 2 := pow_le_pow_left₀ hr0 hB1 2
    have h2 : (n * D) ^ 2 = (n ^ 2 * D) * D := by ring
    have e3 : n ^ 2 * D = n ^ 2 - n ^ 2 * (a ^ 2 + b ^ 2) := by rw [hD]; ring
    have h3 : n ^ 2 * D ≤ n ^ 2 - 1 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hD0
    linarith
  · have hsa : n ^ 2 * a ^ 2 ≤ n ^ 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg b]) (sq_nonneg n)
    have hta : (n * |a|) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, sq_abs, one_pow]
      linarith
    have ht1 : n * |a| < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one hta
    have h1 : r ^ 2 ≤ (n * D) * (n - 1 + n * |a| - n * a ^ 2) := by
      rw [pow_two]
      exact mul_le_mul hB1 hB2 hr0 hnD
    have hfac : 0 ≤ (1 - n * |a|) * (n - 1 - n * |a|) :=
      mul_nonneg (sub_nonneg.2 ht1.le) (by linarith)
    have e : n * (n - 1 + n * |a| - n * a ^ 2) - (n ^ 2 - 1) =
        -((1 - n * |a|) * (n - 1 - n * |a|)) := by
      rw [← sq_abs a]
      ring
    have h4 : n * (n - 1 + n * |a| - n * a ^ 2) ≤ n ^ 2 - 1 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hD0
    have e2 : (n * D) * (n - 1 + n * |a| - n * a ^ 2) =
        D * (n * (n - 1 + n * |a| - n * a ^ 2)) := by
      ring
    linarith

/-- **The variance row, real form.** If the variance of `y` is a real `r ≥ 0`, then
`r² ≤ (n² − 1)(1 − |m|²)`. -/
theorem rowv_real {n : ℕ} (hn : Odd n) (h2 : 2 ≤ n) (y : Fin n → ℂ) (hy : ∀ i, ‖y i‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∑ i, (y i - (∑ j, y j) / n) ^ 2 = (r : ℂ)) :
    r ^ 2 ≤ ((n : ℝ) ^ 2 - 1) * (1 - ‖(∑ j, y j) / n‖ ^ 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  set X : Fin n → ℝ := fun i => (y i).re with hXdef
  set Y : Fin n → ℝ := fun i => (y i).im with hYdef
  set a : ℝ := (∑ i, X i) / n with ha
  set b : ℝ := (∑ i, Y i) / n with hb
  have hSX : ∑ i, X i = n * a := by rw [ha]; field_simp
  have hSY : ∑ i, Y i = n * b := by rw [hb]; field_simp
  have hmre : ((∑ j, y j) / (n : ℂ)).re = a := by
    rw [ha, hXdef]
    simp [Complex.div_re, Complex.normSq, Complex.re_sum]
    field_simp
  have hmim : ((∑ j, y j) / (n : ℂ)).im = b := by
    rw [hb, hYdef]
    simp [Complex.div_im, Complex.normSq, Complex.im_sum]
    field_simp
  have hmn : ‖(∑ j, y j) / (n : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hmre, hmim]
    ring
  have hrre : r = ∑ i, ((X i - a) ^ 2 - (Y i - b) ^ 2) := by
    have h := congrArg Complex.re hr
    rw [Complex.ofReal_re, Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im, hmre, hmim, hXdef,
      hYdef]
  have hvar : ∀ (W : Fin n → ℝ) (c : ℝ), ∑ i, W i = n * c →
      ∑ i, (W i - c) ^ 2 = ∑ i, W i ^ 2 - n * c ^ 2 := by
    intro W c hW
    have e : ∀ i, (W i - c) ^ 2 = W i ^ 2 - 2 * c * W i + c ^ 2 := fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hW]
    ring
  have hvX := hvar X a hSX
  have hvY := hvar Y b hSY
  have hdiff : r = (∑ i, (X i - a) ^ 2) - ∑ i, (Y i - b) ^ 2 := by
    rw [hrre, Finset.sum_sub_distrib]
  have hYnn : 0 ≤ ∑ i, (Y i - b) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpt : ∀ i, X i ^ 2 + Y i ^ 2 ≤ 1 := by
    intro i
    have h := hy i
    have h' : ‖y i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y i)]
    rw [Complex.sq_norm, Complex.normSq_apply] at h'
    simp only [hXdef, hYdef]
    nlinarith
  have hXY : ∑ i, X i ^ 2 ≤ n - ∑ i, Y i ^ 2 := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  have hB1 : r ≤ n * (1 - a ^ 2 - b ^ 2) := by
    rw [hdiff, hvX, hvY]
    nlinarith [hYnn, hvY]
  have hXabs : ∀ i, |X i| ≤ 1 := fun i => (Complex.abs_re_le_norm (y i)).trans (hy i)
  have hsq : ∑ i, X i ^ 2 ≤ ∑ i, |X i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    nlinarith [abs_nonneg (X i), hXabs i]
  have hpar := sum_abs_le_of_odd hn X hXabs
  have habsS : |∑ i, X i| = n * |a| := by
    rw [hSX, abs_mul, abs_of_pos hnpos]
  have hB2 : r ≤ n - 1 + n * |a| - n * a ^ 2 := by
    rw [hdiff, hvX]
    linarith
  rw [hmn]
  exact final_arith hn2 hr0 hB1 hB2

/-- **The variance row on the closed polydisc, `n` odd.** -/
theorem rowv_odd {n : ℕ} (hn : Odd n) (h2 : 2 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∑ i, (z i - (∑ j, z j) / n) ^ 2‖ ^ 2 ≤ ((n : ℝ) ^ 2 - 1) * (1 - ‖(∑ j, z j) / n‖ ^ 2) := by
  set V := ∑ i, (z i - (∑ j, z j) / n) ^ 2 with hV
  set u : ℂ := Complex.exp (((-(Complex.arg V / 2)) : ℝ) * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu2 : u ^ 2 = Complex.exp (-((Complex.arg V : ℂ) * Complex.I)) := by
    rw [hu, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have key : u ^ 2 * V = (‖V‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I V]
    rw [hu2, mul_comm (‖V‖ : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  set y : Fin n → ℂ := fun i => u * z i with hy
  have hyb : ∀ i, ‖y i‖ ≤ 1 := fun i => by
    rw [hy, norm_mul, hu1, one_mul]
    exact hz i
  have hsumy : ∑ j, y j = u * ∑ j, z j := by rw [hy, Finset.mul_sum]
  have hVy : ∑ i, (y i - (∑ j, y j) / n) ^ 2 = (‖V‖ : ℂ) := by
    rw [← key, hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumy, hy]
    ring
  have h := rowv_real hn h2 y hyb (norm_nonneg V) hVy
  rwa [hsumy, mul_div_assoc, norm_mul, hu1, one_mul] at h

end TridiscTetrablockParrott.GammaN
