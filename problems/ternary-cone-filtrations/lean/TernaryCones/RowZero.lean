import TernaryCones.Chart

set_option autoImplicit false

/-!
# The monomials without the last variable, with an even exponent
-/

namespace TernaryCones

open Polynomial

variable {d : ℕ}

theorem quad_nonneg {a b c u : ℝ} (ha : 0 < a) (h : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * u ^ 2 + b * u + c := by
  have h1 : 0 ≤ 4 * a * (a * u ^ 2 + b * u + c) := by nlinarith [sq_nonneg (2 * a * u + b)]
  exact nonneg_of_mul_nonneg_right h1 (by linarith)

/-- The nonnegative form in the variables `w = y ^ 2` and `s`. -/
theorem base_nonneg {w : ℝ} (s : ℝ) (hw : 0 ≤ w) :
    0 ≤ 4 * w * (w - 1) ^ 2 + w * (w - 1) * (s * (s - 2)) + (s * (s - 2 * w)) ^ 2 := by
  rcases eq_or_lt_of_le hw with rfl | hw0
  · nlinarith [sq_nonneg (s * s)]
  have key : w * (s - 2) ^ 2 ≤ 16 * (s - 2 * w) ^ 2 →
      0 ≤ 4 * w * (w - 1) ^ 2 + w * (w - 1) * (s * (s - 2)) + (s * (s - 2 * w)) ^ 2 := by
    intro h
    have h1 := quad_nonneg (a := 4 * w) (b := w * (s * (s - 2))) (c := (s * (s - 2 * w)) ^ 2)
      (u := w - 1) (by linarith) (by
        have := mul_le_mul_of_nonneg_left h (mul_nonneg hw (sq_nonneg s))
        nlinarith)
    nlinarith
  have sgn : 0 ≤ (w - 1) * (s * (s - 2)) →
      0 ≤ 4 * w * (w - 1) ^ 2 + w * (w - 1) * (s * (s - 2)) + (s * (s - 2 * w)) ^ 2 := by
    intro h
    have h1 := mul_nonneg hw h
    nlinarith [mul_nonneg hw (sq_nonneg (w - 1)), sq_nonneg (s * (s - 2 * w))]
  rcases le_total 1 w with h1 | h1
  · by_cases hs0 : s ≤ 0
    · exact sgn (mul_nonneg (by linarith) (mul_nonneg_of_nonpos_of_nonpos hs0 (by linarith)))
    by_cases hs2 : 2 ≤ s
    · exact sgn (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
    push Not at hs0 hs2
    refine key ?_
    have e1 : 0 ≤ w * (2 - s) := mul_nonneg hw (by linarith)
    have e2 : w * (2 - s) ≤ 2 * w - s := by nlinarith [mul_nonneg hs0.le (sub_nonneg.2 h1)]
    have e3 : (w * (2 - s)) ^ 2 ≤ (2 * w - s) ^ 2 := pow_le_pow_left₀ e1 e2 2
    have e4 : w * (s - 2) ^ 2 ≤ (w * (2 - s)) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hw (sub_nonneg.2 h1)) (sq_nonneg (s - 2))]
    nlinarith [sq_nonneg (2 * w - s)]
  · by_cases hs2 : 2 < s
    · refine key ?_
      have e1 : (s - 2) ^ 2 ≤ (s - 2 * w) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (s - 2)), sq_nonneg (s - 2 * w)]
    by_cases hs0 : 0 ≤ s
    · push Not at hs2
      exact sgn (mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)))
    push Not at hs0 hs2
    obtain ⟨z, rfl⟩ : ∃ z, s = -z := ⟨-s, by ring⟩
    have hz : 0 < z := by linarith
    rcases le_total (1 / 16) w with h16 | h16
    · refine key ?_
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 16 - w) (sq_nonneg z),
        mul_nonneg hw hz.le, mul_nonneg hw (sub_nonneg.2 h16)]
    · rcases le_total z 1 with hz1 | hz1
      · have e1 : z * (z + 2) ≤ 3 := by nlinarith
        have e2 : 0 ≤ w * (1 - w) * (4 * (1 - w) - z * (z + 2)) :=
          mul_nonneg (mul_nonneg hw (by linarith)) (by linarith)
        nlinarith [sq_nonneg (-z * (-z - 2 * w))]
      · have e1 : z ^ 2 ≤ z * (z + 2 * w) := by nlinarith [mul_nonneg hz.le hw]
        have e2 : (z ^ 2) ^ 2 ≤ (z * (z + 2 * w)) ^ 2 := pow_le_pow_left₀ (sq_nonneg z) e1 2
        have e3 : z * (z + 2) ≤ 3 * z ^ 2 := by nlinarith
        have e4 : z ^ 2 ≤ (z ^ 2) ^ 2 := by
          nlinarith [sq_nonneg z, mul_le_mul hz1 hz1 zero_le_one hz.le]
        have e5 : w * (1 - w) ≤ 1 / 16 := by nlinarith
        have e6 : w * (1 - w) * (z * (z + 2)) ≤ 1 / 16 * (z * (z + 2)) :=
          mul_le_mul_of_nonneg_right e5 (by positivity)
        have e7 : 0 ≤ w * (w - 1) ^ 2 := mul_nonneg hw (sq_nonneg _)
        have e8 : (-z * (-z - 2 * w)) ^ 2 = (z * (z + 2 * w)) ^ 2 := by ring
        rw [e8]
        nlinarith

/-- The polynomial in the chart; `p` stands for `y ^ j`. -/
def base (p y t : ℝ) : ℝ :=
  t ^ 4 + 4 * p * y ^ 2 * t ^ 3 + p ^ 2 * (5 * y ^ 4 - y ^ 2) * t ^ 2 +
    p ^ 3 * (4 * y ^ 6 - 6 * y ^ 4 + 2 * y ^ 2) * t +
    p ^ 4 * (4 * y ^ 8 - 4 * y ^ 6 - 4 * y ^ 4 + 4 * y ^ 2)

theorem base_one_nonneg (y t : ℝ) : 0 ≤ base 1 y t := by
  have h := base_nonneg (t + 2 * y ^ 2) (sq_nonneg y)
  refine h.trans (le_of_eq ?_)
  rw [base]
  ring

/-- The quadratic form is nonnegative. -/
theorem quad_base_nonneg {u0 u1 u2 u3 u4 w0 w1 w2 e : ℝ}
    (h0 : e * u0 = w0 * w0) (h1 : e * u1 = w0 * w1) (h2 : e * u2 = w1 * w1)
    (h2' : w0 * w2 = w1 * w1) (h3 : e * u3 = w1 * w2) (h4 : e * u4 = w2 * w2)
    (k1 : u1 * u1 = u0 * u2) (k2 : u2 * u2 = u1 * u3) (k3 : u3 * u3 = u2 * u4)
    (k12 : u1 * u2 = u0 * u3) (k13 : u1 * u3 = u0 * u4) :
    0 ≤ 4 * u4 * u4 + -4 * u3 * u3 + -4 * u2 * u2 + 4 * u1 * u1 + 4 * u4 * w2 + -6 * u2 * w2 +
      2 * u2 * w0 + 5 * w2 * w2 + -1 * w1 * w1 + 4 * w2 * e + 1 * e * e := by
  by_cases he : e = 0
  · subst he
    have hw0 : w0 = 0 := by simpa using h0.symm
    have hw1 : w1 = 0 := by simpa using h2.symm
    have hw2 : w2 = 0 := by simpa using h4.symm
    subst hw0 hw1 hw2
    by_cases hu : u0 = 0
    · subst hu
      have e1 : u1 = 0 := by simpa using k1
      subst e1
      have e2 : u2 = 0 := by simpa using k2
      subst e2
      have e3 : u3 = 0 := by simpa using k3
      subst e3
      nlinarith [sq_nonneg u4]
    · obtain ⟨r, rfl⟩ : ∃ r, u1 = u0 * r := ⟨u1 / u0, by field_simp⟩
      have e2 : u2 = u0 * r ^ 2 := mul_left_cancel₀ hu (by rw [← k1]; ring)
      subst e2
      have e3 : u3 = u0 * r ^ 3 := mul_left_cancel₀ hu (by rw [← k12]; ring)
      subst e3
      have e4 : u4 = u0 * r ^ 4 := mul_left_cancel₀ hu (by rw [← k13]; ring)
      subst e4
      have h := mul_nonneg (sq_nonneg u0) (base_one_nonneg r 0)
      refine h.trans (le_of_eq ?_)
      rw [base]
      ring
  · by_cases hw : w0 = 0
    · subst hw
      have e1 : w1 = 0 := by simpa using h2'
      subst e1
      have i1 : u1 = 0 := by simpa [he] using h1
      have i2 : u2 = 0 := by simpa [he] using h2
      have i3 : u3 = 0 := by simpa [he] using h3
      subst i1 i2 i3
      nlinarith [sq_nonneg (e + 2 * w2), sq_nonneg (w2 + 2 * u4)]
    · obtain ⟨r, rfl⟩ : ∃ r, w1 = w0 * r := ⟨w1 / w0, by field_simp⟩
      have e2 : w2 = w0 * r ^ 2 := mul_left_cancel₀ hw (by rw [h2']; ring)
      subst e2
      obtain ⟨l, rfl⟩ : ∃ l, u0 = l := ⟨u0, rfl⟩
      have hl : u0 ≠ 0 := by
        rintro rfl
        rw [mul_zero] at h0
        exact hw (mul_self_eq_zero.1 h0.symm)
      have i1 : u1 = u0 * r := mul_left_cancel₀ he (by linear_combination h1 - r * h0)
      have i2 : u2 = u0 * r ^ 2 := mul_left_cancel₀ he (by linear_combination h2 - r ^ 2 * h0)
      have i3 : u3 = u0 * r ^ 3 := mul_left_cancel₀ he (by linear_combination h3 - r ^ 3 * h0)
      have i4 : u4 = u0 * r ^ 4 := mul_left_cancel₀ he (by linear_combination h4 - r ^ 4 * h0)
      subst i1 i2 i3 i4
      -- `w₀ = u₀ T`, `e = u₀ T ^ 2`
      obtain ⟨T, rfl⟩ : ∃ T, w0 = u0 * T := ⟨w0 / u0, by field_simp⟩
      have e5 : e = u0 * T ^ 2 := mul_right_cancel₀ hl (by rw [h0]; ring)
      subst e5
      have h := mul_nonneg (sq_nonneg u0) (base_one_nonneg r T)
      refine h.trans (le_of_eq ?_)
      rw [base]
      ring

/-- The exponents `(2 j + i, 0)`. -/
noncomputable def uEx {j : ℕ} (hd : 2 * j + 4 ≤ d) (i : Fin 5) : Exponent d :=
  ex d (2 * j + i) 0 (by omega)

/-- The exponents `(j + k, 1)`. -/
noncomputable def wEx {j : ℕ} (hd : 2 * j + 4 ≤ d) (k : Fin 3) : Exponent d :=
  ex d (j + k) 1 (by omega)

/-- The exponent `(0, 2)`. -/
noncomputable def eEx {j : ℕ} (hd : 2 * j + 4 ≤ d) : Exponent d :=
  ex d 0 2 (by omega)

/-- The form of the row zero. -/
noncomputable def zeroForm {j : ℕ} (hd : 2 * j + 4 ≤ d) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.monomial ((uEx hd 4).1 + (uEx hd 4).1) 4 +
    MvPolynomial.monomial ((uEx hd 3).1 + (uEx hd 3).1) (-4) +
    MvPolynomial.monomial ((uEx hd 2).1 + (uEx hd 2).1) (-4) +
    MvPolynomial.monomial ((uEx hd 1).1 + (uEx hd 1).1) 4 +
    MvPolynomial.monomial ((uEx hd 4).1 + (wEx hd 2).1) 4 +
    MvPolynomial.monomial ((uEx hd 2).1 + (wEx hd 2).1) (-6) +
    MvPolynomial.monomial ((uEx hd 2).1 + (wEx hd 0).1) 2 +
    MvPolynomial.monomial ((wEx hd 2).1 + (wEx hd 2).1) 5 +
    MvPolynomial.monomial ((wEx hd 1).1 + (wEx hd 1).1) (-1) +
    MvPolynomial.monomial ((wEx hd 2).1 + (eEx hd).1) 4 +
    MvPolynomial.monomial ((eEx hd).1 + (eEx hd).1) 1

theorem isGram_zeroForm {j : ℕ} (hd : 2 * j + 4 ≤ d) :
    IsGram (zeroForm hd) fun z : Exponent d → ℝ =>
      4 * z (uEx hd 4) * z (uEx hd 4) + -4 * z (uEx hd 3) * z (uEx hd 3) +
        -4 * z (uEx hd 2) * z (uEx hd 2) + 4 * z (uEx hd 1) * z (uEx hd 1) +
        4 * z (uEx hd 4) * z (wEx hd 2) + -6 * z (uEx hd 2) * z (wEx hd 2) +
        2 * z (uEx hd 2) * z (wEx hd 0) + 5 * z (wEx hd 2) * z (wEx hd 2) +
        -1 * z (wEx hd 1) * z (wEx hd 1) + 4 * z (wEx hd 2) * z (eEx hd) +
        1 * z (eEx hd) * z (eEx hd) :=
  (((((((((((isGram_monomial _ _ _).add (isGram_monomial _ _ _)).add
    (isGram_monomial _ _ _)).add (isGram_monomial _ _ _)).add (isGram_monomial _ _ _)).add
    (isGram_monomial _ _ _)).add (isGram_monomial _ _ _)).add (isGram_monomial _ _ _)).add
    (isGram_monomial _ _ _)).add (isGram_monomial _ _ _)).add (isGram_monomial _ _ _))

theorem eval_zeroForm {j : ℕ} (hd : 2 * j + 4 ≤ d) (y t : ℝ) :
    MvPolynomial.eval ![1, y, t] (zeroForm hd) = base (y ^ j) y t := by
  rw [(isGram_zeroForm hd).eval]
  beta_reduce
  simp only [uEx, wEx, eEx, value_ex, base]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl]
  ring

theorem zeroForm_mem {M : Set (Exponent d)} {j : ℕ} (hd : 2 * j + 4 ≤ d) (hu : ∀ i, uEx hd i ∈ M)
    (hw : ∀ k, wEx hd k ∈ M) (he : eEx hd ∈ M) : zeroForm hd ∈ cone M := by
  refine (isGram_zeroForm hd).mem_cone fun z hz => ?_
  have rel : ∀ {α β γ δ : Exponent d}, α ∈ M → β ∈ M → γ ∈ M → δ ∈ M →
      α.1 + β.1 = γ.1 + δ.1 → z α * z β = z γ * z δ := fun a b c e h => realPoints_mul hz a b c e h
  refine quad_base_nonneg (u0 := z (uEx hd 0))
    (rel he (hu 0) (hw 0) (hw 0) ?_) (rel he (hu 1) (hw 0) (hw 1) ?_)
    (rel he (hu 2) (hw 1) (hw 1) ?_) (rel (hw 0) (hw 2) (hw 1) (hw 1) ?_)
    (rel he (hu 3) (hw 1) (hw 2) ?_) (rel he (hu 4) (hw 2) (hw 2) ?_)
    (rel (hu 1) (hu 1) (hu 0) (hu 2) ?_) (rel (hu 2) (hu 2) (hu 1) (hu 3) ?_)
    (rel (hu 3) (hu 3) (hu 2) (hu 4) ?_) (rel (hu 1) (hu 2) (hu 0) (hu 3) ?_)
    (rel (hu 1) (hu 3) (hu 0) (hu 4) ?_) <;>
  · simp only [uEx, wEx, eEx, ex_add, mon_inj, and_true, Fin.val_zero, Fin.val_one,
      Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
    omega

theorem zeroForm_notMem {M : Set (Exponent d)} {j : ℕ} (hd : 2 * j + 4 ≤ d)
    (hM : ∀ α ∈ M, ∀ β ∈ M, α.1 + β.1 ≠ (ex d (2 * j + 4) 0 hd).1 + (ex d (2 * j + 4) 0 hd).1) :
    zeroForm hd ∉ cone M := by
  classical
  refine notMem_cone_chart (a := 2 * j + 4) (b := 0) hd hM ?_ fun H hH => ?_
  · simp only [zeroForm, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      uEx, wEx, eEx, ex_add, mon_inj, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
    rw [if_true, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  have hH' : ∀ y t, H.evalEval y t ^ 2 ≤ base (y ^ j) y t := fun y t => by
    rw [← eval_zeroForm hd]
    exact hH y t
  obtain ⟨e, P, R, rfl, hev, hP, hR⟩ := rows (P3 := fun y => 4 * y ^ j * y ^ 2)
    (P2 := fun y => (y ^ j) ^ 2 * (5 * y ^ 4 - y ^ 2))
    (P1 := fun y => (y ^ j) ^ 3 * (4 * y ^ 6 - 6 * y ^ 4 + 2 * y ^ 2))
    (P0 := fun y => (y ^ j) ^ 4 * (4 * y ^ 8 - 4 * y ^ 6 - 4 * y ^ 4 + 4 * y ^ 2)) (H := H)
    hH'
  -- the row one
  have hlow : ∀ k, k ≤ j → P.coeff k = 0 := by
    intro k hk
    have h1 := coeff_of_sq_le_low (P := expand ℝ 2 P * X ^ (2 * j + 1))
      (Q := (5 + 4 * X ^ 12 - 4 * X ^ 8 - 4 * X ^ 4 + 5 * X ^ 6 - X ^ 2 : ℝ[X]) * X ^ (8 * j + 4))
      (fun τ hτ => by
        have h2 := hP (τ ^ 2) (τ ^ (2 * j + 1))
        simp only [eval_mul, eval_pow, eval_X, expand_eval, eval_add, eval_sub, eval_ofNat]
        refine h2.trans (le_of_eq ?_)
        ring) (4 * j + 2) (fun n hn => by rw [coeff_mul_X_pow', if_neg (by omega)])
      (2 * k + (2 * j + 1)) (by omega)
    rwa [coeff_mul_X_pow, coeff_expand_mul' two_pos] at h1
  have hhigh : ∀ k, j + 2 < k → P.coeff k = 0 := by
    intro k hk
    have h1 := (coeff_of_sq_le (P := P * X ^ (j + 2))
      (Q := (10 * X ^ 8 - 5 * X ^ 6 - 4 * X ^ 4 + 4 * X ^ 2 : ℝ[X]) * X ^ (4 * j))
      (fun τ hτ => by
        have h2 := hP τ (τ ^ (j + 2))
        simp only [eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_ofNat]
        refine h2.trans (le_of_eq ?_)
        ring) (2 * j + 4) (fun n hn => by
          rw [coeff_mul_X_pow']
          split_ifs with h
          · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (b := 8) ?_ (by omega))
            compute_degree
          · rfl)).1 (k + (j + 2)) (by omega)
    rwa [coeff_mul_X_pow] at h1
  have hPform : P = C (P.coeff (j + 1)) * X ^ (j + 1) + C (P.coeff (j + 2)) * X ^ (j + 2) := by
    ext n
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    by_cases h1 : n = j + 1
    · rw [if_pos h1, if_neg (by omega), h1]
      ring
    by_cases h2 : n = j + 2
    · rw [if_neg h1, if_pos h2, h2]
      ring
    rw [if_neg h1, if_neg h2, mul_zero, mul_zero, add_zero]
    rcases le_or_gt n j with h | h
    · exact hlow n h
    · exact hhigh n (by omega)
  set β₁ := P.coeff (j + 1)
  set β₂ := P.coeff (j + 2)
  have hPev : ∀ y : ℝ, P.eval y = y ^ j * (β₁ * y + β₂ * y ^ 2) := by
    intro y
    rw [hPform]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hone : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have sq0 : ∀ {x : ℝ}, x ^ 2 ≤ 0 → x = 0 := fun h =>
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
  have hR1 : R.eval 1 = 0 := sq0 ((hR 1).trans (by norm_num))
  have hRm : R.eval (-1) = 0 := sq0 ((hR (-1)).trans (by
    have : ((-1 : ℝ)) ^ 8 = 1 ∧ ((-1 : ℝ)) ^ 6 = 1 ∧ ((-1 : ℝ)) ^ 4 = 1 ∧ ((-1 : ℝ)) ^ 2 = 1 := by
      norm_num
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
    norm_num))
  have hB1 : β₁ + β₂ = 2 * e := by
    have h1 := sq0 ((hH' 1 (-2)).trans (by rw [base, one_pow]; norm_num))
    rw [hev, hR1, hPev, one_pow] at h1
    linarith
  have hB2 : β₂ - β₁ = 2 * e := by
    have h1 := sq0 ((hH' (-1) (-2 * (-1) ^ j)).trans (by
      rw [base]
      generalize (-1 : ℝ) ^ j = p
      refine le_of_eq ?_
      ring))
    rw [hev, hRm, hPev] at h1
    generalize (-1 : ℝ) ^ j = p at h1 hone
    have h2 : 4 * e * p ^ 2 - 2 * p ^ 2 * (β₂ - β₁) = 0 := by linear_combination h1
    rw [hone] at h2
    linarith
  have hβ1 : β₁ = 0 := by linarith
  have hβ2 : β₂ = 2 * e := by linarith
  -- the row zero
  have hRhigh : ∀ n, 2 * j + 3 < n → R.coeff n = 0 := by
    refine (coeff_of_sq_le (P := R) (Q := (4 * X ^ 6 - 8 * X ^ 4 + 4 * X ^ 2 : ℝ[X]) * X ^ (4 * j))
      (fun τ hτ => by
        have h1 := hH' τ (-2 * τ ^ (j + 2))
        rw [hev, hPev, hβ1, hβ2] at h1
        simp only [eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_ofNat]
        have e1 : e * (-2 * τ ^ (j + 2)) ^ 2 +
            τ ^ j * (0 * τ + 2 * e * τ ^ 2) * (-2 * τ ^ (j + 2)) + R.eval τ = R.eval τ := by ring
        rw [e1] at h1
        refine h1.trans (le_of_eq ?_)
        rw [base]
        ring) (2 * j + 3) (fun n hn => by
          rw [coeff_mul_X_pow']
          split_ifs with h
          · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (b := 6) ?_ (by omega))
            compute_degree
          · rfl)).1
  have hdeg : R.natDegree ≤ 2 * j + 3 := natDegree_le_iff_coeff_eq_zero.2 fun n hn => hRhigh n hn
  rw [show 0 + 0 = 0 by rfl, sq_coeff_zero]
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_pow_le ?_)
  omega

end TernaryCones
