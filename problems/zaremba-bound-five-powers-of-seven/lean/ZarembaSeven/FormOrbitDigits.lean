import ZarembaSeven.RootDigitRuns
import ZarembaSeven.ConvergentCut

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The even digits of the seven-adic square root of 15 and the last partial quotient along the
orbit of the binary form 3 X ^ 2 - 5 Y ^ 2.

The step (X, Y) ↦ (8 X + 5 Y, 3 X + 8 Y) has determinant 49 and multiplies 3 X ^ 2 - 5 Y ^ 2 by
49 (form_step), so its orbit from (-2, 1) represents 7 ^ (2 j + 1) (formOrbit_norm). In a ring
with ρ ^ 2 = 15 one has 3 X_j - ρ Y_j = -(6 + ρ) (8 - ρ) ^ j (formOrbit_root); for the seven-adic
root ρ ≡ 1 modulo 7 the orbit lies on the branch of ρ modulo 7 ^ (2 j + 1) (formOrbit_dvd).
Seven divides X_j - 5 Y_j and never Y_j (formOrbit_seven), 3 X_j is prime to Y_j
(formOrbit_isCoprime), 21 |X_j| < 7 ^ (2 j + 1) from j = 1 on (formOrbit_abs_lt), and from
j = 2 on both coordinates are negative (formOrbit_neg).

Reciprocity in the window form (window_reciprocity): the integers m and k with m Y - N k = 3 X,
that is m / N = 3 X / (N Y) + k / Y, correspond, Y divides X k + 1, and m lies in the window
-N ≤ 7 m < N exactly when 7 |k| < |Y|, with no correction term. Hence the digit of ρ at the
place 2 j is 0 or 6 exactly when an inverse of -X_j modulo Y_j lies in the open window
7 |k| < |Y_j| (sevenDigit_even_zero_or_six_iff_window). For a word t ++ [e] whose value is
congruent to ± X modulo its denominator the window is met exactly when 8 ≤ e, or 7 ≤ e and t is
nonempty (inverse_window_iff_last_letter); for Y prime to 7 the one-letter case has e ≠ 7
(window_iff_last_quotient). So for j ≥ 1 the digit at the place 2 j is 0 or 6 exactly when the
last partial quotient of |X_j| / |Y_j| is at least 7 (sevenDigit_even_iff_last_quotient).

Decide sites: none. -/

/-- The orbit of the representation (-2, 1) of 7 by 3 X ^ 2 - 5 Y ^ 2 under the step
(X, Y) ↦ (8 X + 5 Y, 3 X + 8 Y). -/
def formOrbit : ℕ → ℤ × ℤ
  | 0 => (-2, 1)
  | j + 1 =>
    (8 * (formOrbit j).1 + 5 * (formOrbit j).2, 3 * (formOrbit j).1 + 8 * (formOrbit j).2)

theorem formOrbit_succ (j : ℕ) :
    formOrbit (j + 1) =
      (8 * (formOrbit j).1 + 5 * (formOrbit j).2, 3 * (formOrbit j).1 + 8 * (formOrbit j).2) :=
  rfl

/-- The point of the orbit at j = 1. -/
theorem formOrbit_one : formOrbit 1 = (-11, 2) := rfl

/-- The point of the orbit at j = 2. -/
theorem formOrbit_two : formOrbit 2 = (-78, -17) := rfl

/-- The step of determinant 49 multiplies the form 3 X ^ 2 - 5 Y ^ 2 by 49. -/
theorem form_step (X Y : ℤ) :
    3 * (8 * X + 5 * Y) ^ 2 - 5 * (3 * X + 8 * Y) ^ 2 = 49 * (3 * X ^ 2 - 5 * Y ^ 2) := by
  ring

/-- Every point of the orbit represents 7 ^ (2 j + 1). -/
theorem formOrbit_norm (j : ℕ) :
    3 * (formOrbit j).1 ^ 2 - 5 * (formOrbit j).2 ^ 2 = 7 ^ (2 * j + 1) := by
  induction j with
  | zero => norm_num [formOrbit]
  | succ j ih =>
    rw [formOrbit_succ]
    dsimp only
    rw [form_step, ih]
    ring

/-- Along the orbit 7 divides X_j - 5 Y_j and does not divide Y_j. -/
theorem formOrbit_seven (j : ℕ) :
    (7 : ℤ) ∣ (formOrbit j).1 - 5 * (formOrbit j).2 ∧ ¬ (7 : ℤ) ∣ (formOrbit j).2 := by
  induction j with
  | zero => exact ⟨by norm_num [formOrbit], by norm_num [formOrbit]⟩
  | succ j ih =>
    rw [formOrbit_succ]
    dsimp only
    obtain ⟨h1, h2⟩ := ih
    constructor
    · omega
    · omega

/-- In a commutative ring with ρ ^ 2 = 15 the orbit satisfies
3 X_j - ρ Y_j = -(6 + ρ) (8 - ρ) ^ j. -/
theorem formOrbit_root {R : Type*} [CommRing R] (ρ : R) (hρ : ρ ^ 2 = 15) (j : ℕ) :
    3 * ((formOrbit j).1 : R) - ρ * ((formOrbit j).2 : R) = -(6 + ρ) * (8 - ρ) ^ j := by
  induction j with
  | zero =>
    change 3 * ((-2 : ℤ) : R) - ρ * ((1 : ℤ) : R) = -(6 + ρ) * (8 - ρ) ^ 0
    push_cast
    ring
  | succ j ih =>
    rw [formOrbit_succ]
    push_cast
    linear_combination (8 - ρ) * ih - ((formOrbit j).2 : R) * hρ

/-- The orbit lies on the branch of the root of 15 that is 1 modulo 7, modulo 7 ^ (2 j + 1). -/
theorem formOrbit_dvd (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (h1 : (7 : ℤ_[7]) ∣ ρ - 1) (j : ℕ) :
    (7 : ℤ_[7]) ^ (2 * j + 1) ∣
      3 * ((formOrbit j).1 : ℤ_[7]) - ρ * ((formOrbit j).2 : ℤ_[7]) := by
  rw [formOrbit_root ρ hρ j]
  have h49 : (7 : ℤ_[7]) ^ 2 ∣ 8 - ρ := by
    have h := dvd_appr_sub ρ 2
    rw [sqrt_fifteen_appr_two ρ hρ h1] at h
    simpa using h
  have h7 : (7 : ℤ_[7]) ∣ 6 + ρ := by
    have e : 6 + ρ = (ρ - 1) + 7 := by ring
    rw [e]
    exact dvd_add h1 (dvd_refl _)
  have e : (7 : ℤ_[7]) ^ (2 * j + 1) = 7 * (7 ^ 2) ^ j := by
    rw [← pow_mul]
    ring
  rw [e, neg_mul]
  exact dvd_neg.mpr (mul_dvd_mul h7 (pow_dvd_pow_of_dvd h49 j))

/-- On the cone 3 X ^ 2 - 5 Y ^ 2 > 0 the step multiplies |X| by at most 12. -/
theorem abs_step_le (X Y : ℤ) (h : 0 < 3 * X ^ 2 - 5 * Y ^ 2) :
    |8 * X + 5 * Y| ≤ 12 * |X| := by
  have hsq : (5 * Y) ^ 2 < (4 * X) ^ 2 := by nlinarith [sq_nonneg X]
  have habs : |5 * Y| < |4 * X| := sq_lt_sq.mp hsq
  rw [abs_mul, abs_mul] at habs
  norm_num at habs
  calc |8 * X + 5 * Y| ≤ |8 * X| + |5 * Y| := abs_add_le _ _
    _ = 8 * |X| + 5 * |Y| := by rw [abs_mul 8 X, abs_mul 5 Y]; norm_num
    _ ≤ 12 * |X| := by linarith

/-- From j = 1 on, 21 |X_j| < 7 ^ (2 j + 1). -/
theorem formOrbit_abs_lt (j : ℕ) (hj : 1 ≤ j) : 21 * |(formOrbit j).1| < 7 ^ (2 * j + 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [formOrbit_one]
    norm_num
  | succ j _ ih =>
    have hN := formOrbit_norm j
    have hpos : (0 : ℤ) < 7 ^ (2 * j + 1) := by positivity
    have hs := abs_step_le (formOrbit j).1 (formOrbit j).2 (by rw [hN]; exact hpos)
    rw [formOrbit_succ]
    dsimp only
    have e : (7 : ℤ) ^ (2 * (j + 1) + 1) = 49 * 7 ^ (2 * j + 1) := by ring
    rw [e]
    linarith

/-- From j = 2 on both coordinates of the orbit are negative: (X_2, Y_2) = (-78, -17) and the
step has positive entries. -/
theorem formOrbit_neg (j : ℕ) (hj : 2 ≤ j) : (formOrbit j).1 < 0 ∧ (formOrbit j).2 < -1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [formOrbit_two]
    norm_num
  | succ j _ ih =>
    rw [formOrbit_succ]
    dsimp only
    obtain ⟨h1, h2⟩ := ih
    constructor
    · linarith
    · linarith

/-- From j = 1 on, |Y_j| ≥ 2. -/
theorem formOrbit_two_le (j : ℕ) (hj : 1 ≤ j) : 2 ≤ |(formOrbit j).2| := by
  rcases Nat.lt_or_ge j 2 with h | h
  · obtain rfl : j = 1 := by omega
    rw [formOrbit_one]
    norm_num
  · have h2 := (formOrbit_neg j h).2
    rw [abs_of_neg (by linarith)]
    linarith

/-- Along the orbit 3 X_j is prime to Y_j. -/
theorem formOrbit_isCoprime (j : ℕ) : IsCoprime (3 * (formOrbit j).1) (formOrbit j).2 := by
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h7 : IsCoprime (7 : ℤ) (formOrbit j).2 :=
    hp.coprime_iff_not_dvd.mpr (formOrbit_seven j).2
  have hN : IsCoprime ((7 : ℤ) ^ (2 * j + 1)) (formOrbit j).2 := h7.pow_left
  have e : 3 * (formOrbit j).1 * (formOrbit j).1 =
      7 ^ (2 * j + 1) + (formOrbit j).2 * (5 * (formOrbit j).2) := by
    linear_combination formOrbit_norm j
  have h3 : IsCoprime (3 * (formOrbit j).1 * (formOrbit j).1) (formOrbit j).2 := by
    rw [e]
    exact hN.add_mul_left_left _
  exact h3.of_mul_left_left

/-- Reciprocity of inverses: u Y + v N = 1 gives u / N + v / Y = 1 / (N Y). -/
theorem bezout_reciprocity_rat (N Y u v : ℤ) (hN : N ≠ 0) (hY : Y ≠ 0)
    (h : u * Y + v * N = 1) : (u : ℚ) / N + v / Y = 1 / (N * Y) := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hY' : (Y : ℚ) ≠ 0 := by exact_mod_cast hY
  have h' : (u : ℚ) * Y + v * N = 1 := by exact_mod_cast h
  rw [div_add_div _ _ hN' hY']
  congr 1
  linear_combination h'

/-- Reciprocity in the window form. For 3 X ^ 2 - 5 Y ^ 2 = N with 21 |X| < N, 7 not dividing Y
and 3 X prime to Y, the integers with m Y - N k = 3 X pair the representatives m of 3 X / Y
modulo N with the integers k ≡ -X⁻¹ modulo Y, and -N ≤ 7 m < N exactly when 7 |k| < |Y|. -/
theorem window_reciprocity (X Y N : ℤ) (hN : 3 * X ^ 2 - 5 * Y ^ 2 = N) (hX : 21 * |X| < N)
    (hY : ¬ (7 : ℤ) ∣ Y) (hc : IsCoprime (3 * X) Y) :
    (∃ m : ℤ, -N ≤ 7 * m ∧ 7 * m < N ∧ N ∣ m * Y - 3 * X) ↔
      ∃ k : ℤ, 7 * |k| < |Y| ∧ Y ∣ X * k + 1 := by
  have hNpos : 0 < N := by
    have := abs_nonneg X
    linarith
  constructor
  · rintro ⟨m, hm1, hm2, k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · have e : N * (7 * k) = 7 * m * Y - 21 * X := by linear_combination (-7 : ℤ) * hk
      have h7m : |7 * m| ≤ N := abs_le.mpr ⟨hm1, hm2.le⟩
      have hL : |N * (7 * k)| = N * (7 * |k|) := by
        rw [abs_mul N (7 * k), abs_of_pos hNpos, abs_mul 7 k]
        norm_num
      have hR : |7 * m * Y - 21 * X| ≤ |7 * m| * |Y| + 21 * |X| := by
        calc |7 * m * Y - 21 * X| = |7 * m * Y + (-(21 * X))| := by rw [sub_eq_add_neg]
          _ ≤ |7 * m * Y| + |-(21 * X)| := abs_add_le _ _
          _ = |7 * m| * |Y| + 21 * |X| := by
            rw [abs_neg, abs_mul (7 * m) Y, abs_mul 21 X]
            norm_num
      have hmY : |7 * m| * |Y| ≤ N * |Y| := mul_le_mul_of_nonneg_right h7m (abs_nonneg Y)
      have h3 : N * (7 * |k|) < N * (|Y| + 1) := by
        rw [← hL, e]
        linarith
      have h4 : 7 * |k| < |Y| + 1 := lt_of_mul_lt_mul_left h3 hNpos.le
      have h5 : 7 * |k| ≠ |Y| := by
        intro h
        apply hY
        rw [← dvd_abs, ← h]
        exact dvd_mul_right 7 _
      exact lt_of_le_of_ne (Int.lt_add_one_iff.mp h4) h5
    · have e : (X * k + 1) * (3 * X) = Y * (m + 5 * Y * k) := by
        linear_combination (-1 : ℤ) * hk + k * hN
      exact hc.symm.dvd_of_dvd_mul_right ⟨_, e⟩
  · rintro ⟨k, hk, s, hs⟩
    have e : 7 * (3 * X * s - 5 * Y * k) * Y = N * (7 * k) + 21 * X := by
      linear_combination (-21 * X) * hs + 7 * k * hN
    have hm7 : |7 * (3 * X * s - 5 * Y * k)| * |Y| ≤ N * (7 * |k|) + 21 * |X| := by
      rw [← abs_mul, e]
      calc |N * (7 * k) + 21 * X| ≤ |N * (7 * k)| + |21 * X| := abs_add_le _ _
        _ = N * (7 * |k|) + 21 * |X| := by
          rw [abs_mul N (7 * k), abs_of_pos hNpos, abs_mul 7 k, abs_mul 21 X]
          norm_num
    have hk1 : 7 * |k| + 1 ≤ |Y| := Int.add_one_le_iff.mpr hk
    have hNk : N * (7 * |k|) ≤ N * (|Y| - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    have hlt : |7 * (3 * X * s - 5 * Y * k)| * |Y| < N * |Y| := by linarith
    have h7m : |7 * (3 * X * s - 5 * Y * k)| < N := lt_of_mul_lt_mul_right hlt (abs_nonneg Y)
    refine ⟨3 * X * s - 5 * Y * k, ?_, ?_, ⟨k, ?_⟩⟩
    · have := neg_abs_le (7 * (3 * X * s - 5 * Y * k))
      linarith
    · have := le_abs_self (7 * (3 * X * s - 5 * Y * k))
      linarith
    · linear_combination (-3 * X) * hs + k * hN

/-- Divisibility of an integer by a power of 7 is the same in ℤ_[7] and in ℤ. -/
theorem seven_pow_dvd_int_iff (z : ℤ) (k : ℕ) :
    (7 : ℤ_[7]) ^ k ∣ (z : ℤ_[7]) ↔ (7 : ℤ) ^ k ∣ z := by
  constructor
  · intro h
    have hz : ((7 : ℕ) ^ k : ℤ) ∣ z := by
      rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow,
        Ideal.mem_span_singleton]
      simpa using h
    exact_mod_cast hz
  · intro h
    have hz : ((7 : ℕ) ^ k : ℤ) ∣ z := by exact_mod_cast h
    rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton] at hz
    simpa using hz

/-- At a place i with a representation 3 X ^ 2 - 5 Y ^ 2 = 7 ^ (i + 1) on the branch of ρ
modulo 7 ^ (i + 1), with 21 |X| < 7 ^ (i + 1), 7 not dividing Y and 3 X prime to Y, the digit
of ρ at the place i is 0 or 6 exactly when an inverse of -X modulo Y lies in the open window
7 |k| < |Y|. -/
theorem sevenDigit_zero_or_six_iff_form (ρ : ℤ_[7]) (X Y : ℤ) (i : ℕ)
    (hN : 3 * X ^ 2 - 5 * Y ^ 2 = 7 ^ (i + 1))
    (hB : (7 : ℤ_[7]) ^ (i + 1) ∣ 3 * (X : ℤ_[7]) - ρ * (Y : ℤ_[7]))
    (hX : 21 * |X| < 7 ^ (i + 1)) (hY : ¬ (7 : ℤ) ∣ Y) (hc : IsCoprime (3 * X) Y) :
    (sevenDigit ρ i = 0 ∨ sevenDigit ρ i = 6) ↔ ∃ k : ℤ, 7 * |k| < |Y| ∧ Y ∣ X * k + 1 := by
  rw [sevenDigit_zero_or_six_iff, ← window_reciprocity X Y _ hN hX hY hc]
  have hP : (7 : ℤ) ^ (i + 1) = 7 * 7 ^ i := by ring
  have hU : IsUnit (Y : ℤ_[7]) := by
    rw [PadicInt.isUnit_iff]
    have hlt : ¬ ‖(Y : ℤ_[7])‖ < 1 := by
      intro h
      apply hY
      exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd Y).1 h
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hlt)
  have key : ∀ m : ℤ, (7 : ℤ_[7]) ^ (i + 1) ∣ (m : ℤ_[7]) - ρ ↔
      (7 : ℤ) ^ (i + 1) ∣ m * Y - 3 * X := by
    intro m
    rw [← seven_pow_dvd_int_iff]
    have e : ((m * Y - 3 * X : ℤ) : ℤ_[7]) =
        ((m : ℤ_[7]) - ρ) * (Y : ℤ_[7]) - (3 * (X : ℤ_[7]) - ρ * (Y : ℤ_[7])) := by
      push_cast
      ring
    rw [e]
    constructor
    · intro h
      exact dvd_sub (dvd_mul_of_dvd_left h _) hB
    · intro h
      have h' : (7 : ℤ_[7]) ^ (i + 1) ∣ ((m : ℤ_[7]) - ρ) * (Y : ℤ_[7]) := by
        have := dvd_add h hB
        rwa [sub_add_cancel] at this
      exact hU.dvd_mul_right.mp h'
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, ?_, ?_, (key m).1 h3⟩
    · rw [hP]
      linarith
    · rw [hP]
      linarith
  · rintro ⟨m, h1, h2, h3⟩
    rw [hP] at h1 h2
    exact ⟨m, by linarith, by linarith, (key m).2 h3⟩

/-- At an even place 2 j ≥ 2 the digit of the root of 15 that is 1 modulo 7 is 0 or 6 exactly
when an inverse of -X_j modulo Y_j lies in the open window 7 |k| < |Y_j|. -/
theorem sevenDigit_even_zero_or_six_iff_window (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15)
    (h1 : (7 : ℤ_[7]) ∣ ρ - 1) (j : ℕ) (hj : 1 ≤ j) :
    (sevenDigit ρ (2 * j) = 0 ∨ sevenDigit ρ (2 * j) = 6) ↔
      ∃ k : ℤ, 7 * |k| < |(formOrbit j).2| ∧ (formOrbit j).2 ∣ (formOrbit j).1 * k + 1 :=
  sevenDigit_zero_or_six_iff_form ρ _ _ (2 * j) (formOrbit_norm j) (formOrbit_dvd ρ hρ h1 j)
    (formOrbit_abs_lt j hj) (formOrbit_seven j).2 (formOrbit_isCoprime j)

/-- Euclid's algorithm read backwards: a reduced fraction a / q with 0 < a < q is the value of a
word t ++ [e] with positive letters and e ≥ 2. -/
theorem exists_word_of_coprime (a : ℕ) :
    ∀ q : ℕ, 0 < a → a < q → a.Coprime q →
      ∃ (t : List ℕ) (e : ℕ), 2 ≤ e ∧ Pos t ∧ num (t ++ [e]) = a ∧ den (t ++ [e]) = q := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro q ha haq hc
    by_cases hr : q % a = 0
    · have ha1 : a = 1 := by
        have h := Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hr)
        rw [Nat.Coprime.gcd_eq_one hc] at h
        exact h.symm
      subst ha1
      refine ⟨[], q, by omega, fun x hx => by simp at hx, by simp [num, den], by simp [den]⟩
    · have hr0 : 0 < q % a := Nat.pos_of_ne_zero hr
      have hra : q % a < a := Nat.mod_lt _ ha
      have hc' : (q % a).Coprime a := by
        unfold Nat.Coprime
        rw [← Nat.gcd_rec]
        exact hc
      obtain ⟨t, e, he, ht, hn, hd⟩ := ih (q % a) hra a hr0 hra hc'
      refine ⟨(q / a) :: t, e, he, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.div_pos haq.le ha
        · exact ht x hx
      · rw [List.cons_append, num, hd]
      · rw [List.cons_append, den_cons, hd, hn]
        exact Nat.div_add_mod' q a

/-- The window of inverses read by the last letter. For a word t ++ [e] with positive letters
and e ≥ 2 and an integer X congruent to ± num (t ++ [e]) modulo den (t ++ [e]), an integer k
with den (t ++ [e]) dividing X k + 1 and 7 |k| < den (t ++ [e]) exists exactly when 8 ≤ e, or
7 ≤ e and t is nonempty. -/
theorem inverse_window_iff_last_letter (t : List ℕ) (e : ℕ) (ht : Pos t) (he : 2 ≤ e) (X : ℤ)
    (hX : (den (t ++ [e]) : ℤ) ∣ X - num (t ++ [e]) ∨
      (den (t ++ [e]) : ℤ) ∣ X + num (t ++ [e])) :
    (∃ k : ℤ, 7 * |k| < den (t ++ [e]) ∧ (den (t ++ [e]) : ℤ) ∣ X * k + 1) ↔
      8 ≤ e ∨ (7 ≤ e ∧ t ≠ []) := by
  obtain ⟨hq, ha⟩ := mat_den (t ++ [e])
  obtain ⟨hb, -⟩ := mat_snoc_right t e
  obtain ⟨-, hD⟩ := prefix_rows t [e]
  have hdet := det_mat_unit (t ++ [e])
  have h1e : (mat [e]).q = e ∧ (mat [e]).a = 1 := by simp [mat]
  rw [h1e.1, h1e.2, mul_one] at hD
  rw [← hq, ← ha] at hX
  rw [← hq]
  have hB1 : 1 ≤ (mat t).q := one_le_mat_q t ht
  have hbB : 0 ≤ (mat t).b ∧ (mat t).b ≤ (mat t).q := by
    rcases eq_or_ne t [] with h | h
    · subst h
      simp [mat]
    · obtain ⟨h1, h2, -⟩ := mat_bounds t h ht
      exact ⟨by linarith, h2⟩
  have hb0 : t = [] → (mat t).b = 0 := by
    rintro rfl
    rfl
  have hb1 : t ≠ [] → 1 ≤ (mat t).b := fun h => (mat_bounds t h ht).1
  have key : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      (mat (t ++ [e])).q ∣ X * (σ * (mat t).q) + 1 := by
    simp only [det] at hdet
    rw [hb] at hdet
    rcases hX with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases hdet with hd | hd
    · exact ⟨1, Or.inl rfl, ⟨(mat (t ++ [e])).s + c * (mat t).q,
        by linear_combination (mat t).q * hc - hd⟩⟩
    · exact ⟨-1, Or.inr rfl, ⟨-((mat (t ++ [e])).s + c * (mat t).q),
        by linear_combination (-(mat t).q) * hc + hd⟩⟩
    · exact ⟨-1, Or.inr rfl, ⟨(mat (t ++ [e])).s - c * (mat t).q,
        by linear_combination (-(mat t).q) * hc - hd⟩⟩
    · exact ⟨1, Or.inl rfl, ⟨c * (mat t).q - (mat (t ++ [e])).s,
        by linear_combination (mat t).q * hc + hd⟩⟩
  obtain ⟨σ, hσ, hdv⟩ := key
  have hσB : |σ * (mat t).q| = (mat t).q := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
  have he' : (2 : ℤ) ≤ e := by exact_mod_cast he
  have hD2 : 2 * (mat t).q ≤ (mat (t ++ [e])).q := by
    rw [hD]
    nlinarith [hbB.1]
  constructor
  · rintro ⟨k, hk, hdk⟩
    have h2 : (mat (t ++ [e])).q ∣ (k - σ * (mat t).q) * X := by
      have h := dvd_sub hdk hdv
      have e2 : X * k + 1 - (X * (σ * (mat t).q) + 1) = (k - σ * (mat t).q) * X := by ring
      rwa [e2] at h
    have hcop : IsCoprime (mat (t ++ [e])).q X := by
      obtain ⟨u, hu⟩ := hdv
      exact ⟨u, -(σ * (mat t).q), by linear_combination (-1 : ℤ) * hu⟩
    obtain ⟨v, hv⟩ := hcop.dvd_of_dvd_mul_right h2
    have hkB : (mat t).q ≤ |k| := by
      rcases eq_or_ne v 0 with h0 | h0
      · have hk' : k = σ * (mat t).q := by
          rw [h0, mul_zero] at hv
          linarith
        have hk2 : |k| = (mat t).q := by rw [hk', hσB]
        exact hk2.ge
      · have hv1 : 1 ≤ |v| := Int.one_le_abs h0
        have hq0 : 0 < (mat (t ++ [e])).q := by linarith
        have hMv : (mat (t ++ [e])).q ≤ |(mat (t ++ [e])).q * v| := by
          rw [abs_mul, abs_of_pos hq0]
          nlinarith
        have htri : |(mat (t ++ [e])).q * v| ≤ |k| + |σ * (mat t).q| := by
          rw [← hv]
          calc |k - σ * (mat t).q| = |k + (-(σ * (mat t).q))| := by rw [sub_eq_add_neg]
            _ ≤ |k| + |-(σ * (mat t).q)| := abs_add_le _ _
            _ = |k| + |σ * (mat t).q| := by rw [abs_neg]
        rw [hσB] at htri
        linarith
    have hlt : 7 * (mat t).q < (mat t).q * (e : ℤ) + (mat t).b := by
      rw [← hD]
      linarith
    by_cases h0 : t = []
    · left
      rw [hb0 h0, add_zero] at hlt
      by_contra h8
      have he7 : (e : ℤ) ≤ 7 := by exact_mod_cast (by omega : e ≤ 7)
      nlinarith
    · right
      refine ⟨?_, h0⟩
      by_contra h7
      have he6 : (e : ℤ) ≤ 6 := by exact_mod_cast (by omega : e ≤ 6)
      nlinarith [hbB.2]
  · intro h
    refine ⟨σ * (mat t).q, ?_, hdv⟩
    rw [hσB, hD]
    rcases h with h8 | ⟨h7, hne⟩
    · have he8 : (8 : ℤ) ≤ e := by exact_mod_cast h8
      nlinarith [hbB.1]
    · have he7 : (7 : ℤ) ≤ e := by exact_mod_cast h7
      have := hb1 hne
      nlinarith

/-- For integers X, Y with |Y| ≥ 2, Y prime to 7 and to X, and t ++ [e] the partial quotients of
the fractional part of |X| / |Y|, an integer k with Y dividing X k + 1 and 7 |k| < |Y| exists
exactly when e ≥ 7. -/
theorem window_iff_last_quotient (X Y : ℤ) (hY2 : 2 ≤ |Y|) (hY7 : ¬ (7 : ℤ) ∣ Y)
    (hc : IsCoprime X Y) :
    ∃ (t : List ℕ) (e : ℕ), quotients (X.natAbs % Y.natAbs) Y.natAbs = t ++ [e] ∧ 2 ≤ e ∧
      ((∃ k : ℤ, 7 * |k| < |Y| ∧ Y ∣ X * k + 1) ↔ 7 ≤ e) := by
  have hQ2 : 2 ≤ Y.natAbs := by
    rw [Int.abs_eq_natAbs] at hY2
    exact_mod_cast hY2
  have hcopN : Nat.Coprime X.natAbs Y.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hc
  have ha0 : 0 < X.natAbs % Y.natAbs := by
    rcases Nat.eq_zero_or_pos (X.natAbs % Y.natAbs) with h | h
    · exfalso
      have h' := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
      rw [Nat.Coprime.gcd_eq_one hcopN] at h'
      omega
    · exact h
  have haQ : X.natAbs % Y.natAbs < Y.natAbs := Nat.mod_lt _ (by omega)
  have hca : Nat.Coprime (X.natAbs % Y.natAbs) Y.natAbs := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact Nat.Coprime.symm hcopN
  obtain ⟨t, e, he, ht, hn, hd⟩ := exists_word_of_coprime _ _ ha0 haQ hca
  have hquot := (quotients_word t e he ht).2.2
  rw [hn, hd] at hquot
  refine ⟨t, e, hquot, he, ?_⟩
  have hXc : (den (t ++ [e]) : ℤ) ∣ X - num (t ++ [e]) ∨
      (den (t ++ [e]) : ℤ) ∣ X + num (t ++ [e]) := by
    rw [hn, hd]
    have hdm : (X.natAbs : ℤ) =
        Y.natAbs * (X.natAbs / Y.natAbs : ℕ) + (X.natAbs % Y.natAbs : ℕ) := by
      exact_mod_cast (Nat.div_add_mod X.natAbs Y.natAbs).symm
    rcases Int.natAbs_eq X with h | h
    · left
      exact ⟨(X.natAbs / Y.natAbs : ℕ), by linear_combination h + hdm⟩
    · right
      exact ⟨-((X.natAbs / Y.natAbs : ℕ) : ℤ), by linear_combination h - hdm⟩
  have he7 : (8 ≤ e ∨ (7 ≤ e ∧ t ≠ [])) ↔ 7 ≤ e := by
    constructor
    · rintro (h | ⟨h, -⟩)
      · omega
      · exact h
    · intro h
      by_cases h0 : t = []
      · left
        subst h0
        have hde : e = Y.natAbs := by simpa [den] using hd
        have hne : e ≠ 7 := by
          intro h7
          apply hY7
          rw [← Int.natAbs_dvd_natAbs, ← hde, h7]
          norm_num
        omega
      · exact Or.inr ⟨h, h0⟩
  rw [← he7, ← inverse_window_iff_last_letter t e ht he X hXc, hd, ← Int.abs_eq_natAbs]
  simp only [abs_dvd]

/-- The digit of the root of 15 that is 1 modulo 7 at an even place 2 j ≥ 2 and the last partial
quotient along the orbit: with t ++ [e] the partial quotients of the fractional part of
|X_j| / |Y_j|, the digit is 0 or 6 exactly when e ≥ 7. -/
theorem sevenDigit_even_iff_last_quotient (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15)
    (h1 : (7 : ℤ_[7]) ∣ ρ - 1) (j : ℕ) (hj : 1 ≤ j) :
    ∃ (t : List ℕ) (e : ℕ),
      quotients ((formOrbit j).1.natAbs % (formOrbit j).2.natAbs) (formOrbit j).2.natAbs =
        t ++ [e] ∧ 2 ≤ e ∧ ((sevenDigit ρ (2 * j) = 0 ∨ sevenDigit ρ (2 * j) = 6) ↔ 7 ≤ e) := by
  obtain ⟨t, e, hq, he, hiff⟩ := window_iff_last_quotient (formOrbit j).1 (formOrbit j).2
    (formOrbit_two_le j hj) (formOrbit_seven j).2 (formOrbit_isCoprime j).of_mul_left_right
  exact ⟨t, e, hq, he, (sevenDigit_even_zero_or_six_iff_window ρ hρ h1 j hj).trans hiff⟩

end ZarembaSeven
