import ZarembaSeven.RootDigits

set_option autoImplicit false

namespace ZarembaSeven

/-! Runs of the digits 0 and 6 in the seven-adic square root of 15.

A digit of a seven-adic integer c at the place i is 0 or 6 exactly when c has a balanced
representative modulo 7 ^ (i + 1) below 7 ^ i in absolute value: the representative is the
approximation of order i + 1 itself for the digit 0, and that approximation minus 7 ^ (i + 1)
for the digit 6 (sevenDigit_zero_or_six_iff); the digits 1, ..., 5 are the complement
(sevenDigit_one_five_iff).

For a square root ρ of 15 every integer m congruent to ρ modulo 7 ^ k has 7 ^ k dividing
m ^ 2 - 15 (int_dvd_sq_sub_fifteen); since 15 is not a square, m ^ 2 ≥ 7 ^ k + 15 once k ≥ 2
(seven_pow_add_fifteen_le_sq). So a digit 0 or 6 of ρ at a place i ≥ 1 carries a root m of 15
modulo 7 ^ (i + 1) with 7 ^ (i + 1) + 15 ≤ m ^ 2 ≤ 7 ^ (2 i)
(sqrt_fifteen_digit_zero_or_six_root).

A run of L zeros from the place i keeps the approximation (appr_add_of_digits_zero), a run of L
sixes lowers it by 7 ^ i modulo 7 ^ (i + L) (appr_add_of_digits_six). Either way an integer of
absolute value at most 7 ^ i is congruent to ρ modulo 7 ^ (i + L), and the size of its square
gives L < i (sqrt_fifteen_zero_run_lt, sqrt_fifteen_six_run_lt): from every place i ≥ 1 on,
the window of places i, ..., 2 i - 1 holds a digit other than 0 and a digit other than 6.

Decide sites: none. -/

/-- A run of zeros from the place i keeps the approximation of order i. -/
theorem appr_add_of_digits_zero (c : ℤ_[7]) (i L : ℕ)
    (h : ∀ j, i ≤ j → j < i + L → sevenDigit c j = 0) : c.appr (i + L) = c.appr i := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have h' := h (i + L) (by omega) (by omega)
    rw [← add_assoc, appr_succ_eq_add_digit, h', mul_zero, add_zero]
    exact ih (fun j hj1 hj2 => h j hj1 (by omega))

/-- A run of sixes from the place i adds 7 ^ (i + L) - 7 ^ i to the approximation of order i. -/
theorem appr_add_of_digits_six (c : ℤ_[7]) (i L : ℕ)
    (h : ∀ j, i ≤ j → j < i + L → sevenDigit c j = 6) :
    c.appr (i + L) + 7 ^ i = c.appr i + 7 ^ (i + L) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have h' := h (i + L) (by omega) (by omega)
    have ih' := ih (fun j hj1 hj2 => h j hj1 (by omega))
    rw [← add_assoc, appr_succ_eq_add_digit, h', pow_succ]
    omega

/-- An integer congruent to a square root of 15 modulo 7 ^ k has 7 ^ k dividing m ^ 2 - 15. -/
theorem int_dvd_sq_sub_fifteen (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (m : ℤ) (k : ℕ)
    (h : (7 : ℤ_[7]) ^ k ∣ (m : ℤ_[7]) - ρ) : (7 : ℤ) ^ k ∣ m ^ 2 - 15 := by
  have hd : (7 : ℤ_[7]) ^ k ∣ ((m ^ 2 - 15 : ℤ) : ℤ_[7]) := by
    have e : ((m ^ 2 - 15 : ℤ) : ℤ_[7]) = ((m : ℤ_[7]) - ρ) * ((m : ℤ_[7]) + ρ) := by
      push_cast
      linear_combination hρ
    rw [e]
    exact dvd_mul_of_dvd_left h _
  have hz : ((7 : ℕ) ^ k : ℤ) ∣ m ^ 2 - 15 := by
    rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
    simpa using hd
  exact_mod_cast hz

/-- An integer congruent to a square root of 15 modulo 7 ^ k with k ≥ 2 has square at least
7 ^ k + 15: the integer m ^ 2 - 15 is a nonzero multiple of 7 ^ k. -/
theorem seven_pow_add_fifteen_le_sq (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (m : ℤ) (k : ℕ) (hk : 2 ≤ k)
    (h : (7 : ℤ_[7]) ^ k ∣ (m : ℤ_[7]) - ρ) : (7 : ℤ) ^ k + 15 ≤ m ^ 2 := by
  have hd := int_dvd_sq_sub_fifteen ρ hρ m k h
  have h49 : (49 : ℤ) ≤ 7 ^ k := by
    calc (49 : ℤ) = 7 ^ 2 := by norm_num
      _ ≤ 7 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hne : m ^ 2 - 15 ≠ 0 := by
    intro h0
    have hsq : |m| ^ 2 = 15 := by rw [sq_abs]; linarith
    have ha : 0 ≤ |m| := abs_nonneg m
    rcases le_or_gt |m| 3 with h3 | h4
    · nlinarith
    · have h4' : 4 ≤ |m| := by omega
      nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd' : (7 : ℤ) ^ k ∣ 15 - m ^ 2 := by
      have hn := dvd_neg.mpr hd
      rwa [neg_sub] at hn
    have hle := Int.le_of_dvd (by linarith) hd'
    nlinarith [sq_nonneg m]
  · have hle := Int.le_of_dvd hgt hd
    linarith

/-- The digit at the place i is 0 or 6 exactly when c has a representative modulo 7 ^ (i + 1)
in the window from -7 ^ i to 7 ^ i. -/
theorem sevenDigit_zero_or_six_iff (c : ℤ_[7]) (i : ℕ) :
    (sevenDigit c i = 0 ∨ sevenDigit c i = 6) ↔
      ∃ m : ℤ, -((7 : ℤ) ^ i) ≤ m ∧ m < 7 ^ i ∧ (7 : ℤ_[7]) ^ (i + 1) ∣ (m : ℤ_[7]) - c := by
  have hpos : (0 : ℤ) < 7 ^ i := by positivity
  have hP : (7 : ℤ) ^ (i + 1) = 7 * 7 ^ i := by ring
  have hA := appr_succ_eq_add_digit c i
  have hlt' : (c.appr i : ℤ) < 7 ^ i := by exact_mod_cast c.appr_lt i
  have h0 : (0 : ℤ) ≤ c.appr i := Nat.cast_nonneg _
  constructor
  · rintro (hd | hd)
    · rw [hd, mul_zero, add_zero] at hA
      refine ⟨(c.appr (i + 1) : ℤ), ?_, ?_, ?_⟩
      · rw [hA]
        linarith
      · rw [hA]
        exact hlt'
      · have := dvd_appr_sub c (i + 1)
        simpa using this
    · rw [hd] at hA
      have hA' : (c.appr (i + 1) : ℤ) = c.appr i + 7 ^ i * 6 := by exact_mod_cast hA
      refine ⟨(c.appr (i + 1) : ℤ) - 7 ^ (i + 1), ?_, ?_, ?_⟩
      · rw [hA', hP]
        linarith
      · rw [hA', hP]
        linarith
      · have e : (((c.appr (i + 1) : ℤ) - 7 ^ (i + 1) : ℤ) : ℤ_[7]) - c =
            ((c.appr (i + 1) : ℤ_[7]) - c) - (7 : ℤ_[7]) ^ (i + 1) := by
          push_cast
          ring
        rw [e]
        exact dvd_sub (dvd_appr_sub c (i + 1)) (dvd_refl _)
  · rintro ⟨m, hlo, hhi, hd⟩
    have hpn : 0 < 7 ^ i := by positivity
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have hn : n < 7 ^ i := by exact_mod_cast hhi
      have hn' : n < 7 ^ (i + 1) :=
        lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i))
      left
      rw [sevenDigit_eq_of_dvd_sub c n i hn' (by simpa using hd), Nat.div_eq_of_lt hn]
    · right
      have hnn : 0 ≤ m + 7 ^ (i + 1) := by linarith
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnn
      have hn1 : n < 7 ^ (i + 1) := by
        have : (n : ℤ) < 7 ^ (i + 1) := by linarith
        exact_mod_cast this
      have hdn : (7 : ℤ_[7]) ^ (i + 1) ∣ (n : ℤ_[7]) - c := by
        have hc : ((n : ℤ) : ℤ_[7]) = ((m + 7 ^ (i + 1) : ℤ) : ℤ_[7]) := by rw [hn]
        push_cast at hc
        have e : (n : ℤ_[7]) - c = ((m : ℤ_[7]) - c) + (7 : ℤ_[7]) ^ (i + 1) := by
          rw [hc]
          ring
        rw [e]
        exact dvd_add hd (dvd_refl _)
      rw [sevenDigit_eq_of_dvd_sub c n i hn1 hdn]
      have h6lo : 6 * 7 ^ i ≤ n := by
        have : (6 * 7 ^ i : ℤ) ≤ n := by
          linarith
        exact_mod_cast this
      have h6hi : n < 7 * 7 ^ i := by
        have : (n : ℤ) < 7 * 7 ^ i := by
          linarith
        exact_mod_cast this
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpn).2 (by linarith))
      · exact (Nat.le_div_iff_mul_le hpn).2 (by linarith)

/-- The digit at the place i lies in 1, ..., 5 exactly when no representative of c modulo
7 ^ (i + 1) lies in the window from -7 ^ i to 7 ^ i. -/
theorem sevenDigit_one_five_iff (c : ℤ_[7]) (i : ℕ) :
    (1 ≤ sevenDigit c i ∧ sevenDigit c i ≤ 5) ↔
      ¬ ∃ m : ℤ, -((7 : ℤ) ^ i) ≤ m ∧ m < 7 ^ i ∧ (7 : ℤ_[7]) ^ (i + 1) ∣ (m : ℤ_[7]) - c := by
  rw [← sevenDigit_zero_or_six_iff]
  have := sevenDigit_lt c i
  omega

/-- A digit 0 or 6 of a square root of 15 at a place i ≥ 1 carries a root m of 15 modulo
7 ^ (i + 1) with 7 ^ (i + 1) + 15 ≤ m ^ 2 ≤ 7 ^ (2 i). -/
theorem sqrt_fifteen_digit_zero_or_six_root (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (i : ℕ) (hi : 1 ≤ i)
    (h : sevenDigit ρ i = 0 ∨ sevenDigit ρ i = 6) :
    ∃ m : ℤ, (7 : ℤ) ^ (i + 1) + 15 ≤ m ^ 2 ∧ m ^ 2 ≤ (7 : ℤ) ^ (2 * i) ∧
      (7 : ℤ_[7]) ^ (i + 1) ∣ (m : ℤ_[7]) - ρ := by
  obtain ⟨m, hlo, hhi, hd⟩ := (sevenDigit_zero_or_six_iff ρ i).1 h
  refine ⟨m, seven_pow_add_fifteen_le_sq ρ hρ m (i + 1) (by omega) hd, ?_, hd⟩
  have e : (7 : ℤ) ^ (2 * i) = (7 ^ i) ^ 2 := by ring
  have h1 : 0 ≤ (7 : ℤ) ^ i - m := by linarith
  have h2 : 0 ≤ (7 : ℤ) ^ i + m := by linarith
  rw [e]
  nlinarith [mul_nonneg h1 h2]

/-- A run of zeros in a square root of 15 from a place i ≥ 1 has length below i. -/
theorem sqrt_fifteen_zero_run_lt (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (i L : ℕ) (hi : 1 ≤ i)
    (h : ∀ j, i ≤ j → j < i + L → sevenDigit ρ j = 0) : L < i := by
  by_contra hL
  rw [not_lt] at hL
  have hA := appr_add_of_digits_zero ρ i L h
  have hd : (7 : ℤ_[7]) ^ (i + L) ∣ (((ρ.appr i : ℕ) : ℤ) : ℤ_[7]) - ρ := by
    have := dvd_appr_sub ρ (i + L)
    rw [hA] at this
    simpa using this
  have hsq := seven_pow_add_fifteen_le_sq ρ hρ _ (i + L) (by omega) hd
  have hn : ((ρ.appr i : ℕ) : ℤ) < 7 ^ i := by exact_mod_cast ρ.appr_lt i
  have hn0 : (0 : ℤ) ≤ ((ρ.appr i : ℕ) : ℤ) := Nat.cast_nonneg _
  have h2 : (7 : ℤ) ^ (i + i) ≤ 7 ^ (i + L) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (7 : ℤ) ^ (i + i) = (7 ^ i) ^ 2 := by ring
  rw [e] at h2
  nlinarith

/-- A run of sixes in a square root of 15 from a place i ≥ 1 has length below i. -/
theorem sqrt_fifteen_six_run_lt (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (i L : ℕ) (hi : 1 ≤ i)
    (h : ∀ j, i ≤ j → j < i + L → sevenDigit ρ j = 6) : L < i := by
  by_contra hL
  rw [not_lt] at hL
  have hA := appr_add_of_digits_six ρ i L h
  have hd : (7 : ℤ_[7]) ^ (i + L) ∣ ((((ρ.appr i : ℕ) : ℤ) - 7 ^ i : ℤ) : ℤ_[7]) - ρ := by
    have hc := congrArg (Nat.cast : ℕ → ℤ_[7]) hA
    push_cast at hc
    have e : ((((ρ.appr i : ℕ) : ℤ) - 7 ^ i : ℤ) : ℤ_[7]) - ρ =
        (((ρ.appr (i + L) : ℕ) : ℤ_[7]) - ρ) - (7 : ℤ_[7]) ^ (i + L) := by
      push_cast
      linear_combination (-1 : ℤ_[7]) * hc
    rw [e]
    exact dvd_sub (dvd_appr_sub ρ (i + L)) (dvd_refl _)
  have hsq := seven_pow_add_fifteen_le_sq ρ hρ _ (i + L) (by omega) hd
  have hn : ((ρ.appr i : ℕ) : ℤ) < 7 ^ i := by exact_mod_cast ρ.appr_lt i
  have hn0 : (0 : ℤ) ≤ ((ρ.appr i : ℕ) : ℤ) := Nat.cast_nonneg _
  have h2 : (7 : ℤ) ^ (i + i) ≤ 7 ^ (i + L) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (7 : ℤ) ^ (i + i) = (7 ^ i) ^ 2 := by ring
  rw [e] at h2
  have h1 : 0 ≤ ((ρ.appr i : ℕ) : ℤ) := hn0
  have h3 : 0 ≤ (7 : ℤ) ^ i - ((ρ.appr i : ℕ) : ℤ) := by linarith
  nlinarith [mul_nonneg h1 h3]

end ZarembaSeven
