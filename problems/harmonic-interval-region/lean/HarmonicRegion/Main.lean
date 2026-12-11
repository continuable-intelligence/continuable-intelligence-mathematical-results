import HarmonicRegion.Statement
import HarmonicRegion.Identities
import HarmonicRegion.Delta
import HarmonicRegion.Soundness
import HarmonicRegion.Computation
import HarmonicRegion.Small

set_option autoImplicit false

namespace HarmonicRegion

open GenContFract

/-- The determinant of two consecutive convergents of `coth (1 / 2)` with its sign. -/
theorem conts_sign (n : ℕ) :
    ((GenContFract.of cothHalf).contsAux n).a * ((GenContFract.of cothHalf).contsAux (n + 1)).b
      - ((GenContFract.of cothHalf).contsAux (n + 1)).a * ((GenContFract.of cothHalf).contsAux n).b
      = (-1) ^ n := by
  induction n with
  | zero =>
    rw [zeroth_contAux_eq_one_zero, first_contAux_eq_h_one]
    simp
  | succ n ih =>
    rw [contsAux_recurrence (get_cothHalf n) rfl rfl, pow_succ]
    simp only
    linear_combination -ih

/-- Convergents with odd index lie above `coth (1 / 2)`. -/
theorem lt_of_odd {r : ℚ} {n : ℕ} (h : (GenContFract.of cothHalf).convs n = r) (hn : Odd n) :
    cothHalf < r := by
  obtain ⟨A, B, A', B', h1, h2, -, hB, hBB, hfac, hz⟩ := conts_data n
  have hs := conts_sign n
  rw [h1, h2, hn.neg_one_pow] at hs
  simp only at hs
  have hB'pos : 0 < B' := lt_of_lt_of_le (by positivity) hfac
  have hB'R : (0 : ℝ) < B' := by exact_mod_cast hB'pos
  have hBR : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hx : 0 < quot (n + 1) := by
    have := (quot_bounds (n + 1)).1
    have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hr : (r : ℝ) = A' / B' := by
    rw [← h, conv_eq_num_div_den, num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux,
      h2]
  rw [hr, lt_div_iff₀ hB'R]
  have hD : 0 < B' * quot (n + 1) + B := by positivity
  have hprod : (cothHalf * B' - A') * (B' * quot (n + 1) + B) = -1 := by
    linear_combination (B' : ℝ) * hz + hs
  by_contra hge
  push Not at hge
  have := mul_nonneg (sub_nonneg.2 hge) hD.le
  linarith

theorem dens_one : (GenContFract.of cothHalf).dens 1 = 6 := by
  rw [first_den_eq (get_cothHalf 0)]
  push_cast
  norm_num

theorem conts_three : (GenContFract.of cothHalf).contsAux 3 = ⟨132, 61⟩ := by
  have h1 : (GenContFract.of cothHalf).contsAux 1 = ⟨2, 1⟩ := by
    rw [first_contAux_eq_h_one, of_h_eq_floor, ← quot_zero, floor_quot]
    norm_num
  have h2 := contsAux_recurrence (get_cothHalf 0) zeroth_contAux_eq_one_zero h1
  have h3 := contsAux_recurrence (get_cothHalf 1) h1 h2
  rw [h3]
  push_cast
  congr 1 <;> norm_num

/-- The greatest common divisor attached to an interval. -/
def divisor (a b : ℕ) : ℕ := Nat.gcd (2 * a - 1) (2 * b + 1)

theorem divisor_odd {a b : ℕ} : divisor a b % 2 = 1 := by
  have h1 : divisor a b ∣ 2 * b + 1 := Nat.gcd_dvd_right _ _
  by_contra hne
  have h2 : 2 ∣ divisor a b := by omega
  have h3 := h2.trans h1
  omega

/-- The situation for a solution with `38 ≤ a`: the fraction is a convergent. -/
theorem exists_conv {a b k : ℕ} (ha : 38 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) :
    ∃ n : ℕ, (GenContFract.of cothHalf).convs n = (ratio a b : ℚ) ∧
      b + 1 - a = divisor a b * (ratio a b).den ∧
      (4 * n + 6) * |err a b| ≤ (divisor a b : ℝ) ^ 2 ∧
      (divisor a b : ℝ) ^ 2 ≤ (4 * n + 8) * |err a b| ∧
      4 ^ n * n.factorial ≤ b + 1 - a := by
  have hlen : b + 1 - a = divisor a b * (ratio a b).den := length_eq (by omega) hab
  have hpos : 1 ≤ divisor a b := by
    have := divisor_odd (a := a) (b := b)
    omega
  have hposR : (1 : ℝ) ≤ divisor a b := by exact_mod_cast hpos
  have hd2 : (1 : ℝ) ≤ (divisor a b : ℝ) ^ 2 := one_le_pow₀ hposR
  have he := abs_err_eq hab hlen
  have hb := (err_bounds ha hab hk0 hk).1
  have hden : (0 : ℝ) < (ratio a b).den := by exact_mod_cast (ratio a b).den_pos
  have hQ0 : 0 ≤ ((ratio a b).den : ℝ) ^ 2 * |cothHalf - (ratio a b : ℚ)| := by positivity
  have hQ : ((ratio a b).den : ℝ) ^ 2 * |cothHalf - (ratio a b : ℚ)| < 1 / 2 := by nlinarith
  have h3 : |cothHalf - (ratio a b : ℚ)| < 1 / (2 * ((ratio a b).den : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat h3
  obtain ⟨q0, q1, q2⟩ := quality_bounds _ n hn
  have hd0 : 0 ≤ (divisor a b : ℝ) ^ 2 := by positivity
  refine ⟨n, hn, hlen, ?_, ?_, ?_⟩
  · rw [he]
    have := mul_le_mul_of_nonneg_left q2 hd0
    linarith
  · rw [he]
    have := mul_le_mul_of_nonneg_left q1 hd0
    linarith
  · have h1 : 4 ^ n * n.factorial ≤ (ratio a b).den := by exact_mod_cast q0
    rw [hlen]
    exact h1.trans (Nat.le_mul_of_pos_left _ hpos)

/-- The indices `0`, `1` and `2` do not occur. -/
theorem three_le {a b k n : ℕ} (ha : 38 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1)
    (hn : (GenContFract.of cothHalf).convs n = (ratio a b : ℚ))
    (hlen : b + 1 - a = divisor a b * (ratio a b).den)
    (hup : (divisor a b : ℝ) ^ 2 ≤ (4 * n + 8) * |err a b|) : 3 ≤ n := by
  have h2a := two_mul_le (by omega) hab hk0 hk
  have hb := (err_bounds ha hab hk0 hk).1
  by_contra hlt
  have hodd := divisor_odd (a := a) (b := b)
  have hnR : (n : ℝ) ≤ 2 := by
    have : n ≤ 2 := by omega
    exact_mod_cast this
  have h4 : (divisor a b : ℝ) ^ 2 < 2 ^ 2 := by
    have h0 := abs_nonneg (err a b)
    nlinarith
  have hlt2 : (divisor a b : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h4
  have hd1 : divisor a b = 1 := by
    have : divisor a b < 2 := by exact_mod_cast hlt2
    omega
  rw [hd1, Nat.one_mul] at hlen
  have hd := den_le_dens _ n hn
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with h0 | h0 | h0
  · subst h0
    rw [zeroth_den_eq_one] at hd
    have : (ratio a b).den ≤ 1 := by exact_mod_cast hd
    omega
  · subst h0
    rw [dens_one] at hd
    have : (ratio a b).den ≤ 6 := by exact_mod_cast hd
    omega
  · subst h0
    rw [conv_eq_num_div_den, num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux,
      conts_three] at hn
    have hr : ratio a b = 132 / 61 := by
      have h5 : ((132 / 61 : ℚ) : ℝ) = (ratio a b : ℚ) := by
        push_cast
        exact hn
      exact_mod_cast h5.symm
    have e : (132 / 61 : ℚ) = ((132 : ℤ) : ℚ) / ((61 : ℤ) : ℚ) := by norm_num
    have hden2 : (ratio a b).den = 61 := by
      rw [hr, e]
      have h6 := Rat.den_div_eq_of_coprime (a := 132) (b := 61) (by norm_num) (by norm_num)
      exact Int.natCast_inj.1 (h6.trans (by norm_num))
    rw [hden2] at hlen
    have hM : ((a + b : ℕ) : ℚ) = 132 := by
      unfold ratio at hr
      rw [hlen] at hr
      push_cast at hr ⊢
      field_simp at hr
      linarith
    have hM' : a + b = 132 := by exact_mod_cast hM
    omega

theorem limitErr_close : 19586 / 100000 < limitErr ∧ limitErr < 19588 / 100000 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  unfold limitErr
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

theorem cube_step {x : ℕ} (hx : 100 ≤ x) : (x + 4) ^ 3 ≤ 4 * x ^ 3 := by
  have h1 : 100 * x ≤ x * x := Nat.mul_le_mul_right x hx
  have h2 : 100 * (x * x) ≤ x * (x * x) := Nat.mul_le_mul_right (x * x) hx
  have h3 : (x + 4) ^ 3 = x * (x * x) + 12 * (x * x) + 48 * x + 64 := by ring
  have h4 : x ^ 3 = x * (x * x) := by ring
  rw [h3, h4]
  omega

theorem pow_large (n : ℕ) (hn : 24 ≤ n) : 400000 * (4 * n + 6) ^ 3 ≤ 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 := cube_step (show 100 ≤ 4 * n + 6 by omega)
    calc 400000 * (4 * (n + 1) + 6) ^ 3 = 400000 * (4 * n + 6 + 4) ^ 3 := by ring
      _ ≤ 400000 * (4 * (4 * n + 6) ^ 3) := Nat.mul_le_mul_left _ h1
      _ = 400000 * (4 * n + 6) ^ 3 * 4 := by ring
      _ ≤ 4 ^ n * 4 := Nat.mul_le_mul_right _ ih
      _ = 4 ^ (n + 1) := (pow_succ 4 n).symm

/-- Small indices do not occur. -/
theorem index_large {a b k n : ℕ} (ha : 38 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1)
    (hn : (GenContFract.of cothHalf).convs n = (ratio a b : ℚ))
    (hlen : b + 1 - a = divisor a b * (ratio a b).den)
    (hlow : (4 * n + 6) * |err a b| ≤ (divisor a b : ℝ) ^ 2)
    (hup : (divisor a b : ℝ) ^ 2 ≤ (4 * n + 8) * |err a b|)
    (hpow : 4 ^ n * n.factorial ≤ b + 1 - a) (h3 : 3 ≤ n) : 24 ≤ n ∧ 8192 ≤ a := by
  have hb4 := le_three_mul (by omega) hab hk
  have hodd := divisor_odd (a := a) (b := b)
  have hlen4 : b + 1 - a ≤ 4 * a := by omega
  have ha128 : 128 ≤ a ∧ 4 * a ≥ 4 ^ 3 * 6 := by
    have h1 : 4 ^ 3 * Nat.factorial 3 ≤ 4 ^ n * n.factorial :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h3) (Nat.factorial_le h3)
    have h2 : Nat.factorial 3 = 6 := rfl
    rw [h2] at h1
    omega
  obtain ⟨hlt, hge⟩ := err_bounds ha hab hk0 hk
  have he := hge ha128.1
  have herr : |err a b| = err a b := abs_of_pos (by linarith)
  rw [herr] at hlt hlow hup
  have hNpos : 0 < b + 1 - a := by omega
  have hNR : (0 : ℝ) < ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hNpos
  have heven : ¬ Odd n := fun ho => by
    have h1 := lt_of_odd hn ho
    have h2 := err_sq hab
    have h4 : ((b + 1 - a : ℕ) : ℝ) ^ 2 * (cothHalf - (ratio a b : ℚ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  rw [Nat.not_odd_iff_even] at heven
  obtain ⟨i, hi⟩ := heven
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hsq1 : (divisor a b : ℝ) ^ 2 < n + 2 := by nlinarith
  have hsq2 : 2 / 25 * (4 * n + 6) ≤ (divisor a b : ℝ) ^ 2 := by nlinarith
  have hd1 : divisor a b ≠ 1 := fun h1 => by
    rw [h1] at hsq2
    push_cast at hsq2
    linarith
  have hd3 : 3 ≤ divisor a b := by omega
  have hd9 : (9 : ℝ) ≤ (divisor a b : ℝ) ^ 2 := by
    have h1 : (3 : ℝ) ≤ divisor a b := by exact_mod_cast hd3
    nlinarith
  have hn8 : 8 ≤ n := by
    have h1 : (7 : ℝ) < n := by linarith
    have h2 : 7 < n := by exact_mod_cast h1
    omega
  have hden8 : 4 ^ 8 * Nat.factorial 8 ≤ 4 * a := by
    have h1 : 4 ^ 8 * Nat.factorial 8 ≤ 4 ^ n * n.factorial :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hn8) (Nat.factorial_le hn8)
    exact h1.trans (hpow.trans hlen4)
  have h8 : Nat.factorial 8 = 40320 := rfl
  rw [h8] at hden8
  have haBig : 400000000 ≤ a := by omega
  refine ⟨?_, by omega⟩
  by_contra hn24
  have hdlt : (divisor a b : ℝ) ^ 2 < 5 ^ 2 := by
    have h1 : (n : ℝ) ≤ 23 := by
      have : n ≤ 23 := by omega
      exact_mod_cast this
    linarith
  have hdlt5 : divisor a b < 5 := by
    have h1 : (divisor a b : ℝ) < 5 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hdlt
    exact_mod_cast h1
  have hdeq : divisor a b = 3 := by omega
  have hsharp := err_sharp (by omega) hab hk0 hk
  have h1 : 4000 / (a : ℝ) ≤ 1 / 100000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (400000000 : ℝ) ≤ a := by exact_mod_cast haBig
    linarith
  have h2 := abs_le.1 (hsharp.trans h1)
  obtain ⟨s1, s2⟩ := limitErr_close
  rw [hdeq] at hlow hup
  push_cast at hlow hup
  have hiR : (n : ℝ) = 2 * i := by
    rw [hi]
    push_cast
    ring
  rw [hiR] at hlow hup
  rcases Nat.lt_or_ge i 5 with h5 | h5
  · have h6 : (i : ℝ) ≤ 4 := by
      have : i ≤ 4 := by omega
      exact_mod_cast this
    nlinarith
  · have h6 : (5 : ℝ) ≤ i := by exact_mod_cast h5
    nlinarith

/-- For a solution the number `d ^ 2 / (4 n + 6)` is a convergent of `sinh 1 / 6`, and it lies in a
narrow window. -/
theorem window_of_solution {a b k n : ℕ} (ha : 8192 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1)
    (hn : (GenContFract.of cothHalf).convs n = (ratio a b : ℚ))
    (hlen : b + 1 - a = divisor a b * (ratio a b).den)
    (hpow : 4 ^ n * n.factorial ≤ b + 1 - a) (h24 : 24 ≤ n) :
    Window limitErr (divisor a b ^ 2) (4 * n + 6) ∧
      ∃ j : ℕ, (GenContFract.of limitErr).convs j
        = ((divisor a b ^ 2 : ℕ) : ℝ) / ((4 * n + 6 : ℕ) : ℝ) := by
  have hb4 := le_three_mul (by omega) hab hk
  have hlen4 : b + 1 - a ≤ 4 * a := by omega
  have he := (err_bounds (by omega) hab hk0 hk).2 (by omega)
  have herr : |err a b| = err a b := abs_of_pos (by linarith)
  have hd := abs_err_eq hab hlen
  rw [herr] at hd
  have hs := err_sharp ha hab hk0 hk
  obtain ⟨f, hf, hf1, hf2⟩ := quality_exact _ n (by omega) hn
  have hbig : 100000 * (4 * n + 6) ^ 3 ≤ a := by
    have h1 := pow_large n h24
    have h2 : 4 ^ n ≤ 4 ^ n * n.factorial := Nat.le_mul_of_pos_right _ n.factorial_pos
    omega
  have hbigR : 100000 * (4 * (n : ℝ) + 6) ^ 3 ≤ a := by exact_mod_cast hbig
  have hnR : (24 : ℝ) ≤ n := by exact_mod_cast h24
  obtain ⟨s1, s2⟩ := limitErr_bounds
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * (n : ℝ) + 6 := ⟨_, rfl⟩
  have e1 : 4 * (n : ℝ) + 11 = m + 5 := by rw [hm]; ring
  have e2 : 4 * (n : ℝ) + 3 = m - 3 := by rw [hm]; ring
  have e3 : 4 * (n : ℝ) + 10 = m + 4 := by rw [hm]; ring
  have e4 : 4 * (n : ℝ) + 2 = m - 4 := by rw [hm]; ring
  rw [e1, e2] at hf1
  rw [e3, e4] at hf2
  rw [← hm] at hf hbigR
  have hm102 : 102 ≤ m := by linarith
  have hwin := delta_core (D := (divisor a b : ℝ) ^ 2 / m - limitErr) (by linarith) s1 s2 hf1 hf2
    hbigR hs (by
      rw [hd, mul_sub, mul_div_cancel₀ _ (by linarith)]
      linear_combination -(divisor a b : ℝ) ^ 2 * hf)
  have hYm : ((4 * n + 6 : ℕ) : ℝ) = m := by
    rw [hm]
    push_cast
    rfl
  have hw : Window limitErr (divisor a b ^ 2) (4 * n + 6) := by
    unfold Window
    rw [hYm]
    push_cast
    exact hwin
  -- Legendre
  have hconv : ∃ j : ℕ, (GenContFract.of limitErr).convs j
      = ((divisor a b ^ 2 : ℕ) : ℝ) / ((4 * n + 6 : ℕ) : ℝ) := by
    obtain ⟨r, hr⟩ : ∃ r : ℚ, r = ((divisor a b ^ 2 : ℕ) : ℚ) / ((4 * n + 6 : ℕ) : ℚ) := ⟨_, rfl⟩
    have hrR : (r : ℝ) = ((divisor a b ^ 2 : ℕ) : ℝ) / ((4 * n + 6 : ℕ) : ℝ) := by
      rw [hr]
      push_cast
      rfl
    rw [← hrR]
    refine Real.exists_convs_eq_rat ?_
    have hden : (r.den : ℤ) ∣ ((4 * n + 6 : ℕ) : ℤ) := by
      have e : r = (((divisor a b ^ 2 : ℕ) : ℤ) : ℚ) / (((4 * n + 6 : ℕ) : ℤ) : ℚ) := by
        rw [hr]
        push_cast
        rfl
      rw [e, ← Rat.divInt_eq_div]
      exact Rat.den_dvd _ _
    have hden2 : r.den ≤ 4 * n + 6 :=
      Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hden)
    have hden3 : (r.den : ℝ) ≤ m := by
      rw [← hYm]
      exact_mod_cast hden2
    have hden0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hwp := window_pos (by linarith) (by omega : 102 ≤ 4 * n + 6) hw
    have hw2 := hw.2
    rw [← hrR, hYm] at hwp hw2
    have hm2 : 0 < m ^ 2 := by positivity
    have hD0 : 0 < (r : ℝ) - limitErr := by
      by_contra hneg
      push Not at hneg
      have := mul_nonpos_of_nonneg_of_nonpos hm2.le hneg
      linarith
    have t2 : 2 * limitErr / m ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [abs_sub_comm, abs_of_pos hD0, lt_div_iff₀ (by positivity)]
    have h5 : (r.den : ℝ) ^ 2 ≤ m ^ 2 := by gcongr
    have h6 := mul_le_mul_of_nonneg_right h5 hD0.le
    linarith
  exact ⟨hw, hconv⟩

/-- The certificate pushes the index beyond the bound. -/
theorem index_huge {a b k n : ℕ} (ha : 8192 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1)
    (hn : (GenContFract.of cothHalf).convs n = (ratio a b : ℚ))
    (hlen : b + 1 - a = divisor a b * (ratio a b).den)
    (hpow : 4 ^ n * n.factorial ≤ b + 1 - a) (h24 : 24 ≤ n) {Q : ℕ}
    (hc : cert 420 Q 2000 = true) : Q ≤ 3 * (4 * n + 6) := by
  obtain ⟨hw, j, hj⟩ := window_of_solution ha hab hk0 hk hn hlen hpow h24
  rw [limitErr_eq] at hw hj
  by_contra hlt
  push Not at hlt
  exact cert_sound hc (by omega) hlt hw hj

theorem one_le_ten_pow (n : ℕ) : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by norm_num)

/-- The main theorem. -/
theorem main : Statement := by
  rintro ⟨a, b⟩ ⟨ha, hab, k, hk0, hk⟩
  simp only at ha hab hk ⊢
  rcases Nat.lt_or_ge a 38 with h38 | h38
  · rcases small_case ha h38 hab hk0 hk with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ?_))
    obtain ⟨n, hn, hlen, hlow, hup, hpow⟩ := exists_conv h38 hab hk0 hk
    have h3 := three_le h38 hab hk0 hk hn hlen hup
    obtain ⟨h24, h8192⟩ := index_large h38 hab hk0 hk hn hlen hlow hup hpow h3
    have hhuge := index_huge h8192 hab hk0 hk hn hlen hpow h24 cert_holds
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 10 ^ 1000 := ⟨_, rfl⟩
    rw [← hT] at hhuge
    have hTR : (10 : ℝ) ^ 1000 = T := by
      rw [hT, Nat.cast_pow, Nat.cast_ofNat]
    have hT1 : 1 ≤ T := hT.symm ▸ one_le_ten_pow 1000
    have hTn : T < n := by omega
    rw [hTR]
    have hTnR : (T : ℝ) < n := by exact_mod_cast hTn
    have hpb : 4 ^ n ≤ b := by
      have h2 : 4 ^ n ≤ 4 ^ n * n.factorial := Nat.le_mul_of_pos_right _ n.factorial_pos
      omega
    have hpbR : (4 : ℝ) ^ n ≤ b := by exact_mod_cast hpb
    have hlog := Real.log_le_log (by positivity) hpbR
    rw [Real.log_pow] at hlog
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9
      push_cast
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := mul_le_mul_of_nonneg_left hlog4 hn0
    linarith

end HarmonicRegion
