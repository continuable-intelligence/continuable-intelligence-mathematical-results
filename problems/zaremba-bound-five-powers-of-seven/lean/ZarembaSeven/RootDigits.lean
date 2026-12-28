import ZarembaSeven.InsertionPairTwoPlaces
import ZarembaSeven.DigitShadow

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The seven-adic reading of the pair (2, 3) at an even level.

A member x ++ [2, 3] ++ y of the class (2, 3) at an even level a has
(num (x ++ y) + 3 e) ^ 2 ≡ 15 modulo 7 ^ (a - 1) with e = det (mat x) = ± 1
(pair_two_three_seven_adic). For a square root ρ of 15 in the seven-adic integers the two
factors X - ρ and X + ρ of X ^ 2 - 15 differ by the unit 2 ρ, so one of them is a unit and the
other carries the whole power of seven (sq_sub_fifteen_branch). Hence num (x ++ y) is the
approximation of order a - 1 of one of the four seven-adic integers 3 + ρ, 3 - ρ, -3 + ρ,
-3 - ρ, its leading base-seven digit is the digit of that integer at the place a - 2, which
lies in 1, ..., 5 (pair_two_three_top_digit), and each of its top windows of k digits is a
top window of a word with letters from one to five (pair_two_three_root_window). So the levels
with a member are finite as soon as each of the four integers has only finitely many digits in
1, ..., 5 (pair_two_three_levels_finite), or only finitely many places whose approximation is
the numerator of such a word of denominator a power of seven
(pair_two_three_levels_finite_of_windows). A square root of 15 exists by Hensel's lemma from
the root 1 modulo 7 (exists_sq_eq_fifteen). The digits enter at the top:
the approximation of order i + 1 is the approximation of order i plus 7 ^ i times the digit at
the place i (appr_succ_eq_add_digit).

For the root ρ that is 1 modulo 7 (exists_sq_eq_fifteen_one) one has ρ ≡ 8 modulo 49
(sqrt_fifteen_appr_two), so 3 + ρ and -3 + ρ carry the digits of ρ from the place 2 on
(sevenDigit_three_add, sevenDigit_neg_three_add) and their negatives the digits 6 - d
(sevenDigit_neg). The set 1, ..., 5 is closed under d ↦ 6 - d, so the levels with a member are
finite as soon as ρ has only finitely many even places with a digit in 1, ..., 5
(pair_two_three_levels_finite_of_sqrt).

Decide sites: none. -/

instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The base-seven digit of a seven-adic integer at the place i. -/
noncomputable def sevenDigit (c : ℤ_[7]) (i : ℕ) : ℕ := c.appr (i + 1) / 7 ^ i

theorem sevenDigit_lt (c : ℤ_[7]) (i : ℕ) : sevenDigit c i < 7 := by
  unfold sevenDigit
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc c.appr (i + 1) < 7 ^ (i + 1) := c.appr_lt (i + 1)
    _ = 7 * 7 ^ i := by ring

/-- The new digit enters at the top: the approximation of order i + 1 is the approximation of
order i plus 7 ^ i times the digit at the place i. -/
theorem appr_succ_eq_add_digit (c : ℤ_[7]) (i : ℕ) :
    c.appr (i + 1) = c.appr i + 7 ^ i * sevenDigit c i := by
  have hmono : c.appr i ≤ c.appr (i + 1) := c.appr_mono (Nat.le_succ i)
  obtain ⟨t, ht⟩ := c.dvd_appr_sub_appr i (i + 1) (Nat.le_succ i)
  have hlt : c.appr i < 7 ^ i := c.appr_lt i
  rw [Nat.sub_eq_iff_eq_add hmono] at ht
  have hd : c.appr (i + 1) / 7 ^ i = t := by
    rw [ht, add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  unfold sevenDigit
  rw [hd, ht, add_comm]

/-- A square root of 15 in the seven-adic integers (Hensel's lemma from the root 1 modulo 7). -/
theorem exists_sq_eq_fifteen : ∃ ρ : ℤ_[7], ρ ^ 2 = 15 := by
  have h14 : ‖(14 : ℤ_[7])‖ < 1 := by
    have h := (PadicInt.norm_int_lt_one_iff_dvd (p := 7) 14).2 (by norm_num)
    simpa using h
  have h2 : ‖(2 : ℤ_[7])‖ = 1 := by
    have h := PadicInt.norm_natCast_eq_one_iff (p := 7) (n := 2) |>.2 (by norm_num)
    simpa using h
  have hev (z : ℤ_[7]) :
      Polynomial.aeval z (Polynomial.X ^ 2 - Polynomial.C 15 : Polynomial ℤ) = z ^ 2 - 15 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp
  have hder : Polynomial.aeval (1 : ℤ_[7])
      (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C 15 : Polynomial ℤ)) = 2 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_sq, Polynomial.derivative_C, sub_zero,
      map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    simp
  have hnorm : ‖Polynomial.aeval (1 : ℤ_[7]) (Polynomial.X ^ 2 - Polynomial.C 15 : Polynomial ℤ)‖ <
      ‖Polynomial.aeval (1 : ℤ_[7])
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C 15 : Polynomial ℤ))‖ ^ 2 := by
    rw [hev, hder, h2]
    have e : (1 : ℤ_[7]) ^ 2 - 15 = -14 := by norm_num
    rw [e, norm_neg, one_pow]
    exact h14
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  exact ⟨z, sub_eq_zero.1 ((hev z).symm.trans hz)⟩

/-- One of the two factors of X ^ 2 - 15 carries the whole power of seven: they differ by the
unit 2 ρ. -/
theorem sq_sub_fifteen_branch (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (X : ℤ) (k : ℕ)
    (h : (7 : ℤ) ^ k ∣ X ^ 2 - 15) :
    (7 : ℤ_[7]) ^ k ∣ (X : ℤ_[7]) - ρ ∨ (7 : ℤ_[7]) ^ k ∣ (X : ℤ_[7]) + ρ := by
  have hprod : (7 : ℤ_[7]) ^ k ∣ ((X : ℤ_[7]) - ρ) * ((X : ℤ_[7]) + ρ) := by
    have hc := map_dvd (Int.castRingHom ℤ_[7]) h
    simp only [eq_intCast] at hc
    push_cast at hc
    have e : ((X : ℤ_[7]) - ρ) * ((X : ℤ_[7]) + ρ) = (X : ℤ_[7]) ^ 2 - 15 := by
      linear_combination (-1 : ℤ_[7]) * hρ
    rw [e]
    exact hc
  have h15 : IsUnit (15 : ℤ_[7]) := by
    rw [PadicInt.isUnit_iff]
    have h := PadicInt.norm_natCast_eq_one_iff (p := 7) (n := 15) |>.2 (by norm_num)
    simpa using h
  have h2 : IsUnit (2 : ℤ_[7]) := by
    rw [PadicInt.isUnit_iff]
    have h := PadicInt.norm_natCast_eq_one_iff (p := 7) (n := 2) |>.2 (by norm_num)
    simpa using h
  have hρu : IsUnit ρ := by
    have hsq : IsUnit (ρ * ρ) := by rw [← sq, hρ]; exact h15
    exact isUnit_of_mul_isUnit_left hsq
  have hsum : IsUnit (((X : ℤ_[7]) + ρ) + (-((X : ℤ_[7]) - ρ))) := by
    have e : ((X : ℤ_[7]) + ρ) + (-((X : ℤ_[7]) - ρ)) = 2 * ρ := by ring
    rw [e]
    exact h2.mul hρu
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hu | hu
  · left
    exact hu.dvd_mul_right.mp hprod
  · right
    have hu' : IsUnit ((X : ℤ_[7]) - ρ) := by
      have hn := hu.neg
      rwa [neg_neg] at hn
    exact hu'.dvd_mul_left.mp hprod

/-- A natural number below 7 ^ k congruent to c modulo 7 ^ k is the approximation of order k. -/
theorem appr_eq_of_dvd_sub (c : ℤ_[7]) (n k : ℕ) (hn : n < 7 ^ k)
    (h : (7 : ℤ_[7]) ^ k ∣ (n : ℤ_[7]) - c) : c.appr k = n := by
  have hs := PadicInt.appr_spec k c
  rw [Ideal.mem_span_singleton] at hs
  have hd : (7 : ℤ_[7]) ^ k ∣ (((n : ℤ) - (c.appr k : ℤ) : ℤ) : ℤ_[7]) := by
    have hsum := dvd_add h hs
    have e : (((n : ℤ) - (c.appr k : ℤ) : ℤ) : ℤ_[7]) =
        ((n : ℤ_[7]) - c) + (c - ((c.appr k : ℕ) : ℤ_[7])) := by
      push_cast
      ring
    rw [e]
    simpa using hsum
  have hz : ((7 : ℕ) ^ k : ℤ) ∣ (n : ℤ) - (c.appr k : ℤ) := by
    rw [← PadicInt.norm_int_le_pow_iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
    simpa using hd
  have hlt := c.appr_lt k
  have hn' : (n : ℤ) < (7 : ℤ) ^ k := by exact_mod_cast hn
  have hlt' : (c.appr k : ℤ) < (7 : ℤ) ^ k := by exact_mod_cast hlt
  have h0 : (n : ℤ) - (c.appr k : ℤ) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (by simpa using hz)
    rw [abs_lt]
    constructor <;> linarith [(Nat.cast_nonneg n : (0 : ℤ) ≤ n),
      (Nat.cast_nonneg (c.appr k) : (0 : ℤ) ≤ c.appr k)]
  omega

/-- A seven-adic integer congruent to num (x ++ y) modulo 7 ^ (a - 1), for a word with letters
from one to five and denominator 7 ^ (a - 1), has num (x ++ y) as its approximation of order
a - 1, its digit at the place a - 2 in 1, ..., 5, and its top windows among the top windows of
the words with letters from one to five. -/
theorem root_window_of_dvd (c : ℤ_[7]) (a : ℕ) (ha : 3 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (hc : (7 : ℤ_[7]) ^ (a - 1) ∣ (num (x ++ y) : ℤ_[7]) - c) :
    c.appr (a - 1) = num (x ++ y) ∧ 1 ≤ sevenDigit c (a - 2) ∧ sevenDigit c (a - 2) ≤ 5 ∧
      ∀ k ≤ a - 1, c.appr (a - 1) / 7 ^ (a - 1 - k) ∈ topWindows k (a - 1 - k) := by
  obtain ⟨hlo, hhi⟩ := pair_two_three_top_digit a ha x y hx hy hd
  have hP : (7 : ℕ) ^ (a - 1) = 7 * 7 ^ (a - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hrlt : num (x ++ y) < 7 ^ (a - 1) := by
    rw [hP]
    omega
  have happr := appr_eq_of_dvd_sub c (num (x ++ y)) (a - 1) hrlt hc
  have hpos : 0 < 7 ^ (a - 2) := by positivity
  have hdig : sevenDigit c (a - 2) = num (x ++ y) / 7 ^ (a - 2) := by
    unfold sevenDigit
    rw [show a - 2 + 1 = a - 1 by omega, happr]
  refine ⟨happr, ?_, ?_, ?_⟩
  · rw [hdig, Nat.le_div_iff_mul_le hpos]
    omega
  · rw [hdig]
    have : num (x ++ y) / 7 ^ (a - 2) < 6 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      omega
    omega
  · intro k hk
    rw [happr, mem_topWindows]
    refine ⟨x ++ y, fun t ht => (List.mem_append.mp ht).elim (hx t) (hy t), ?_, rfl⟩
    rw [hd]
    congr 1
    omega

/-- A member of the pair (2, 3) at an even level a ≥ 3 reads one of the four seven-adic integers
3 + ρ, 3 - ρ, -3 + ρ, -3 - ρ: its numerator num (x ++ y) is the approximation of order a - 1,
the digit at the place a - 2 lies in 1, ..., 5, and every top window of k digits is a top
window of a word with letters from one to five and denominator 7 ^ (a - 1). -/
theorem pair_two_three_root_window (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (a : ℕ) (ha : 3 ≤ a)
    (he : Even a) (x y : List ℕ) (hx : Letters x) (hy : Letters y)
    (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ∃ c ∈ ({3 + ρ, 3 - ρ, -3 + ρ, -3 - ρ} : Set ℤ_[7]),
      c.appr (a - 1) = num (x ++ y) ∧ 1 ≤ sevenDigit c (a - 2) ∧ sevenDigit c (a - 2) ≤ 5 ∧
        ∀ k ≤ a - 1, c.appr (a - 1) / 7 ^ (a - 1 - k) ∈ topWindows k (a - 1 - k) := by
  have h7 := pair_two_three_seven_adic a (by omega) he x y hx hy hd h
  have he2 : det (mat x) = 1 ∨ det (mat x) = -1 := by
    have hsq := det_mat_sq x
    have h0 : (det (mat x) - 1) * (det (mat x) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left
      linarith
    · right
      linarith
  have key (c : ℤ_[7])
      (hcb : (c = -3 * ((det (mat x) : ℤ) : ℤ_[7]) + ρ ∧
          (7 : ℤ_[7]) ^ (a - 1) ∣ (((num (x ++ y) : ℤ) + 3 * det (mat x) : ℤ) : ℤ_[7]) - ρ) ∨
        (c = -3 * ((det (mat x) : ℤ) : ℤ_[7]) - ρ ∧
          (7 : ℤ_[7]) ^ (a - 1) ∣ (((num (x ++ y) : ℤ) + 3 * det (mat x) : ℤ) : ℤ_[7]) + ρ)) :
      (7 : ℤ_[7]) ^ (a - 1) ∣ (num (x ++ y) : ℤ_[7]) - c := by
    rcases hcb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · convert hb using 1
      push_cast
      ring
    · convert hb using 1
      push_cast
      ring
  rcases sq_sub_fifteen_branch ρ hρ ((num (x ++ y) : ℤ) + 3 * det (mat x)) (a - 1) h7 with
    hb | hb <;> rcases he2 with he1 | he1
  · refine ⟨-3 + ρ, by simp, root_window_of_dvd _ a ha x y hx hy hd ?_⟩
    exact key _ (Or.inl ⟨by rw [he1]; push_cast; ring, hb⟩)
  · refine ⟨3 + ρ, by simp, root_window_of_dvd _ a ha x y hx hy hd ?_⟩
    exact key _ (Or.inl ⟨by rw [he1]; push_cast; ring, hb⟩)
  · refine ⟨-3 - ρ, by simp, root_window_of_dvd _ a ha x y hx hy hd ?_⟩
    exact key _ (Or.inr ⟨by rw [he1]; push_cast; ring, hb⟩)
  · refine ⟨3 - ρ, by simp, root_window_of_dvd _ a ha x y hx hy hd ?_⟩
    exact key _ (Or.inr ⟨by rw [he1]; push_cast; ring, hb⟩)

/-- The levels of the pair (2, 3) are finite as soon as each of the four seven-adic integers
3 + ρ, 3 - ρ, -3 + ρ, -3 - ρ has only finitely many digits in 1, ..., 5. -/
theorem pair_two_three_levels_finite (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15)
    (hfin : ∀ c ∈ ({3 + ρ, 3 - ρ, -3 + ρ, -3 - ρ} : Set ℤ_[7]),
      {i : ℕ | 1 ≤ sevenDigit c i ∧ sevenDigit c i ≤ 5}.Finite) :
    {a : ℕ | 3 ≤ a ∧ Even a ∧ ∃ x y : List ℕ, Letters x ∧ Letters y ∧
      den (x ++ y) = 7 ^ (a - 1) ∧ den (x ++ [2, 3] ++ y) = 7 ^ a}.Finite := by
  have hS : ({3 + ρ, 3 - ρ, -3 + ρ, -3 - ρ} : Set ℤ_[7]).Finite :=
    (((Set.finite_singleton _).insert _).insert _).insert _
  refine Set.Finite.subset (hS.biUnion fun c hc => (hfin c hc).image (· + 2)) ?_
  rintro a ⟨ha, hev, x, y, hx, hy, hd, h⟩
  obtain ⟨c, hc, -, h1, h5, -⟩ := pair_two_three_root_window ρ hρ a ha hev x y hx hy hd h
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨c, hc, a - 2, ⟨h1, h5⟩, by omega⟩

/-- The levels of the pair (2, 3) are finite as soon as each of the four seven-adic integers has
only finitely many places i whose approximation of order i + 1 is the numerator of a word with
letters from one to five and denominator 7 ^ (i + 1). -/
theorem pair_two_three_levels_finite_of_windows (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15)
    (hfin : ∀ c ∈ ({3 + ρ, 3 - ρ, -3 + ρ, -3 - ρ} : Set ℤ_[7]),
      {i : ℕ | c.appr (i + 1) ∈ topWindows (i + 1) 0}.Finite) :
    {a : ℕ | 3 ≤ a ∧ Even a ∧ ∃ x y : List ℕ, Letters x ∧ Letters y ∧
      den (x ++ y) = 7 ^ (a - 1) ∧ den (x ++ [2, 3] ++ y) = 7 ^ a}.Finite := by
  have hS : ({3 + ρ, 3 - ρ, -3 + ρ, -3 - ρ} : Set ℤ_[7]).Finite :=
    (((Set.finite_singleton _).insert _).insert _).insert _
  refine Set.Finite.subset (hS.biUnion fun c hc => (hfin c hc).image (· + 2)) ?_
  rintro a ⟨ha, hev, x, y, hx, hy, hd, h⟩
  obtain ⟨c, hc, -, -, -, hw⟩ := pair_two_three_root_window ρ hρ a ha hev x y hx hy hd h
  have hwa := hw (a - 1) le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one] at hwa
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨c, hc, a - 2, ?_, by omega⟩
  change c.appr (a - 2 + 1) ∈ topWindows (a - 2 + 1) 0
  rw [show a - 2 + 1 = a - 1 by omega]
  exact hwa

/-- The approximations are compatible: the approximation of order i reduced modulo 7 ^ j is the
approximation of order j. -/
theorem appr_mod_pow (c : ℤ_[7]) (j i : ℕ) (h : j ≤ i) : c.appr i % 7 ^ j = c.appr j := by
  obtain ⟨t, ht⟩ := c.dvd_appr_sub_appr j i h
  rw [Nat.sub_eq_iff_eq_add (c.appr_mono h)] at ht
  rw [ht, Nat.mul_add_mod, Nat.mod_eq_of_lt (c.appr_lt j)]

/-- The digit at the place i read from any natural number below 7 ^ (i + 1) congruent to c. -/
theorem sevenDigit_eq_of_dvd_sub (c : ℤ_[7]) (n i : ℕ) (hn : n < 7 ^ (i + 1))
    (h : (7 : ℤ_[7]) ^ (i + 1) ∣ (n : ℤ_[7]) - c) : sevenDigit c i = n / 7 ^ i := by
  unfold sevenDigit
  rw [appr_eq_of_dvd_sub c n (i + 1) hn h]

/-- The approximation of c of order k differs from c by a multiple of 7 ^ k. -/
theorem dvd_appr_sub (c : ℤ_[7]) (k : ℕ) : (7 : ℤ_[7]) ^ k ∣ (c.appr k : ℤ_[7]) - c := by
  have hs := PadicInt.appr_spec k c
  rw [Ideal.mem_span_singleton] at hs
  have e : (c.appr k : ℤ_[7]) - c = -(c - (c.appr k : ℤ_[7])) := by ring
  rw [e, dvd_neg]
  simpa using hs

/-- The root of 15 that is 1 modulo 7 is 8 modulo 49. -/
theorem sqrt_fifteen_appr_two (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (h1 : (7 : ℤ_[7]) ∣ ρ - 1) :
    ρ.appr 2 = 8 := by
  apply appr_eq_of_dvd_sub ρ 8 2 (by norm_num)
  have hm : ρ - 1 ∈ IsLocalRing.maximalIdeal ℤ_[7] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    simpa using h1
  have h9 : IsUnit (9 : ℤ_[7]) := by
    rw [PadicInt.isUnit_iff]
    have h := PadicInt.norm_natCast_eq_one_iff (p := 7) (n := 9) |>.2 (by norm_num)
    simpa using h
  have hu : IsUnit (ρ + 8) := by
    have e : ρ + 8 = 9 + (ρ - 1) := by ring
    rw [e]
    by_contra hn
    have h9m : (9 : ℤ_[7]) ∈ IsLocalRing.maximalIdeal ℤ_[7] := by
      have e2 : (9 : ℤ_[7]) = (9 + (ρ - 1)) - (ρ - 1) := by ring
      rw [e2]
      exact Ideal.sub_mem _ hn hm
    exact h9m h9
  have hprod : (7 : ℤ_[7]) ^ 2 ∣ ((8 : ℕ) - ρ) * (ρ + 8) := by
    refine ⟨1, ?_⟩
    push_cast
    linear_combination (-1 : ℤ_[7]) * hρ
  exact hu.dvd_mul_right.mp hprod

/-- Every approximation of order at least 2 of the root of 15 that is 1 modulo 7 is 8 modulo 49. -/
theorem sqrt_fifteen_appr_mod (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (h1 : (7 : ℤ_[7]) ∣ ρ - 1) (k : ℕ)
    (hk : 2 ≤ k) : ρ.appr k % 49 = 8 := by
  have := appr_mod_pow ρ 2 k hk
  norm_num at this
  rw [this, sqrt_fifteen_appr_two ρ hρ h1]

/-- Adding 3 to the root of 15 that is 1 modulo 7 keeps every digit from the place 1 on. -/
theorem sevenDigit_three_add (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (h1 : (7 : ℤ_[7]) ∣ ρ - 1) (i : ℕ)
    (hi : 1 ≤ i) : sevenDigit (3 + ρ) i = sevenDigit ρ i := by
  set A := ρ.appr (i + 1) with hA
  set M := 7 ^ i with hM
  have hA49 : A % 49 = 8 := sqrt_fifteen_appr_mod ρ hρ h1 (i + 1) (by omega)
  have hlt : A < 7 * M := by
    have := ρ.appr_lt (i + 1)
    rw [pow_succ] at this
    rw [hM]
    linarith
  have h7M : 7 ∣ M := dvd_pow_self 7 (by omega)
  have hAM : A % M % 7 = 1 := by
    rw [Nat.mod_mod_of_dvd _ h7M]
    omega
  have hrM : A % M < M := Nat.mod_lt _ (by positivity)
  have hr3 : A % M + 3 < M := by
    obtain ⟨t, ht⟩ := h7M
    omega
  have hn : A + 3 < 7 ^ (i + 1) := by
    have hdiv := Nat.div_add_mod A M
    have hq : A / M < 7 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith
    rw [pow_succ, ← hM]
    nlinarith
  rw [sevenDigit_eq_of_dvd_sub (3 + ρ) (A + 3) i hn ?_]
  · unfold sevenDigit
    rw [← hA, ← hM]
    have hdiv := Nat.div_add_mod A M
    have e : A + 3 = (A % M + 3) + M * (A / M) := by omega
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr3, zero_add]
  · have e : ((A + 3 : ℕ) : ℤ_[7]) - (3 + ρ) = (A : ℤ_[7]) - ρ := by
      push_cast
      ring
    rw [e]
    exact dvd_appr_sub ρ (i + 1)

/-- Subtracting 3 from the root of 15 that is 1 modulo 7 keeps every digit from the place 2 on. -/
theorem sevenDigit_neg_three_add (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15) (h1 : (7 : ℤ_[7]) ∣ ρ - 1)
    (i : ℕ) (hi : 2 ≤ i) : sevenDigit (-3 + ρ) i = sevenDigit ρ i := by
  set A := ρ.appr (i + 1) with hA
  set M := 7 ^ i with hM
  have hA49 : A % 49 = 8 := sqrt_fifteen_appr_mod ρ hρ h1 (i + 1) (by omega)
  have h49M : 49 ∣ M := by
    rw [hM, show i = 2 + (i - 2) by omega, pow_add]
    exact dvd_mul_right _ _
  have hAM : A % M % 49 = 8 := by
    rw [Nat.mod_mod_of_dvd _ h49M]
    exact hA49
  have hr3 : 3 ≤ A % M := by omega
  have hA3 : 3 ≤ A := le_trans hr3 (Nat.mod_le _ _)
  have hn : A - 3 < 7 ^ (i + 1) := by
    have := ρ.appr_lt (i + 1)
    omega
  rw [sevenDigit_eq_of_dvd_sub (-3 + ρ) (A - 3) i hn ?_]
  · unfold sevenDigit
    rw [← hA, ← hM]
    have hdiv := Nat.div_add_mod A M
    have e : A - 3 = (A % M - 3) + M * (A / M) := by omega
    have hrM : A % M < M := Nat.mod_lt _ (by positivity)
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  · have e : ((A - 3 : ℕ) : ℤ_[7]) - (-3 + ρ) = (A : ℤ_[7]) - ρ := by
      rw [Nat.cast_sub hA3]
      push_cast
      ring
    rw [e]
    exact dvd_appr_sub ρ (i + 1)

/-- Negation turns every digit d from the place 1 on into 6 - d for c prime to 7. -/
theorem sevenDigit_neg (c : ℤ_[7]) (hc : ¬ (7 : ℤ_[7]) ∣ c) (i : ℕ) (hi : 1 ≤ i) :
    sevenDigit (-c) i = 6 - sevenDigit c i := by
  set A := c.appr (i + 1) with hA
  set M := 7 ^ i with hM
  have h1 : c.appr 1 ≠ 0 := by
    intro h0
    apply hc
    have hd := dvd_appr_sub c 1
    rw [h0, pow_one] at hd
    simpa using hd
  have hA7 : A % 7 = c.appr 1 := by
    have := appr_mod_pow c 1 (i + 1) (by omega)
    rwa [pow_one] at this
  have h7M : 7 ∣ M := dvd_pow_self 7 (by omega)
  have hAM : A % M % 7 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ h7M, hA7]
    exact h1
  have hr0 : 0 < A % M := by
    rcases Nat.eq_zero_or_pos (A % M) with h | h
    · rw [h] at hAM
      simp at hAM
    · exact h
  have hrM : A % M < M := Nat.mod_lt _ (by positivity)
  have hlt : A < 7 * M := by
    have := c.appr_lt (i + 1)
    rw [pow_succ] at this
    rw [hM]
    linarith
  have hq : A / M < 7 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    linarith
  have hdiv := Nat.div_add_mod A M
  have hA1 : 1 ≤ A := le_trans hr0 (Nat.mod_le _ _)
  have hP : (7 : ℕ) ^ (i + 1) = 7 * M := by rw [pow_succ, hM, mul_comm]
  have hn : 7 ^ (i + 1) - A < 7 ^ (i + 1) := by omega
  rw [sevenDigit_eq_of_dvd_sub (-c) (7 ^ (i + 1) - A) i hn ?_]
  · unfold sevenDigit
    rw [← hA, ← hM, hP]
    have hmul : M * (6 - A / M) = M * 6 - M * (A / M) := Nat.mul_sub _ _ _
    have hle : M * (A / M) ≤ M * 6 := Nat.mul_le_mul_left _ (by omega)
    have e : 7 * M - A = (M - A % M) + M * (6 - A / M) := by omega
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  · have hle : A ≤ 7 ^ (i + 1) := by omega
    have e : ((7 ^ (i + 1) - A : ℕ) : ℤ_[7]) - (-c) =
        (7 : ℤ_[7]) ^ (i + 1) - ((A : ℤ_[7]) - c) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [e]
    exact dvd_sub (dvd_refl _) (dvd_appr_sub c (i + 1))

/-- The levels of the pair (2, 3) are finite as soon as the square root of 15 that is 1
modulo 7 has only finitely many even places with a digit in 1, ..., 5. -/
theorem pair_two_three_levels_finite_of_sqrt (ρ : ℤ_[7]) (hρ : ρ ^ 2 = 15)
    (h1 : (7 : ℤ_[7]) ∣ ρ - 1)
    (hfin : {i : ℕ | Even i ∧ 1 ≤ sevenDigit ρ i ∧ sevenDigit ρ i ≤ 5}.Finite) :
    {a : ℕ | 3 ≤ a ∧ Even a ∧ ∃ x y : List ℕ, Letters x ∧ Letters y ∧
      den (x ++ y) = 7 ^ (a - 1) ∧ den (x ++ [2, 3] ++ y) = 7 ^ a}.Finite := by
  have h7ρ : ¬ (7 : ℤ_[7]) ∣ 3 + ρ := by
    intro h
    have h4 : (7 : ℤ_[7]) ∣ (3 + ρ) - (ρ - 1) := dvd_sub h h1
    have e : (3 + ρ) - (ρ - 1) = ((4 : ℕ) : ℤ_[7]) := by push_cast; ring
    rw [e] at h4
    have hn := (PadicInt.norm_natCast_eq_one_iff (p := 7) (n := 4)).2 (by norm_num)
    have hlt : ‖((4 : ℕ) : ℤ_[7])‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      simpa using h4
    linarith
  have h7ρ' : ¬ (7 : ℤ_[7]) ∣ -3 + ρ := by
    intro h
    have h4 : (7 : ℤ_[7]) ∣ (-3 + ρ) - (ρ - 1) := dvd_sub h h1
    have e : (-3 + ρ) - (ρ - 1) = -((2 : ℕ) : ℤ_[7]) := by push_cast; ring
    rw [e, dvd_neg] at h4
    have hn := (PadicInt.norm_natCast_eq_one_iff (p := 7) (n := 2)).2 (by norm_num)
    have hlt : ‖((2 : ℕ) : ℤ_[7])‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      simpa using h4
    linarith
  apply Set.Finite.subset (hfin.image (· + 2))
  rintro a ⟨ha, hev, x, y, hx, hy, hd, h⟩
  obtain ⟨c, hc, -, hlo, hhi, -⟩ := pair_two_three_root_window ρ hρ a ha hev x y hx hy hd h
  have ha4 : 4 ≤ a := by
    obtain ⟨t, ht⟩ := hev
    omega
  have hevi : Even (a - 2) := by
    obtain ⟨t, ht⟩ := hev
    exact ⟨t - 1, by omega⟩
  have hdig : 1 ≤ sevenDigit ρ (a - 2) ∧ sevenDigit ρ (a - 2) ≤ 5 := by
    have hρ7 := sevenDigit_lt ρ (a - 2)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [sevenDigit_three_add ρ hρ h1 _ (by omega)] at hlo hhi
      exact ⟨hlo, hhi⟩
    · have e : 3 - ρ = -(-3 + ρ) := by ring
      rw [e, sevenDigit_neg _ h7ρ' _ (by omega),
        sevenDigit_neg_three_add ρ hρ h1 _ (by omega)] at hlo hhi
      constructor <;> omega
    · rw [sevenDigit_neg_three_add ρ hρ h1 _ (by omega)] at hlo hhi
      exact ⟨hlo, hhi⟩
    · have e : -3 - ρ = -(3 + ρ) := by ring
      rw [e, sevenDigit_neg _ h7ρ _ (by omega), sevenDigit_three_add ρ hρ h1 _ (by omega)]
        at hlo hhi
      constructor <;> omega
  exact ⟨a - 2, ⟨hevi, hdig⟩, by dsimp only; omega⟩

/-- The square root of 15 in the seven-adic integers that is 1 modulo 7. -/
theorem exists_sq_eq_fifteen_one :
    ∃ ρ : ℤ_[7], ρ ^ 2 = 15 ∧ (7 : ℤ_[7]) ∣ ρ - 1 := by
  obtain ⟨ρ, hρ⟩ := exists_sq_eq_fifteen
  by_cases h : (7 : ℤ_[7]) ∣ ρ - 1
  · exact ⟨ρ, hρ, h⟩
  · refine ⟨-ρ, by rw [neg_sq]; exact hρ, ?_⟩
    have hprod : (7 : ℤ_[7]) ∣ (ρ - 1) * (-ρ - 1) := by
      refine ⟨-2, ?_⟩
      linear_combination (-1 : ℤ_[7]) * hρ
    have hp : Prime (7 : ℤ_[7]) := by
      have := PadicInt.prime_p (p := 7)
      simpa using this
    rcases hp.dvd_or_dvd hprod with h' | h'
    · exact absurd h' h
    · exact h'

end ZarembaSeven
