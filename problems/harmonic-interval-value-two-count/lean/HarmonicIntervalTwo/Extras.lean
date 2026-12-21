import HarmonicIntervalTwo.Sanity
import HarmonicIntervalTwo.Main

/-!
# Two sub-cases of the statement

The bound on `gcd (2 a - 1) (2 b + 1)` and the length `b + 1 - a` of the interval: the greatest
common divisor divides the length, so the intervals of one fixed length lie in one set
`solutions R`, and the main theorem gives their finiteness (`fixedLength_finite`). The bound does
not bound the length: every length is reached with greatest common divisor `1`
(`exists_length_gcd_one`). The intervals with `b < 2 a` reduce to `[1, 1]` (`top_half`). The
statement `Statement` is not changed here.
-/

set_option autoImplicit false

namespace HarmonicIntervalTwo

/-- The complete quotients `K n / K (n + 1)` of `coth 1` have integer part `2 n + 1`. -/
theorem floor_quotient (n : ℕ) : ⌊seqK2 n / seqK2 (n + 1)⌋ = 2 * (n : ℤ) + 1 := by
  have h := seqK2_rec n
  have h1 := seqK2_pos (n + 1)
  have h2 := seqK2_pos (n + 2)
  have h3 := seqK2_succ_lt (n + 1)
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ h1]
    linarith
  · rw [div_lt_iff₀ h1]
    linarith

/-- The next complete quotient is the reciprocal of the fractional part of the previous one. -/
theorem quotient_succ (n : ℕ) :
    seqK2 (n + 1) / seqK2 (n + 2) = 1 / (seqK2 n / seqK2 (n + 1) - (2 * n + 1)) := by
  have h := seqK2_rec n
  have h1 := seqK2_pos (n + 1)
  have h2 := seqK2_pos (n + 2)
  have e : seqK2 n / seqK2 (n + 1) - (2 * n + 1) = seqK2 (n + 2) / seqK2 (n + 1) := by
    rw [h]
    field_simp
    ring
  rw [e, one_div_div]

/-- The greatest common divisor of `2 a - 1` and `2 b + 1` divides the length `b + 1 - a`. -/
theorem gcd_dvd_length {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.gcd (2 * a - 1) (2 * b + 1) ∣ b + 1 - a := by
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (2 * a - 1) (2 * b + 1))
    (Nat.gcd_dvd_left (2 * a - 1) (2 * b + 1))
  have e : 2 * b + 1 - (2 * a - 1) = 2 * (b + 1 - a) := by omega
  rw [e] at h
  have hodd : Nat.Coprime (2 * b + 1) 2 := by
    rw [Nat.coprime_two_right]
    exact odd_two_mul_add_one b
  exact (hodd.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_left h

/-- The intervals of length `R` whose harmonic sum and a unit fraction add up to `2`. -/
def fixedLength (R : ℕ) : Set (ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 + 1 - x.1 = R ∧
    ∃ k : ℕ, 1 ≤ k ∧ ∑ m ∈ Finset.Icc x.1 x.2, (1 : ℚ) / m + 1 / k = 2}

/-- An interval of length `R` satisfies the bound `R` on the greatest common divisor. -/
theorem fixedLength_subset (R : ℕ) : fixedLength R ⊆ solutions R := by
  rintro ⟨a, b⟩ ⟨ha, hab, hR, hk⟩
  dsimp only at ha hab hR
  refine ⟨ha, hab, ?_, hk⟩
  have h := gcd_dvd_length ha hab
  rw [hR] at h
  exact Nat.le_of_dvd (by omega) h

/-- For every length there are only finitely many intervals of that length. -/
theorem fixedLength_finite (R : ℕ) : (fixedLength R).Finite :=
  (main R).subset (fixedLength_subset R)

/-- The bound on the greatest common divisor does not bound the length: the interval `[1, R]` has
greatest common divisor `gcd 1 (2 R + 1) = 1`. -/
theorem exists_length_gcd_one (R : ℕ) (hR : 1 ≤ R) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b + 1 - a = R ∧ Nat.gcd (2 * a - 1) (2 * b + 1) = 1 :=
  ⟨1, R, le_rfl, hR, by omega, by simp⟩

/-- A solution with `b < 2 a` has `a ≤ 2`. -/
theorem le_two_of_lt_two_mul {G a b : ℕ} (h : (a, b) ∈ solutions G) (hb : b < 2 * a) : a ≤ 2 := by
  obtain ⟨-, hab, -, k, hk0, hk⟩ := h
  rcases Nat.lt_or_ge 2 a with h3 | h3
  · have := two_mul_le (by omega) hab hk0 hk
    omega
  · exact h3

/-- The only solution with `b < 2 a` is the interval `[1, 1]` (with `k = 1`). The three candidate
intervals `[1, 1]`, `[2, 2]`, `[2, 3]` left by `le_two_of_lt_two_mul` are checked one by one. -/
theorem top_half {G a b : ℕ} (h : (a, b) ∈ solutions G) (hb : b < 2 * a) : a = 1 ∧ b = 1 := by
  have ha2 := le_two_of_lt_two_mul h hb
  have h22 := two_two_not_mem G
  obtain ⟨ha, hab, hG, k, hk0, hk⟩ := h
  dsimp only at ha hab hG hk
  have hkQ : (1 : ℚ) ≤ k := by exact_mod_cast hk0
  have hk1 : (1 : ℚ) / k ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hkQ
  interval_cases a <;> interval_cases b
  · exact ⟨rfl, rfl⟩
  · exact absurd ⟨ha, hab, hG, k, hk0, hk⟩ h22
  · have e : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by rfl
    rw [e, Finset.sum_pair (by norm_num)] at hk
    push_cast at hk
    linarith

end HarmonicIntervalTwo
