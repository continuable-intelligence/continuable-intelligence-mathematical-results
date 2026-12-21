import CasasAlveroThreeTerm.GcdBound

set_option autoImplicit false

/-!
# Digit recursion of divisibility and the common-prime place

`prime_dvd_choose_iff` is the digit recursion behind Kummer's and Lucas's theorems:
`p ∣ C(n, m)` iff the lowest base-`p` digit of `m` exceeds that of `n`, or `p ∣ C(n / p, m / p)`.
Iterated, `p ∤ C(n, m)` iff every base-`p` digit of `m` is at most the digit of `n` (digit
domination). A prime dividing `C(d,m₁)`, `C(d,m₂)` and `C(d,m₃)` gives P' with `g = p`
(`coverAt_of_common_prime`); in exploratory computations (not used in any proof) such a prime
exists on the domain of RES except on the line `m₃ = d - 1`, where `C(d, m₃) = d` and P' asks
for a prime of `gcd(C(d,m₁), C(d,m₂))` that does not divide `d - 1` (`coverAt_of_last`).
-/

namespace CasasAlveroThreeTerm

/-- For `a < p`, `p ∤ C(a, b)` unless `C(a, b) = 0`, i.e. `p ∣ C(a, b) ↔ a < b`. -/
lemma prime_dvd_choose_small_iff {p a b : ℕ} (hp : p.Prime) (ha : a < p) :
    p ∣ a.choose b ↔ a < b := by
  constructor
  · intro h
    by_contra hba
    have hba' : b ≤ a := Nat.le_of_not_lt hba
    have hfac := Nat.choose_mul_factorial_mul_factorial hba'
    have hf : p ∣ a.factorial := by
      rw [← hfac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact absurd ((hp.dvd_factorial).1 hf) (by omega)
  · intro h
    rw [Nat.choose_eq_zero_of_lt h]
    exact dvd_zero p

/-- **Digit recursion (Lucas).** `p ∣ C(n, m) ↔ n % p < m % p ∨ p ∣ C(n / p, m / p)`. -/
theorem prime_dvd_choose_iff {p n m : ℕ} (hp : p.Prime) :
    p ∣ n.choose m ↔ n % p < m % p ∨ p ∣ (n / p).choose (m / p) := by
  have := Fact.mk hp
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := m) (p := p)
  have hiff : p ∣ n.choose m ↔ p ∣ (n % p).choose (m % p) * (n / p).choose (m / p) :=
    (Nat.ModEq.dvd_iff hL dvd_rfl)
  rw [hiff, hp.dvd_mul, prime_dvd_choose_small_iff hp (Nat.mod_lt n hp.pos)]

/-- **Common-prime place.** A prime dividing `C(d,m₁)`, `C(d,m₂)` and `C(d,m₃)` gives P'. -/
theorem coverAt_of_common_prime {d m₁ m₂ m₃ p : ℕ} (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (hp : p.Prime) (h₁ : p ∣ d.choose m₁) (h₂ : p ∣ d.choose m₂)
    (h₃ : p ∣ d.choose m₃) : CoverAt d m₁ m₂ m₃ := by
  refine Or.inl ⟨(p : ℤ), ?_, ?_, ?_⟩
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 h₁
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 h₂
  · rw [choose_sub_eq (by omega)]
    exact not_dvd_sub_one_of_dvd hp (Int.natCast_dvd_natCast.2 h₃)

/-- **The line `m₃ = d - 1`.** There `C(d, m₃) = d`, and a divisor `g` of `C(d,m₁)` and
`C(d,m₂)` with `g ∤ d - 1` gives P'. -/
theorem coverAt_of_last {d m₁ m₂ g : ℕ} (h12 : m₁ < m₂) (h2 : m₂ < d - 1)
    (h₁ : g ∣ d.choose m₁) (h₂ : g ∣ d.choose m₂) (hg : ¬ g ∣ d - 1) :
    CoverAt d m₁ m₂ (d - 1) := by
  refine Or.inl ⟨(g : ℤ), ?_, ?_, ?_⟩
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 h₁
  · rw [choose_sub_eq (by omega)]
    exact Int.natCast_dvd_natCast.2 h₂
  · have hd : d - (d - 1) = 1 := by omega
    rw [hd, Nat.choose_one_right]
    have hc : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by
      have : 1 ≤ d := by omega
      push_cast [this]
      ring
    rw [hc]
    exact fun h => hg (Int.natCast_dvd_natCast.1 h)

end CasasAlveroThreeTerm
