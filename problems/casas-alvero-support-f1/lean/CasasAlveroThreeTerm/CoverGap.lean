import CasasAlveroThreeTerm.CommonPrime

set_option autoImplicit false

/-!
# The family `F1` and a support on which `CoverAt` is silent

On the family `F1 = (2q, 2, q, 2q - 1)`, `q` odd, the three whole-normal-form places of `CoverAt`
reduce to one residue condition (`coverAt_family₁_iff`): `CoverAt (2q) 2 q (2q - 1)` holds iff some
prime `p ∣ q` has `C(2q, q) ≢ 1 (mod p)`. Indeed `C(2q, 2q - (2q - 1)) = 2q`, so the residue places
need a prime of `2q`; at `p = 2` the place (2, 3) asks for `2 ∤ q(2q - 1) - 1`, which fails since
`q(2q - 1)` is odd; at `p ∣ q` it asks for `p ∣ C(2q, q)`; the place (1, 3) asks for
`p ∤ C(2q, q) - 1`; and P' with any `g` would make `g` a divisor of `q(2q - 1)` and of `C(2q, q)`,
hence of `2q - 1` when `C(2q, q)` is prime to `q`.

At `q = 5831 = 7³ · 17` both primes have `C(11662, 5831) ≡ 1` (Lucas: `C(4,2) C(6,3) = 120 ≡ 1
(mod 7)`, `C(2,1) C(6,3)² = 800 ≡ 1 (mod 17)`), so `CoverAt 11662 2 5831 11661` fails
(`not_coverAt_11662`). Hence `BinomialCover` and the residual statement RES are false
(`not_binomialCover`, `not_residual`). `Statement` is not touched: the support
`{2, 5831, 11661}` in degree `11662` needs a place other than P', (2, 3), (1, 3).
-/

namespace CasasAlveroThreeTerm

/-- Lucas step with explicit lowest digits. -/
lemma choose_modEq_digit {p n k a b c e : ℕ} (hp : p.Prime) (hn : n = b + p * a)
    (hk : k = e + p * c) (hb : b < p) (he : e < p) :
    n.choose k ≡ b.choose e * a.choose c [MOD p] := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  have h1 : n % p = b := by rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have h2 : n / p = a := by
    rw [hn, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hb, zero_add]
  have h3 : k % p = e := by rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have h4 : k / p = c := by
    rw [hk, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt he, zero_add]
  rwa [h1, h2, h3, h4] at h

/-- `C(2q, 2) = q (2q - 1)`. -/
lemma choose_two_mul_two (q : ℕ) : (2 * q).choose 2 = q * (2 * q - 1) := by
  rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ two_pos]

/-- **The family `F1`, residue form.** For odd `q ≥ 3`, `CoverAt (2q) 2 q (2q - 1)` holds iff
some prime `p ∣ q` has `p ∤ C(2q, q) - 1`. -/
theorem coverAt_family₁_iff {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    CoverAt (2 * q) 2 q (2 * q - 1) ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ (p : ℤ) ∣ ((2 * q).choose q : ℤ) - 1 := by
  have e₁ : ((2 * q).choose (2 * q - 2) : ℤ) = (q : ℤ) * ((2 * q - 1 : ℕ) : ℤ) := by
    rw [choose_sub_eq (by omega), choose_two_mul_two]
    push_cast
    ring
  have e₂ : ((2 * q).choose (2 * q - q) : ℤ) = ((2 * q).choose q : ℤ) := by
    rw [show 2 * q - q = q by omega]
  have e₃ : ((2 * q).choose (2 * q - (2 * q - 1)) : ℤ) = 2 * (q : ℤ) := by
    rw [show 2 * q - (2 * q - 1) = 1 by omega, Nat.choose_one_right]
    push_cast
    ring
  have e₂₃ : ((2 * q - q).choose (2 * q - (2 * q - 1)) : ℤ) = (q : ℤ) := by
    rw [show 2 * q - (2 * q - 1) = 1 by omega, Nat.choose_one_right, show 2 * q - q = q by omega]
  have hsub : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by
    have : 1 ≤ 2 * q := by omega
    push_cast [this]
    ring
  constructor
  · intro h
    by_contra hno
    push Not at hno
    -- every prime of `q` divides `C(2q, q) - 1`, so `C(2q, q)` is prime to `q`
    have hcop : IsCoprime ((2 * q).choose q : ℤ) (q : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
      have h3 := hno p hp h2
      have h4 := dvd_sub (Int.natCast_dvd_natCast.2 h1) h3
      rw [sub_sub_cancel] at h4
      exact hp.not_dvd_one (by exact_mod_cast h4)
    rcases h with ⟨g, hg1, hg2, hg3⟩ | ⟨p, hp, h2, -, h3, -, hc⟩ | ⟨p, hp, -, -, h23, hc⟩
    · rw [e₁] at hg1
      rw [e₂] at hg2
      rw [e₃] at hg3
      have hgq : IsCoprime g (q : ℤ) := hcop.of_isCoprime_of_dvd_left hg2
      have := hgq.dvd_of_dvd_mul_left hg1
      rw [hsub] at this
      exact hg3 (by simpa using this)
    · rw [e₂] at h2
      rw [e₃] at h3
      rw [e₁] at hc
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h3 with h | h
      · -- `p = 2`, but `q (2q - 1) - 1` is even
        have hp2 : p = 2 := by
          have : p ∣ 2 := by exact_mod_cast h
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
        subst hp2
        apply hc
        obtain ⟨r, rfl⟩ := hodd
        rw [hsub]
        exact ⟨4 * (r : ℤ) ^ 2 + 3 * r, by push_cast; ring⟩
      · have h4 := dvd_sub h2 (hno p hp (by exact_mod_cast h))
        rw [sub_sub_cancel] at h4
        exact hp.not_dvd_one (by exact_mod_cast h4)
    · rw [e₂₃] at h23
      rw [e₂] at hc
      exact hc (hno p hp (by exact_mod_cast h23))
  · rintro ⟨p, hp, hpq, hc⟩
    refine Or.inr (Or.inr ⟨p, hp, ?_, ?_, ?_, ?_⟩)
    · rw [e₁]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hpq) _
    · rw [e₃]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hpq) _
    · rw [e₂₃]
      exact Int.natCast_dvd_natCast.2 hpq
    · rwa [e₂]

/-- `C(11662, 5831) ≡ 1 (mod 7)` (Lucas: `C(4,2) C(6,3) = 120`). -/
lemma choose_11662_modEq_seven : (11662).choose 5831 ≡ 1 [MOD 7] := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  have h1 := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 7) (k := 3) (a := 34) (b := 17)
  rw [show (7 : ℕ) ^ 3 * 34 = 11662 by norm_num, show (7 : ℕ) ^ 3 * 17 = 5831 by norm_num] at h1
  have h2 : (34).choose 17 ≡ (6).choose 3 * (4).choose 2 [MOD 7] :=
    choose_modEq_digit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (6).choose 3 * (4).choose 2 ≡ 1 [MOD 7] := by decide
  exact h1.trans (h2.trans h3)

/-- `C(11662, 5831) ≡ 1 (mod 17)` (Lucas: `C(6,3) C(6,3) C(2,1) = 800`). -/
lemma choose_11662_modEq_seventeen : (11662).choose 5831 ≡ 1 [MOD 17] := by
  have := Fact.mk (show Nat.Prime 17 by norm_num)
  have h1 := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := 17) (k := 1) (a := 686)
    (b := 343)
  rw [show (17 : ℕ) ^ 1 * 686 = 11662 by norm_num, show (17 : ℕ) ^ 1 * 343 = 5831 by norm_num] at h1
  have h2 : (686).choose 343 ≡ (6).choose 3 * (40).choose 20 [MOD 17] :=
    choose_modEq_digit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (40).choose 20 ≡ (6).choose 3 * (2).choose 1 [MOD 17] :=
    choose_modEq_digit (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (6).choose 3 * ((6).choose 3 * (2).choose 1) ≡ 1 [MOD 17] := by decide
  exact h1.trans (h2.trans ((Nat.ModEq.mul_left _ h3).trans h4))

lemma int_dvd_sub_one_of_modEq {p n : ℕ} (h : n ≡ 1 [MOD p]) : (p : ℤ) ∣ (n : ℤ) - 1 := by
  have := (Int.natCast_modEq_iff.2 h)
  simpa using (Int.ModEq.dvd this.symm)

/-- **A support on which `CoverAt` is silent**: `(d, m₁, m₂, m₃) = (11662, 2, 5831, 11661)`,
`F1` at `q = 5831 = 7³ · 17`. -/
theorem not_coverAt_11662 : ¬ CoverAt 11662 2 5831 11661 := by
  have h := coverAt_family₁_iff (q := 5831) (by norm_num) (by decide)
  rw [show 2 * 5831 = 11662 by norm_num, show 11662 - 1 = 11661 by norm_num] at h
  rw [h]
  rintro ⟨p, hp, hpq, hc⟩
  have hfac : (5831 : ℕ) = 7 ^ 3 * 17 := by norm_num
  rw [hfac] at hpq
  rcases (Nat.Prime.dvd_mul hp).1 hpq with h7 | h17
  · have h7' : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h7)
    subst h7'
    exact hc (int_dvd_sub_one_of_modEq choose_11662_modEq_seven)
  · have h17' : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h17
    subst h17'
    exact hc (int_dvd_sub_one_of_modEq choose_11662_modEq_seventeen)

/-- **`BinomialCover` is false** (at the support `{2, 5831, 11661}` in degree `11662`). -/
theorem not_binomialCover : ¬ BinomialCover := fun h =>
  not_coverAt_11662 (h 11662 2 5831 11661 le_rfl (by norm_num) (by norm_num) (by norm_num))

/-- **RES is false**: the residual statement `RES` fails at the same support (which has no
unitary certificate, since such a certificate gives `CoverAt`). -/
theorem not_residual :
    ¬ (∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
      ¬ UnitaryCertificate d m₁ m₂ m₃ → CoverAt d m₁ m₂ m₃) := fun h =>
  not_binomialCover (binomialCover_of_residual h)

/-- The digit form RES-D is false as well. -/
theorem not_digit_residual :
    ¬ (∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
      ¬ UnitaryCertificate d m₁ m₂ m₃ → DigitCertificate d m₁ m₂ m₃) := fun h =>
  not_residual fun d m₁ m₂ m₃ h1 h12 h23 h3 hU =>
    coverAt_of_digitCertificate h12 h23 h3 (h d m₁ m₂ m₃ h1 h12 h23 h3 hU)

end CasasAlveroThreeTerm
