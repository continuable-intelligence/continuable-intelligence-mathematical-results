import CasasAlveroThreeTerm.Trans

set_option autoImplicit false

/-!
# LAST-core: the product law

Under `G = gcd(C(d, m₁), C(d, m₂)) ∣ d - 1` the Erdős-Szekeres divisibility
`C(d, m₁) ∣ G · C(m₂, m₁)` gives `C(d, m₁) ∣ (d - 1) C(m₂, m₁)`. Multiplied by `m₁!` this is a
divisibility of falling factorials in which the factor `d - 1` cancels exactly:
`d (d - 2)(d - 3) ⋯ (d - m₁ + 1) ∣ m₂ (m₂ - 1) ⋯ (m₂ - m₁ + 1)` (`choose_dvd_iff_product`,
`product_dvd_of_gcd_dvd`). A triple violating it lies outside the residue of LAST-core
(`not_gcd_dvd_of_not_product`); the size class `not_gcd_dvd_of_size` is the case where the left
side exceeds the right one.
-/

namespace CasasAlveroThreeTerm

/-- `d^(m) = (d - 1) · (d · (d - 2)^(m - 2))` for falling factorials, `2 ≤ m`, `2 ≤ d`. -/
lemma descFactorial_eq_sub_one_mul {d m : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) :
    d.descFactorial m = (d - 1) * (d * (d - 2).descFactorial (m - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.succ_descFactorial_succ, show e + 2 - 1 = e + 1 by omega,
    show e + 2 - 2 = e by omega, show k + 2 - 2 = k by omega]
  ring

/-- **The product law, exact form.** For `2 ≤ m₁ ≤ d`:
`C(d, m₁) ∣ (d - 1) C(m₂, m₁) ↔ d (d - 2)(d - 3) ⋯ (d - m₁ + 1) ∣ m₂ (m₂ - 1) ⋯ (m₂ - m₁ + 1)`. -/
theorem choose_dvd_iff_product {d m₁ m₂ : ℕ} (h1 : 2 ≤ m₁) (h2 : m₁ ≤ d) :
    d.choose m₁ ∣ (d - 1) * m₂.choose m₁ ↔
      d * (d - 2).descFactorial (m₁ - 2) ∣ m₂.descFactorial m₁ := by
  rw [← Nat.mul_dvd_mul_iff_left (Nat.factorial_pos m₁),
    ← Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.descFactorial_eq_factorial_mul_choose,
    descFactorial_eq_sub_one_mul h1 (by omega), Nat.mul_dvd_mul_iff_left (by omega)]

/-- `G ∣ d - 1` gives `C(d, m₁) ∣ (d - 1) C(m₂, m₁)` (`m₁ ≤ m₂`). -/
lemma choose_dvd_of_gcd_dvd {d m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂)
    (hG : Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1) :
    d.choose m₁ ∣ (d - 1) * m₂.choose m₁ := by
  have hid := Nat.choose_mul (n := d) (k := m₂) (s := m₁) h12
  have h1 : d.choose m₁ ∣ d.choose m₂ * m₂.choose m₁ := hid ▸ dvd_mul_right _ _
  have h3 : d.choose m₁ ∣ Nat.gcd (d.choose m₁) (d.choose m₂) * m₂.choose m₁ := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right _ _) h1
  exact h3.trans (Nat.mul_dvd_mul_right hG _)

/-- **The product law of LAST-core.** `2 ≤ m₁ ≤ m₂`, `m₁ ≤ d`, `G ∣ d - 1` give
`d (d - 2)(d - 3) ⋯ (d - m₁ + 1) ∣ m₂ (m₂ - 1) ⋯ (m₂ - m₁ + 1)`. -/
theorem product_dvd_of_gcd_dvd {d m₁ m₂ : ℕ} (h1 : 2 ≤ m₁) (h12 : m₁ ≤ m₂) (h2 : m₁ ≤ d)
    (hG : Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1) :
    d * (d - 2).descFactorial (m₁ - 2) ∣ m₂.descFactorial m₁ :=
  (choose_dvd_iff_product h1 h2).1 (choose_dvd_of_gcd_dvd h12 hG)

/-- **A class of LAST-core: the product law fails.** -/
theorem not_gcd_dvd_of_not_product {d m₁ m₂ : ℕ} (h1 : 2 ≤ m₁) (h12 : m₁ ≤ m₂) (h2 : m₁ ≤ d)
    (h : ¬ d * (d - 2).descFactorial (m₁ - 2) ∣ m₂.descFactorial m₁) :
    ¬ Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1 :=
  fun hG => h (product_dvd_of_gcd_dvd h1 h12 h2 hG)

/-! ### The slice `min(m, d - m) = 3` of LAST-core -/

/-- Pascal twice: `C(n + 2, c + 2) = C(n, c + 2) + 2 C(n, c + 1) + C(n, c)`. -/
lemma choose_add_two (n c : ℕ) :
    (n + 2).choose (c + 2) = n.choose (c + 2) + 2 * n.choose (c + 1) + n.choose c := by
  rw [Nat.choose_succ_succ (n + 1) (c + 1), Nat.choose_succ_succ n c,
    Nat.choose_succ_succ n (c + 1)]
  ring

/-- `C(2^L + 2, c + 2)` is even for `1 ≤ c` and `c + 2 < 2^L`. -/
lemma two_dvd_choose_pow_add_two {L c : ℕ} (hc : 1 ≤ c) (hcL : c + 2 < 2 ^ L) :
    2 ∣ (2 ^ L + 2).choose (c + 2) := by
  rw [choose_add_two]
  refine dvd_add (dvd_add ?_ (dvd_mul_right 2 _)) ?_
  · exact Nat.prime_two.dvd_choose_pow (by omega) (by omega)
  · exact Nat.prime_two.dvd_choose_pow (by omega) (by omega)

/-- **LAST-core at `min(m₁, d - m₁) = 3`, half form.** For `4 ≤ b` and `2b ≤ d`,
`gcd(C(d, 3), C(d, b))` does not divide `d - 1`. Proof: every prime-power part of `d` not dividing
`3` divides `b` (class LC-A), so `d ∣ 3b`, hence `d = 3b`; a prime `p ≥ 5` of `d - 2` would divide
`C(d, 3)` and, by the lowest digit (`d ≡ 2`, `b mod p ≥ 3`), `C(d, b)`, so `d - 2 = 2^L`; then `2`
divides `C(d, 3)` and `C(2^L + 2, b)` (Pascal twice) but not `d - 1 = 2^L + 1`. -/
theorem not_gcd_dvd_three {d b : ℕ} (hb : 4 ≤ b) (h2b : 2 * b ≤ d) :
    ¬ Nat.gcd (d.choose 3) (d.choose b) ∣ d - 1 := by
  intro hG
  have hcp : ∀ p, p ∣ d.choose 3 → p ∣ d.choose b → p ∣ d - 1 := fun p h3 hb' =>
    (Nat.dvd_gcd h3 hb').trans hG
  -- `d ∣ 3 b`, hence `d = 3 b`
  have hd3b : d ∣ 3 * b := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    by_cases h3 : p ^ k ∣ 3
    · exact h3.trans (dvd_mul_right 3 b)
    by_cases hbk : p ^ k ∣ b
    · exact hbk.trans (dvd_mul_left b 3)
    exact absurd hG (not_gcd_dvd_of_primePow hp (by omega) hpk h3 hbk)
  obtain ⟨j, hj⟩ := hd3b
  obtain rfl : d = 3 * b := by
    rcases j with _ | _ | j
    · omega
    · omega
    · nlinarith
  clear hj
  -- every prime of `3 b - 2` is `2`
  have h2 : ∀ {p : ℕ}, p.Prime → p ∣ 3 * b - 2 → p = 2 := by
    intro p hp hpd
    by_contra hp2
    have hp3 : p ≠ 3 := by
      rintro rfl
      have := Nat.dvd_sub (dvd_mul_right 3 b) hpd
      rw [show 3 * b - (3 * b - 2) = 2 by omega] at this
      omega
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by norm_num)
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    -- `p ∣ C(3b, 3)`
    have hdesc : p ∣ (3 * b).descFactorial 3 := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, show 3 * b - 0 = 3 * b by omega]
      exact dvd_mul_of_dvd_left hpd _
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hp6 : ¬ p ∣ Nat.factorial 3 := by
      rw [show Nat.factorial 3 = 2 * 3 by rfl]
      intro h
      rcases hp.dvd_mul.1 h with h | h <;> have := Nat.le_of_dvd (by norm_num) h <;> omega
    have hc3 : p ∣ (3 * b).choose 3 := (hp.dvd_mul.1 hdesc).resolve_left hp6
    -- the lowest digit: `3 b ≡ 2` and `b mod p ≥ 3`
    obtain ⟨t, ht⟩ := hpd
    have h3b : 3 * b = 2 + p * t := by omega
    have hmod3 : (3 * b) % p = 2 := by
      rw [h3b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hr : 3 ≤ b % p := by
      by_contra hlt
      have key : (p : ℤ) ∣ 3 * ((b % p : ℕ) : ℤ) - 2 := by
        have e : (b : ℤ) = p * (b / p : ℕ) + (b % p : ℕ) := by
          exact_mod_cast (Nat.div_add_mod b p).symm
        refine ⟨t - 3 * (b / p : ℕ), ?_⟩
        have h3b' : (3 * (b : ℤ)) = 2 + p * t := by exact_mod_cast h3b
        rw [e] at h3b'
        linear_combination h3b'
      have hlt' : b % p < 3 := by omega
      have habs := Int.natAbs_dvd_natAbs.2 key
      simp only [Int.natAbs_natCast] at habs
      interval_cases h : b % p <;> norm_num at habs <;>
        first | omega | (have := Nat.le_of_dvd (by norm_num) habs; omega)
    have hcb : p ∣ (3 * b).choose b :=
      prime_dvd_choose_of_mod_lt hp (by rw [hmod3]; omega)
    have h1 := hcp p hc3 hcb
    have := Nat.dvd_sub h1 ⟨t, ht⟩
    rw [show 3 * b - 1 - (3 * b - 2) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  -- `3 b - 2 = 2^L`
  obtain ⟨L, hL⟩ : ∃ L, 3 * b - 2 = 2 ^ L :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) h2⟩
  have hL1 : L ≠ 0 := by
    rintro rfl
    omega
  have h2L : 2 ∣ 2 ^ L := dvd_pow_self 2 hL1
  have hc3 : 2 ∣ (3 * b).choose 3 := by
    refine prime_dvd_choose_of_pow_dvd (a := 1) Nat.prime_two ?_ (by norm_num)
    rw [pow_one, show 3 * b = 2 ^ L + 2 by omega]
    exact dvd_add h2L dvd_rfl
  have hcb : 2 ∣ (3 * b).choose b := by
    rw [show 3 * b = 2 ^ L + 2 by omega, show b = (b - 2) + 2 by omega]
    exact two_dvd_choose_pow_add_two (by omega) (by omega)
  have h1 := hcp 2 hc3 hcb
  rw [show 3 * b - 1 = 2 ^ L + 1 by omega] at h1
  have := Nat.dvd_sub h1 h2L
  rw [show 2 ^ L + 1 - 2 ^ L = 1 by omega] at this
  omega

/-- The half form on both halves: `4 ≤ b`, `b + 4 ≤ d` (mirror `C(d, b) = C(d, d - b)`). -/
theorem not_gcd_dvd_three' {d b : ℕ} (hb : 4 ≤ b) (hbd : b + 4 ≤ d) :
    ¬ Nat.gcd (d.choose 3) (d.choose b) ∣ d - 1 := by
  by_cases h : 2 * b ≤ d
  · exact not_gcd_dvd_three hb h
  · rw [← Nat.choose_symm (by omega : b ≤ d)]
    exact not_gcd_dvd_three (by omega) (by omega)

/-- `d - 1 < C(d, 3)` for `4 ≤ d`. -/
lemma sub_one_lt_choose_three {d : ℕ} (hd : 4 ≤ d) : d - 1 < d.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose d 3
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
    show e + 4 - 0 = e + 4 by omega, show e + 4 - 1 = e + 3 by omega,
    show e + 4 - 2 = e + 2 by omega, show Nat.factorial 3 = 6 by rfl] at h ⊢
  have h8 : 6 * (e + 3) < (e + 2) * ((e + 3) * ((e + 4) * 1)) := by
    have h1 : 8 ≤ (e + 2) * (e + 4) := by nlinarith
    have h2 : (e + 2) * ((e + 3) * ((e + 4) * 1)) = ((e + 2) * (e + 4)) * (e + 3) := by ring
    rw [h2]
    have := Nat.mul_le_mul_right (e + 3) h1
    omega
  omega

/-- **The slice `min = 3` of LAST-core.** `3 ≤ m₁ < m₂ ≤ d - 3` with `m₁ = 3` or `m₂ = d - 3`:
`gcd(C(d, m₁), C(d, m₂))` does not divide `d - 1`. -/
theorem not_gcd_dvd_of_three {d m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h12 : m₁ < m₂) (h2 : m₂ ≤ d - 3)
    (h : m₁ = 3 ∨ m₂ = d - 3) : ¬ Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1 := by
  have hsame : ¬ Nat.gcd (d.choose 3) (d.choose (d - 3)) ∣ d - 1 := by
    rw [Nat.choose_symm (by omega), Nat.gcd_self]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have := sub_one_lt_choose_three (d := d) (by omega)
    omega
  rcases h with rfl | rfl
  · by_cases e : m₂ = d - 3
    · rw [e]
      exact hsame
    · exact not_gcd_dvd_three' (by omega) (by omega)
  · by_cases e : m₁ = 3
    · rw [e]
      exact hsame
    · rw [Nat.choose_symm (by omega), Nat.gcd_comm]
      exact not_gcd_dvd_three' (by omega) (by omega)

end CasasAlveroThreeTerm
