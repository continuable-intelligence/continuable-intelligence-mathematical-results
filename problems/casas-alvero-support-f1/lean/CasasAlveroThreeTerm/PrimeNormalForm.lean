import CasasAlveroThreeTerm.NormalForm

set_option autoImplicit false

/-!
# One divisibility obstruction for the whole normal form

For every solution of the normal form (all scenarios at once: `T1`, `T2a`, `T2b`, `T2c`,
`T3`), every integer `g` dividing `c01 = C(d, m₁)` and `c02 = C(d, m₂)` and coprime to
`c23 - 1`, `c23 = C(d - m₂, m₃ - m₂)`, divides `c03 - 1`, `c03 = C(d, m₃)`
(`dvd_sub_one_of_normalForm`).

In valuation terms, at a prime `p ∣ c01, c02` with `p ∤ c23 - 1`: the root `λ₂` is a `p`-adic
unit (the fixed polynomial `Φ₂ / λ^(m₂)` has unit extreme coefficients `c01 - 1`, `1 - c02` and
middle coefficients divisible by `p`), `λ₃` is `p`-integral (leading coefficient
`(c23 - 1)(c01 - 1)`), so in the compatibility `W(λ₂) (c23 - 1) λ₃^(m₂) = V(λ₃) λ₂^(m₂)` the
left side is divisible by `p` while the right side is `(1 - c03) λ₂^(m₂)` modulo `p`. The proof
uses only that `ℤ` is integrally closed: `(c01 - 1) λ₂`, `(1 - c02) λ₂⁻¹` and
`(c23 - 1)(c01 - 1) λ₃` are integral over `ℤ`.
-/

namespace CasasAlveroThreeTerm

open Polynomial

variable {K : Type} [Field K]

/-- A root of `L X^n + a₁ X^(e₁) + a₂ X^(e₂) + a₃ X^(e₃) + a₀` (integers, `e_i < n`) times `L` is
integral over `ℤ`. -/
lemma isIntegral_mul_of_root {s : K} {n e₁ e₂ e₃ : ℕ} (h₁ : e₁ < n) (h₂ : e₂ < n) (h₃ : e₃ < n)
    {L a₁ a₂ a₃ a₀ : ℤ}
    (h : (L : K) * s ^ n + a₁ * s ^ e₁ + a₂ * s ^ e₂ + a₃ * s ^ e₃ + a₀ = 0) :
    IsIntegral ℤ ((L : K) * s) := by
  have key : ∀ e : ℕ, e < n →
      (L : K) ^ (n - 1 - e) * ((L : K) * s) ^ e = (L : K) ^ (n - 1) * s ^ e := by
    intro e he
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : e ≤ n - 1)]
  have keyn : ((L : K) * s) ^ n = (L : K) ^ (n - 1) * ((L : K) * s ^ n) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [mul_pow, pow_succ]; simp only [Nat.add_sub_cancel]; ring
  refine ⟨X ^ n + (C (a₁ * L ^ (n - 1 - e₁)) * X ^ e₁ + C (a₂ * L ^ (n - 1 - e₂)) * X ^ e₂
      + C (a₃ * L ^ (n - 1 - e₃)) * X ^ e₃ + C (a₀ * L ^ (n - 1))), ?_, ?_⟩
  · refine monic_X_pow_add (lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_))
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast h₁)
        · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast h₂)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast h₃)
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n))
  · simp only [eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C]
    push_cast
    have k1 := key e₁ h₁
    have k2 := key e₂ h₂
    have k3 := key e₃ h₃
    linear_combination (L : K) ^ (n - 1) * h + (a₁ : K) * k1 + (a₂ : K) * k2 + (a₃ : K) * k3
      + keyn

/-- A rational value of an integral element: `N = g T` with `T` integral over `ℤ` and `g ≠ 0` gives
`g ∣ N`. -/
lemma dvd_of_eq_mul_isIntegral [CharZero K] {T : K} (hT : IsIntegral ℤ T) {g N : ℤ} (hg : g ≠ 0)
    (h : (N : K) = g * T) : g ∣ N := by
  set q : ℚ := (N : ℚ) / (g : ℚ) with hq
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hgK : (g : K) ≠ 0 := by exact_mod_cast hg
  have hqK : algebraMap ℚ K q = T := by
    rw [hq, map_div₀, map_intCast, map_intCast, h, mul_div_cancel_left₀ _ hgK]
  have hqint : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (algebraMap ℚ K).injective, hqK]
    exact hT
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
  refine ⟨y, ?_⟩
  have hy' : (y : ℚ) = q := hy
  rw [hq, eq_div_iff hgq] at hy'
  have h' : ((N : ℤ) : ℚ) = ((g * y : ℤ) : ℚ) := by
    rw [Int.cast_mul]; linear_combination -hy'
  exact_mod_cast h'

variable {d m₁ m₂ m₃ : ℕ}

/-- **Divisibility obstruction for the whole normal form.** If the normal form of the tuple has a
solution (any scenario), then every integer `g` dividing `C(d, m₁)` and `C(d, m₂)` and coprime to
`C(d - m₂, m₃ - m₂) - 1` divides `C(d, m₃) - 1` (binomials written as `C(·, d - m_k)` as in
`NormalForm`). -/
theorem dvd_sub_one_of_normalForm [CharZero K] (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (hN : NormalForm K d m₁ m₂ m₃) {g : ℤ} (hg1 : g ∣ (d.choose (d - m₁) : ℤ))
    (hg2 : g ∣ (d.choose (d - m₂) : ℤ))
    (hcop : IsCoprime g (((d - m₂).choose (d - m₃) : ℤ) - 1)) :
    g ∣ (d.choose (d - m₃) : ℤ) - 1 := by
  obtain ⟨β', γ', l₂, l₃, -, -, hl₂, -, N1, N2a, N2b, N3a, N3b⟩ := hN
  obtain ⟨j, rfl⟩ : ∃ j, m₂ = m₁ + j := ⟨m₂ - m₁, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m₃ = m₁ + j + k := ⟨m₃ - (m₁ + j), by omega⟩
  have hj : 1 ≤ j := by omega
  have hk : 1 ≤ k := by omega
  set c01 : ℤ := (d.choose (d - m₁) : ℤ) with hc01
  set c02 : ℤ := (d.choose (d - (m₁ + j)) : ℤ) with hc02
  set c03 : ℤ := (d.choose (d - (m₁ + j + k)) : ℤ) with hc03
  set c12 : ℤ := ((d - m₁).choose (d - (m₁ + j)) : ℤ) with hc12
  set c13 : ℤ := ((d - m₁).choose (d - (m₁ + j + k)) : ℤ) with hc13
  set c23 : ℤ := ((d - (m₁ + j)).choose (d - (m₁ + j + k)) : ℤ) with hc23
  obtain ⟨A, hA⟩ := hg1
  obtain ⟨B, hB⟩ := hg2
  have hg : g ≠ 0 := by
    rintro rfl
    have : (0 : ℤ) < c01 := by rw [hc01]; exact_mod_cast Nat.choose_pos (Nat.sub_le d m₁)
    rw [hA, zero_mul] at this
    exact lt_irrefl _ this
  -- casts of the integer abbreviations
  have e01 : (c01 : K) = (d.choose (d - m₁) : K) := by rw [hc01]; push_cast; rfl
  have e02 : (c02 : K) = (d.choose (d - (m₁ + j)) : K) := by rw [hc02]; push_cast; rfl
  have e03 : (c03 : K) = (d.choose (d - (m₁ + j + k)) : K) := by rw [hc03]; push_cast; rfl
  have e12 : (c12 : K) = ((d - m₁).choose (d - (m₁ + j)) : K) := by rw [hc12]; push_cast; rfl
  have e13 : (c13 : K) = ((d - m₁).choose (d - (m₁ + j + k)) : K) := by rw [hc13]; push_cast; rfl
  have e23 : (c23 : K) = ((d - (m₁ + j)).choose (d - (m₁ + j + k)) : K) := by
    rw [hc23]; push_cast; rfl
  rw [← e01, ← e02, ← e12] at N2a
  rw [← e01] at N1 N2b N3b
  rw [← e01, ← e03, ← e13, ← e23] at N3a
  -- `Φ₂ / λ^(m₂)` at `λ₂`
  have P2 : ((c01 - 1 : ℤ) : K) * l₂ ^ (m₁ + j + k) + ((-(c12 * c01)) : ℤ) * l₂ ^ (m₁ + k)
      + (c02 : K) * l₂ ^ k + ((c01 * (c12 - 1) : ℤ) : K) * l₂ ^ m₁ + ((1 - c02 : ℤ) : K) = 0 := by
    push_cast
    linear_combination l₂ ^ k * N2a + (N2b - N2a) - l₂ ^ (m₁ + j + k) * N1
  -- the reversed polynomial at `y = λ₂⁻¹`
  set y : K := l₂⁻¹ with hy
  have hly : l₂ * y = 1 := mul_inv_cancel₀ hl₂
  have hp : ∀ a b : ℕ, l₂ ^ a * y ^ (a + b) = y ^ b := by
    intro a b; rw [pow_add, ← mul_assoc, ← mul_pow, hly, one_pow, one_mul]
  have R2 : ((1 - c02 : ℤ) : K) * y ^ (m₁ + j + k) + ((c01 * (c12 - 1) : ℤ) : K) * y ^ (j + k)
      + (c02 : K) * y ^ (m₁ + j) + ((-(c12 * c01)) : ℤ) * y ^ j + ((c01 - 1 : ℤ) : K) = 0 := by
    have t1 := hp (m₁ + j + k) 0
    have t2 := hp (m₁ + k) j
    have t3 := hp k (m₁ + j)
    have t4 := hp m₁ (j + k)
    simp only [add_zero, pow_zero] at t1
    have := congrArg (· * y ^ (m₁ + j + k)) P2
    simp only [zero_mul] at this
    rw [show m₁ + k + j = m₁ + j + k by ring] at t2
    rw [show k + (m₁ + j) = m₁ + j + k by ring] at t3
    rw [show m₁ + (j + k) = m₁ + j + k by ring] at t4
    linear_combination this - ((c01 - 1 : ℤ) : K) * t1 - ((-(c12 * c01)) : ℤ) * t2
      - (c02 : K) * t3 - ((c01 * (c12 - 1) : ℤ) : K) * t4
  -- `Φ₃ / λ^(m₂)` at `λ₃`
  have P3 : (((c23 - 1) * (c01 - 1) : ℤ) : K) * l₃ ^ (m₁ + j + k) + ((c03 - 1 : ℤ) : K) * l₃ ^ k
      + ((-(c01 * (c13 - 1))) : ℤ) * l₃ ^ (m₁ + k) + ((c01 * (c13 - c23)) : ℤ) * l₃ ^ m₁
      + ((c23 - c03 : ℤ) : K) = 0 := by
    push_cast
    linear_combination (-(l₃ ^ k)) * (N3b - N3a) + ((c23 : K) * N3b - N3a)
      - ((c23 : K) - 1) * l₃ ^ (m₁ + j + k) * N1
  -- integrality of the three scaled roots
  have I2 := isIntegral_mul_of_root (by omega : m₁ + k < m₁ + j + k) (by omega : k < m₁ + j + k)
    (by omega : m₁ < m₁ + j + k) P2
  have J2 := isIntegral_mul_of_root (by omega : j + k < m₁ + j + k) (by omega : m₁ + j < m₁ + j + k)
    (by omega : j < m₁ + j + k) R2
  have I3 := isIntegral_mul_of_root (by omega : k < m₁ + j + k) (by omega : m₁ + k < m₁ + j + k)
    (by omega : m₁ < m₁ + j + k) P3
  set L₂ : ℤ := c01 - 1 with hL₂
  set K₂ : ℤ := 1 - c02 with hK₂
  set L₃ : ℤ := (c23 - 1) * (c01 - 1)
  have hint : ∀ z : ℤ, IsIntegral ℤ (z : K) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := z))
  -- the compatibility, divided by `g`
  have comp : ((1 - c03 : ℤ) : K) * l₂ ^ (m₁ + j) = (g : K) * (((c23 : K) - 1) * l₃ ^ (m₁ + j)
      * ((c12 : K) * A * l₂ ^ m₁ - B) - (A : K) * ((c13 : K) - 1) * l₃ ^ m₁ * l₂ ^ (m₁ + j)) := by
    have hA' : (c01 : K) = g * A := by exact_mod_cast hA
    have hB' : (c02 : K) = g * B := by exact_mod_cast hB
    push_cast
    linear_combination l₂ ^ (m₁ + j) * (N3b - N3a) + ((c23 : K) - 1) * l₃ ^ (m₁ + j) * N2a
      + (((c23 : K) - 1) * l₃ ^ (m₁ + j) * (c12 : K) * l₂ ^ m₁
        - ((c13 : K) - 1) * l₃ ^ m₁ * l₂ ^ (m₁ + j)) * hA'
      - ((c23 : K) - 1) * l₃ ^ (m₁ + j) * hB'
  set T : K := ((c23 : K) - 1) * ((L₃ : K) * l₃) ^ (m₁ + j) * (L₃ : K) ^ m₁
      * ((c12 : K) * A * ((L₂ : K) * l₂) ^ m₁ - (B : K) * (L₂ : K) ^ m₁) * ((K₂ : K) * y) ^ (m₁ + j)
      - (A : K) * ((c13 : K) - 1) * ((L₃ : K) * l₃) ^ m₁ * (L₃ : K) ^ (m₁ + j) * (L₂ : K) ^ m₁
        * (K₂ : K) ^ (m₁ + j) with hT
  have hTint : IsIntegral ℤ T := by
    refine IsIntegral.sub ?_ ?_
    · refine IsIntegral.mul (IsIntegral.mul (IsIntegral.mul ((hint c23).sub isIntegral_one)
        (I3.pow _)) ((hint L₃).pow _)) ?_ |>.mul (J2.pow _)
      exact ((((hint c12).mul (hint A)).mul (I2.pow _))).sub ((hint B).mul ((hint L₂).pow _))
    · exact ((((((hint A).mul ((hint c13).sub isIntegral_one)).mul (I3.pow _)).mul
        ((hint L₃).pow _)).mul ((hint L₂).pow _)).mul ((hint K₂).pow _))
  have hN : (((1 - c03) * K₂ ^ (m₁ + j) * L₂ ^ m₁ * L₃ ^ (m₁ + (m₁ + j)) : ℤ) : K) = g * T := by
    have t := hp (m₁ + j) 0
    simp only [add_zero, pow_zero] at t
    rw [hT]
    push_cast at comp ⊢
    linear_combination ((K₂ : K) ^ (m₁ + j) * (L₂ : K) ^ m₁ * (L₃ : K) ^ (m₁ + (m₁ + j))
      * y ^ (m₁ + j)) * comp
      - ((1 - (c03 : K)) + (g : K) * A * ((c13 : K) - 1) * l₃ ^ m₁)
        * ((K₂ : K) ^ (m₁ + j) * (L₂ : K) ^ m₁ * (L₃ : K) ^ (m₁ + (m₁ + j))) * t
  have hdvd := dvd_of_eq_mul_isIntegral hTint hg hN
  have cK₂ : IsCoprime g K₂ := ⟨B, 1, by rw [hK₂, hB]; ring⟩
  have cL₂ : IsCoprime g L₂ := ⟨A, -1, by rw [hL₂, hA]; ring⟩
  have cL₃ : IsCoprime g L₃ := hcop.mul_right cL₂
  have h1 : g ∣ (1 - c03) :=
    ((((cK₂.pow_right).dvd_of_dvd_mul_right ((cL₂.pow_right).dvd_of_dvd_mul_right
      ((cL₃.pow_right).dvd_of_dvd_mul_right hdvd)))))
  have : c03 - 1 = -(1 - c03) := by ring
  rw [this]
  exact h1.neg_right

/-- **Prime place for the whole normal form.** A prime `p` dividing `C(d, m₁)` and `C(d, m₂)` and
dividing neither `C(d - m₂, m₃ - m₂) - 1` nor `C(d, m₃) - 1` excludes every solution of the normal
form (all scenarios at once). -/
theorem not_normalForm_of_prime [CharZero K] (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    {p : ℕ} (hp : p.Prime) (hp1 : p ∣ d.choose (d - m₁)) (hp2 : p ∣ d.choose (d - m₂))
    (hp23 : ¬ (p : ℤ) ∣ ((d - m₂).choose (d - m₃) : ℤ) - 1)
    (hp3 : ¬ (p : ℤ) ∣ (d.choose (d - m₃) : ℤ) - 1) : ¬ NormalForm K d m₁ m₂ m₃ := fun hN =>
  hp3 (dvd_sub_one_of_normalForm h1 h12 h23 hN (Int.natCast_dvd_natCast.2 hp1)
    (Int.natCast_dvd_natCast.2 hp2)
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).2 hp23))

/-- **Common prime place for the whole normal form.** A prime dividing `C(d, m₁)`, `C(d, m₂)`
and `C(d, m₃)` but not `C(d - m₂, m₃ - m₂) - 1` excludes every solution of the normal form. -/
theorem not_normalForm_of_common_prime [CharZero K] (h1 : 1 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) {p : ℕ} (hp : p.Prime) (hp1 : p ∣ d.choose (d - m₁))
    (hp2 : p ∣ d.choose (d - m₂)) (hp3 : p ∣ d.choose (d - m₃))
    (hp23 : ¬ (p : ℤ) ∣ ((d - m₂).choose (d - m₃) : ℤ) - 1) : ¬ NormalForm K d m₁ m₂ m₃ := by
  refine not_normalForm_of_prime h1 h12 h23 hp hp1 hp2 hp23 fun h => ?_
  have h3 : (p : ℤ) ∣ (d.choose (d - m₃) : ℤ) := Int.natCast_dvd_natCast.2 hp3
  have h4 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h3 h
    rwa [sub_sub_cancel] at this
  exact hp.not_dvd_one (by exact_mod_cast h4)

/-- **Stratum form of the prime place.** Under the hypotheses of `not_normalForm_of_prime`, no
polynomial `x^d + a x^(d-m₁) + b x^(d-m₂) + c x^(d-m₃)` with `a b c ≠ 0` has the Casas-Alvero
property. -/
theorem not_hasCA_of_prime [CharZero K] {a b c : K} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {p : ℕ}
    (hp : p.Prime) (hp1 : p ∣ d.choose (d - m₁)) (hp2 : p ∣ d.choose (d - m₂))
    (hp23 : ¬ (p : ℤ) ∣ ((d - m₂).choose (d - m₃) : ℤ) - 1)
    (hp3 : ¬ (p : ℤ) ∣ (d.choose (d - m₃) : ℤ) - 1) :
    ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) := fun hCA =>
  not_normalForm_of_prime (by omega) h12 h23 hp hp1 hp2 hp23 hp3
    (normalForm_of_hasCA h1 h12 h23 h3 ha hb hc hCA)

/-- The first two binomials of a tuple always share a prime: `C(d, m₁) ∣ C(d, m₂) C(m₂, m₁)` and
`C(m₂, m₁) < C(d, m₁)`, so `C(d, m₁)` and `C(d, m₂)` are not coprime. (So the hypotheses `hp1`,
`hp2` of `not_normalForm_of_prime` are satisfiable for every tuple; the remaining conditions are
`hp23`, `hp3`.) -/
theorem exists_prime_dvd_choose_choose (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h2 : m₂ < d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d.choose (d - m₁) ∧ p ∣ d.choose (d - m₂) := by
  rw [Nat.choose_symm (by omega), Nat.choose_symm (by omega)]
  have hmul := Nat.choose_mul (n := d) (k := m₂) (s := m₁) (by omega)
  have hlt : m₂.choose m₁ < d.choose m₁ := by
    obtain ⟨s, rfl⟩ : ∃ s, m₁ = s + 1 := ⟨m₁ - 1, by omega⟩
    have e := Nat.choose_succ_succ' m₂ s
    have hpos : 0 < m₂.choose s := Nat.choose_pos (by omega)
    have hle : (m₂ + 1).choose (s + 1) ≤ d.choose (s + 1) := Nat.choose_le_choose _ (by omega)
    omega
  have hne : Nat.gcd (d.choose m₁) (d.choose m₂) ≠ 1 := by
    intro hcop
    have hdvd : d.choose m₁ ∣ d.choose m₂ * m₂.choose m₁ :=
      ⟨(d - m₁).choose (m₂ - m₁), hmul⟩
    have := (Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd)
    exact absurd (Nat.le_of_dvd (Nat.choose_pos (by omega)) this) (not_le.2 hlt)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

/-- Regression guard (a fixed instance, not evidence): the prime place applies to `d = 5`,
support `{2, 3, 4}`, `p = 5` (`C(5, 2) = C(5, 3) = 10`, `C(2, 1) - 1 = 1`, `C(5, 4) - 1 = 4`). -/
example : ∀ (a b c : ℂ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ¬ HasCasasAlveroProperty (threeTerm 5 2 3 4 a b c) := fun a b c ha hb hc =>
  not_hasCA_of_prime (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hc
    Nat.prime_five (by decide) (by decide) (by decide) (by decide)

end CasasAlveroThreeTerm
