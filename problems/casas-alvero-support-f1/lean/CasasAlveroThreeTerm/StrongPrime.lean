import CasasAlveroThreeTerm.PrimeNormalForm

set_option autoImplicit false

/-!
# The divisibility place of the normal form without a coprimality condition

`dvd_sub_one_of_normalForm` (`PrimeNormalForm.lean`) needs `g` coprime to `c23 - 1`,
`c23 = C(d - m₂, m₃ - m₂)`, because it bounds the root `λ₃` through the fixed polynomial `Φ₃`,
whose leading coefficient is `(c23 - 1)(c01 - 1)`. Here `λ₃` is bounded through the root equation
`1 - c01 λ₃^(m₁) + β' λ₃^(m₂) + γ' λ₃^(m₃) = 0` itself: `β'` is `g` times an element integral
up to an integer prime to `g`, so the leading coefficient `γ' = c01 - 1 - β'` is a `g`-adic unit
and `γ' λ₃` is integral over `ℤ` (integrality over the integral closure of `ℤ`, then
transitivity). The result (`dvd_sub_one_of_normalForm'`): for every solution of the normal form
(all scenarios at once), every integer `g` dividing `C(d, m₁)` and `C(d, m₂)` divides
`C(d, m₃) - 1`.

Consequences: the stratum form `not_hasCA_of_dvd`, and the window place `not_hasCA_of_window` for
a prime `p` with `p ≤ d < 2p` (Lucas: `p ∣ C(d, m)` for `d - p < m < p`, and
`C(d, m) ≡ C(d - p, m - p) (mod p)` for `p ≤ m ≤ d`); `exists_window_prime` is Bertrand's
postulate (mathlib `Nat.exists_prime_lt_and_le_two_mul`) in window form.
-/

namespace CasasAlveroThreeTerm

open Polynomial

variable {K : Type} [Field K]


/-- Over any coefficient ring: a root of `L X^n + a₁ X^(e₁) + a₂ X^(e₂) + a₀` (`e_i < n`) times
`L` is integral. -/
lemma isIntegral_algebraMap_mul_of_root {R : Type} [CommRing R] [Algebra R K] {s : K}
    {n e₁ e₂ : ℕ} (h₁ : e₁ < n) (h₂ : e₂ < n) {L a₁ a₂ a₀ : R}
    (h : algebraMap R K L * s ^ n + algebraMap R K a₁ * s ^ e₁ + algebraMap R K a₂ * s ^ e₂
      + algebraMap R K a₀ = 0) :
    IsIntegral R (algebraMap R K L * s) := by
  set l : K := algebraMap R K L with hl
  have key : ∀ e : ℕ, e < n → l ^ (n - 1 - e) * (l * s) ^ e = l ^ (n - 1) * s ^ e := by
    intro e he
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : e ≤ n - 1)]
  have keyn : (l * s) ^ n = l ^ (n - 1) * (l * s ^ n) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [mul_pow, pow_succ]; simp only [Nat.add_sub_cancel]; ring
  refine ⟨X ^ n + (C (a₁ * L ^ (n - 1 - e₁)) * X ^ e₁ + C (a₂ * L ^ (n - 1 - e₂)) * X ^ e₂
      + C (a₀ * L ^ (n - 1))), ?_, ?_⟩
  · refine monic_X_pow_add (lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_))
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast h₁)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast h₂)
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n))
  · simp only [eval₂_add, eval₂_X, eval₂_mul, eval₂_C, eval₂_pow, map_mul, map_pow]
    try rw [← hl]
    have k1 := key e₁ h₁
    have k2 := key e₂ h₂
    linear_combination l ^ (n - 1) * h + (algebraMap R K a₁) * k1 + (algebraMap R K a₂) * k2
      + keyn

/-- A root of `L X^n + a₁ X^(e₁) + a₂ X^(e₂) + a₀` with coefficients integral over `ℤ`
(`e_i < n`) times `L` is integral over `ℤ`. -/
lemma isIntegral_mul_of_root_of_isIntegral {s L a₁ a₂ a₀ : K} {n e₁ e₂ : ℕ} (h₁ : e₁ < n)
    (h₂ : e₂ < n) (hL : IsIntegral ℤ L) (ha₁ : IsIntegral ℤ a₁) (ha₂ : IsIntegral ℤ a₂)
    (ha₀ : IsIntegral ℤ a₀) (h : L * s ^ n + a₁ * s ^ e₁ + a₂ * s ^ e₂ + a₀ = 0) :
    IsIntegral ℤ (L * s) := by
  let O := integralClosure ℤ K
  have hO := isIntegral_algebraMap_mul_of_root (R := O) (s := s) h₁ h₂ (L := ⟨L, hL⟩)
    (a₁ := ⟨a₁, ha₁⟩) (a₂ := ⟨a₂, ha₂⟩) (a₀ := ⟨a₀, ha₀⟩) h
  exact isIntegral_trans (R := ℤ) (A := O) _ hO

variable {d m₁ m₂ m₃ : ℕ}

/-- **Divisibility obstruction for the whole normal form, without a coprimality condition.**
If the normal form of the tuple has a solution (any scenario), then every integer `g` dividing
`C(d, m₁)` and `C(d, m₂)` divides `C(d, m₃) - 1`. -/
theorem dvd_sub_one_of_normalForm' [CharZero K] (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (hN : NormalForm K d m₁ m₂ m₃) {g : ℤ} (hg1 : g ∣ (d.choose (d - m₁) : ℤ))
    (hg2 : g ∣ (d.choose (d - m₂) : ℤ)) :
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
  have hA' : (c01 : K) = g * A := by exact_mod_cast hA
  have hB' : (c02 : K) = g * B := by exact_mod_cast hB
  -- `λ₂` is a `g`-adic unit: `(c01 - 1) λ₂` and `(1 - c02) λ₂⁻¹` are integral
  have P2 : ((c01 - 1 : ℤ) : K) * l₂ ^ (m₁ + j + k) + ((-(c12 * c01)) : ℤ) * l₂ ^ (m₁ + k)
      + (c02 : K) * l₂ ^ k + ((c01 * (c12 - 1) : ℤ) : K) * l₂ ^ m₁ + ((1 - c02 : ℤ) : K) = 0 := by
    push_cast
    linear_combination l₂ ^ k * N2a + (N2b - N2a) - l₂ ^ (m₁ + j + k) * N1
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
  have I2 := isIntegral_mul_of_root (by omega : m₁ + k < m₁ + j + k) (by omega : k < m₁ + j + k)
    (by omega : m₁ < m₁ + j + k) P2
  have J2 := isIntegral_mul_of_root (by omega : j + k < m₁ + j + k)
    (by omega : m₁ + j < m₁ + j + k) (by omega : j < m₁ + j + k) R2
  set L₂ : ℤ := c01 - 1 with hL₂
  set K₂ : ℤ := 1 - c02 with hK₂
  have hint : ∀ z : ℤ, IsIntegral ℤ (z : K) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := z))
  -- `β'` is `g` times an integral element, up to the integer `D` prime to `g`
  set X₂ : K := (L₂ : K) * l₂ with hX₂
  set Y₂ : K := (K₂ : K) * y with hY₂
  set D : ℤ := L₂ ^ m₁ * K₂ ^ (m₁ + j) with hD
  set b₀ : K := ((c12 : K) * A * X₂ ^ m₁ - (B : K) * (L₂ : K) ^ m₁) * Y₂ ^ (m₁ + j) with hb₀
  have hb₀int : IsIntegral ℤ b₀ :=
    ((((hint c12).mul (hint A)).mul (I2.pow _)).sub ((hint B).mul ((hint L₂).pow _))).mul
      (J2.pow _)
  have hβ : (D : K) * β' = g * b₀ := by
    have t := hp (m₁ + j) 0
    simp only [add_zero, pow_zero] at t
    rw [hb₀, hX₂, hY₂, hD]
    push_cast
    linear_combination (-((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * β')) * t
      + ((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * y ^ (m₁ + j)) * N2a
      + ((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * y ^ (m₁ + j) * (c12 : K) * l₂ ^ m₁) * hA'
      - ((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * y ^ (m₁ + j)) * hB'
  clear_value b₀
  -- `λ₃` is integral up to the factor `ℓ = D γ'`, a `g`-adic unit
  set c : ℤ := D * L₂ with hc
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : K, ℓ = (c : K) - g * b₀ := ⟨_, rfl⟩
  have hℓint : IsIntegral ℤ ℓ := hℓ ▸ (hint c).sub ((hint g).mul hb₀int)
  have E3 : ℓ * l₃ ^ (m₁ + j + k) + ((g : K) * b₀) * l₃ ^ (m₁ + j)
      + (-((D : K) * (c01 : K))) * l₃ ^ m₁ + (D : K) = 0 := by
    have eL : (c : K) = (D : K) * ((c01 : K) - 1) := by rw [hc, hL₂]; push_cast; ring
    rw [hℓ, eL]
    linear_combination (D : K) * N3b + (l₃ ^ (m₁ + j + k) - l₃ ^ (m₁ + j)) * hβ
      - (D : K) * l₃ ^ (m₁ + j + k) * N1
  have I3 : IsIntegral ℤ (ℓ * l₃) :=
    isIntegral_mul_of_root_of_isIntegral (by omega : m₁ + j < m₁ + j + k)
      (by omega : m₁ < m₁ + j + k) hℓint ((hint g).mul hb₀int)
      ((hint D).mul (hint c01)).neg (hint D) E3
  -- the condition of index `m₃` minus the root equation, times `D ℓ^(m₂)`
  have E4 : ((D * (c03 - 1) : ℤ) : K) * ℓ ^ (m₁ + j) = (g : K) * ((D : K) * A * ((c13 : K) - 1)
      * ℓ ^ j * (ℓ * l₃) ^ m₁ - ((c23 : K) - 1) * b₀ * (ℓ * l₃) ^ (m₁ + j)) := by
    push_cast
    linear_combination (D : K) * ℓ ^ (m₁ + j) * (N3a - N3b)
      - ((c23 : K) - 1) * ℓ ^ (m₁ + j) * l₃ ^ (m₁ + j) * hβ
      + (D : K) * ((c13 : K) - 1) * ℓ ^ (m₁ + j) * l₃ ^ m₁ * hA'
  -- `ℓ ≡ c (mod g)`, so `ℓ^(m₂) ≡ c^(m₂)`
  set S : K := ∑ i ∈ Finset.range (m₁ + j), ℓ ^ i * (c : K) ^ (m₁ + j - 1 - i) with hS
  have hSint : IsIntegral ℤ S :=
    IsIntegral.sum _ fun i _ => (hℓint.pow _).mul ((hint c).pow _)
  have hgeom := geom_sum₂_mul ℓ (c : K) (m₁ + j)
  rw [← hS] at hgeom
  set T : K := ((D : K) * A * ((c13 : K) - 1) * ℓ ^ j * (ℓ * l₃) ^ m₁
      - ((c23 : K) - 1) * b₀ * (ℓ * l₃) ^ (m₁ + j)) + ((D * (c03 - 1) : ℤ) : K) * b₀ * S with hT
  have hTint : IsIntegral ℤ T := by
    refine IsIntegral.add (IsIntegral.sub ?_ ?_) ?_
    · exact ((((hint D).mul (hint A)).mul ((hint c13).sub isIntegral_one)).mul
        (hℓint.pow _)).mul (I3.pow _)
    · exact (((hint c23).sub isIntegral_one).mul hb₀int).mul (I3.pow _)
    · exact ((hint _).mul hb₀int).mul hSint
  have hNT : ((D * (c03 - 1) * c ^ (m₁ + j) : ℤ) : K) = g * T := by
    rw [hT]
    have h5 : ℓ - (c : K) = -((g : K) * b₀) := by rw [hℓ]; ring
    rw [h5] at hgeom
    push_cast at E4 ⊢
    linear_combination E4 + (D : K) * ((c03 : K) - 1) * hgeom
  have hdvd := dvd_of_eq_mul_isIntegral hTint hg hNT
  have cK₂ : IsCoprime g K₂ := ⟨B, 1, by rw [hK₂, hB]; ring⟩
  have cL₂ : IsCoprime g L₂ := ⟨A, -1, by rw [hL₂, hA]; ring⟩
  have cD : IsCoprime g D := cL₂.pow_right.mul_right cK₂.pow_right
  have cc : IsCoprime g c := cD.mul_right cL₂
  have h0 : g ∣ (c03 - 1) :=
    (cD.dvd_of_dvd_mul_left ((cc.pow_right).dvd_of_dvd_mul_right hdvd))
  exact h0


/-- Integer form: `g ∣ C(d, m₁)`, `g ∣ C(d, m₂)` and `g ∤ C(d, m₃) - 1` exclude the normal
form. -/
theorem not_normalForm_of_dvd [CharZero K] (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) {g : ℤ}
    (hg1 : g ∣ (d.choose (d - m₁) : ℤ)) (hg2 : g ∣ (d.choose (d - m₂) : ℤ))
    (hg3 : ¬ g ∣ (d.choose (d - m₃) : ℤ) - 1) : ¬ NormalForm K d m₁ m₂ m₃ := fun hN =>
  hg3 (dvd_sub_one_of_normalForm' h1 h12 h23 hN hg1 hg2)

/-- **Stratum form.** An integer `g` dividing `C(d, m₁)` and `C(d, m₂)` but not `C(d, m₃) - 1`
excludes every Casas-Alvero polynomial `x^d + a x^(d-m₁) + b x^(d-m₂) + c x^(d-m₃)`, `a b c ≠ 0`. -/
theorem not_hasCA_of_dvd [CharZero K] {a b c : K} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {g : ℤ}
    (hg1 : g ∣ (d.choose (d - m₁) : ℤ)) (hg2 : g ∣ (d.choose (d - m₂) : ℤ))
    (hg3 : ¬ g ∣ (d.choose (d - m₃) : ℤ) - 1) :
    ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) := fun hCA =>
  not_normalForm_of_dvd (by omega) h12 h23 hg1 hg2 hg3
    (normalForm_of_hasCA h1 h12 h23 h3 ha hb hc hCA)

/-- In the Lucas window of a prime `p` with `p ≤ d < 2p`: `p ∣ C(d, m)` for `d - p < m < p`. -/
lemma prime_dvd_choose_window {p m : ℕ} (hp : p.Prime) (hpd : p ≤ d) (hm1 : d - p < m)
    (hm2 : m < p) : (p : ℤ) ∣ (d.choose (d - m) : ℤ) := by
  rw [Nat.choose_symm (by omega)]
  exact Int.natCast_dvd_natCast.2 (hp.dvd_choose hm2 (by omega) hpd)

/-- Lucas above the window: for `p ≤ m ≤ d < 2p`, `C(d, m) ≡ C(d - p, m - p) (mod p)`. -/
lemma choose_modEq_window {p m : ℕ} (hp : p.Prime) (hd : d < 2 * p) (hpm : p ≤ m)
    (hmd : m ≤ d) : (p : ℤ) ∣ ((d - p).choose (m - p) : ℤ) - (d.choose (d - m) : ℤ) := by
  have := Fact.mk hp
  have hL := Choose.choose_modEq_choose_mod_mul_choose_div (n := d) (k := m) (p := p)
  have hdm : d % p = d - p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hdd : d / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hmm : m % p = m - p := by
    rw [Nat.mod_eq_sub_mod hpm, Nat.mod_eq_of_lt (by omega)]
  have hmd' : m / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hdm, hmm, hdd, hmd', Nat.choose_self, Nat.cast_one, mul_one] at hL
  rw [Nat.choose_symm hmd]
  exact hL.dvd

/-- **Window place (Bertrand window).** For a prime `p` with `p ≤ d < 2p` and
`d - p < m₁ < m₂ < p`, the stratum has no Casas-Alvero polynomial whenever `m₃ < p` or
`C(d - p, m₃ - p) ≢ 1 (mod p)`. -/
theorem not_hasCA_of_window [CharZero K] {a b c : K} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpd : p ≤ d) (hd : d < 2 * p) (hw1 : d - p < m₁) (hw2 : m₂ < p)
    (hw3 : m₃ < p ∨ ¬ (p : ℤ) ∣ ((d - p).choose (m₃ - p) : ℤ) - 1) :
    ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) := by
  refine not_hasCA_of_dvd h1 h12 h23 h3 ha hb hc
    (prime_dvd_choose_window (m := m₁) hp hpd hw1 (by omega))
    (prime_dvd_choose_window (m := m₂) hp hpd (by omega) hw2) fun h => ?_
  by_cases hm3 : m₃ < p
  · have h0 := prime_dvd_choose_window hp hpd (m := m₃) (by omega) hm3
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub h0 h
      rwa [sub_sub_cancel] at this
    exact hp.not_dvd_one (by exact_mod_cast this)
  · refine (hw3.resolve_left hm3) ?_
    have := dvd_add (choose_modEq_window hp hd (m := m₃) (by omega) (by omega)) h
    rwa [sub_add_sub_cancel] at this

/-- Bertrand's postulate in window form: every `d ≥ 2` has a prime `p` with `p ≤ d < 2p`. -/
lemma exists_window_prime (hd : 2 ≤ d) : ∃ p : ℕ, p.Prime ∧ p ≤ d ∧ d < 2 * p := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

end CasasAlveroThreeTerm
