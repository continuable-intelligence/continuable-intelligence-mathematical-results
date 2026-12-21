import CasasAlveroThreeTerm.StrongPrime

set_option autoImplicit false

/-!
# Residue places of the normal form: a nilpotent root at `λ₃`

Two further divisibility places for the whole normal form (all scenarios at once). In both, modulo
`g` the root `λ₂` is a unit (the fixed polynomial `Φ₂ / λ^(m₂)` has extreme coefficients
`c01 - 1`, `1 - c02`), the leading coefficient `γ'` of the root equation at `λ₃` is a unit, the
condition of index `m₃` makes `z = D γ' λ₃` nilpotent modulo `g`, and the root equation at `λ₃`
then reads `D (D γ')^(m₃ - 1) ≡ 0`, a unit (`dvd_one_of_nilpotent_root`).

* (2, 3): `g ∣ c02, c12 c01, c03, c13 c01`, `g` prime to `c01 - 1` (`dvd_one_of_normalForm₂₃`);
  here `β' ≡ 0` and `γ' ≡ c01 - 1`.
* (1, 3): `g ∣ c01, c03, c23`, `g` prime to `c02 - 1` (`dvd_one_of_normalForm₁₃`); here
  `γ' λ₂^(m₃) ≡ c02 - 1`.

They are silent where P' (`StrongPrime.lean`) is silent in exploratory computations: the families
`(2q, q, 2q - 2, 2q - 1)` (place (2, 3) at a prime of `q`) and `(2q, 2, q, 2q - 1)` (place (1, 3)).
-/

namespace CasasAlveroThreeTerm

open Polynomial

variable {K : Type} [Field K]

/-- The common ending of the residue places: an integral `z` with `z^n ∈ g·O`, an identity
`D Γ^a = z^m Q` (`m ≥ 1`) and `Γ U ≡ e (mod g)` (all integral) force `g ∣ 1` when `g` is prime to
`D` and `e`. -/
lemma dvd_one_of_nilpotent_root [CharZero K] {g D e : ℤ} (hg : g ≠ 0) (hcD : IsCoprime g D)
    (hce : IsCoprime g e) {Γ U z Q w₃ w : K} {a m n : ℕ} (hm : 1 ≤ m) (hU : IsIntegral ℤ U)
    (hz : IsIntegral ℤ z) (hQ : IsIntegral ℤ Q) (hw₃ : IsIntegral ℤ w₃) (hw : IsIntegral ℤ w)
    (hzn : z ^ n = g * w₃) (hDQ : (D : K) * Γ ^ a = z ^ m * Q) (hΓU : Γ * U = e - g * w) :
    g ∣ 1 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hint : ∀ t : ℤ, IsIntegral ℤ (t : K) := fun t => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := t))
  have h1 : ((D : K) * Γ ^ a) ^ n = (z ^ (m' + 1) * Q) ^ n := by rw [hDQ]
  have hpow : (Γ * U) ^ (a * n) = ((e : K) - g * w) ^ (a * n) := by rw [hΓU]
  have G := geom_sum₂_mul ((e : K) - g * w) (e : K) (a * n)
  set S : K := ∑ i ∈ Finset.range (a * n), ((e : K) - g * w) ^ i * (e : K) ^ (a * n - 1 - i)
    with hS
  have hSint : IsIntegral ℤ S :=
    IsIntegral.sum _ fun i _ => (((hint e).sub ((hint g).mul hw)).pow _).mul ((hint e).pow _)
  set T : K := w₃ * (z ^ m') ^ n * Q ^ n * U ^ (a * n) + (D : K) ^ n * w * S with hT
  have hTint : IsIntegral ℤ T :=
    ((((hw₃.mul ((hz.pow _).pow _)).mul (hQ.pow _)).mul (hU.pow _))).add
      ((((hint D).pow _).mul hw).mul hSint)
  have hNT : ((D ^ n * e ^ (a * n) : ℤ) : K) = g * T := by
    rw [hT]
    push_cast
    linear_combination (D : K) ^ n * G - (D : K) ^ n * hpow + U ^ (a * n) * h1
      + (z ^ m') ^ n * Q ^ n * U ^ (a * n) * hzn
  have hdvd := dvd_of_eq_mul_isIntegral hTint hg hNT
  have hc : IsCoprime g (D ^ n * e ^ (a * n)) := hcD.pow_right.mul_right hce.pow_right
  exact hc.dvd_of_dvd_mul_left (by simpa using hdvd)

variable {d m₁ m₂ m₃ : ℕ}

/-- **Residue place (2, 3).** If `g` divides `C(d, m₂)`, `c12·C(d, m₁)`, `C(d, m₃)` and
`c13·C(d, m₁)` and is prime to `C(d, m₁) - 1`, every solution of the normal form forces `g ∣ 1`:
modulo `g` the root `λ₂` is a unit and `β' ≡ 0`, so `γ' ≡ C(d, m₁) - 1` is a unit, the condition of
index `m₃` makes `γ' λ₃` nilpotent and the root equation at `λ₃` then reads `1 ≡ 0`. -/
theorem dvd_one_of_normalForm₂₃ [CharZero K] (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (hN : NormalForm K d m₁ m₂ m₃) {g : ℤ} (hg0 : g ≠ 0)
    (hg2 : g ∣ (d.choose (d - m₂) : ℤ))
    (hg12 : g ∣ ((d - m₁).choose (d - m₂) : ℤ) * (d.choose (d - m₁) : ℤ))
    (hg3 : g ∣ (d.choose (d - m₃) : ℤ))
    (hg13 : g ∣ ((d - m₁).choose (d - m₃) : ℤ) * (d.choose (d - m₁) : ℤ))
    (hcop : IsCoprime g ((d.choose (d - m₁) : ℤ) - 1)) : g ∣ 1 := by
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
  obtain ⟨A₁₂, hA₁₂⟩ := hg12
  obtain ⟨B, hB⟩ := hg2
  obtain ⟨C₃, hC₃⟩ := hg3
  obtain ⟨A₁₃, hA₁₃⟩ := hg13
  have hA₁₂' : (c12 : K) * c01 = g * A₁₂ := by exact_mod_cast hA₁₂
  have hB' : (c02 : K) = g * B := by exact_mod_cast hB
  have hC₃' : (c03 : K) = g * C₃ := by exact_mod_cast hC₃
  have hA₁₃' : (c13 : K) * c01 = g * A₁₃ := by exact_mod_cast hA₁₃
  set X₂ : K := (L₂ : K) * l₂ with hX₂
  set Y₂ : K := (K₂ : K) * y with hY₂
  set D : ℤ := L₂ ^ m₁ * K₂ ^ (m₁ + j) with hD
  set b₀ : K := ((A₁₂ : K) * X₂ ^ m₁ - (B : K) * (L₂ : K) ^ m₁) * Y₂ ^ (m₁ + j) with hb₀
  have hb₀int : IsIntegral ℤ b₀ :=
    ((((hint A₁₂).mul (I2.pow _))).sub ((hint B).mul ((hint L₂).pow _))).mul (J2.pow _)
  have hβ : (D : K) * β' = g * b₀ := by
    have t := hp (m₁ + j) 0
    simp only [add_zero, pow_zero] at t
    rw [hb₀, hX₂, hY₂, hD]
    push_cast
    linear_combination (-((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * β')) * t
      + ((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * y ^ (m₁ + j)) * N2a
      + ((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * y ^ (m₁ + j) * l₂ ^ m₁) * hA₁₂'
      - ((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * y ^ (m₁ + j)) * hB'
  clear_value b₀
  set c : ℤ := D * L₂ with hc
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : K, ℓ = (c : K) - g * b₀ := ⟨_, rfl⟩
  have hℓint : IsIntegral ℤ ℓ := hℓ ▸ (hint c).sub ((hint g).mul hb₀int)
  have eL : (c : K) = (D : K) * ((c01 : K) - 1) := by rw [hc, hL₂]; push_cast; ring
  have hγ : (D : K) * γ' = ℓ := by
    rw [hℓ, eL]; linear_combination (D : K) * N1 - hβ
  have E3 : ℓ * l₃ ^ (m₁ + j + k) + ((g : K) * b₀) * l₃ ^ (m₁ + j)
      + (-((D : K) * (c01 : K))) * l₃ ^ m₁ + (D : K) = 0 := by
    rw [hℓ, eL]
    linear_combination (D : K) * N3b + (l₃ ^ (m₁ + j + k) - l₃ ^ (m₁ + j)) * hβ
      - (D : K) * l₃ ^ (m₁ + j + k) * N1
  have I3 : IsIntegral ℤ (ℓ * l₃) :=
    isIntegral_mul_of_root_of_isIntegral (by omega : m₁ + j < m₁ + j + k)
      (by omega : m₁ < m₁ + j + k) hℓint ((hint g).mul hb₀int)
      ((hint D).mul (hint c01)).neg (hint D) E3
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set z : K := ℓ * l₃ with hz
  -- the condition of index `m₃` times `D ℓ^(m₃ - 1)`: `z^(m₃) ∈ g O`
  have hzn : z ^ (m₁ + j + (k' + 1)) = g * (-((D : K) * C₃ * ℓ ^ (m₁ + j + k')
      - (D : K) * A₁₃ * ℓ ^ (j + k') * z ^ m₁ + (c23 : K) * b₀ * ℓ ^ k' * z ^ (m₁ + j))) := by
    rw [hz]
    linear_combination (D : K) * ℓ ^ (m₁ + j + k') * N3a - (D : K) * ℓ ^ (m₁ + j + k') * hC₃'
      + (D : K) * ℓ ^ (j + k') * ℓ ^ m₁ * l₃ ^ m₁ * hA₁₃'
      - (c23 : K) * ℓ ^ (m₁ + j + k') * l₃ ^ (m₁ + j) * hβ
      - ℓ ^ (m₁ + j + k') * l₃ ^ (m₁ + j + (k' + 1)) * hγ
  -- the root equation at `λ₃` times `D ℓ^(m₃ - 1)`: `D ℓ^(m₃ - 1) = z^(m₁) Q`
  have hDQ : (D : K) * ℓ ^ (m₁ + j + k') = z ^ m₁ * ((D : K) * c01 * ℓ ^ (j + k')
      - (g : K) * b₀ * ℓ ^ k' * z ^ j - z ^ (j + (k' + 1))) := by
    rw [hz]
    linear_combination (D : K) * ℓ ^ (m₁ + j + k') * N3b
      - ℓ ^ (m₁ + j + k') * l₃ ^ (m₁ + j) * hβ
      - ℓ ^ (m₁ + j + k') * l₃ ^ (m₁ + j + (k' + 1)) * hγ
  have cK₂ : IsCoprime g K₂ := ⟨B, 1, by rw [hK₂, hB]; ring⟩
  have cD : IsCoprime g D := hcop.pow_right.mul_right cK₂.pow_right
  have cc : IsCoprime g c := cD.mul_right hcop
  refine dvd_one_of_nilpotent_root hg0 cD cc (U := 1) (w := b₀) h1 isIntegral_one I3 ?_ ?_
    hb₀int hzn hDQ (by rw [mul_one, hℓ])
  · exact (((hint D).mul (hint c01)).mul (hℓint.pow _)).sub
      ((((hint g).mul hb₀int).mul (hℓint.pow _)).mul (I3.pow _)) |>.sub (I3.pow _)
  · exact ((((hint D).mul (hint C₃)).mul (hℓint.pow _)).sub ((((hint D).mul (hint A₁₃)).mul
      (hℓint.pow _)).mul (I3.pow _)) |>.add ((((hint c23).mul hb₀int).mul (hℓint.pow _)).mul
      (I3.pow _))).neg

/-- **Residue place (1, 3).** If `g` divides `C(d, m₁)`, `C(d, m₃)` and `c23 = C(d - m₂, m₃ - m₂)`
and is prime to `C(d, m₂) - 1`, every solution of the normal form forces `g ∣ 1`: modulo `g` the
root `λ₂` is a unit and `γ' λ₂^(m₃) ≡ C(d, m₂) - 1` is a unit, the condition of index `m₃` makes
`γ' λ₃` nilpotent and the root equation at `λ₃` then reads `1 ≡ 0`. -/
theorem dvd_one_of_normalForm₁₃ [CharZero K] (h1 : 1 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (hN : NormalForm K d m₁ m₂ m₃) {g : ℤ} (hg0 : g ≠ 0)
    (hg1 : g ∣ (d.choose (d - m₁) : ℤ)) (hg3 : g ∣ (d.choose (d - m₃) : ℤ))
    (hg23 : g ∣ ((d - m₂).choose (d - m₃) : ℤ))
    (hcop : IsCoprime g ((d.choose (d - m₂) : ℤ) - 1)) : g ∣ 1 := by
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
  obtain ⟨A, hA⟩ := hg1
  obtain ⟨C₃, hC₃⟩ := hg3
  obtain ⟨E, hE⟩ := hg23
  have hA' : (c01 : K) = g * A := by exact_mod_cast hA
  have hC₃' : (c03 : K) = g * C₃ := by exact_mod_cast hC₃
  have hE' : (c23 : K) = g * E := by exact_mod_cast hE
  set X₂ : K := (L₂ : K) * l₂ with hX₂
  set Y₂ : K := (K₂ : K) * y with hY₂
  set D : ℤ := L₂ ^ m₁ * K₂ ^ (m₁ + j) with hD
  set b₁ : K := ((c12 : K) * c01 * X₂ ^ m₁ - (c02 : K) * (L₂ : K) ^ m₁) * Y₂ ^ (m₁ + j) with hb₁
  have hb₁int : IsIntegral ℤ b₁ :=
    (((((hint c12).mul (hint c01)).mul (I2.pow _))).sub ((hint c02).mul ((hint L₂).pow _))).mul
      (J2.pow _)
  have hβ : (D : K) * β' = b₁ := by
    have t := hp (m₁ + j) 0
    simp only [add_zero, pow_zero] at t
    rw [hb₁, hX₂, hY₂, hD]
    push_cast
    linear_combination (-((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * β')) * t
      + ((L₂ : K) ^ m₁ * (K₂ : K) ^ (m₁ + j) * y ^ (m₁ + j)) * N2a
  -- `γ' λ₂^(m₃) = (c02 - 1) - c01 (c12 - 1) λ₂^(m₁)`
  have hγ₂ : γ' * l₂ ^ (m₁ + j + k) = (c02 : K) - 1 - (c01 : K) * ((c12 : K) - 1) * l₂ ^ m₁ := by
    linear_combination N2b - N2a
  clear_value b₁
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : K, Γ = (D : K) * ((c01 : K) - 1) - b₁ := ⟨_, rfl⟩
  have hΓint : IsIntegral ℤ Γ := hΓ ▸ ((hint D).mul ((hint c01).sub isIntegral_one)).sub hb₁int
  have hγ : (D : K) * γ' = Γ := by
    rw [hΓ]; linear_combination (D : K) * N1 - hβ
  have E3 : Γ * l₃ ^ (m₁ + j + k) + b₁ * l₃ ^ (m₁ + j)
      + (-((D : K) * (c01 : K))) * l₃ ^ m₁ + (D : K) = 0 := by
    linear_combination (D : K) * N3b - l₃ ^ (m₁ + j) * hβ - l₃ ^ (m₁ + j + k) * hγ
  have I3 : IsIntegral ℤ (Γ * l₃) :=
    isIntegral_mul_of_root_of_isIntegral (by omega : m₁ + j < m₁ + j + k)
      (by omega : m₁ < m₁ + j + k) hΓint hb₁int ((hint D).mul (hint c01)).neg (hint D) E3
  -- `Γ X₂^(m₃) = e - g w`
  have hΓU : Γ * X₂ ^ (m₁ + j + k) = ((D * L₂ ^ (m₁ + j + k) * (c02 - 1) : ℤ) : K)
      - g * ((A : K) * ((c12 : K) - 1) * D * (L₂ : K) ^ (j + k) * X₂ ^ m₁) := by
    rw [hX₂]
    push_cast
    linear_combination (-(L₂ : K) ^ (m₁ + j + k) * l₂ ^ (m₁ + j + k)) * hγ
      + (D : K) * (L₂ : K) ^ (m₁ + j + k) * hγ₂
      - (D : K) * (L₂ : K) ^ (m₁ + j + k) * ((c12 : K) - 1) * l₂ ^ m₁ * hA'
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set z : K := Γ * l₃ with hz
  have hzn : z ^ (m₁ + j + (k' + 1)) = g * (-((D : K) * C₃ * Γ ^ (m₁ + j + k')
      - (D : K) * c13 * A * Γ ^ (j + k') * z ^ m₁ + E * b₁ * Γ ^ k' * z ^ (m₁ + j))) := by
    rw [hz]
    linear_combination (D : K) * Γ ^ (m₁ + j + k') * N3a - (D : K) * Γ ^ (m₁ + j + k') * hC₃'
      + (D : K) * (c13 : K) * Γ ^ (j + k') * Γ ^ m₁ * l₃ ^ m₁ * hA'
      - b₁ * Γ ^ (m₁ + j + k') * l₃ ^ (m₁ + j) * hE'
      - (c23 : K) * Γ ^ (m₁ + j + k') * l₃ ^ (m₁ + j) * hβ
      - Γ ^ (m₁ + j + k') * l₃ ^ (m₁ + j + (k' + 1)) * hγ
  have hDQ : (D : K) * Γ ^ (m₁ + j + k') = z ^ m₁ * ((D : K) * c01 * Γ ^ (j + k')
      - b₁ * Γ ^ k' * z ^ j - z ^ (j + (k' + 1))) := by
    rw [hz]
    linear_combination (D : K) * Γ ^ (m₁ + j + k') * N3b
      - Γ ^ (m₁ + j + k') * l₃ ^ (m₁ + j) * hβ
      - Γ ^ (m₁ + j + k') * l₃ ^ (m₁ + j + (k' + 1)) * hγ
  have cL₂ : IsCoprime g L₂ := ⟨A, -1, by rw [hL₂, hA]; ring⟩
  have cK₂ : IsCoprime g K₂ := by
    have : K₂ = -((c02 : ℤ) - 1) := by rw [hK₂]; ring
    rw [this]; exact hcop.neg_right
  have cD : IsCoprime g D := cL₂.pow_right.mul_right cK₂.pow_right
  have ce : IsCoprime g (D * L₂ ^ (m₁ + j + (k' + 1)) * (c02 - 1)) :=
    (cD.mul_right cL₂.pow_right).mul_right hcop
  refine dvd_one_of_nilpotent_root hg0 cD ce h1 (I2.pow _) I3 ?_ ?_ ?_ hzn hDQ hΓU
  · exact (((hint D).mul (hint c01)).mul (hΓint.pow _)).sub
      (((hb₁int.mul (hΓint.pow _)).mul (I3.pow _))) |>.sub (I3.pow _)
  · exact ((((hint D).mul (hint C₃)).mul (hΓint.pow _)).sub (((((hint D).mul (hint c13)).mul
      (hint A)).mul (hΓint.pow _)).mul (I3.pow _)) |>.add ((((hint E).mul hb₁int).mul
      (hΓint.pow _)).mul (I3.pow _))).neg
  · exact (((((hint A).mul ((hint c12).sub isIntegral_one)).mul (hint D)).mul
      ((hint L₂).pow _)).mul (I2.pow _))

/-- Stratum form of the residue place (2, 3) at a prime `p`. -/
theorem not_hasCA_of_residue₂₃ [CharZero K] {a b c : K} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {p : ℕ}
    (hp : p.Prime) (hg2 : (p : ℤ) ∣ (d.choose (d - m₂) : ℤ))
    (hg12 : (p : ℤ) ∣ ((d - m₁).choose (d - m₂) : ℤ) * (d.choose (d - m₁) : ℤ))
    (hg3 : (p : ℤ) ∣ (d.choose (d - m₃) : ℤ))
    (hg13 : (p : ℤ) ∣ ((d - m₁).choose (d - m₃) : ℤ) * (d.choose (d - m₁) : ℤ))
    (hcop : ¬ (p : ℤ) ∣ (d.choose (d - m₁) : ℤ) - 1) :
    ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) := fun hCA => by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have := dvd_one_of_normalForm₂₃ (by omega) h12 h23
    (normalForm_of_hasCA h1 h12 h23 h3 ha hb hc hCA) (by exact_mod_cast hp.ne_zero) hg2 hg12
    hg3 hg13 ((Prime.coprime_iff_not_dvd hpz).2 hcop)
  exact hpz.not_isUnit (isUnit_of_dvd_one this)

/-- Stratum form of the residue place (1, 3) at a prime `p`. -/
theorem not_hasCA_of_residue₁₃ [CharZero K] {a b c : K} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {p : ℕ}
    (hp : p.Prime) (hg1 : (p : ℤ) ∣ (d.choose (d - m₁) : ℤ))
    (hg3 : (p : ℤ) ∣ (d.choose (d - m₃) : ℤ))
    (hg23 : (p : ℤ) ∣ ((d - m₂).choose (d - m₃) : ℤ))
    (hcop : ¬ (p : ℤ) ∣ (d.choose (d - m₂) : ℤ) - 1) :
    ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) := fun hCA => by
  have hpz := Nat.prime_iff_prime_int.mp hp
  have := dvd_one_of_normalForm₁₃ (by omega) h12 h23
    (normalForm_of_hasCA h1 h12 h23 h3 ha hb hc hCA) (by exact_mod_cast hp.ne_zero) hg1 hg3
    hg23 ((Prime.coprime_iff_not_dvd hpz).2 hcop)
  exact hpz.not_isUnit (isUnit_of_dvd_one this)

end CasasAlveroThreeTerm
