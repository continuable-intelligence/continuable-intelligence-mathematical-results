import CasasAlveroThreeTerm.SilentSupports

set_option autoImplicit false

/-!
# A second-approximation place on the silent supports `F1` and `F2`

On `F1(q) = (2q, 2, q, 2q - 1)` and `F2(q) = (2q, q, 2q - 2, 2q - 1)`, `q` odd, every
solution of the normal form forces the full congruence `C(2q, q) ≡ 1 (mod q)`
(`dvd_choose_sub_one_of_normalForm_F₁`, `dvd_choose_sub_one_of_normalForm_F₂`), while the places
P', (2, 3), (1, 3) of `CoverAt` see only `C(2q, q) ≡ 1 (mod p)` for each prime `p ∣ q`
(`coverAt_family₁_iff`, `coverAt_family₂_iff`). The proof is integrality over `ℤ` with
denominators prime to `q`, as in `StrongPrime.lean`.

`F1`, `N = C(2q, q)`, `A = q (2q - 1)`, `C = q (q - 1) / 2`, `q = 2r + 1`: the normal form gives
`β' λ₂^q = N (C λ₂² - 1)`, `γ' λ₂^(2q-1) = (N - 1) + (A - N C) λ₂²`,
`2r β' λ₃^q = (2q - 3) A λ₃² - (2q - 1)`, `2r γ' λ₃^(2q-1) = q - (q - 2) A λ₃²`. With
`ρ = λ₂ / λ₃` the first and third give `E ρ^q = 2r N (1 - C λ₂²)`, `E = (2q - 1) - (2q - 3) A λ₃²`,
`E ≡ 2q - 1 (mod q)`, so `E ρ` is integral up to integers prime to `q`; the second and fourth give
`2r (N - 1) = q ((1 - (q - 2)(2q - 1) λ₃²) ρ^(2q-1) + 2r (N r - (2q - 1)) λ₂²)`. `(A - 1) λ₂` and
`2r (A - 1) λ₃` are integral (the fixed polynomials `Φ₂ / λ^q`, `Φ₃ / λ^q`).

`F2`: with `y_k = λ_k⁻¹`, `β' = q (r N y₂^(q-2) - (2q - 1) y₂^(2q-2))` and
`(q - 2) β' y₃ + (q - 1) γ' = q y₃^(2q-1)`, so `(q - 1)(N - 1) = (q - 1)(β' + γ')` is `q` times an
element integral up to integers prime to `q` (`(1 - A) y₂` and `-2(q - 1) y₃` are integral).

Consequence: the silent set shrinks from `SilentF` to `StrongSilentF`
(`q ∣ C(2q, q) - 1`), and `statement_of_binomialCover''` reduces `Statement` to `BinomialCover'`
and the unsolvability of the normal form at `StrongSilentF` only.
-/

namespace CasasAlveroThreeTerm

variable {K : Type} [Field K]

lemma choose_four_mul_add_two_two (r : ℕ) :
    (4 * r + 2).choose (4 * r) = (2 * r + 1) * (4 * r + 1) := by
  rw [Nat.choose_symm_of_eq_add (show 4 * r + 2 = 4 * r + 2 from rfl), Nat.choose_two_right,
    show 4 * r + 2 - 1 = 4 * r + 1 by omega,
    show (4 * r + 2) * (4 * r + 1) = 2 * ((2 * r + 1) * (4 * r + 1)) by ring,
    Nat.mul_div_cancel_left _ two_pos]

lemma choose_two_mul_add_one_two (r : ℕ) : (2 * r + 1).choose 2 = (2 * r + 1) * r := by
  rw [Nat.choose_two_right, show 2 * r + 1 - 1 = 2 * r by omega,
    show (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) by ring, Nat.mul_div_cancel_left _ two_pos]

lemma choose_four_mul_add_two_two' (r : ℕ) :
    (4 * r + 2).choose 2 = (2 * r + 1) * (4 * r + 1) := by
  rw [← choose_four_mul_add_two_two,
    Nat.choose_symm_of_eq_add (show 4 * r + 2 = 4 * r + 2 from rfl)]

lemma choose_mul_F₁ {r : ℕ} (hr : 1 ≤ r) :
    (4 * r).choose (2 * r + 1) * ((2 * r + 1) * (4 * r + 1))
      = (4 * r + 2).choose (2 * r + 1) * ((2 * r + 1) * r) := by
  have h := Nat.choose_mul (n := 4 * r + 2) (k := 2 * r + 1) (s := 2) (by omega)
  have h2 := choose_two_mul_add_one_two r
  have h3 := choose_four_mul_add_two_two' r
  have h4 : (4 * r + 2 - 2).choose (2 * r + 1 - 2) = (4 * r).choose (2 * r + 1) := by
    rw [show 4 * r + 2 - 2 = 4 * r by omega, show 2 * r + 1 - 2 = 4 * r - (2 * r + 1) by omega,
      Nat.choose_symm (by omega)]
  rw [h2, h3, h4] at h
  rw [h]; ring

theorem dvd_choose_sub_one_of_normalForm_F₁_aux [CharZero K] {r : ℕ} (hr : 1 ≤ r)
    (hN : NormalForm K (4 * r + 2) 2 (2 * r + 1) (4 * r + 1)) :
    (2 * (r : ℤ) + 1) ∣ ((4 * r + 2).choose (2 * r + 1) : ℤ) - 1 := by
  obtain ⟨β', γ', l₂, l₃, -, -, hl₂, hl₃, N1, N2a, N2b, N3a, N3b⟩ := hN
  simp only [show 4 * r + 2 - 2 = 4 * r by omega, show 4 * r + 2 - (2 * r + 1) = 2 * r + 1 by omega,
    show 4 * r + 2 - (4 * r + 1) = 1 by omega, Nat.choose_one_right,
    choose_four_mul_add_two_two] at N1 N2a N2b N3a N3b
  have hc12 := choose_mul_F₁ hr
  obtain ⟨c12, hc⟩ : ∃ c12 : ℕ, (4 * r).choose (2 * r + 1) = c12 := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, (4 * r + 2).choose (2 * r + 1) = N := ⟨_, rfl⟩
  rw [hc, hNd] at hc12
  rw [hc, hNd] at N2a
  rw [hNd]
  have hc12K : (c12 : K) * ((2 * r + 1) * (4 * r + 1)) = N * ((2 * r + 1) * r) := by
    exact_mod_cast hc12
  push_cast at N1 N2a N2b N3a N3b
  -- notation: `A = q (4r + 1)`, `C = q r`, `q = 2r + 1`
  have S1 : β' * l₂ ^ (2 * r + 1) = N * ((2 * r + 1) * r) * l₂ ^ 2 - N := by
    linear_combination N2a + l₂ ^ 2 * hc12K
  have S2 : γ' * l₂ ^ (4 * r + 1) = ((N : K) - 1)
      + ((2 * r + 1) * (4 * r + 1) - N * ((2 * r + 1) * r)) * l₂ ^ 2 := by
    linear_combination N2b - N2a - l₂ ^ 2 * hc12K
  have T1 : 2 * (r : K) * β' * l₃ ^ (2 * r + 1)
      = (4 * r - 1) * ((2 * r + 1) * (4 * r + 1)) * l₃ ^ 2 - (4 * r + 1) := by
    linear_combination N3a - N3b
  have T2 : 2 * (r : K) * γ' * l₃ ^ (4 * r + 1)
      = (2 * r + 1) - (2 * r - 1) * ((2 * r + 1) * (4 * r + 1)) * l₃ ^ 2 := by
    linear_combination (2 * (r : K) + 1) * N3b - N3a
  have hint : ∀ z : ℤ, IsIntegral ℤ (z : K) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := z))
  -- `L₂ λ₂` and `L₃ λ₃` are integral, `L₂ = A - 1`, `L₃ = 2r (A - 1)`
  have P2 : ((((2 * r + 1) * (4 * r + 1) - 1 : ℤ)) : K) * l₂ ^ (4 * r + 1)
      + ((-((N : ℤ) * ((2 * r + 1) * r)) : ℤ) : K) * l₂ ^ (2 * r + 2)
      + ((N : ℤ) : K) * l₂ ^ (2 * r)
      + (((N : ℤ) * ((2 * r + 1) * r) - (2 * r + 1) * (4 * r + 1) : ℤ) : K) * l₂ ^ 2
      + ((1 - (N : ℤ) : ℤ) : K) = 0 := by
    push_cast
    linear_combination -(l₂ ^ (4 * r + 1)) * N1 + l₂ ^ (2 * r) * S1 + S2
  have P3 : (((2 * r) * ((2 * r + 1) * (4 * r + 1) - 1) : ℤ) : K) * l₃ ^ (4 * r + 1)
      + ((-((4 * r - 1) * ((2 * r + 1) * (4 * r + 1))) : ℤ) : K) * l₃ ^ (2 * r + 2)
      + ((4 * r + 1 : ℤ) : K) * l₃ ^ (2 * r)
      + (((2 * r - 1) * ((2 * r + 1) * (4 * r + 1)) : ℤ) : K) * l₃ ^ 2
      + ((-(2 * r + 1) : ℤ) : K) = 0 := by
    push_cast
    linear_combination -(2 * (r : K) * l₃ ^ (4 * r + 1)) * N1 + l₃ ^ (2 * r) * T1 + T2
  have I2 := isIntegral_mul_of_root (by omega : 2 * r + 2 < 4 * r + 1)
    (by omega : 2 * r < 4 * r + 1) (by omega : 2 < 4 * r + 1) P2
  have I3 := isIntegral_mul_of_root (by omega : 2 * r + 2 < 4 * r + 1)
    (by omega : 2 * r < 4 * r + 1) (by omega : 2 < 4 * r + 1) P3
  -- the ratio `ρ = λ₂ / λ₃`
  obtain ⟨ρ, rfl⟩ : ∃ ρ : K, l₂ = l₃ * ρ := ⟨l₂ * l₃⁻¹, by field_simp⟩
  have COMP : l₃ ^ (2 * r + 1) * (2 * (r : K) * (N * (1 - (2 * r + 1) * r * (l₃ * ρ) ^ 2))
      - ((4 * r + 1) - (4 * r - 1) * ((2 * r + 1) * (4 * r + 1)) * l₃ ^ 2) * ρ ^ (2 * r + 1))
      = 0 := by
    linear_combination 2 * (r : K) * l₃ ^ (2 * r + 1) * S1 - (l₃ * ρ) ^ (2 * r + 1) * T1
  have COMP' := (mul_eq_zero.1 COMP).resolve_left (pow_ne_zero _ hl₃)
  -- integers: `L₂ = A - 1`, `L₃ = 2r L₂`, `e₀ = L₂² L₃² (4r + 1)`
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℤ, L₂ = (2 * r + 1) * (4 * r + 1) - 1 := ⟨_, rfl⟩
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : ℤ, L₃ = 2 * r * L₂ := ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℤ, e₀ = L₂ ^ 2 * L₃ ^ 2 * (4 * r + 1) := ⟨_, rfl⟩
  rw [← hL₂] at I2
  rw [show (2 * (r : ℤ)) * ((2 * r + 1) * (4 * r + 1) - 1) = L₃ by rw [hL₃, hL₂]] at I3
  have eL₂ : (L₂ : K) = (2 * r + 1) * (4 * r + 1) - 1 := by rw [hL₂]; push_cast; ring
  have eL₃ : (L₃ : K) = 2 * r * L₂ := by rw [hL₃]; push_cast; ring
  have ee₀ : (e₀ : K) = L₂ ^ 2 * L₃ ^ 2 * (4 * r + 1) := by rw [he₀]; push_cast; ring
  -- `Ẽ = L₂² L₃² E = e₀ - q w`, `w` integral
  obtain ⟨w, hw⟩ : ∃ w : K, w = (((4 * r - 1) * (4 * r + 1) * L₂ ^ 2 : ℤ) : K)
      * ((L₃ : K) * l₃) ^ 2 := ⟨_, rfl⟩
  have hwint : IsIntegral ℤ w := hw ▸ (hint _).mul (I3.pow 2)
  obtain ⟨Et, hEt⟩ : ∃ Et : K, Et = (e₀ : K) - ((2 * r + 1 : ℤ) : K) * w := ⟨_, rfl⟩
  have hEtint : IsIntegral ℤ Et := hEt ▸ (hint _).sub ((hint _).mul hwint)
  obtain ⟨Ft, hFt⟩ : ∃ Ft : K, Ft = ((2 * r * L₃ ^ 2 * N * L₂ ^ 2 : ℤ) : K)
      - ((2 * r * L₃ ^ 2 * N * ((2 * r + 1) * r) : ℤ) : K) * ((L₂ : K) * (l₃ * ρ)) ^ 2 :=
    ⟨_, rfl⟩
  have hFtint : IsIntegral ℤ Ft := hFt ▸ (hint _).sub ((hint _).mul (I2.pow 2))
  have hEF : Et * ρ ^ (2 * r + 1) + 0 * ρ ^ 0 + 0 * ρ ^ 0 + (-Ft) = 0 := by
    rw [hEt, hFt, hw, ee₀]
    push_cast
    rw [eL₃]
    linear_combination (-((L₂ : K) ^ 2 * (2 * r * L₂) ^ 2)) * COMP'
  have IEρ : IsIntegral ℤ (Et * ρ) :=
    isIntegral_mul_of_root_of_isIntegral (by omega : 0 < 2 * r + 1) (by omega : 0 < 2 * r + 1)
      hEtint isIntegral_zero isIntegral_zero hFtint.neg hEF
  -- `2r (N - 1) = q ((1 - c₁ λ₃²) ρ^(2q-1) + 2r h λ₂²)`
  have D : 2 * (r : K) * ((N : K) - 1) = (2 * r + 1) * ((1 - (2 * r - 1) * (4 * r + 1) * l₃ ^ 2)
      * ρ ^ (4 * r + 1) + 2 * r * (N * r - (4 * r + 1)) * (l₃ * ρ) ^ 2) := by
    linear_combination ρ ^ (4 * r + 1) * T2 - 2 * (r : K) * S2
  -- `2r L₂² L₃² Ẽ^(2q-1) (N - 1) = q T₁`, `T₁` integral
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : K, T₁ = ((L₂ ^ 2 : ℤ) : K) * (((L₃ ^ 2 : ℤ) : K)
      - (((2 * r - 1) * (4 * r + 1) : ℤ) : K) * ((L₃ : K) * l₃) ^ 2) * (Et * ρ) ^ (4 * r + 1)
      + ((2 * r * L₃ ^ 2 * (N * r - (4 * r + 1)) : ℤ) : K) * Et ^ (4 * r + 1)
        * ((L₂ : K) * (l₃ * ρ)) ^ 2 := ⟨_, rfl⟩
  have hT₁int : IsIntegral ℤ T₁ := by
    rw [hT₁]
    exact (((hint _).mul ((hint _).sub ((hint _).mul (I3.pow 2)))).mul (IEρ.pow _)).add
      (((hint _).mul (hEtint.pow _)).mul (I2.pow 2))
  have key : ((2 * r * L₂ ^ 2 * L₃ ^ 2 : ℤ) : K) * Et ^ (4 * r + 1) * ((N : K) - 1)
      = ((2 * r + 1 : ℤ) : K) * T₁ := by
    rw [hT₁]
    push_cast
    linear_combination ((L₂ : K) ^ 2 * (L₃ : K) ^ 2 * Et ^ (4 * r + 1)) * D
  -- `Ẽ ≡ e₀ (mod q)`
  obtain ⟨S, hS⟩ : ∃ S : K, S = ∑ i ∈ Finset.range (4 * r + 1), Et ^ i * (e₀ : K) ^ (4 * r - i) :=
    ⟨_, rfl⟩
  have hSint : IsIntegral ℤ S :=
    hS ▸ IsIntegral.sum _ fun i _ => (hEtint.pow _).mul ((hint e₀).pow _)
  have hgeom := geom_sum₂_mul Et (e₀ : K) (4 * r + 1)
  simp only [Nat.add_sub_cancel] at hgeom
  rw [← hS] at hgeom
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = 2 * r * L₂ ^ 2 * L₃ ^ 2 * e₀ ^ (4 * r + 1) := ⟨_, rfl⟩
  have hZ : ((((N : ℤ) - 1) * M : ℤ) : K) = ((2 * r + 1 : ℤ) : K)
      * (T₁ + ((2 * r * L₂ ^ 2 * L₃ ^ 2 * ((N : ℤ) - 1) : ℤ) : K) * w * S) := by
    rw [hM]
    have h5 : Et - (e₀ : K) = -(((2 * r + 1 : ℤ) : K) * w) := by rw [hEt]; ring
    rw [h5] at hgeom
    push_cast at key hgeom ⊢
    linear_combination key + (2 * (r : K) * (L₂ : K) ^ 2 * (L₃ : K) ^ 2 * ((N : K) - 1)) * hgeom
  have hq0 : (2 * (r : ℤ) + 1) ≠ 0 := by omega
  have hdvd := dvd_of_eq_mul_isIntegral
    ((hT₁int.add (((hint _).mul hwint).mul hSint))) hq0 hZ
  have cr : IsCoprime (2 * (r : ℤ) + 1) (2 * r) := ⟨1, -1, by ring⟩
  have cL₂ : IsCoprime (2 * (r : ℤ) + 1) L₂ := ⟨4 * r + 1, -1, by rw [hL₂]; ring⟩
  have c4 : IsCoprime (2 * (r : ℤ) + 1) (4 * r + 1) := ⟨2, -1, by ring⟩
  have cL₃ : IsCoprime (2 * (r : ℤ) + 1) L₃ := hL₃ ▸ cr.mul_right cL₂
  have ce₀ : IsCoprime (2 * (r : ℤ) + 1) e₀ :=
    he₀ ▸ (cL₂.pow_right.mul_right cL₃.pow_right).mul_right c4
  have cM : IsCoprime (2 * (r : ℤ) + 1) M :=
    hM ▸ ((cr.mul_right cL₂.pow_right).mul_right cL₃.pow_right).mul_right ce₀.pow_right
  exact cM.dvd_of_dvd_mul_right hdvd

/-- `l^a y^(a+b) = y^b` when `l y = 1`. -/
lemma pow_mul_pow_add_of_mul_eq_one {l y : K} (h : l * y = 1) (a b : ℕ) :
    l ^ a * y ^ (a + b) = y ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

theorem dvd_choose_sub_one_of_normalForm_F₂_aux [CharZero K] {r : ℕ} (hr : 1 ≤ r)
    (hN : NormalForm K (4 * r + 2) (2 * r + 1) (4 * r) (4 * r + 1)) :
    (2 * (r : ℤ) + 1) ∣ ((4 * r + 2).choose (2 * r + 1) : ℤ) - 1 := by
  obtain ⟨β', γ', l₂, l₃, -, -, hl₂, hl₃, N1, N2a, N2b, N3a, N3b⟩ := hN
  simp only [show 4 * r + 2 - 4 * r = 2 by omega, show 4 * r + 2 - (2 * r + 1) = 2 * r + 1 by omega,
    show 4 * r + 2 - (4 * r + 1) = 1 by omega, Nat.choose_one_right,
    choose_four_mul_add_two_two', choose_two_mul_add_one_two] at N1 N2a N2b N3a N3b
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, (4 * r + 2).choose (2 * r + 1) = N := ⟨_, rfl⟩
  rw [hNd] at N1 N2a N2b N3a N3b
  rw [hNd]
  push_cast at N1 N2a N2b N3a N3b
  have hint : ∀ z : ℤ, IsIntegral ℤ (z : K) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := z))
  -- pass to `y_k = λ_k⁻¹`
  obtain ⟨y₂, h₂⟩ : ∃ y : K, l₂ * y = 1 := ⟨l₂⁻¹, mul_inv_cancel₀ hl₂⟩
  obtain ⟨y₃, h₃⟩ : ∃ y : K, l₃ * y = 1 := ⟨l₃⁻¹, mul_inv_cancel₀ hl₃⟩
  have a1 := pow_mul_pow_add_of_mul_eq_one h₂ (2 * r + 1) (2 * r - 1)
  have a2 := pow_mul_pow_add_of_mul_eq_one h₂ (4 * r) 0
  have a3 := pow_mul_pow_add_of_mul_eq_one h₂ (2 * r + 1) (2 * r)
  have a4 := pow_mul_pow_add_of_mul_eq_one h₂ (4 * r) 1
  have a5 := pow_mul_pow_add_of_mul_eq_one h₂ (4 * r + 1) 0
  have b1 := pow_mul_pow_add_of_mul_eq_one h₃ (2 * r + 1) (2 * r - 1)
  have b2 := pow_mul_pow_add_of_mul_eq_one h₃ (4 * r) 0
  have b3 := pow_mul_pow_add_of_mul_eq_one h₃ (2 * r + 1) (2 * r)
  have b4 := pow_mul_pow_add_of_mul_eq_one h₃ (4 * r) 1
  have b5 := pow_mul_pow_add_of_mul_eq_one h₃ (4 * r + 1) 0
  rw [show 2 * r + 1 + (2 * r - 1) = 4 * r by omega] at a1 b1
  rw [show 2 * r + 1 + 2 * r = 4 * r + 1 by omega] at a3 b3
  simp only [add_zero, pow_zero, pow_one] at a2 a4 a5 b2 b4 b5
  have c2 : y₂ ^ (2 * r - 1) * y₂ = y₂ ^ (2 * r) := by
    rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]
  have c3 : y₃ ^ (2 * r - 1) * y₃ = y₃ ^ (2 * r) := by
    rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]
  -- `β' = q B₀`, `B₀ = r N y₂^(2r-1) - (4r+1) y₂^(4r)`
  have R1 : β' = (2 * r + 1) * (r * N * y₂ ^ (2 * r - 1) - (4 * r + 1) * y₂ ^ (4 * r)) := by
    linear_combination y₂ ^ (4 * r) * N2a + ((2 * r + 1) * r * N : K) * a1 - β' * a2
  -- the reversed fixed polynomials: `(1 - A) y₂` and `-4r y₃` are integral
  have Q2 : ((1 - (2 * r + 1) * (4 * r + 1) : ℤ) : K) * y₂ ^ (4 * r + 1)
      + (((2 * r + 1) * (4 * r + 1) : ℤ) : K) * y₂ ^ (4 * r)
      + ((-((N : ℤ) * (1 - (2 * r + 1) * r)) : ℤ) : K) * y₂ ^ (2 * r)
      + ((-((2 * r + 1) * r * (N : ℤ))) : ℤ) * y₂ ^ (2 * r - 1) + (((N : ℤ) - 1 : ℤ) : K) = 0 := by
    push_cast
    linear_combination y₂ ^ (4 * r + 1) * N2b + N * a3 - β' * a4 - γ' * a5
      + (1 - y₂) * R1 - N1 - (2 * r + 1) * r * N * c2
  have Y3 : (2 * r - 1) * β' * y₃ + 2 * r * γ' = (2 * r + 1) * y₃ ^ (4 * r + 1) := by
    linear_combination
      y₃ ^ (4 * r + 1) * ((2 * (r : K) - 1) * (N3a - N3b) - 2 * r * (N3a - 2 * N3b))
      - (2 * (r : K) - 1) * β' * b4 - 2 * r * γ' * b5
  have R3 : β' = 2 * r * N * y₃ ^ (2 * r - 1) - (4 * r + 1) * y₃ ^ (4 * r) := by
    linear_combination y₃ ^ (4 * r) * (N3a - N3b) + (2 * r * N : K) * b1 - β' * b2
  have Q3 : ((-(4 * r) : ℤ) : K) * y₃ ^ (4 * r + 1) + ((4 * r + 1 : ℤ) : K) * y₃ ^ (4 * r)
      + (((2 * r - 1) * (N : ℤ)) : ℤ) * y₃ ^ (2 * r)
      + ((-(2 * r * (N : ℤ))) : ℤ) * y₃ ^ (2 * r - 1) + (((N : ℤ) - 1 : ℤ) : K) = 0 := by
    push_cast
    linear_combination y₃ ^ (4 * r + 1) * N3b + N * b3 - β' * b4 - γ' * b5
      + (1 - y₃) * R3 - N1 - 2 * r * N * c3
  have I2 := isIntegral_mul_of_root (by omega : 4 * r < 4 * r + 1) (by omega : 2 * r < 4 * r + 1)
    (by omega : 2 * r - 1 < 4 * r + 1) Q2
  have I3 := isIntegral_mul_of_root (by omega : 4 * r < 4 * r + 1) (by omega : 2 * r < 4 * r + 1)
    (by omega : 2 * r - 1 < 4 * r + 1) Q3
  have D : 2 * (r : K) * ((N : K) - 1) = (2 * r + 1) * (2 * r * (r * N * y₂ ^ (2 * r - 1)
      - (4 * r + 1) * y₂ ^ (4 * r)) + y₃ ^ (4 * r + 1)
      - (2 * r - 1) * y₃ * (r * N * y₂ ^ (2 * r - 1) - (4 * r + 1) * y₂ ^ (4 * r))) := by
    linear_combination -2 * (r : K) * N1 + (2 * r - (2 * r - 1) * y₃) * R1 + Y3
  obtain ⟨Lu, hLu⟩ : ∃ Lu : ℤ, Lu = 1 - (2 * r + 1) * (4 * r + 1) := ⟨_, rfl⟩
  obtain ⟨Lv, hLv⟩ : ∃ Lv : ℤ, Lv = -(4 * r) := ⟨_, rfl⟩
  rw [← hLu] at I2
  rw [← hLv] at I3
  have eLu : (Lu : K) ^ (4 * r) = (Lu : K) ^ (2 * r + 1) * (Lu : K) ^ (2 * r - 1) := by
    rw [← pow_add, show 2 * r + 1 + (2 * r - 1) = 4 * r by omega]
  obtain ⟨Bt, hBt⟩ : ∃ Bt : K,
      Bt = ((r * N * Lu ^ (2 * r + 1) : ℤ) : K) * ((Lu : K) * y₂) ^ (2 * r - 1)
      - ((4 * r + 1 : ℤ) : K) * ((Lu : K) * y₂) ^ (4 * r) := ⟨_, rfl⟩
  have hBtint : IsIntegral ℤ Bt :=
    hBt ▸ ((hint _).mul (I2.pow _)).sub ((hint _).mul (I2.pow _))
  obtain ⟨T, hT⟩ : ∃ T : K, T = ((2 * r * Lv ^ (4 * r + 1) : ℤ) : K) * Bt
      + ((Lu ^ (4 * r) : ℤ) : K) * ((Lv : K) * y₃) ^ (4 * r + 1)
      - (((2 * r - 1) * Lv ^ (4 * r) : ℤ) : K) * ((Lv : K) * y₃) * Bt := ⟨_, rfl⟩
  have hTint : IsIntegral ℤ T := hT ▸ (((hint _).mul hBtint).add ((hint _).mul (I3.pow _))).sub
    (((hint _).mul I3).mul hBtint)
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = 2 * r * Lu ^ (4 * r) * Lv ^ (4 * r + 1) := ⟨_, rfl⟩
  have hZ : ((((N : ℤ) - 1) * M : ℤ) : K) = ((2 * r + 1 : ℤ) : K) * T := by
    rw [hM, hT, hBt]
    push_cast
    linear_combination ((Lu : K) ^ (4 * r) * (Lv : K) ^ (4 * r + 1)) * D
      + (2 * r + 1) * (2 * r * (Lv : K) ^ (4 * r + 1) - (2 * r - 1) * (Lv : K) ^ (4 * r + 1) * y₃)
        * r * N * y₂ ^ (2 * r - 1) * eLu
  have hq0 : (2 * (r : ℤ) + 1) ≠ 0 := by omega
  have hdvd := dvd_of_eq_mul_isIntegral hTint hq0 hZ
  have cr : IsCoprime (2 * (r : ℤ) + 1) (2 * r) := ⟨1, -1, by ring⟩
  have c2 : IsCoprime (2 * (r : ℤ) + 1) 2 := ⟨1, -r, by ring⟩
  have cLu : IsCoprime (2 * (r : ℤ) + 1) Lu := ⟨4 * r + 1, 1, by rw [hLu]; ring⟩
  have cLv : IsCoprime (2 * (r : ℤ) + 1) Lv := by
    rw [hLv, show (4 * (r : ℤ)) = 2 * (2 * r) by ring]
    exact (c2.mul_right cr).neg_right
  have cM : IsCoprime (2 * (r : ℤ) + 1) M :=
    hM ▸ (cr.mul_right cLu.pow_right).mul_right cLv.pow_right
  exact cM.dvd_of_dvd_mul_right hdvd

/-- **Second-approximation place on `F1`.** For odd `q ≥ 3`, a solution of the normal form of
`F1(q) = (2q, 2, q, 2q - 1)` forces `q ∣ C(2q, q) - 1`. -/
theorem dvd_choose_sub_one_of_normalForm_F₁ [CharZero K] {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hN : NormalForm K (2 * q) 2 q (2 * q - 1)) : (q : ℤ) ∣ ((2 * q).choose q : ℤ) - 1 := by
  obtain ⟨r, rfl⟩ := hodd
  rw [show 2 * (2 * r + 1) = 4 * r + 2 by ring, show 4 * r + 2 - 1 = 4 * r + 1 by omega] at hN
  rw [show 2 * (2 * r + 1) = 4 * r + 2 by ring]
  push_cast
  exact dvd_choose_sub_one_of_normalForm_F₁_aux (by omega) hN

/-- **Second-approximation place on `F2`.** For odd `q ≥ 3`, a solution of the normal form of
`F2(q) = (2q, q, 2q - 2, 2q - 1)` forces `q ∣ C(2q, q) - 1`. -/
theorem dvd_choose_sub_one_of_normalForm_F₂ [CharZero K] {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hN : NormalForm K (2 * q) q (2 * q - 2) (2 * q - 1)) :
    (q : ℤ) ∣ ((2 * q).choose q : ℤ) - 1 := by
  obtain ⟨r, rfl⟩ := hodd
  rw [show 2 * (2 * r + 1) = 4 * r + 2 by ring, show 4 * r + 2 - 1 = 4 * r + 1 by omega,
    show 4 * r + 2 - 2 = 4 * r by omega] at hN
  rw [show 2 * (2 * r + 1) = 4 * r + 2 by ring]
  push_cast
  exact dvd_choose_sub_one_of_normalForm_F₂_aux (by omega) hN

/-- The strongly silent set: odd `q ≥ 3` with `C(2q, q) ≡ 1 (mod q)`. -/
def StrongSilentF (q : ℕ) : Prop :=
  Odd q ∧ 3 ≤ q ∧ (q : ℤ) ∣ ((2 * q).choose q : ℤ) - 1

/-- The strongly silent set lies in the silent set. -/
theorem silentF_of_strongSilentF {q : ℕ} (h : StrongSilentF q) : SilentF q :=
  ⟨h.1, h.2.1, fun _ _ hpq => (Int.natCast_dvd_natCast.2 hpq).trans h.2.2⟩

/-- `NF_F1` reduces to the strongly silent `q`. -/
theorem noNormalFormF₁_of_strong
    (h : ∀ q : ℕ, StrongSilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ¬ NormalForm K (2 * q) 2 q (2 * q - 1)) : NoNormalFormF₁ :=
  fun q hq K _ _ _ hN =>
    h q ⟨hq.1, hq.2.1, dvd_choose_sub_one_of_normalForm_F₁ hq.2.1 hq.1 hN⟩ K hN

/-- `NF_F2` reduces to the strongly silent `q`. -/
theorem noNormalFormF₂_of_strong
    (h : ∀ q : ℕ, StrongSilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ¬ NormalForm K (2 * q) q (2 * q - 2) (2 * q - 1)) : NoNormalFormF₂ :=
  fun q hq K _ _ _ hN =>
    h q ⟨hq.1, hq.2.1, dvd_choose_sub_one_of_normalForm_F₂ hq.2.1 hq.1 hN⟩ K hN

/-- **Reduction after the second approximation.** -/
theorem statement_of_binomialCover'' (hB : BinomialCover')
    (h₁ : ∀ q : ℕ, StrongSilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ¬ NormalForm K (2 * q) 2 q (2 * q - 1))
    (h₂ : ∀ q : ℕ, StrongSilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      ¬ NormalForm K (2 * q) q (2 * q - 2) (2 * q - 1)) : Statement :=
  statement_of_binomialCover' hB (noNormalFormF₁_of_strong h₁) (noNormalFormF₂_of_strong h₂)

/-- **Obstruction line, stratum form on `F1`.** A Casas-Alvero polynomial
`x^(2q) + a x^(2q-2) + b x^q + c x`, `a b c ≠ 0`, `q` odd `≥ 3`, forces `q` strongly silent. -/
theorem strongSilentF_of_hasCA_F₁ [CharZero K] {q : ℕ} {a b c : K} (hq : 3 ≤ q) (hodd : Odd q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hCA : HasCasasAlveroProperty (threeTerm (2 * q) 2 q (2 * q - 1) a b c)) : StrongSilentF q :=
  ⟨hodd, hq, dvd_choose_sub_one_of_normalForm_F₁ hq hodd
    (normalForm_of_hasCA le_rfl (by omega) (by omega) (by omega) ha hb hc hCA)⟩

/-- **Obstruction line, stratum form on `F2`.** A Casas-Alvero polynomial
`x^(2q) + a x^q + b x^2 + c x`, `a b c ≠ 0`, `q` odd `≥ 3`, forces `q` strongly silent. -/
theorem strongSilentF_of_hasCA_F₂ [CharZero K] {q : ℕ} {a b c : K} (hq : 3 ≤ q) (hodd : Odd q)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hCA : HasCasasAlveroProperty (threeTerm (2 * q) q (2 * q - 2) (2 * q - 1) a b c)) :
    StrongSilentF q :=
  ⟨hodd, hq, dvd_choose_sub_one_of_normalForm_F₂ hq hodd
    (normalForm_of_hasCA (by omega) (by omega) (by omega) (by omega) ha hb hc hCA)⟩

end CasasAlveroThreeTerm
