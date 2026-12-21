import CasasAlveroThreeTerm.LastProduct

set_option autoImplicit false

/-!
# The normal form on `F2` as three unknowns and four equations

On the support `F2(q) = (2q, q, 2q - 2, 2q - 1)`, `q = 2r + 1`, the normal form (`NormalForm`)
is written in `y_k = λ_k⁻¹` and `γ' = N - 1 - β'` is eliminated (`archSystem_F₂`), with
`N = C(2q, q)`, `A = C(2q, 2) = q(4r + 1)`, `C = C(q, 2) = qr`:
`β' = q (r N y₂^(2r-1) - (4r + 1) y₂^(4r))`; the split equation
`(1 - A) y₂^(4r+1) + A y₂^(4r) - 1 + N ((C - 1) y₂^(2r) - C y₂^(2r-1) + 1) = 0`;
`(2r - 1) β' y₃ + 2r (N - 1 - β') = q y₃^(4r+1)`; `N - 1 - β' = 4r y₃^(4r+1) - (2r - 1) N y₃^(2r)`.
As on `F1` (`archSystem_F₁`), the huge coefficient `N` multiplies one polynomial only, which
vanishes at `y₂ = 1`; this is the mirror entry point of the archimedean argument.
The module ends with the reduction of `Statement` to H-CP, LAST-core off the slice `min = 3`
(`LastCoreFour`) and NF-SS over `ℂ` (`statement_of_commonPrime_lastCoreFour`); the three are the
subject of the implication, not premises of a main theorem.
-/

namespace CasasAlveroThreeTerm

variable {K : Type} [Field K]

/-- **The reduced system on `F2`.** -/
theorem archSystem_F₂ [CharZero K] {r : ℕ} (hr : 1 ≤ r)
    (hN : NormalForm K (4 * r + 2) (2 * r + 1) (4 * r) (4 * r + 1)) :
    ∃ β' y₂ y₃ : K, y₂ ≠ 0 ∧ y₃ ≠ 0 ∧ β' ≠ 0 ∧
      ((4 * r + 2).choose (2 * r + 1) : K) - 1 - β' ≠ 0 ∧
      β' = (2 * r + 1) * (r * ((4 * r + 2).choose (2 * r + 1) : K) * y₂ ^ (2 * r - 1)
        - (4 * r + 1) * y₂ ^ (4 * r)) ∧
      (1 - (2 * r + 1) * (4 * r + 1)) * y₂ ^ (4 * r + 1) + (2 * r + 1) * (4 * r + 1) * y₂ ^ (4 * r)
        - 1 + ((4 * r + 2).choose (2 * r + 1) : K)
          * (((2 * r + 1) * r - 1) * y₂ ^ (2 * r) - (2 * r + 1) * r * y₂ ^ (2 * r - 1) + 1) = 0 ∧
      (2 * r - 1) * β' * y₃ + 2 * r * (((4 * r + 2).choose (2 * r + 1) : K) - 1 - β')
        = (2 * r + 1) * y₃ ^ (4 * r + 1) ∧
      ((4 * r + 2).choose (2 * r + 1) : K) - 1 - β'
        = 4 * r * y₃ ^ (4 * r + 1)
          - (2 * r - 1) * ((4 * r + 2).choose (2 * r + 1) : K) * y₃ ^ (2 * r) := by
  obtain ⟨β', γ', l₂, l₃, hβ, hγ, hl₂, hl₃, N1, N2a, N2b, N3a, N3b⟩ := hN
  simp only [show 4 * r + 2 - 4 * r = 2 by omega, show 4 * r + 2 - (2 * r + 1) = 2 * r + 1 by omega,
    show 4 * r + 2 - (4 * r + 1) = 1 by omega, Nat.choose_one_right,
    choose_four_mul_add_two_two', choose_two_mul_add_one_two] at N1 N2a N2b N3a N3b
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, (4 * r + 2).choose (2 * r + 1) = N := ⟨_, rfl⟩
  rw [hNd] at N1 N2a N2b N3a N3b
  rw [hNd]
  push_cast at N1 N2a N2b N3a N3b
  obtain ⟨y₂, h₂⟩ : ∃ y : K, l₂ * y = 1 := ⟨l₂⁻¹, mul_inv_cancel₀ hl₂⟩
  obtain ⟨y₃, h₃⟩ : ∃ y : K, l₃ * y = 1 := ⟨l₃⁻¹, mul_inv_cancel₀ hl₃⟩
  have hy₂ : y₂ ≠ 0 := right_ne_zero_of_mul_eq_one h₂
  have hy₃ : y₃ ≠ 0 := right_ne_zero_of_mul_eq_one h₃
  have a1 := pow_mul_pow_add_of_mul_eq_one h₂ (2 * r + 1) (2 * r - 1)
  have a2 := pow_mul_pow_add_of_mul_eq_one h₂ (4 * r) 0
  have a3 := pow_mul_pow_add_of_mul_eq_one h₂ (2 * r + 1) (2 * r)
  have a4 := pow_mul_pow_add_of_mul_eq_one h₂ (4 * r) 1
  have a5 := pow_mul_pow_add_of_mul_eq_one h₂ (4 * r + 1) 0
  have b3 := pow_mul_pow_add_of_mul_eq_one h₃ (2 * r + 1) (2 * r)
  have b4 := pow_mul_pow_add_of_mul_eq_one h₃ (4 * r) 1
  have b5 := pow_mul_pow_add_of_mul_eq_one h₃ (4 * r + 1) 0
  rw [show 2 * r + 1 + (2 * r - 1) = 4 * r by omega] at a1
  rw [show 2 * r + 1 + 2 * r = 4 * r + 1 by omega] at a3 b3
  simp only [add_zero, pow_zero, pow_one] at a2 a4 a5 b4 b5
  have c2 : y₂ ^ (2 * r - 1) * y₂ = y₂ ^ (2 * r) := by
    rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]
  have hγe : γ' = (N : K) - 1 - β' := by linear_combination N1
  have R1 : β' = (2 * r + 1) * (r * N * y₂ ^ (2 * r - 1) - (4 * r + 1) * y₂ ^ (4 * r)) := by
    linear_combination y₂ ^ (4 * r) * N2a + ((2 * r + 1) * r * N : K) * a1 - β' * a2
  refine ⟨β', y₂, y₃, hy₂, hy₃, hβ, hγe ▸ hγ, R1, ?_, ?_, ?_⟩
  · linear_combination y₂ ^ (4 * r + 1) * N2b + N * a3 - β' * a4 - γ' * a5
      + (1 - y₂) * R1 - N1 - (2 * r + 1) * r * N * c2
  · rw [← hγe]
    linear_combination
      y₃ ^ (4 * r + 1) * ((2 * (r : K) - 1) * (N3a - N3b) - 2 * r * (N3a - 2 * N3b))
      - (2 * (r : K) - 1) * β' * b4 - 2 * r * γ' * b5
  · rw [← hγe]
    linear_combination -(y₃ ^ (4 * r + 1)) * (N3a - 2 * N3b) - γ' * b5
      - (2 * (r : K) - 1) * N * b3

/-- **LAST-core off the slice `min = 3`**: both indices at distance at least `4` from the ends. -/
def LastCoreFour : Prop :=
  ∀ d m₁ m₂ : ℕ, 4 ≤ m₁ → m₁ < m₂ → m₂ ≤ d - 4 → ¬ Nat.gcd (d.choose m₁) (d.choose m₂) ∣ d - 1

/-- LAST-core reduces to `LastCoreFour` (the slice `m₁ = 3` or `m₂ = d - 3` is
`not_gcd_dvd_of_three`). -/
theorem lastCore_of_four (h : LastCoreFour) : LastCore := by
  intro d m₁ m₂ h1 h12 h2
  by_cases e : m₁ = 3 ∨ m₂ = d - 3
  · exact not_gcd_dvd_of_three h1 h12 h2 e
  · exact h d m₁ m₂ (by omega) h12 (by omega)

/-- **Reduction.** `Statement` follows from H-CP, `LastCoreFour` and NF-SS over
`ℂ`. -/
theorem statement_of_commonPrime_lastCoreFour (hH : CommonPrimeOffLine) (hL : LastCoreFour)
    (h₁ : ∀ q : ℕ, StrongSilentF q → ¬ NormalForm ℂ (2 * q) 2 q (2 * q - 1))
    (h₂ : ∀ q : ℕ, StrongSilentF q → ¬ NormalForm ℂ (2 * q) q (2 * q - 2) (2 * q - 1)) :
    Statement :=
  statement_of_commonPrime_lastCore_complex hH (lastCore_of_four hL) h₁ h₂

end CasasAlveroThreeTerm
