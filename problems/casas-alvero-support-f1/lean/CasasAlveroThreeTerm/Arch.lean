import CasasAlveroThreeTerm.Last

set_option autoImplicit false

/-!
# The normal form on `F1` as three unknowns and four equations

On the support `F1(q) = (2q, 2, q, 2q - 1)` the normal form (`NormalForm`) eliminates `γ'`
through `β' + γ' = A - 1` and leaves, with `N = C(2q, q)`, `A = C(2q, 2)`, `C = C(q, 2)`:
`β' λ₂^q = N (C λ₂² - 1)`; the split equation
`1 - A λ₂² + (A - 1) λ₂^(2q-1) + N (C λ₂² - 1)(1 - λ₂^(q-1)) = 0`;
`(q - 1) β' λ₃^q = (2q - 3) A λ₃² - (2q - 1)`; `(q - 1)(A - 1 - β') λ₃^(2q-1) = q - (q - 2) A λ₃²`.
In the split equation the huge coefficient `N` multiplies the product `(C λ₂² - 1)(1 - λ₂^(q-1))`
only (`archSystem_F₁`); this is the entry point of the archimedean argument.
-/

namespace CasasAlveroThreeTerm

variable {K : Type} [Field K]

/-- `C(2q-2, q) C(2q, 2) = C(2q, q) C(q, 2)` (`C(d,m₂) C(m₂,m₁) = C(d,m₁) C(d-m₁, m₂-m₁)`). -/
lemma choose_mul_F₁' {q : ℕ} (hq : 2 ≤ q) :
    (2 * q - 2).choose q * (2 * q).choose 2 = (2 * q).choose q * q.choose 2 := by
  have h := Nat.choose_mul (n := 2 * q) (k := q) (s := 2) hq
  rw [show 2 * q - 2 = (q - 2) + q by omega, ← Nat.choose_symm_of_eq_add rfl] at *
  rw [h, mul_comm]

/-- **The reduced system on `F1`.** -/
theorem archSystem_F₁ [CharZero K] {q : ℕ} (hq : 3 ≤ q)
    (hN : NormalForm K (2 * q) 2 q (2 * q - 1)) :
    ∃ β' l₂ l₃ : K, l₂ ≠ 0 ∧ l₃ ≠ 0 ∧ β' ≠ 0 ∧ ((2 * q).choose 2 : K) - 1 - β' ≠ 0 ∧
      β' * l₂ ^ q = ((2 * q).choose q : K) * ((q.choose 2 : K) * l₂ ^ 2 - 1) ∧
      1 - ((2 * q).choose 2 : K) * l₂ ^ 2 + (((2 * q).choose 2 : K) - 1) * l₂ ^ (2 * q - 1)
        + ((2 * q).choose q : K) * ((q.choose 2 : K) * l₂ ^ 2 - 1) * (1 - l₂ ^ (q - 1)) = 0 ∧
      ((q : K) - 1) * β' * l₃ ^ q
        = (2 * (q : K) - 3) * ((2 * q).choose 2 : K) * l₃ ^ 2 - (2 * (q : K) - 1) ∧
      ((q : K) - 1) * (((2 * q).choose 2 : K) - 1 - β') * l₃ ^ (2 * q - 1)
        = (q : K) - ((q : K) - 2) * ((2 * q).choose 2 : K) * l₃ ^ 2 := by
  obtain ⟨β', γ', l₂, l₃, hβ, hγ, hl₂, hl₃, N1, N2a, N2b, N3a, N3b⟩ := hN
  have hsym : (2 * q).choose (2 * q - 2) = (2 * q).choose 2 := Nat.choose_symm (by omega)
  simp only [show 2 * q - q = q by omega, show 2 * q - (2 * q - 1) = 1 by omega,
    Nat.choose_one_right, hsym] at N1 N2a N2b N3a N3b
  have hid : (((2 * q - 2).choose q : ℕ) : K) * ((2 * q).choose 2 : ℕ)
      = ((2 * q).choose q : ℕ) * (q.choose 2 : ℕ) := by
    exact_mod_cast choose_mul_F₁' (by omega : 2 ≤ q)
  have c22 : ((2 * q - 2 : ℕ) : K) = 2 * (q : K) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [c22] at N3a
  push_cast at N3a N3b
  have hγ' : γ' = ((2 * q).choose 2 : K) - 1 - β' := by linear_combination N1
  have P2 : l₂ ^ (2 * q - 1) = l₂ ^ q * l₂ ^ (q - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have E1 : β' * l₂ ^ q = ((2 * q).choose q : K) * ((q.choose 2 : K) * l₂ ^ 2 - 1) := by
    linear_combination N2a + l₂ ^ 2 * hid
  refine ⟨β', l₂, l₃, hl₂, hl₃, hβ, hγ' ▸ hγ, E1, ?_, ?_, ?_⟩
  · rw [P2] at N2b ⊢
    linear_combination N2b - l₂ ^ q * l₂ ^ (q - 1) * N1 + (l₂ ^ (q - 1) - 1) * E1
  · linear_combination N3a - N3b
  · linear_combination (q : K) * N3b - N3a - ((q : K) - 1) * l₃ ^ (2 * q - 1) * N1

end CasasAlveroThreeTerm
