import CasasAlveroThreeTerm.Arch

set_option autoImplicit false

/-!
# Transfer of the normal form to the complex numbers

A solution of the normal form (`NormalForm`) in a field of characteristic zero is algebraic over
`ℚ`: `λ₂` is a root of the nonzero rational polynomial
`(C₁ - 1) X^(m₂+m₃) - c12 C₁ X^(m₁+m₃) + C₂ X^(m₃) + (c12 - 1) C₁ X^(m₁+m₂) + (1 - C₂) X^(m₂)`
(`λ₂^(m₂)` times the root equation at `λ₂`, with `β' λ₂^(m₂)` and `γ' = C₁ - 1 - β'` eliminated),
`β'` and `γ'` lie in `ℚ(λ₂)`, and `λ₃` is a root of `1 - C₁ X^(m₁) + β' X^(m₂) + γ' X^(m₃)`. So
the solution lies in the relative algebraic closure of `ℚ`, which embeds in `ℂ`
(`IsAlgClosed.lift`), and a field homomorphism carries the solution to `ℂ`
(`normalForm_complex`). Hence the whole stratum, and each of its supports, is decided over `ℂ`.
-/

namespace CasasAlveroThreeTerm

open Polynomial

/-- The equations and inequations of `NormalForm` at a given point. -/
def NormalFormAt (K : Type) [Field K] (d m₁ m₂ m₃ : ℕ) (β' γ' l₂ l₃ : K) : Prop :=
  β' ≠ 0 ∧ γ' ≠ 0 ∧ l₂ ≠ 0 ∧ l₃ ≠ 0 ∧
    β' + γ' = (d.choose (d - m₁) : K) - 1 ∧
    (d.choose (d - m₂) : K) - ((d - m₁).choose (d - m₂) : K) * d.choose (d - m₁) * l₂ ^ m₁
      + β' * l₂ ^ m₂ = 0 ∧
    1 - (d.choose (d - m₁) : K) * l₂ ^ m₁ + β' * l₂ ^ m₂ + γ' * l₂ ^ m₃ = 0 ∧
    (d.choose (d - m₃) : K) - ((d - m₁).choose (d - m₃) : K) * d.choose (d - m₁) * l₃ ^ m₁
      + ((d - m₂).choose (d - m₃) : K) * β' * l₃ ^ m₂ + γ' * l₃ ^ m₃ = 0 ∧
    1 - (d.choose (d - m₁) : K) * l₃ ^ m₁ + β' * l₃ ^ m₂ + γ' * l₃ ^ m₃ = 0

lemma normalForm_iff_exists {K : Type} [Field K] {d m₁ m₂ m₃ : ℕ} :
    NormalForm K d m₁ m₂ m₃ ↔ ∃ β' γ' l₂ l₃ : K, NormalFormAt K d m₁ m₂ m₃ β' γ' l₂ l₃ :=
  Iff.rfl

/-- A homomorphism of fields carries the normal form at a point, in both directions. -/
lemma normalFormAt_map_iff {L M : Type} [Field L] [Field M] (φ : L →+* M) {d m₁ m₂ m₃ : ℕ}
    {β' γ' l₂ l₃ : L} :
    NormalFormAt M d m₁ m₂ m₃ (φ β') (φ γ') (φ l₂) (φ l₃) ↔
      NormalFormAt L d m₁ m₂ m₃ β' γ' l₂ l₃ := by
  have key : ∀ x y : L, φ x = φ y ↔ x = y := fun x y => φ.injective.eq_iff
  simp only [NormalFormAt, _root_.map_ne_zero φ, ← key, map_add, map_sub, map_mul, map_pow,
    map_natCast, map_one, map_zero]

/-- `C(d, d - m) ≠ 1` for `0 < m < d`. -/
lemma choose_sub_ne_one {d m : ℕ} (h0 : 0 < m) (hd : m < d) : d.choose (d - m) ≠ 1 := by
  rw [Ne, Nat.choose_eq_one_iff]
  omega

variable {K : Type} [Field K] [CharZero K] {d m₁ m₂ m₃ : ℕ}

/-- **`λ₂` is algebraic over `ℚ`.** It is a root of the rational polynomial
`(C₁ - 1) X^(m₂+m₃) - c12 C₁ X^(m₁+m₃) + C₂ X^(m₃) + (c12 - 1) C₁ X^(m₁+m₂) + (1 - C₂) X^(m₂)`,
whose coefficient at `m₂ + m₃` is `C₁ - 1 ≠ 0`. -/
lemma isAlgebraic_l₂ (h1 : 0 < m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ < d)
    {β' γ' l₂ l₃ : K} (h : NormalFormAt K d m₁ m₂ m₃ β' γ' l₂ l₃) : IsAlgebraic ℚ l₂ := by
  obtain ⟨-, -, -, -, N1, N2a, N2b, -, -⟩ := h
  refine ⟨C ((d.choose (d - m₁) : ℚ) - 1) * X ^ (m₂ + m₃)
      - C (((d - m₁).choose (d - m₂) : ℚ) * d.choose (d - m₁)) * X ^ (m₁ + m₃)
      + C (d.choose (d - m₂) : ℚ) * X ^ m₃
      + C ((((d - m₁).choose (d - m₂) : ℚ) - 1) * d.choose (d - m₁)) * X ^ (m₁ + m₂)
      + C (1 - (d.choose (d - m₂) : ℚ)) * X ^ m₂, ?_, ?_⟩
  · intro hp
    have hc := congrArg (fun p : ℚ[X] => p.coeff (m₂ + m₃)) hp
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [if_pos trivial, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)] at hc
    have hC : ((d.choose (d - m₁) : ℕ) : ℚ) ≠ 1 := by
      exact_mod_cast choose_sub_ne_one h1 (by omega)
    exact hC (by linear_combination hc)
  · simp only [map_add, map_sub, map_mul, aeval_X_pow, map_natCast, map_one]
    linear_combination l₂ ^ m₂ * N2b + (l₂ ^ m₃ - l₂ ^ m₂) * N2a - l₂ ^ (m₂ + m₃) * N1

local notation "F" => algebraicClosure ℚ K

/-- **TRANS.** A solution of the normal form in a field of characteristic zero gives a solution
in `ℂ`. -/
theorem normalForm_complex (h1 : 0 < m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ < d)
    (hN : NormalForm K d m₁ m₂ m₃) : NormalForm ℂ d m₁ m₂ m₃ := by
  obtain ⟨β', γ', l₂, l₃, h⟩ := hN
  have hl₂ : l₂ ∈ F := mem_algebraicClosure_iff.2 (isAlgebraic_l₂ h1 h12 h23 h3 h)
  obtain ⟨-, -, l₂0, -, N1, N2a, -, -, N3b⟩ := id h
  have hβe : β' = (((d - m₁).choose (d - m₂) : K) * d.choose (d - m₁) * l₂ ^ m₁
      - d.choose (d - m₂)) / l₂ ^ m₂ := by
    rw [eq_div_iff (pow_ne_zero _ l₂0)]
    linear_combination N2a
  have hβ : β' ∈ F := by
    rw [hβe]
    exact div_mem (sub_mem (mul_mem (mul_mem (natCast_mem _ _) (natCast_mem _ _))
      (pow_mem hl₂ _)) (natCast_mem _ _)) (pow_mem hl₂ _)
  have hγ : γ' ∈ F := by
    rw [show γ' = (d.choose (d - m₁) : K) - 1 - β' by linear_combination N1]
    exact sub_mem (sub_mem (natCast_mem _ _) (one_mem _)) hβ
  have hl₃F : IsAlgebraic F l₃ := by
    refine ⟨1 - C ((d.choose (d - m₁) : ℕ) : F) * X ^ m₁ + C (⟨β', hβ⟩ : F) * X ^ m₂
      + C (⟨γ', hγ⟩ : F) * X ^ m₃, ?_, ?_⟩
    · intro hp
      have hc := congrArg (fun p : F[X] => p.coeff 0) hp
      simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul_X_pow, coeff_zero] at hc
      rw [if_pos trivial, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hc
      simp at hc
    · simp only [map_add, map_sub, map_mul, map_one, aeval_C, aeval_X_pow, map_natCast]
      exact N3b
  -- the algebra structure of the intermediate field, not the one of a field of characteristic zero
  let : Algebra ℚ F := (algebraicClosure ℚ K).algebra'
  have : Algebra.IsAlgebraic ℚ F := algebraicClosure.isAlgebraic ℚ K
  have hl₃ : l₃ ∈ F := mem_algebraicClosure_iff.2 (hl₃F.restrictScalars ℚ)
  let ψ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hF : NormalFormAt F d m₁ m₂ m₃ ⟨β', hβ⟩ ⟨γ', hγ⟩ ⟨l₂, hl₂⟩ ⟨l₃, hl₃⟩ :=
    (normalFormAt_map_iff (algebraMap F K)).1 h
  exact ⟨_, _, _, _, (normalFormAt_map_iff ψ.toRingHom).2 hF⟩

omit [CharZero K] in
/-- **The stratum is decided over `ℂ`.** -/
theorem statement_iff_normalForm_complex :
    Statement ↔ ∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
      ¬ NormalForm ℂ d m₁ m₂ m₃ := by
  rw [statement_iff_normalForm]
  constructor
  · intro h d m₁ m₂ m₃ h1 h12 h23 h3
    exact h ℂ d m₁ m₂ m₃ h1 h12 h23 h3
  · intro h K _ _ _ d m₁ m₂ m₃ h1 h12 h23 h3 hN
    exact h d m₁ m₂ m₃ h1 h12 h23 h3 (normalForm_complex (by omega) h12 h23 (by omega) hN)

/-- **Reduction.** `Statement` follows from H-CP, LAST-core and NF-SS over `ℂ`. -/
theorem statement_of_commonPrime_lastCore_complex (hH : CommonPrimeOffLine) (hL : LastCore)
    (h₁ : ∀ q : ℕ, StrongSilentF q → ¬ NormalForm ℂ (2 * q) 2 q (2 * q - 1))
    (h₂ : ∀ q : ℕ, StrongSilentF q → ¬ NormalForm ℂ (2 * q) q (2 * q - 2) (2 * q - 1)) :
    Statement :=
  statement_of_commonPrime_lastCore hH hL
    (fun q hq _ _ _ _ hN => h₁ q hq (normalForm_complex (by omega) (by have := hq.2.1; omega)
      (by have := hq.2.1; omega) (by have := hq.2.1; omega) hN))
    (fun q hq _ _ _ _ hN => h₂ q hq (normalForm_complex (by have := hq.2.1; omega)
      (by have := hq.2.1; omega) (by have := hq.2.1; omega) (by have := hq.2.1; omega) hN))

end CasasAlveroThreeTerm
