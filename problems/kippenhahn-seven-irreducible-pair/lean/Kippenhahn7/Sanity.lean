import Kippenhahn7.Statement

/-!
# Sanity checks for `Kippenhahn7.Statement`

* `statement_iff_not_kippenhahnAt`: `Statement` is exactly the negation of Kippenhahn's conjecture
  (`[SY]` Conjecture 9.1) at size `7`.
* `eval_charPoly_e0`, `charPoly_ne_zero`: `Q_A(1, 0, 0) = 1`, so `Q_A ≠ 0` and the degenerate
  divisor `p = 0` never gives a repeated factor.
* Witnesses of every conjunct: `isHermitian_zero`; `hasRepeatedFactor_zero_two` (the zero pair of
  size `2`, `Q = z₀²`); `not_isReducible_one` (every pair of size `1` is irreducible).
* The conjecture's conclusion is not vacuous either: `isReducible_zero_two`.
* Negative witness: `not_hasRepeatedFactor_zero_one` (`Q = z₀` for the zero pair of size `1`), so
  "repeated factor" is a genuine condition.

These are fixed exact objects that test the definitions, not evidence for `Statement`.
-/

set_option autoImplicit false

open Matrix MvPolynomial

namespace Kippenhahn7

/-- `Statement` is the negation of Kippenhahn's conjecture at size `7`. -/
theorem statement_iff_not_kippenhahnAt : Statement ↔ ¬ KippenhahnAt 7 := by
  constructor
  · rintro ⟨A₁, A₂, h₁, h₂, h₃, h₄⟩ h
    exact h₄ (h A₁ A₂ h₁ h₂ h₃)
  · intro h
    by_contra h'
    apply h
    intro A₁ A₂ h₁ h₂ h₃
    by_contra h₄
    exact h' ⟨A₁, A₂, h₁, h₂, h₃, h₄⟩

/-- `Q_A(1, 0, 0) = det I = 1`. -/
theorem eval_charPoly_e0 {k : ℕ} (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    eval ![1, 0, 0] (charPoly A₁ A₂) = 1 := by
  unfold charPoly
  rw [RingHom.map_det]
  convert Matrix.det_one (n := Fin k) (R := ℂ)
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- The characteristic polynomial is never `0`. -/
theorem charPoly_ne_zero {k : ℕ} (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) : charPoly A₁ A₂ ≠ 0 := by
  intro h
  have := eval_charPoly_e0 A₁ A₂
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The zero matrix is Hermitian (witness of the first two conjuncts). -/
theorem isHermitian_zero {k : ℕ} : (0 : Matrix (Fin k) (Fin k) ℂ).IsHermitian :=
  Matrix.isHermitian_zero

/-- For the zero pair of size `k`, `Q = z₀ ^ k`. -/
theorem charPoly_zero (k : ℕ) :
    charPoly (0 : Matrix (Fin k) (Fin k) ℂ) 0 = X 0 ^ k := by
  simp [charPoly]

/-- The zero pair of size `2` has the repeated factor `z₀`: `Q = z₀²`. -/
theorem hasRepeatedFactor_zero_two :
    HasRepeatedFactor (charPoly (0 : Matrix (Fin 2) (Fin 2) ℂ) 0) :=
  ⟨X 0, (MvPolynomial.X_prime (i := (0 : Fin 3)) (R := ℂ)).not_isUnit, by rw [charPoly_zero]⟩

/-- The zero pair of size `2` is reducible: `ℂ e₀` is a common invariant subspace. -/
theorem isReducible_zero_two : IsReducible (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
  refine ⟨ℂ ∙ Pi.single 0 1, ?_, ?_, ?_, ?_⟩
  · rw [Ne, Submodule.span_singleton_eq_bot]
    intro h
    have := congrFun h 0
    simp at this
  · intro h
    have hmem : (Pi.single 1 1 : Fin 2 → ℂ) ∈ ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) := h ▸ trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have := congrFun ha 1
    simp at this
  · intro v _
    simp
  · intro v _
    simp

/-- Every pair of size `1` is irreducible (witness of the last conjunct). -/
theorem not_isReducible_one (A₁ A₂ : Matrix (Fin 1) (Fin 1) ℂ) : ¬ IsReducible A₁ A₂ := by
  rintro ⟨V, hb, ht, -, -⟩
  apply ht
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hv00 : v 0 ≠ 0 := by
    intro h
    apply hv0
    ext i
    fin_cases i
    simpa using h
  rw [eq_top_iff]
  intro w _
  have hw : w = (w 0 / v 0) • v := by
    ext i
    fin_cases i
    simp [div_mul_cancel₀ _ hv00]
  rw [hw]
  exact V.smul_mem _ hv

/-- Negative witness: the zero pair of size `1` has `Q = z₀`, which has no repeated factor. -/
theorem not_hasRepeatedFactor_zero_one :
    ¬ HasRepeatedFactor (charPoly (0 : Matrix (Fin 1) (Fin 1) ℂ) 0) := by
  rintro ⟨p, hp, r, hr⟩
  rw [charPoly_zero, pow_one, pow_two, mul_assoc] at hr
  have hX : Irreducible (X 0 : MvPolynomial (Fin 3) ℂ) := MvPolynomial.X_prime.irreducible
  rcases hX.isUnit_or_isUnit hr with h | h
  · exact hp h
  · exact hp (isUnit_of_mul_isUnit_left h)

end Kippenhahn7
