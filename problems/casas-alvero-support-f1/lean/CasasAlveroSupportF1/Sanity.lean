import CasasAlveroSupportF1.Statement
import CasasAlveroThreeTerm.Sanity

set_option autoImplicit false

/-!
# Sanity of the statement

* `poly_eq_threeTerm`: the polynomial of `Statement` is `threeTerm (2q) 2 q (2q-1) a b c` of the
  module `CasasAlveroThreeTerm.Statement`; `support_conditions`: for `q ≥ 15` the support
  `{2, q, 2q - 1}` satisfies the conditions `2 ≤ m₁ < m₂ < m₃ ≤ d - 1` of that module.
* `natDegree_poly`, `coeff_poly_pred`, `coeff_poly_two`, `isRoot_poly_zero`: for `q ≥ 15` the
  polynomial has degree `2q`, no `x^(2q-1)` term, coefficient `a` at `x^(2q-2)` and a root at the
  origin (centred normal form).
* `witness`: the hypotheses of `Statement` outside the negation are satisfiable (`K = ℂ`,
  `q = 15`, `a = b = c = 1`), stated as the telescope of `Statement`.
* Negative statement (the rule for negative statements): the predicate under the negation,
  `HasCasasAlveroProperty`, holds at other instances, so the negation is not vacuous:
  `hasCasasAlveroProperty_X_sub_C_pow` (every `(X - r)^n`, `n ≥ 1`, over any field of
  characteristic zero) and `hasCasasAlveroProperty_poly_zero` (the polynomial of `Statement` with
  `a = b = c = 0`, which is `X^(2q)`).
* `statement_of_conjecture`: the Casas-Alvero conjecture implies `Statement`;
  `statement_of_threeTerm`: the three-element statement of the companion project implies
  `Statement`.
-/

namespace CasasAlveroSupportF1

open Polynomial CasasAlveroThreeTerm

variable {K : Type} [Field K]

/-- The polynomial of `Statement` is the three-term polynomial of the companion project at the
support `{2, q, 2q - 1}` in degree `2q`. -/
lemma poly_eq_threeTerm {q : ℕ} (hq : 1 ≤ q) (a b c : K) :
    X ^ (2 * q) + C a * X ^ (2 * q - 2) + C b * X ^ q + C c * X
      = threeTerm (2 * q) 2 q (2 * q - 1) a b c := by
  rw [threeTerm, show 2 * q - q = q by omega, show 2 * q - (2 * q - 1) = 1 by omega, pow_one]

/-- For `q ≥ 15` the support `{2, q, 2q - 1}` satisfies the support conditions of the companion
project. -/
lemma support_conditions {q : ℕ} (hq : 15 ≤ q) :
    2 ≤ 2 ∧ 2 < q ∧ q < 2 * q - 1 ∧ 2 * q - 1 ≤ 2 * q - 1 := by
  refine ⟨le_rfl, ?_, ?_, le_rfl⟩ <;> omega

lemma natDegree_poly {q : ℕ} (hq : 15 ≤ q) (a b c : K) :
    (X ^ (2 * q) + C a * X ^ (2 * q - 2) + C b * X ^ q + C c * X).natDegree = 2 * q := by
  rw [poly_eq_threeTerm (by omega)]
  exact natDegree_threeTerm a b c le_rfl (by omega) (by omega) le_rfl

/-- No `x^(2q-1)` term. -/
lemma coeff_poly_pred {q : ℕ} (hq : 15 ≤ q) (a b c : K) :
    (X ^ (2 * q) + C a * X ^ (2 * q - 2) + C b * X ^ q + C c * X).coeff (2 * q - 1) = 0 := by
  rw [poly_eq_threeTerm (by omega)]
  exact coeff_threeTerm_pred a b c le_rfl (by omega) (by omega) le_rfl

/-- The coefficient at `x^(2q-2)` is `a`. -/
lemma coeff_poly_two {q : ℕ} (hq : 15 ≤ q) (a b c : K) :
    (X ^ (2 * q) + C a * X ^ (2 * q - 2) + C b * X ^ q + C c * X).coeff (2 * q - 2) = a := by
  rw [poly_eq_threeTerm (by omega)]
  exact coeff_threeTerm_m₁ a b c le_rfl (by omega) (by omega) le_rfl

/-- The origin is a root. -/
lemma isRoot_poly_zero {q : ℕ} (hq : 15 ≤ q) (a b c : K) :
    (X ^ (2 * q) + C a * X ^ (2 * q - 2) + C b * X ^ q + C c * X).IsRoot 0 := by
  rw [poly_eq_threeTerm (by omega)]
  exact isRoot_threeTerm_zero a b c le_rfl (by omega) (by omega) le_rfl

/-- The hypotheses of `Statement` outside the negation are satisfiable, in the form of the
telescope of `Statement`: `K = ℂ`, `q = 15`, `a = b = c = 1`. -/
theorem witness : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (q : ℕ)
    (_ : 15 ≤ q) (a b c : K) (_ : a ≠ 0) (_ : b ≠ 0) (_ : c ≠ 0), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, 15, le_rfl, 1, 1, 1, one_ne_zero, one_ne_zero,
    one_ne_zero, trivial⟩

/-- The predicate under the negation is satisfiable: every `(X - r)^n` with `n ≥ 1` has the
Casas-Alvero property (the common root is `r`). -/
theorem hasCasasAlveroProperty_X_sub_C_pow [CharZero K] (r : K) {n : ℕ} (hn : 1 ≤ n) :
    HasCasasAlveroProperty ((X - C r) ^ n) := by
  intro j hj1 hj
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hj
  refine ⟨r, ?_, ?_⟩
  · simp [IsRoot, zero_pow (show n ≠ 0 by omega)]
  · rw [iterate_derivative_X_sub_pow]
    simp [IsRoot, zero_pow (show n - j ≠ 0 by omega)]

/-- The predicate under the negation at the same shape with `a = b = c = 0`: the polynomial is
`X^(2q)`, which has the property. So the hypotheses `a, b, c ≠ 0` carry the content. -/
theorem hasCasasAlveroProperty_poly_zero {q : ℕ} (hq : 1 ≤ q) :
    HasCasasAlveroProperty
      (X ^ (2 * q) + C (0 : K) * X ^ (2 * q - 2) + C 0 * X ^ q + C 0 * X) := by
  rw [poly_eq_threeTerm hq, threeTerm_zero]
  exact hasCasasAlveroProperty_X_pow (2 * q) (by omega)

/-- The Casas-Alvero conjecture implies `Statement`. -/
theorem statement_of_conjecture (hconj : CasasAlveroConjecture) : Statement := by
  intro K _ _ _ q hq a b c ha hb hc
  rw [poly_eq_threeTerm (by omega)]
  exact CasasAlveroThreeTerm.statement_of_conjecture hconj K (2 * q) 2 q (2 * q - 1) a b c
    le_rfl (by omega) (by omega) le_rfl ha hb hc

/-- The three-element statement of the companion project implies `Statement`. -/
theorem statement_of_threeTerm (h : CasasAlveroThreeTerm.Statement) : Statement := by
  intro K _ _ _ q hq a b c ha hb hc
  rw [poly_eq_threeTerm (by omega)]
  exact h K (2 * q) 2 q (2 * q - 1) a b c le_rfl (by omega) (by omega) le_rfl ha hb hc

end CasasAlveroSupportF1
