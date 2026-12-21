import CasasAlveroThreeTerm.Statement

set_option autoImplicit false

/-!
# Sanity of the statement

* `coeff_threeTerm`, `natDegree_threeTerm`, `coeff_threeTerm_pred`, `isRoot_threeTerm_zero`,
  `coeff_threeTerm_m₁`: under the hypotheses of `Statement` the polynomial has degree `d`, no
  `x^(d-1)` term and a root at the origin (centred normal form), and its coefficient at `x^(d-m₁)`
  is `a`.
* `witness`: the hypotheses of `Statement` are satisfiable (`d = 5`, support `{2, 3, 4}` over `ℂ`).
* `threeTerm_zero`, `hasCasasAlveroProperty_X_pow`: with `a = b = c = 0` the polynomial is `x^d`,
  which has the property; so the hypotheses `a, b, c ≠ 0` carry the content of the statement.
* `complex_of_statement`: the instance `K = ℂ`, the field of the source.
* `statement_of_conjecture`: the Casas-Alvero conjecture implies `Statement` (the stratum is a part
  of the conjecture; a polynomial of the stratum is never a `d`-th power of a linear polynomial).
-/

namespace CasasAlveroThreeTerm

open Polynomial

variable {K : Type} [Field K]

lemma coeff_threeTerm (d m₁ m₂ m₃ : ℕ) (a b c : K) (k : ℕ) :
    (threeTerm d m₁ m₂ m₃ a b c).coeff k =
      (if k = d then 1 else 0) + (if k = d - m₁ then a else 0) + (if k = d - m₂ then b else 0)
        + (if k = d - m₃ then c else 0) := by
  simp [threeTerm, coeff_add, coeff_C_mul, coeff_X_pow]

section hyp

variable {d m₁ m₂ m₃ : ℕ} (a b c : K)

lemma coeff_threeTerm_top (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) :
    (threeTerm d m₁ m₂ m₃ a b c).coeff d = 1 := by
  rw [coeff_threeTerm, if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

lemma natDegree_threeTerm (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) :
    (threeTerm d m₁ m₂ m₃ a b c).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_threeTerm, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    ring
  · rw [coeff_threeTerm_top a b c h1 h12 h23 h3]
    exact one_ne_zero

/-- No `x^(d-1)` term: the arithmetic mean of the roots is the origin. -/
lemma coeff_threeTerm_pred (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) :
    (threeTerm d m₁ m₂ m₃ a b c).coeff (d - 1) = 0 := by
  rw [coeff_threeTerm, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  ring

/-- The origin is a root. -/
lemma isRoot_threeTerm_zero (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) :
    (threeTerm d m₁ m₂ m₃ a b c).IsRoot 0 := by
  rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_threeTerm, if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
  ring

lemma coeff_threeTerm_m₁ (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) :
    (threeTerm d m₁ m₂ m₃ a b c).coeff (d - m₁) = a := by
  rw [coeff_threeTerm, if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
  ring

end hyp

/-- The hypotheses of `Statement` are satisfiable: `x^5 + x^3 + x^2 + x` over `ℂ`. -/
theorem witness : ∃ (d m₁ m₂ m₃ : ℕ) (a b c : ℂ),
    2 ≤ m₁ ∧ m₁ < m₂ ∧ m₂ < m₃ ∧ m₃ ≤ d - 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 :=
  ⟨5, 2, 3, 4, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, one_ne_zero,
    one_ne_zero, one_ne_zero⟩

lemma threeTerm_zero (d m₁ m₂ m₃ : ℕ) : threeTerm d m₁ m₂ m₃ (0 : K) 0 0 = X ^ d := by
  simp [threeTerm]

/-- The trivial solution `x^d` has the Casas-Alvero property. -/
theorem hasCasasAlveroProperty_X_pow (d : ℕ) (hd : 1 ≤ d) :
    HasCasasAlveroProperty (X ^ d : K[X]) := by
  intro j hj1 hj
  rw [natDegree_X_pow] at hj
  refine ⟨0, ?_, ?_⟩
  · simp [IsRoot, zero_pow (show d ≠ 0 by omega)]
  · rw [iterate_derivative_X_pow_eq_C_mul]
    simp [IsRoot, zero_pow (show d - j ≠ 0 by omega)]

/-- The instance `K = ℂ`, the field of the source. -/
theorem complex_of_statement (h : Statement) (d m₁ m₂ m₃ : ℕ) (a b c : ℂ)
    (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) :=
  h ℂ d m₁ m₂ m₃ a b c h1 h12 h23 h3 ha hb hc

/-- The Casas-Alvero conjecture implies the statement. -/
theorem statement_of_conjecture (hconj : CasasAlveroConjecture) : Statement := by
  intro K _ _ _ d m₁ m₂ m₃ a b c h1 h12 h23 h3 ha _ _ hCA
  have hdeg := natDegree_threeTerm a b c h1 h12 h23 h3
  obtain ⟨u, α, hf⟩ := hconj K _ (by omega) hCA
  rw [hdeg, sub_eq_add_neg, ← C_neg] at hf
  have ctop := congrArg (fun p => coeff p d) hf
  have cpred := congrArg (fun p => coeff p (d - 1)) hf
  have cm := congrArg (fun p => coeff p (d - m₁)) hf
  simp only [coeff_C_mul, coeff_X_add_C_pow] at ctop cpred cm
  rw [coeff_threeTerm_top a b c h1 h12 h23 h3, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one] at ctop
  rw [coeff_threeTerm_pred a b c h1 h12 h23 h3, ← ctop, one_mul,
    show d - (d - 1) = 1 by omega, pow_one, Nat.choose_symm (by omega), Nat.choose_one_right]
    at cpred
  have hd0 : (d : K) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hα : α = 0 := by
    have := (mul_eq_zero.mp cpred.symm).resolve_right hd0
    simpa using this
  rw [coeff_threeTerm_m₁ a b c h1 h12 h23 h3, hα, neg_zero,
    zero_pow (show d - (d - m₁) ≠ 0 by omega), zero_mul, mul_zero] at cm
  exact ha cm

end CasasAlveroThreeTerm
