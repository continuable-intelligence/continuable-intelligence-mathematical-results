import CasasAlveroThreeTerm.Sanity

set_option autoImplicit false

namespace CasasAlveroThreeTerm

open Polynomial

variable {K : Type} [Field K]

/-- The `j`-th derivative at the origin is `j! · coeff_j`. -/
lemma iterate_derivative_eval_zero (p : K[X]) (j : ℕ) :
    (derivative^[j] p).eval 0 = (j.factorial : K) * p.coeff j := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

section hyp

variable {d m₁ m₂ m₃ : ℕ} {a b c : K}

lemma coeff_threeTerm_sub_ne_zero (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {m : ℕ}
    (hm : m ∈ ({m₁, m₂, m₃} : Finset ℕ)) :
    (threeTerm d m₁ m₂ m₃ a b c).coeff (d - m) ≠ 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · rw [coeff_threeTerm, if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
    simpa using ha
  · rw [coeff_threeTerm, if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]
    simpa using hb
  · rw [coeff_threeTerm, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    simpa using hc

lemma coeff_threeTerm_eq_zero (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    {j : ℕ} (hj : j ≤ d - 1) (hJ : ¬ (j = d - m₁ ∨ j = d - m₂ ∨ j = d - m₃)) :
    (threeTerm d m₁ m₂ m₃ a b c).coeff j = 0 := by
  simp only [not_or] at hJ
  rw [coeff_threeTerm, if_neg (by omega), if_neg hJ.1, if_neg hJ.2.1, if_neg hJ.2.2]
  ring

/-- **Lemma V (support reduction; Marashdeh, arXiv:2608.14726v1, Theorem 3.1 and Corollary 3.2,
credited).** On the three-element stratum the Casas-Alvero property is the conjunction of the
three conditions indexed by the support, and each of them is realised by a nonzero root. -/
theorem hasCasasAlveroProperty_threeTerm_iff [CharZero K] (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c) ↔
      ∀ m ∈ ({m₁, m₂, m₃} : Finset ℕ), ∃ θ : K, θ ≠ 0 ∧
        (threeTerm d m₁ m₂ m₃ a b c).IsRoot θ ∧
        (derivative^[d - m] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ := by
  have hdeg := natDegree_threeTerm a b c h1 h12 h23 h3
  constructor
  · intro h m hm
    have hm' := hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
    obtain ⟨θ, hθ, hθ'⟩ := h (d - m) (by omega) (by rw [hdeg]; omega)
    refine ⟨θ, ?_, hθ, hθ'⟩
    rintro rfl
    rw [IsRoot, iterate_derivative_eval_zero] at hθ'
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _))
      (coeff_threeTerm_sub_ne_zero h1 h12 h23 h3 ha hb hc hm) hθ'
  · intro h j hj1 hj
    rw [hdeg] at hj
    by_cases hJ : j = d - m₁ ∨ j = d - m₂ ∨ j = d - m₃
    · rcases hJ with rfl | rfl | rfl
      · obtain ⟨θ, -, hθ⟩ := h m₁ (by simp)
        exact ⟨θ, hθ⟩
      · obtain ⟨θ, -, hθ⟩ := h m₂ (by simp)
        exact ⟨θ, hθ⟩
      · obtain ⟨θ, -, hθ⟩ := h m₃ (by simp)
        exact ⟨θ, hθ⟩
    · refine ⟨0, isRoot_threeTerm_zero a b c h1 h12 h23 h3, ?_⟩
      rw [IsRoot, iterate_derivative_eval_zero, coeff_threeTerm_eq_zero h1 h12 h23 hj hJ,
        mul_zero]

end hyp

/-- `θ^j · (d/dx)^j x^n` at `θ` is `j! · C(n, j) · θ^n` (for `j > n` both sides vanish). -/
lemma pow_mul_eval_iterate_derivative_X_pow (n j : ℕ) (θ : K) :
    θ ^ j * (derivative^[j] (X ^ n : K[X])).eval θ =
      (j.factorial : K) * (n.choose j : K) * θ ^ n := by
  rw [iterate_derivative_X_pow_eq_C_mul, eval_mul, eval_C, eval_pow, eval_X,
    Nat.descFactorial_eq_factorial_mul_choose]
  rcases le_or_gt j n with hjn | hjn
  · push_cast
    rw [show θ ^ n = θ ^ j * θ ^ (n - j) by rw [← pow_add]; congr 1; omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt hjn]
    simp

/-- The scaled value of the `j`-th derivative of `threeTerm` at `θ`. -/
lemma pow_mul_eval_iterate_derivative_threeTerm (d m₁ m₂ m₃ : ℕ) (a b c : K) (j : ℕ) (θ : K) :
    θ ^ j * (derivative^[j] (threeTerm d m₁ m₂ m₃ a b c)).eval θ =
      (j.factorial : K) * ((d.choose j : K) * θ ^ d + a * ((d - m₁).choose j : K) * θ ^ (d - m₁)
        + b * ((d - m₂).choose j : K) * θ ^ (d - m₂)
        + c * ((d - m₃).choose j : K) * θ ^ (d - m₃)) := by
  have e := fun n => pow_mul_eval_iterate_derivative_X_pow (K := K) n j θ
  simp only [threeTerm, iterate_map_add, iterate_derivative_C_mul, eval_add, eval_mul,
    eval_C]
  have h0 := e d
  have h1 := e (d - m₁)
  have h2 := e (d - m₂)
  have h3 := e (d - m₃)
  linear_combination h0 + a * h1 + b * h2 + c * h3

/-- For `θ ≠ 0` in characteristic zero, `θ` is a root of the `j`-th derivative exactly when the
binomially weighted sum of the monomial values vanishes. -/
lemma isRoot_iterate_derivative_threeTerm_iff [CharZero K] (d m₁ m₂ m₃ : ℕ) (a b c : K) (j : ℕ)
    {θ : K} (hθ : θ ≠ 0) :
    (derivative^[j] (threeTerm d m₁ m₂ m₃ a b c)).IsRoot θ ↔
      (d.choose j : K) * θ ^ d + a * ((d - m₁).choose j : K) * θ ^ (d - m₁)
        + b * ((d - m₂).choose j : K) * θ ^ (d - m₂)
        + c * ((d - m₃).choose j : K) * θ ^ (d - m₃) = 0 := by
  have key := pow_mul_eval_iterate_derivative_threeTerm d m₁ m₂ m₃ a b c j θ
  have hf : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hp : θ ^ j ≠ 0 := pow_ne_zero _ hθ
  rw [IsRoot]
  constructor
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key.symm).resolve_left hf
  · intro h
    rw [h, mul_zero] at key
    exact (mul_eq_zero.mp key).resolve_left hp

lemma isRoot_threeTerm_iff (d m₁ m₂ m₃ : ℕ) (a b c θ : K) :
    (threeTerm d m₁ m₂ m₃ a b c).IsRoot θ ↔
      θ ^ d + a * θ ^ (d - m₁) + b * θ ^ (d - m₂) + c * θ ^ (d - m₃) = 0 := by
  simp [threeTerm, IsRoot]

end CasasAlveroThreeTerm
