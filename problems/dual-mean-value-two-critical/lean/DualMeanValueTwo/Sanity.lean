import DualMeanValueTwo.Statement

set_option autoImplicit false

/-!
# Sanity of the statement

* `witness`: `f = z - z³/3` lies in `P_3` and has exactly the two critical points `±1`, so the
  hypotheses of `Statement` are satisfiable.
* `three_le_of_twoCriticalValues`: two distinct critical points force degree at least three (the
  case `n = 2` of the statement is vacuous, as it must be: `f'` is then linear).
* `extremal_inPn`, `extremal_critical`, `extremal_value`: the extremal polynomial of Dubinin and
  Sugawa, `((z + 1)^d - 1)/d`, lies in `P_d`, has the single critical value `-1` (one cluster, so
  it is excluded by `TwoCriticalValues`), and attains `|f(ζ)/ζ| = 1/d` there: the constant `1/n`
  of the statement is the value on the coalesced configuration.
-/

namespace DualMeanValueTwo

open Polynomial

/-- The witness `z - z³/3`. -/
noncomputable def witnessPoly : ℂ[X] := X - C (1 / 3 : ℂ) * X ^ 3

lemma derivative_witnessPoly : derivative witnessPoly = -((X - C 1) * (X - C (-1))) := by
  unfold witnessPoly
  simp only [derivative_sub, derivative_X, derivative_C_mul, derivative_X_pow, map_neg, map_one]
  have h3 : (C (1 / 3 : ℂ)) * (C ((3 : ℕ) : ℂ)) = 1 := by
    rw [← C_mul, ← C_1]; congr 1; push_cast; norm_num
  have : C (1 / 3 : ℂ) * (C ((3 : ℕ) : ℂ) * X ^ (3 - 1)) = X ^ 2 := by
    rw [← mul_assoc, h3, one_mul]
  rw [this]
  ring

lemma witness_inPn : InPn 3 witnessPoly := by
  refine ⟨?_, ?_, ?_⟩
  · unfold witnessPoly
    have h3 : (C (1 / 3 : ℂ) * X ^ 3).natDegree = 3 :=
      natDegree_C_mul_X_pow 3 _ (by norm_num)
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [h3, natDegree_X]; norm_num), h3]
  · simp [witnessPoly]
  · rw [derivative_witnessPoly]; simp

lemma witness_roots : (derivative witnessPoly).roots = {1, -1} := by
  rw [derivative_witnessPoly, roots_neg, roots_mul, roots_X_sub_C, roots_X_sub_C]
  · rfl
  · exact mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))

lemma witness_two : TwoCriticalValues witnessPoly := by
  unfold TwoCriticalValues
  rw [witness_roots, Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton]
  exact Finset.card_pair (by norm_num)

/-- The hypotheses of `Statement` are satisfiable. -/
theorem witness : ∃ f : ℂ[X], InPn 3 f ∧ TwoCriticalValues f :=
  ⟨witnessPoly, witness_inPn, witness_two⟩

/-- The number of distinct critical points of `f ∈ P_n` is at most `n - 1`. -/
lemma card_critical_le {n : ℕ} {f : ℂ[X]} (hf : InPn n f) :
    (derivative f).roots.toFinset.card ≤ n - 1 := by
  calc (derivative f).roots.toFinset.card ≤ Multiset.card (derivative f).roots :=
        Multiset.toFinset_card_le _
    _ ≤ (derivative f).natDegree := card_roots' _
    _ ≤ f.natDegree - 1 := natDegree_derivative_le f
    _ = n - 1 := by rw [hf.1]

/-- Two distinct critical points force degree at least three. -/
theorem three_le_of_twoCriticalValues {n : ℕ} {f : ℂ[X]} (hf : InPn n f)
    (h2 : TwoCriticalValues f) : 3 ≤ n := by
  have := card_critical_le hf
  unfold TwoCriticalValues at h2
  omega

/-- The extremal polynomial `((z + 1)^d - 1)/d` of Dubinin and Sugawa. -/
noncomputable def extremal (d : ℕ) : ℂ[X] := C (1 / (d : ℂ)) * ((X + C 1) ^ d - 1)

lemma derivative_extremal (d : ℕ) (hd : 1 ≤ d) :
    derivative (extremal d) = (X - C (-1)) ^ (d - 1) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold extremal
  rw [derivative_C_mul, derivative_sub, derivative_one, sub_zero, derivative_X_add_C_pow,
    ← mul_assoc, ← C_mul, show (1 / (d : ℂ)) * ((d : ℕ) : ℂ) = 1 by field_simp, C_1, one_mul]
  simp [sub_eq_add_neg]

theorem extremal_inPn (d : ℕ) (hd : 1 ≤ d) : InPn d (extremal d) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold extremal
    rw [natDegree_C_mul (by simpa using hd0)]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_pow_X_add_C d 1
    · rw [natDegree_one, natDegree_pow_X_add_C]; omega
  · simp [extremal]
  · rw [derivative_extremal d hd]; simp

/-- The extremal polynomial has the single critical value `-1`. -/
theorem extremal_critical (d : ℕ) (hd : 2 ≤ d) :
    (derivative (extremal d)).roots.toFinset = {-1} := by
  rw [derivative_extremal d (by omega), roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.toFinset_replicate]
  simp; omega

/-- At its critical point the extremal polynomial attains `|f(ζ)/ζ| = 1/d`. -/
theorem extremal_value (d : ℕ) (hd : 1 ≤ d) :
    ‖(extremal d).eval (-1) / (-1)‖ = 1 / (d : ℝ) := by
  have hd' : d ≠ 0 := by omega
  simp [extremal, zero_pow hd']

end DualMeanValueTwo
