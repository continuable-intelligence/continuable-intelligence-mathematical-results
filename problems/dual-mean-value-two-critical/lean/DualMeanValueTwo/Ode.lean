import DualMeanValueTwo.Mode

set_option autoImplicit false

/-!
# The first-order relation of the far value (toward the mode bound)

With `q = 1 + S_{M,K}` and `c_j = C(K,j)/C(M+K,j)`: `(M + K - j) c_{j+1} = (K - j) c_j`
(`qc_succ`), and `-(1 - x) x q'(x) + (M + 1 + K (1 - x)) q(x) = M + K + 1` with
`x q'(x) = ∑ j c_j x^j` (`q_ode`), for all `K`, `M`.
-/

namespace DualMeanValueTwo

open Finset Complex

/-- The coefficients of `q = 1 + S_{M,K}`: `c_j = C(K,j)/C(M+K,j)` (`c_0 = 1`). -/
noncomputable def qc (K M j : ℕ) : ℂ := (K.choose j : ℂ) / ((M + K).choose j : ℂ)

lemma qc_succ (K M j : ℕ) (hj : j < K) :
    ((M : ℂ) + K - j) * qc K M (j + 1) = ((K : ℂ) - j) * qc K M j := by
  have h1 := Nat.choose_succ_right_eq K j
  have h2 := Nat.choose_succ_right_eq (M + K) j
  have c1 : ((K.choose (j + 1) : ℕ) : ℂ) * ((j : ℂ) + 1) = (K.choose j : ℂ) * ((K : ℂ) - j) := by
    rw [← Nat.cast_sub hj.le]; exact_mod_cast h1
  have c2 : (((M + K).choose (j + 1) : ℕ) : ℂ) * ((j : ℂ) + 1)
      = ((M + K).choose j : ℂ) * ((M : ℂ) + K - j) := by
    have : ((M : ℂ) + K - j) = ((M + K - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact_mod_cast h2
  have p1 : ((M + K).choose j : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have p2 : ((M + K).choose (j + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have key : ((M : ℂ) + K - j) * (K.choose (j + 1) : ℂ) * ((M + K).choose j : ℂ)
      = ((K : ℂ) - j) * (K.choose j : ℂ) * ((M + K).choose (j + 1) : ℂ) := by
    apply mul_right_cancel₀ hj1
    linear_combination ((M : ℂ) + K - j) * ((M + K).choose j : ℂ) * c1
      - ((K : ℂ) - j) * (K.choose j : ℂ) * c2
  unfold qc
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff p2 p1]
  linear_combination key

lemma qc_zero (K M : ℕ) : qc K M 0 = 1 := by simp [qc]

/-- `1 + S_{M,K}(x) = ∑_{j ≤ K} c_j x^j`. -/
lemma one_add_shiftedS_eq (K M : ℕ) (x : ℂ) :
    1 + shiftedS M K x = ∑ j ∈ range (K + 1), qc K M j * x ^ j := by
  rw [Finset.sum_range_succ', qc_zero, pow_zero, mul_one, add_comm]
  congr 1
  unfold shiftedS
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun j _ => ?_
  rw [add_comm 1 j]
  rfl

/-- For all `K`, `M`: with `q = 1 + S_{M,K}` and `x q'(x) = ∑ j c_j x^j`,
`-(1 - x) x q'(x) + (M + 1 + K (1 - x)) q(x) = M + K + 1`. -/
theorem q_ode (K M : ℕ) (x : ℂ) :
    -(1 - x) * (∑ j ∈ range (K + 1), (j : ℂ) * (qc K M j * x ^ j))
      + ((M : ℂ) + 1 + K * (1 - x)) * (1 + shiftedS M K x) = (M : ℂ) + K + 1 := by
  rw [one_add_shiftedS_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have split : ∀ j ∈ range (K + 1),
      -(1 - x) * ((j : ℂ) * (qc K M j * x ^ j)) + ((M : ℂ) + 1 + K * (1 - x)) * (qc K M j * x ^ j)
        = ((M : ℂ) + 1 + K - j) * (qc K M j * x ^ j) - ((K : ℂ) - j) * qc K M j * x ^ (j + 1) := by
    intro j _; ring
  rw [Finset.sum_congr rfl split, Finset.sum_sub_distrib]
  have shift : ∑ j ∈ range (K + 1), ((K : ℂ) - j) * qc K M j * x ^ (j + 1)
      = ∑ j ∈ range K, ((M : ℂ) + 1 + K - ((j + 1 : ℕ) : ℂ)) * (qc K M (j + 1) * x ^ (j + 1)) := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjK : j < K := Finset.mem_range.mp hj
    have h := qc_succ K M j hjK
    have e : ((M : ℂ) + 1 + K - ((j + 1 : ℕ) : ℂ)) = (M : ℂ) + K - j := by push_cast; ring
    rw [e, ← mul_assoc, h]
  rw [shift, Finset.sum_range_succ', qc_zero]
  push_cast
  ring

end DualMeanValueTwo
