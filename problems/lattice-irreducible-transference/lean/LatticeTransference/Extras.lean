import LatticeTransference.NTRU

set_option autoImplicit false

/-!
# Explicit linear bounds

In even dimension `N` the bound for the Hermite constant is at most `(N + 2) / π`, so the products
of the statements are at most `(N + 2) / π`.
-/

namespace LatticeTransference

open Module Submodule

/-- `m! ≤ ((m + 1) / 2)^m`. -/
theorem two_pow_mul_factorial_le (m : ℕ) : 2 ^ m * m.factorial ≤ (m + 1) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hb : 2 * (m + 1) ^ (m + 1) ≤ (m + 2) ^ (m + 1) := by
      have h := one_add_mul_le_pow (a := (1 / (m + 1) : ℚ))
        (by have : (0 : ℚ) ≤ 1 / (m + 1) := by positivity
            linarith) (m + 1)
      have h1 : (1 : ℚ) + ((m + 1 : ℕ) : ℚ) * (1 / (m + 1)) = 2 := by
        push_cast
        field_simp
        norm_num
      have h2 : (1 + 1 / (m + 1) : ℚ) = (m + 2) / (m + 1) := by
        field_simp
        ring
      rw [h1, h2, div_pow, le_div_iff₀ (by positivity)] at h
      exact_mod_cast h
    calc 2 ^ (m + 1) * (m + 1).factorial = 2 * (m + 1) * (2 ^ m * m.factorial) := by
          rw [Nat.factorial_succ]
          ring
      _ ≤ 2 * (m + 1) * (m + 1) ^ m := by gcongr
      _ = 2 * (m + 1) ^ (m + 1) := by ring
      _ ≤ (m + 1 + 1) ^ (m + 1) := hb

/-- In even dimension the Hermite constant is at most `(N + 2) / π`. -/
theorem hermiteConstant_even_le {m : ℕ} (hm : 1 ≤ m) :
    hermiteConstant (2 * m) ≤ ((2 * m : ℕ) + 2) / Real.pi := by
  refine (hermite_main (2 * m) (by lia)).2.trans ?_
  have h1 : ((2 * m : ℕ) : ℝ) / 2 + 1 = m + 1 := by
    push_cast
    ring
  have h2 : (2 / (2 * m : ℕ) : ℝ) = (m : ℝ)⁻¹ := by
    have : (m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have h3 : (m.factorial : ℝ) ≤ ((m + 1) / 2) ^ m := by
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast two_pow_mul_factorial_le m
  have h4 : (m.factorial : ℝ) ^ (m : ℝ)⁻¹ ≤ (m + 1) / 2 :=
    calc (m.factorial : ℝ) ^ (m : ℝ)⁻¹ ≤ ((((m : ℝ) + 1) / 2) ^ m) ^ (m : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
      _ = (m + 1) / 2 := Real.pow_rpow_inv_natCast (by positivity) (by lia)
  rw [h1, h2, Real.Gamma_nat_eq_factorial]
  calc 4 / Real.pi * (m.factorial : ℝ) ^ (m : ℝ)⁻¹ ≤ 4 / Real.pi * ((m + 1) / 2) := by
        have := Real.pi_pos
        gcongr
    _ = ((2 * m : ℕ) + 2) / Real.pi := by
        push_cast
        ring

/-- Ideals of `ℤ[x]/(x^n + 1)`, `n = 2 ^ k ≥ 2`: the product is at most `(n + 2) / π`. -/
theorem ideal_linear_bound {k : ℕ} (I : Ideal (TwoPowRing (k + 1))) (hI : I ≠ ⊥) :
    successiveMinimum (idealLattice I) 1 *
      successiveMinimum (dualLattice (idealLattice I)) (2 ^ (k + 1)) ≤
      ((2 ^ (k + 1) : ℕ) + 2) / Real.pi := by
  refine (ideal_main (k + 1) I hI).2.2.trans ?_
  rw [pow_succ' 2 k]
  exact hermiteConstant_even_le Nat.one_le_two_pow

/-- NTRU lattices of rank `2n`, `n = 2 ^ k`: the product is at most `(2n + 2) / π`. -/
theorem ntru_linear_bound {k q : ℕ} (h : TwoPowRing k) (hq : 1 ≤ q) :
    successiveMinimum (ntruLattice q h) 1 *
      successiveMinimum (dualLattice (ntruLattice q h)) (2 * 2 ^ k) ≤
      ((2 * 2 ^ k : ℕ) + 2) / Real.pi :=
  (ntru_main k q h hq).2.2.trans (hermiteConstant_even_le Nat.one_le_two_pow)

end LatticeTransference
