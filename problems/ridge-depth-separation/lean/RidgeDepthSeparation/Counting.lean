import Mathlib

set_option autoImplicit false

/-!
# Counting homogeneous polynomials
-/

namespace RidgeDepthSeparation

/-- With `m = 16 A² d` the space of homogeneous polynomials of degree `m` in `d ≥ 2` variables has
dimension at least `16 A ^ d`. -/
theorem sixteen_mul_pow_le_choose {A d : ℕ} (hA : 1 ≤ A) (hd : 2 ≤ d) :
    16 * A ^ d ≤ (16 * A ^ 2 * d + d - 1).choose (16 * A ^ 2 * d) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he : 1 ≤ e := by omega
  set m := 16 * A ^ 2 * (e + 1) with hm
  have hsub : m + (e + 1) - 1 = m + e := by omega
  rw [hsub, Nat.choose_symm_add]
  have h1 : (m + 1) ^ e ≤ e.factorial * (m + e).choose e := by
    have h : (((m + e + 1 - e : ℕ) : ℚ) ^ e) / (e.factorial : ℚ) ≤ (m + e).choose e :=
      Nat.pow_le_choose e (m + e)
    rw [show m + e + 1 - e = m + 1 by omega,
      div_le_iff₀ (by exact_mod_cast e.factorial_pos)] at h
    rw [mul_comm]
    exact_mod_cast h
  have h2 : e.factorial * (16 * A ^ 2) ^ e ≤ e.factorial * (m + e).choose e := by
    refine le_trans ?_ h1
    calc e.factorial * (16 * A ^ 2) ^ e ≤ (e + 1) ^ e * (16 * A ^ 2) ^ e :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow e).trans
            (Nat.pow_le_pow_left (Nat.le_succ e) e))
      _ = m ^ e := by rw [hm, ← mul_pow, mul_comm]
      _ ≤ (m + 1) ^ e := Nat.pow_le_pow_left (Nat.le_succ m) e
  refine le_trans ?_ (Nat.le_of_mul_le_mul_left h2 e.factorial_pos)
  rw [mul_pow, ← pow_mul]
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hA (by omega))
  calc 16 = 16 ^ 1 := rfl
    _ ≤ 16 ^ e := Nat.pow_le_pow_right (by norm_num) he

end RidgeDepthSeparation
