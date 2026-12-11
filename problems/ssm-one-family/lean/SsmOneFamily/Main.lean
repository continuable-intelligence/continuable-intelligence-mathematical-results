import SsmOneFamily.Bridge
import SsmOneFamily.Upper

set_option autoImplicit false

/-!
# The theorem
-/

namespace SsmOneFamily

/-- The strong form: at every depth `L` a solving SSM has `r ≤ L (d + 1) + 1` or
`r² < (d² + d) p`; and every depth solves the task with `d = 2 r` and one bit. -/
theorem strong_form : ∃ K : ℕ → ℕ,
    (∀ (r L d m p : ℕ) (S : SSM L d m), 1 ≤ L → Solves S (composition r (K r)) →
      HasPrecision S (composition r (K r)) p → r ≤ L * (d + 1) + 1 ∨ r ^ 2 < (d ^ 2 + d) * p) ∧
    ∀ L r : ℕ, 1 ≤ L → 1 ≤ r → ∃ (m : ℕ) (S : SSM L (2 * r) m),
      Solves S (composition r (K r)) ∧ HasFullPrecision S (composition r (K r)) 1 := by
  obtain ⟨K, hK⟩ := exists_length_strong
  exact ⟨K, hK, fun L r hL hr => upper L r (K r) hL hr⟩

theorem main : Statement := by
  obtain ⟨K, hK, hU⟩ := strong_form
  refine ⟨K, fun r L d m p S hL hd hp hS hP => ?_, hU⟩
  have hdd : d ≤ d ^ 2 := by nlinarith
  rcases hK r L d m p S hL hS hP with h | h
  · have h1 : r - 1 ≤ 2 * (L * d) := by
      have : L * (d + 1) ≤ L * (2 * d) := Nat.mul_le_mul le_rfl (by omega)
      have h2 : L * (2 * d) = 2 * (L * d) := by ring
      omega
    calc (r - 1) ^ 2 ≤ (2 * (L * d)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * L ^ 2 * d ^ 2 * 1 := by ring
      _ ≤ 4 * L ^ 2 * d ^ 2 * p := Nat.mul_le_mul le_rfl hp
  · have h1 : (r - 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
    have h2 : (d ^ 2 + d) * p ≤ 2 * d ^ 2 * p := Nat.mul_le_mul (by omega) le_rfl
    have h3 : 2 * d ^ 2 * p ≤ 4 * L ^ 2 * d ^ 2 * p := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) le_rfl
      omega
    omega

/-- The bound (a) with one layer and one bit is linear in the dimension, so the dimension of the
construction is optimal up to the factor four there. -/
theorem one_layer_one_bit : ∃ K : ℕ → ℕ, ∀ (r d m : ℕ) (S : SSM 1 d m), 1 ≤ d →
    Solves S (composition r (K r)) → HasPrecision S (composition r (K r)) 1 → r - 1 ≤ 2 * d := by
  obtain ⟨K, hK, -⟩ := main
  refine ⟨K, fun r d m S hd hS hP => ?_⟩
  have h := hK r 1 d m 1 S le_rfl hd le_rfl hS hP
  have h2 : (r - 1) ^ 2 ≤ (2 * d) ^ 2 := by
    calc (r - 1) ^ 2 ≤ _ := h
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by omega)).mp h2

end SsmOneFamily
