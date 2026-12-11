import SsmOneFamilyExplicit.Bridge
import SsmOneFamilyExplicit.Upper

set_option autoImplicit false

/-!
# The theorem
-/

namespace SsmOneFamilyExplicit

/-- The strong form: at every depth `L` a solving SSM has `r ≤ L (d + 1) + 1` or
`r² < (d² + d) p`. -/
theorem strong_form (r L d m p : ℕ) (S : SSM L d m) (hL : 1 ≤ L)
    (hS : Solves S (composition r (Kexp r))) (hp : HasPrecision S (composition r (Kexp r)) p) :
    r ≤ L * (d + 1) + 1 ∨ r ^ 2 < (d ^ 2 + d) * p :=
  kexp_strong r L d m p S hL hS hp

theorem main : ExplicitStatement := by
  refine ⟨fun r L d m p S hL hd hp hS hP => ?_, fun L r hL hr => upper L r (Kexp r) hL hr⟩
  have hdd : d ≤ d ^ 2 := by nlinarith
  rcases strong_form r L d m p S hL hS hP with h | h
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

/-- With one layer and one bit, `r - 1 ≤ 2 d`, against `d = 2 r` in the construction. -/
theorem one_layer_one_bit (r d m : ℕ) (S : SSM 1 d m) (hd : 1 ≤ d)
    (hS : Solves S (composition r (Kexp r))) (hP : HasPrecision S (composition r (Kexp r)) 1) :
    r - 1 ≤ 2 * d := by
  have h := main.1 r 1 d m 1 S le_rfl hd le_rfl hS hP
  have h2 : (r - 1) ^ 2 ≤ (2 * d) ^ 2 := by
    calc (r - 1) ^ 2 ≤ _ := h
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by omega)).mp h2

end SsmOneFamilyExplicit
