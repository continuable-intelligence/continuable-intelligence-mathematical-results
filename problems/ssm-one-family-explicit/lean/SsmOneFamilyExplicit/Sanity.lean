import SsmOneFamilyExplicit.Model

set_option autoImplicit false

/-!
# Readability checks

The bound (a) compared with the bound `N ≤ 2 L (d² + d) p + 1` that holds for every composition
task of at least `L` functions: the first is quadratic in the alphabet, the second linear.
-/

namespace SsmOneFamilyExplicit

/-- One function: the answer is `f_0(a)`. -/
theorem answer_one {N : ℕ} (a : Fin N) (f : Fin 1 → Fin N → Fin N) :
    (composition N 1).answer (a, f) = f 0 a := by
  simp [composition, pointer]

/-- Two functions: the answer is `f_1(f_0(a))`. -/
theorem answer_two {N : ℕ} (a : Fin N) (f : Fin 2 → Fin N → Fin N) :
    (composition N 2).answer (a, f) = f 1 (f 0 a) := by
  simp [composition, pointer]

/-- At `r = 100`, `L = 1`, `d = 7`, `p = 1` the linear bound allows a model and (a) does not. -/
theorem sharper_example :
    100 ≤ 2 * 1 * (7 ^ 2 + 7) * 1 + 1 ∧ ¬ (100 - 1) ^ 2 ≤ 4 * 1 ^ 2 * 7 ^ 2 * 1 := by
  norm_num

/-- Under (a) with one layer and one bit the dimension is at least `(r - 1) / 2`. -/
theorem dimension_of_bound {r d : ℕ} (h : (r - 1) ^ 2 ≤ 4 * 1 ^ 2 * d ^ 2 * 1) : r - 1 ≤ 2 * d := by
  have : (r - 1) ^ 2 ≤ (2 * d) ^ 2 := by
    calc (r - 1) ^ 2 ≤ _ := h
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by omega)).mp this

end SsmOneFamilyExplicit
