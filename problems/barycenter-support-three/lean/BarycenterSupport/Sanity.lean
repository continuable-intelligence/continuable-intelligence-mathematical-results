import BarycenterSupport.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace BarycenterSupport

open MeasureTheory

/-- The telescope of the statement is inhabited. -/
theorem main_witness : ∃ (d : ℕ) (_ _ _ : Fin 3 → E d), True :=
  ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, trivial⟩

/-- The subject hypothesis of the second conjunct is satisfiable: every configuration has a
barycenter. -/
theorem exists_barycenter : ∀ (d : ℕ) (x y z : Fin 3 → E d),
    ∃ ν, IsBarycenter ![uniform x, uniform y, uniform z] ν :=
  fun d x y z => (main.1 d x y z).elim fun ν h => ⟨ν, h.1⟩

/-- A uniform measure on three points is a probability measure. -/
theorem uniform_univ {d : ℕ} (x : Fin 3 → E d) : uniform x Set.univ = 1 := by
  simp only [uniform, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [ENNReal.mul_inv_cancel]

end BarycenterSupport
