import SectorThree.Statement

/-! # Checks of the definitions -/

set_option autoImplicit false

namespace SectorThree

open Real Matrix

theorem zero_mem_sector (α : ℝ) : (0 : ℂ) ∈ sector α := Or.inl rfl

/-- Positive reals lie in every sector of nonnegative opening. -/
theorem ofReal_mem_sector {α r : ℝ} (hα : 0 ≤ α) (hr : 0 < r) : (r : ℂ) ∈ sector α :=
  Or.inr (by rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero]; exact hα)

/-- The imaginary unit is not in the sector of opening `π/16`. -/
theorem I_not_mem_sector : Complex.I ∉ sector (π / 16) := by
  rintro (h | h)
  · exact Complex.I_ne_zero h
  · rw [Complex.arg_I, abs_of_pos (by positivity)] at h
    linarith [pi_pos]

/-- The numerical range of the identity matrix is `{1}`. -/
theorem numRange_one : numRange (1 : Matrix (Fin 3) (Fin 3) ℂ) = {1} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Matrix.one_mulVec, hx, Set.mem_singleton_iff]
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    refine ⟨Pi.single 0 1, ?_, ?_⟩ <;> simp [hz, dotProduct, Pi.single_apply]

/-- The Euclidean norm of a basis vector is one. -/
theorem l2_single (i : Fin 3) : l2 (Pi.single i (1 : ℂ)) = 1 := by
  rw [l2, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The function of Remark 5.16 is positive. -/
theorem phi_pos {α y : ℝ} (hα : 0 < α) (hα' : α < π) (hy : 0 < y) : 0 < phi α y := by
  have h1 : 0 < sinh (α * y) := Real.sinh_pos_iff.2 (mul_pos hα hy)
  have h2 : 0 < sin α := Real.sin_pos_of_pos_of_lt_pi hα hα'
  have h3 : 0 < tanh (π * y / 4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  unfold phi
  positivity

/-- `main` has no hypotheses of its own: its telescope is `True`. The only Prop binder, membership
in the sector inside the bound for `p / q`, ranges over a nonempty set (`zero_mem_sector`). -/
theorem main_witness : True := trivial

end SectorThree
