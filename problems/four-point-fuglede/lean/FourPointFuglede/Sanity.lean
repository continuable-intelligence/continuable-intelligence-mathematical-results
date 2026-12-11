import FourPointFuglede.Extras

set_option autoImplicit false

/-!
# Checks of the definitions

* `extremal_spectrum`: the extremal matrix has exactly four distinct eigenvalues.
* `equality_witness`: the commutators of the equality case are not zero.
* `statement_witness`: the hypotheses of the statement are satisfiable.
* `ptolemyConstant_bounds`: the constant of four points lies between `1` and `3 / 2`.
* `square_constant`: for the four points `1, i, -1, -i` of a circle the constant is one.
* `normal_needed`: without normality there is no constant.
* `unitarilyInvariant_norm`: the operator norm is a unitarily invariant seminorm.
-/

namespace FourPointFuglede

open Complex
open scoped Matrix.Norms.L2Operator

theorem extremal_spectrum : (spectrum ℂ (Matrix.diagonal extremalPoints)).ncard = 4 := by
  rw [spectrum_diagonal, ← Set.image_univ,
    Set.ncard_image_of_injective _ extremalPoints_injective]
  simp [Set.ncard_univ]

/-- A normal matrix of order four with four distinct eigenvalues and a matrix with a nonzero
commutator and equality. -/
theorem equality_witness :
    ∃ A X : Matrix (Fin 4) (Fin 4) ℂ, IsStarNormal A ∧ (spectrum ℂ A).ncard = 4 ∧
      0 < ‖A * X - X * A‖ ∧ ‖star A * X - X * star A‖ = 3 / 2 * ‖A * X - X * A‖ := by
  obtain ⟨h₁, h₂⟩ := extremal_commutators
  refine ⟨Matrix.diagonal extremalPoints, extremalX, isStarNormal_diagonal _, extremal_spectrum,
    ?_, ?_⟩
  · rw [h₁]; norm_num
  · rw [h₁, h₂]; norm_num

theorem ptolemyConstant_bounds {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    1 ≤ ptolemyConstant a ∧ ptolemyConstant a ≤ 3 / 2 :=
  ⟨one_le_ptolemyConstant ha, ptolemyConstant_le ha⟩

theorem square_injective : Function.Injective (![1, I, -1, -I] : Fin 4 → ℂ) := by
  intro i j hij
  have h₁ := congrArg Complex.re hij
  have h₂ := congrArg Complex.im hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; norm_num at h₁; done)
    | (exfalso; norm_num at h₂)

theorem square_constant : ptolemyConstant ![1, I, -1, -I] = 1 := by
  rw [ptolemyConstant_eq_one_iff square_injective]
  simp [side]

/-- A nilpotent matrix of order two commutes with itself and not with its adjoint. -/
theorem normal_needed (c : ℝ) : ∃ A X : Matrix (Fin 2) (Fin 2) ℂ,
    (spectrum ℂ A).ncard ≤ 4 ∧ c * ‖A * X - X * A‖ < ‖star A * X - X * star A‖ := by
  refine ⟨!![0, 1; 0, 0], !![0, 1; 0, 0], ?_, ?_⟩
  · have h := spectrum_finite (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    have : spectrum ℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊆ {0} := by
      intro z hz
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
      simpa [Matrix.det_fin_two, Matrix.algebraMap_matrix_apply] using hz
    exact (Set.ncard_le_ncard this).trans (by simp)
  · rw [sub_self, norm_zero, mul_zero, norm_pos_iff]
    intro h
    have := congrFun (congrFun h 0) 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at this
    simp [Matrix.star_apply] at this

theorem unitarilyInvariant_norm (n : ℕ) :
    UnitarilyInvariant (normSeminorm ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  fun _ hU X => norm_unitary_mul hU X

/-- The hypotheses of the statement are satisfiable. -/
theorem statement_witness :
    (∃ (a : Fin 4 → ℂ) (_ : Function.Injective a), True) ∧
    (∃ (n : ℕ) (N : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ)) (_ : UnitarilyInvariant N)
      (A B _ : Matrix (Fin n) (Fin n) ℂ) (_ : IsStarNormal A) (_ : IsStarNormal B)
      (_ : (spectrum ℂ A ∪ spectrum ℂ B).ncard ≤ 4), True) ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A B _ : H →L[ℂ] H) (_ : IsStarNormal A) (_ : IsStarNormal B)
      (_ : (spectrum ℂ A ∪ spectrum ℂ B).encard ≤ 4), True := by
  refine ⟨⟨_, extremalPoints_injective, trivial⟩,
    ⟨4, _, unitarilyInvariant_norm 4, _, _, extremalX, isStarNormal_diagonal extremalPoints,
      isStarNormal_diagonal extremalPoints, ?_, trivial⟩,
    ⟨ℂ, inferInstance, inferInstance, inferInstance, 1, 1, 1, inferInstance, inferInstance, ?_,
      trivial⟩⟩
  · rw [Set.union_self, extremal_spectrum]
  · rw [Set.union_self, spectrum.one_eq, Set.encard_singleton]
    norm_num

end FourPointFuglede
