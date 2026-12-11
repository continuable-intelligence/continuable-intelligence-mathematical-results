import HarmonicCubic.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace HarmonicCubic

open MvPolynomial

/-- The hypotheses of the statement are satisfiable: the form `x₁ x₂ x₃`. -/
theorem main_witness : ∃ (p : MvPolynomial (Fin 3) ℝ) (_ : p ≠ 0) (_ : IsHarmonicCubic p), True :=
  ⟨prodForm, prodForm_ne_zero, isHarmonicCubic_prodForm, trivial⟩

/-- The values of the two norms at `x₁ x₂ x₃`. -/
theorem prodForm_norms : supNorm prodForm ^ 2 = 1 / 27 ∧ meanSq prodForm = 1 / 105 :=
  ⟨supNorm_prodForm, meanSq_prodForm⟩

/-- The sup norm is a maximum. -/
theorem supNorm_attained (p : MvPolynomial (Fin 3) ℝ) :
    ∃ x : Space 3, ‖x‖ = 1 ∧ |val p x| = supNorm p := exists_eq_supNorm p

/-- The mean of the square of a nonzero harmonic cubic form is positive, so the ratio is a quotient
with a nonzero denominator. -/
theorem meanSq_pos {p : MvPolynomial (Fin 3) ℝ} (hp0 : p ≠ 0) (hp : IsHarmonicCubic p) :
    0 < meanSq p := by
  obtain ⟨m, A, a, hm, hval, ha, h0, H⟩ := exists_normal hp0 hp
  obtain ⟨b, κ, c, β, hb, hc, h1, h2, h3, h5, h4, h6, h8, h7, h9, hle, heq⟩ :=
    normal_form ha.2 h0 H
  have hval' : ∀ x, val p x = m * val (cubic a) (A.symm x) := fun x => by
    rw [← hval, A.apply_symm_apply]
  rw [meanSq_of_val hp.1 ha.1 A.symm hval', meanSq_normal h0 h1 h2 h3 h5 h4 h6 h8 h7 h9 ha.1]
  positivity

/-- The cube of a coordinate is not harmonic. -/
theorem not_isHarmonicCubic_cube : ¬ IsHarmonicCubic (X 0 ^ 3 : MvPolynomial (Fin 3) ℝ) := by
  intro h
  have e : (X 0 ^ 3 : MvPolynomial (Fin 3) ℝ) = cubic ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    simp [cubic]
  have h2 := h.2
  rw [e, laplacian_cubic] at h2
  have := congrArg (eval ![1, 0, 0]) h2
  simp at this

end HarmonicCubic
