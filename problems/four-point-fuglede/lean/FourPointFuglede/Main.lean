import FourPointFuglede.Lower

set_option autoImplicit false

/-!
# The main theorem
-/

namespace FourPointFuglede

open scoped Matrix.Norms.L2Operator

theorem spectrum_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (spectrum ℂ A).Finite :=
  Module.End.finite_spectrum (Matrix.toLin' A) |>.subset (by rw [Matrix.spectrum_toLin'])

theorem isStarNormal_diagonal {n : ℕ} (a : Fin n → ℂ) : IsStarNormal (Matrix.diagonal a) := by
  constructor
  rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm]

theorem three_halves_mem (n : ℕ) : 3 / 2 ∈ fourConstants n := by
  intro A X hA h
  refine norm_le_three_halves hA hA ?_ X
  rw [Set.union_self, ← (spectrum_finite A).cast_ncard_eq]
  exact_mod_cast h

theorem three_halves_le {c : ℝ} (hc : c ∈ fourConstants 4) : 3 / 2 ≤ c := by
  rw [← ptolemyConstant_extremalPoints]
  refine le_of_mem_matrixConstants extremalPoints_injective fun X =>
    hc _ X (isStarNormal_diagonal _) ?_
  rw [spectrum_diagonal, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp [Set.ncard_univ]

theorem main : Statement := by
  refine ⟨⟨⟨three_halves_mem, fun c hc => three_halves_le (hc 4)⟩, three_halves_mem 4,
    fun c hc => three_halves_le hc⟩, fun a ha => ⟨⟨fun n A X hA h => ?_, fun c hc => ?_⟩,
      fun X => ?_, fun c hc => le_of_mem_matrixConstants ha hc⟩, fun n N hN A B X hA hB h => ?_,
        fun H _ _ _ A B X hA hB h => norm_le_three_halves hA hB h X⟩
  · exact norm_le ha hA hA h h X
  · refine le_of_mem_matrixConstants ha fun X => hc 4 _ X (isStarNormal_diagonal _) ?_
    rw [spectrum_diagonal]
  · have := isStarNormal_diagonal a
    exact norm_le ha this this (spectrum_diagonal a).subset (spectrum_diagonal a).subset X
  · refine seminorm_le_three_halves N hN hA hB ?_ X
    rw [← ((spectrum_finite A).union (spectrum_finite B)).cast_ncard_eq]
    exact_mod_cast h

end FourPointFuglede
