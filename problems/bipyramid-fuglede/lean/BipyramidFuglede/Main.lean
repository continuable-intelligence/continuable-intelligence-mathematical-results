import BipyramidFuglede.Upper
import FivePointFuglede.Bipyramid
import FivePointFuglede.Mobius

set_option autoImplicit false

/-!
# The main theorem

Upper bound: `t_mem` (a factorisation of Haagerup tensor form). Lower bound: the conference
matrix of order five
(`FivePointFuglede.bipyramid_le`, copied). Fractional linear maps and conjugation:
`FivePointFuglede.mobius_eq` and `FivePointFuglede.conj_eq` (copied); the definitions here
are those of the copied files, word for word.
-/

namespace BipyramidFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

theorem isStarNormal_diagonal {n : ℕ} (a : Fin n → ℂ) : IsStarNormal (Matrix.diagonal a) := by
  constructor
  rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm]

theorem bipyramid_eq_pts : FivePointFuglede.bipyramid = pts := by
  funext i
  fin_cases i <;> simp [FivePointFuglede.bipyramid, pts, sqrt3_I]

theorem range_bipyramid : Set.range FivePointFuglede.bipyramid = bipyramidSet := by
  rw [bipyramid_eq_pts, range_pts]

/-- Order five already needs the constant `t`. -/
theorem le_of_mem_five {c : ℝ} (hc : c ∈ spectrumConstants bipyramidSet 5) : t ≤ c :=
  FivePointFuglede.bipyramid_le fun X => hc _ X (isStarNormal_diagonal _)
    (by rw [spectrum_diagonal, range_bipyramid])

theorem least : IsLeast {c : ℝ | ∀ n, c ∈ spectrumConstants bipyramidSet n} t :=
  ⟨t_mem, fun _ hc => le_of_mem_five (hc 5)⟩

theorem least_of_eq {S : Set ℂ}
    (h : ∀ n, spectrumConstants S n = spectrumConstants bipyramidSet n) :
    IsLeast {c : ℝ | ∀ n, c ∈ spectrumConstants S n} t := by
  have e : {c : ℝ | ∀ n, c ∈ spectrumConstants S n} =
      {c : ℝ | ∀ n, c ∈ spectrumConstants bipyramidSet n} := by
    ext c
    simp only [Set.mem_ofPred_eq, h]
  rw [e]
  exact least

theorem mobius_eq {a b c d : ℂ} (hΔ : a * d - b * c ≠ 0) (hS : ∀ z ∈ bipyramidSet, c * z + d ≠ 0)
    (n : ℕ) : spectrumConstants (mobius a b c d '' bipyramidSet) n =
      spectrumConstants bipyramidSet n :=
  FivePointFuglede.mobius_eq hΔ hS

theorem conj_mobius_eq {a b c d : ℂ} (hΔ : a * d - b * c ≠ 0)
    (hS : ∀ z ∈ bipyramidSet, c * z + d ≠ 0) (n : ℕ) :
    spectrumConstants (conj '' (mobius a b c d '' bipyramidSet)) n =
      spectrumConstants bipyramidSet n :=
  (FivePointFuglede.conj_eq _ n).trans (mobius_eq hΔ hS n)

theorem main : Statement :=
  ⟨least, fun _ hc => le_of_mem_five hc, fun _ _ _ _ hΔ hS =>
    ⟨least_of_eq (mobius_eq hΔ hS), least_of_eq (conj_mobius_eq hΔ hS)⟩⟩

end BipyramidFuglede
