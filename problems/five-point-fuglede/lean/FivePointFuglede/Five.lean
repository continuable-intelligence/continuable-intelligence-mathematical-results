import FivePointFuglede.Bipyramid
import FivePointFuglede.Border
import FivePointFuglede.FourPointUpper

set_option autoImplicit false

/-!
# Five eigenvalues

Four of the five eigenvalues have the constant `3 / 2` (the bound for four eigenvalues),
and bordering by the fifth gives `(3/2 + √(9/4 + 4)) / 2 = 2`. The bipyramid gives the lower bound.
-/

namespace FivePointFuglede

open scoped Matrix.Norms.L2Operator

theorem isStarNormal_diagonal {n : ℕ} (a : Fin n → ℂ) : IsStarNormal (Matrix.diagonal a) := by
  constructor
  rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm]

theorem bordering_three_halves : bordering (3 / 2) = 2 := by
  have h : √((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
    rw [show (3 / 2 : ℝ) ^ 2 + 4 = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [bordering, h]
  norm_num

theorem three_halves_mem {S : Set ℂ} (hfin : S.Finite) (hS : S.ncard ≤ 4) (n : ℕ) :
    (3 / 2 : ℝ) ∈ spectrumConstants S n := by
  intro A X hA hAS
  refine FourPoint.norm_le_three_halves hA hA ?_ X
  rw [Set.union_self]
  refine (Set.encard_le_encard hAS).trans ?_
  rw [hfin.cast_ncard_eq.symm]
  exact_mod_cast hS

theorem two_mem (n : ℕ) : (2 : ℝ) ∈ fiveConstants n := by
  intro A X hA h5
  have hfin := spectrum_finite A
  rcases (spectrum ℂ A).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · have h := three_halves_mem Set.finite_empty (by simp) n
    have hb := bordering_mem (p := 0) (by norm_num) h
    rw [bordering_three_halves] at hb
    exact hb A X hA (by rw [he]; exact Set.empty_subset _)
  · have hS : (spectrum ℂ A \ {p}).ncard ≤ 4 := by
      rw [Set.ncard_sdiff_singleton_of_mem hp]
      omega
    have h := three_halves_mem (hfin.sdiff) hS n
    have hb := bordering_mem (p := p) (by norm_num) h
    rw [bordering_three_halves] at hb
    refine hb A X hA fun z hz => ?_
    by_cases hzp : z = p
    · exact Or.inl hzp
    · exact Or.inr ⟨hz, hzp⟩

theorem bipyramid_mem_le {c : ℝ} (hc : c ∈ fiveConstants 5) : (1 + √33) / 4 ≤ c := by
  refine bipyramid_le fun X => hc _ X (isStarNormal_diagonal _) ?_
  rw [spectrum_diagonal, ← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp [Set.ncard_univ]

/-- The least constant for five eigenvalues exists and lies between `(1 + √33) / 4` and `2`. -/
theorem exists_least :
    ∃ c₅ : ℝ, IsLeast {c : ℝ | ∀ n, c ∈ fiveConstants n} c₅ ∧ (1 + √33) / 4 ≤ c₅ ∧ c₅ ≤ 2 := by
  set K := {c : ℝ | ∀ n, c ∈ fiveConstants n} with hK
  have hclosed : IsClosed K := by
    have e : K = ⋂ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
        (_ : IsStarNormal A) (_ : (spectrum ℂ A).ncard ≤ 5),
          {c : ℝ | ‖star A * X - X * star A‖ ≤ c * ‖A * X - X * A‖} := by
      ext c
      simp [hK, fiveConstants]
    rw [e]
    exact isClosed_iInter fun n => isClosed_iInter fun A => isClosed_iInter fun X =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.mul continuous_const)
  have hne : K.Nonempty := ⟨2, two_mem⟩
  have hlow : ∀ c ∈ K, (1 + √33) / 4 ≤ c := fun c hc => bipyramid_mem_le (hc 5)
  have hbdd : BddBelow K := ⟨_, hlow⟩
  exact ⟨sInf K, ⟨hclosed.csInf_mem hne hbdd, fun c hc => csInf_le hbdd hc⟩,
    le_csInf hne hlow, csInf_le hbdd two_mem⟩

end FivePointFuglede
