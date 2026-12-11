import FivePointFuglede.Main

set_option autoImplicit false

/-!
# Checks of the definitions

* `bipyramid_spectrum`: the diagonal matrix of the bipyramid has exactly five distinct eigenvalues.
* `bipyramid_witness`: its commutators with `confX` are not zero and their norms have ratio at
  least `(1 + √33) / 4`.
* `polygon_witness`: for `n ≥ 4` a normal matrix of order `n + 1` with eigenvalues in the centred
  `n`-gon, and a matrix with a nonzero commutator and ratio at least `(1 + √5) / 2`.
* `bordering_values`: `bordering 0 = 1`, `bordering 1 = (1 + √5) / 2`, `bordering (3 / 2) = 2`.
* `two_points`: two eigenvalues (the bordering of one point with constant `0`) have the constant
  `1`, the bordering value of `0`.
* `bordering_needs_nonneg`: the bordering clause fails for `c < 0` (one point has every constant,
  two points do not), so the side condition `0 ≤ c` is needed.
* `mobius_witness`, `statement_witness`: the hypotheses of the statement are satisfiable.
-/

namespace FivePointFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

theorem bipyramid_spectrum : (spectrum ℂ (Matrix.diagonal bipyramid)).ncard = 5 := by
  rw [spectrum_diagonal, ← Set.image_univ, Set.ncard_image_of_injective _ bipyramid_injective]
  simp [Set.ncard_univ]

theorem bipyramid_witness :
    0 < ‖Matrix.diagonal bipyramid * confX - confX * Matrix.diagonal bipyramid‖ ∧
      (1 + √33) / 4 * ‖Matrix.diagonal bipyramid * confX - confX * Matrix.diagonal bipyramid‖ ≤
        ‖star (Matrix.diagonal bipyramid) * confX - confX * star (Matrix.diagonal bipyramid)‖ := by
  rw [confX_commutators.1, confX_commutators.2]
  have h₁ := norm_confM
  have h₂ := norm_confY
  have h₃ : 0 ≤ √33 := Real.sqrt_nonneg _
  have hY : confY ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [confY] at this
  refine ⟨norm_pos_iff.2 hY, ?_⟩
  nlinarith [norm_nonneg confY]

theorem polygon_witness {n : ℕ} (hn : 4 ≤ n) :
    ∃ A X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsStarNormal A ∧
      spectrum ℂ A ⊆ centredPolygon n ∧ 0 < ‖A * X - X * A‖ ∧
        (1 + √5) / 2 * ‖A * X - X * A‖ ≤ ‖star A * X - X * star A‖ := by
  obtain ⟨A, X, hA, hAS, h0, hY, hE⟩ := polygon_extremal hn
  refine ⟨A, X, hA, hAS, norm_pos_iff.2 h0, ?_⟩
  have h5 : 0 ≤ (1 + √5) / 2 := by positivity
  nlinarith [norm_nonneg (A * X - X * A)]

theorem bordering_values :
    bordering 0 = 1 ∧ bordering 1 = (1 + √5) / 2 ∧ bordering (3 / 2) = 2 := by
  refine ⟨?_, bordering_one, bordering_three_halves⟩
  rw [bordering, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem zero_mem_point (p : ℂ) (n : ℕ) : (0 : ℝ) ∈ spectrumConstants {p} n := by
  intro A X hA hAS
  have hA' : A = algebraMap ℂ _ p := by
    have h : cfc (fun z : ℂ => z) A = cfc (fun _ => p) A := cfc_congr fun z hz => hAS hz
    rwa [cfc_id' ℂ (a := A), cfc_const p A] at h
  rw [hA', ← algebraMap_star_comm, Algebra.commutes, sub_self, norm_zero, zero_mul]

theorem neg_one_mem_zero (n : ℕ) : (-1 : ℝ) ∈ spectrumConstants {0} n := by
  intro A X hA hAS
  have hA' : A = 0 := by
    have h : cfc (fun z : ℂ => z) A = cfc (fun _ => (0 : ℂ)) A := cfc_congr fun z hz => hAS hz
    rwa [cfc_id' ℂ (a := A), cfc_const_zero] at h
  simp [hA']

/-- Two points have no constant below `1`: `diag(0, 1)` is Hermitian. -/
theorem two_points_le {c : ℝ} (hc : c ∈ spectrumConstants (insert 1 {0}) 2) : 1 ≤ c := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1] with hAdef
  have hA : IsStarNormal A := isStarNormal_diagonal _
  have hs : star A = A := by
    rw [hAdef, star_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  have hAS : spectrum ℂ A ⊆ insert 1 {0} := by
    rw [hAdef, spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp
  set X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have h := hc A X hA hAS
  rw [hs] at h
  have hD : A * X - X * A ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 1
    rw [hAdef, commutator_diagonal] at this
    simp [X] at this
  have hpos := norm_pos_iff.2 hD
  nlinarith

/-- The side condition `0 ≤ c` of the bordering clause is needed. -/
theorem bordering_needs_nonneg :
    (-1 : ℝ) ∈ spectrumConstants {0} 2 ∧ bordering (-1) ∉ spectrumConstants (insert 1 {0}) 2 := by
  refine ⟨neg_one_mem_zero 2, fun h => ?_⟩
  have h₁ := two_points_le h
  have h₂ : √(5 : ℝ) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [bordering] at h₁
  norm_num at h₁
  linarith

/-- Bordering is sharp for one point and constant `0`: two points have the least constant `1`. -/
theorem two_points :
    IsLeast {c : ℝ | ∀ n, c ∈ spectrumConstants (insert 1 {0}) n} (bordering 0) := by
  refine ⟨fun n => bordering_mem le_rfl (zero_mem_point 0 n), fun c hc => ?_⟩
  rw [bordering_values.1]
  exact two_points_le (hc 2)

/-- The hypotheses of the statement are satisfiable. -/
theorem statement_witness :
    (∃ (_ : ℕ), True) ∧
    (∃ (c : ℝ) (_ : c ∈ matrixConstants (Matrix.diagonal bipyramid)), True) ∧
    (∃ (S : Set ℂ) (_ : ℂ) (c : ℝ) (n : ℕ) (_ : 0 ≤ c) (_ : c ∈ spectrumConstants S n), True) ∧
    (∃ (S : Set ℂ) (a b c d : ℂ) (_ : ℕ) (_ : a * d - b * c ≠ 0) (_ : ∀ z ∈ S, c * z + d ≠ 0),
      True) ∧
    (∃ (_ : Set ℂ) (_ : ℕ), True) ∧
    (∃ (n : ℕ) (_ : 4 ≤ n) (c : ℝ) (_ : c ∈ spectrumConstants (centredPolygon n) (n + 1)), True) :=
  ⟨⟨0, trivial⟩,
    ⟨2, fun X => two_mem 5 _ X (isStarNormal_diagonal _) bipyramid_spectrum.le, trivial⟩,
    ⟨{0}, 1, 0, 2, le_rfl, zero_mem_point 0 2, trivial⟩,
    ⟨Set.univ, 1, 0, 0, 1, 0, by norm_num, fun _ _ => by norm_num, trivial⟩, ⟨∅, 0, trivial⟩,
    ⟨4, le_rfl, _, golden_mem (by norm_num) 5, trivial⟩⟩

end FivePointFuglede
