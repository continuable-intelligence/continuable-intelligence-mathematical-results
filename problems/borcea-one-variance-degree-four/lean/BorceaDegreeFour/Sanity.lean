import BorceaDegreeFour.Statement

set_option autoImplicit false

/-!
# Sanity of the statement

* `pVariance_one_le`, `le_pVariance_one`, `pVariance_nonneg`: the infimum in `pVariance 1 F` is the
  greatest lower bound of the mean distances `(1/n) ∑_k |z_k - c|` over `c ∈ ℂ` (the function is
  bounded below by `0`, so the infimum is not a junk value of `⨅`).
* `witness`: `F = z (z - 1)` has degree two, real zeros `0, 1`, and `0` is its smallest zero, so
  the hypotheses of `StatementRealExtreme` are satisfiable; `witness_pVariance_le` gives
  `σ_1(F) ≤ 1/2`.
* `degree_one_fails`: for `F = z` (degree one) no critical point exists, so the hypothesis
  `2 ≤ deg F` of the source cannot be dropped.

For `Statement` (degree four):
* `degreeFour_witness`: `(z - 1)^4` has degree four and a zero, so the hypotheses are satisfiable.
* `exists_critical_of_multiple`: a multiple zero is itself a critical point, so the conclusion holds
  at it with distance `0` (any degree at least one); the content of `Statement` is at the
  simple zeros.
* `degreeFour_all_equal`: all four zeros equal, `F = (z - c)^4`: the conclusion holds at its
  zero and `σ_1(F) = 0`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- The mean distance from the zeros of `F` to `c`. -/
noncomputable def meanDist (F : ℂ[X]) (c : ℂ) : ℝ :=
  (F.roots.map fun z => ‖z - c‖).sum / F.natDegree

lemma meanDist_nonneg (F : ℂ[X]) (c : ℂ) : 0 ≤ meanDist F c := by
  unfold meanDist
  refine div_nonneg (Multiset.sum_nonneg fun x hx => ?_) (Nat.cast_nonneg _)
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
  exact norm_nonneg _

lemma pVariance_one_eq (F : ℂ[X]) : pVariance 1 F = ⨅ c : ℂ, meanDist F c := by
  unfold pVariance meanDist
  simp

lemma bddBelow_meanDist (F : ℂ[X]) : BddBelow (Set.range (meanDist F)) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact meanDist_nonneg F c⟩

/-- `σ_1(F)` is at most the mean distance to any center. -/
theorem pVariance_one_le (F : ℂ[X]) (c : ℂ) : pVariance 1 F ≤ meanDist F c := by
  rw [pVariance_one_eq]
  exact ciInf_le (bddBelow_meanDist F) c

/-- A common lower bound of the mean distances is a lower bound of `σ_1(F)`. -/
theorem le_pVariance_one (F : ℂ[X]) (t : ℝ) (h : ∀ c : ℂ, t ≤ meanDist F c) :
    t ≤ pVariance 1 F := by
  rw [pVariance_one_eq]
  exact le_ciInf h

theorem pVariance_nonneg (F : ℂ[X]) : 0 ≤ pVariance 1 F :=
  le_pVariance_one F 0 (meanDist_nonneg F)

/-- The witness `z (z - 1)`. -/
noncomputable def witnessPoly : ℂ[X] := X * (X - C 1)

lemma witness_roots : witnessPoly.roots = {0, 1} := by
  unfold witnessPoly
  rw [roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)), roots_X, roots_X_sub_C]
  rfl

lemma witness_natDegree : witnessPoly.natDegree = 2 := by
  unfold witnessPoly
  rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]

/-- The hypotheses of `StatementRealExtreme` are satisfiable. -/
theorem witness :
    2 ≤ witnessPoly.natDegree ∧ (∀ z ∈ witnessPoly.roots, z.im = 0) ∧
      ∃ a ∈ witnessPoly.roots, ∀ z ∈ witnessPoly.roots, a.re ≤ z.re := by
  refine ⟨by rw [witness_natDegree], ?_, 0, ?_, ?_⟩
  · intro z hz
    rw [witness_roots] at hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · simp
    · rw [Multiset.mem_singleton.mp hz]; simp
  · rw [witness_roots]; simp
  · intro z hz
    rw [witness_roots] at hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · simp
    · rw [Multiset.mem_singleton.mp hz]; simp

/-- On the witness, `σ_1 ≤ 1/2` (center `c = 0`). -/
theorem witness_pVariance_le : pVariance 1 witnessPoly ≤ 1 / 2 := by
  refine (pVariance_one_le _ 0).trans (le_of_eq ?_)
  unfold meanDist
  rw [witness_roots, witness_natDegree]
  simp

/-- Degree one: `F = z` has no critical point, so the conclusion fails; the hypothesis
`2 ≤ deg F` is necessary. -/
theorem degree_one_fails :
    ¬ ∃ ζ ∈ (derivative (X : ℂ[X])).roots, ‖(0 : ℂ) - ζ‖ ≤ pVariance 1 X := by
  rintro ⟨ζ, hζ, -⟩
  simp at hζ

/-! ## Degree four -/

theorem degreeFour_witness : ∃ F : ℂ[X], F.natDegree = 4 ∧ ∃ a, a ∈ F.roots :=
  ⟨(X - C 1) ^ 4, by rw [natDegree_pow, natDegree_X_sub_C], 1, by
    rw [roots_pow, roots_X_sub_C]; simp⟩

/-- A multiple zero is a critical point. -/
theorem exists_critical_of_multiple (F : ℂ[X]) (hF : 1 ≤ F.natDegree) (a : ℂ)
    (ha : 1 < F.rootMultiplicity a) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  have hd : derivative F ≠ 0 := derivative_ne_zero.mpr (by omega)
  refine ⟨a, (mem_roots hd).mpr ((one_lt_rootMultiplicity_iff_isRoot hF0).mp ha).2, ?_⟩
  rw [sub_self, norm_zero]
  exact pVariance_nonneg F

/-- All four zeros equal. -/
theorem degreeFour_all_equal (c : ℂ) :
    ((X - C c) ^ 4).natDegree = 4 ∧ ((X - C c) ^ 4).roots = Multiset.replicate 4 c ∧
      (∃ ζ ∈ (derivative ((X - C c) ^ 4)).roots, ‖c - ζ‖ ≤ pVariance 1 ((X - C c) ^ 4)) ∧
      pVariance 1 ((X - C c) ^ 4) = 0 := by
  have hdeg : ((X - C c) ^ 4).natDegree = 4 := by rw [natDegree_pow, natDegree_X_sub_C]
  have hroots : ((X - C c) ^ 4).roots = Multiset.replicate 4 c := by
    rw [roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]
  refine ⟨hdeg, hroots, ?_, ?_⟩
  · refine exists_critical_of_multiple _ (by rw [hdeg]; norm_num) c ?_
    rw [rootMultiplicity_X_sub_C_pow]; norm_num
  · refine le_antisymm ((pVariance_one_le _ c).trans (le_of_eq ?_)) (pVariance_nonneg _)
    unfold meanDist
    rw [hroots]
    simp

end BorceaDegreeFour
