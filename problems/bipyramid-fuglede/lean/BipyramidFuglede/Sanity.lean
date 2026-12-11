import BipyramidFuglede.Main

set_option autoImplicit false

/-!
# Checks of the definitions

* `t_eq`, `t_rel`, `t_bounds`: `t = (1 + √33) / 4` is the positive root of `2t² - t - 4`, and
  `3/2 < t < 2`.
* `bipyramidSet_ncard`: the set has exactly five points.
* `conj_bipyramidSet`: the set is symmetric under conjugation. Since `conj (T z) = T' (conj z)`
  with `T'` the map with conjugated coefficients, which is again finite on the set, the conjugate
  half of item 3 of the statement follows from its first half.
* `bipyramid_vertices`: `T z = (1 - z) / (1 + z)` sends `0, 1, ω, ω²` to `1, 0, -i√3, i√3`, and
  `‖ω‖ = 1`; with `T ∞ = -1` the five points are the image of `0, ∞, 1, ω, ω²`.
* `bipyramid_witness`: a matrix `X` with a nonzero commutator and ratio at least `t` for the
  diagonal matrix of the points.
* `mobius_example`: `z ↦ 1 / (z - 2)` is finite on the points and satisfies the hypotheses.
* `statement_witness`: the hypotheses of the statement are satisfiable.
-/

namespace BipyramidFuglede

open ComplexConjugate
open scoped Matrix.Norms.L2Operator

theorem t_eq : t = (1 + √33) / 4 := rfl

theorem t_bounds : 3 / 2 < t ∧ t < 2 := by
  have h := t_rel
  have h₁ := one_le_t
  constructor <;> nlinarith

theorem bipyramidSet_ncard : bipyramidSet.ncard = 5 := by
  rw [← range_pts, ← Set.image_univ, Set.ncard_image_of_injective _ pts_injective]
  simp [Set.ncard_univ]

theorem conj_bipyramidSet : conj '' bipyramidSet = bipyramidSet := by
  rw [← range_pts, ← Set.range_comp]
  ext z
  simp only [Set.mem_range, Function.comp_apply, conj_pts]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, by simp [pts, cpts]⟩, ⟨3, by simp [pts, cpts]⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨4, by simp [pts, cpts]⟩, ⟨3, by simp [pts, cpts]⟩]

/-- `T z = (1 - z) / (1 + z)` sends `0, 1, ω, ω²` to `1, 0, -i√3, i√3`, and `ω` has modulus one. -/
theorem bipyramid_vertices :
    mobius (-1) 1 1 1 0 = 1 ∧ mobius (-1) 1 1 1 1 = 0 ∧
      mobius (-1) 1 1 1 ω = -(√3 * Complex.I) ∧ mobius (-1) 1 1 1 (ω ^ 2) = √3 * Complex.I ∧
      ‖ω‖ = 1 := by
  have hω := ω_rel
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h] at hω
    norm_num at hω
  have hω1 : (1 : ℂ) * ω + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp [ω] at h'
  have hω2 : (1 : ℂ) * ω ^ 2 + 1 ≠ 0 := by
    intro h
    exact hω0 (by linear_combination hω - h)
  refine ⟨by simp [mobius], by norm_num [mobius], ?_, ?_, ?_⟩
  · unfold mobius
    rw [sqrt3_I, div_eq_iff hω1]
    linear_combination 2 * hω
  · unfold mobius
    rw [sqrt3_I, div_eq_iff hω2]
    linear_combination (-2 * ω) * hω
  · exact Complex.norm_eq_one_of_pow_eq_one (n := 3) (by linear_combination (ω - 1) * hω)
      (by norm_num)

theorem bipyramid_witness :
    let A := Matrix.diagonal FivePointFuglede.bipyramid
    0 < ‖A * FivePointFuglede.confX - FivePointFuglede.confX * A‖ ∧
      t * ‖A * FivePointFuglede.confX - FivePointFuglede.confX * A‖ ≤
        ‖star A * FivePointFuglede.confX - FivePointFuglede.confX * star A‖ := by
  intro A
  rw [FivePointFuglede.confX_commutators.1, FivePointFuglede.confX_commutators.2]
  have h₁ := FivePointFuglede.norm_confM
  have h₂ := FivePointFuglede.norm_confY
  have h₃ : 0 ≤ √33 := Real.sqrt_nonneg _
  have hY : FivePointFuglede.confY ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [FivePointFuglede.confY] at this
  refine ⟨norm_pos_iff.2 hY, ?_⟩
  rw [t_eq]
  nlinarith [norm_nonneg FivePointFuglede.confY]

/-- `z ↦ 1 / (z - 2)`, that is `a = 0`, `b = 1`, `c = 1`, `d = -2`, satisfies the hypotheses of
item 3. -/
theorem mobius_example :
    (0 : ℂ) * -2 - 1 * 1 ≠ 0 ∧ ∀ z ∈ bipyramidSet, (1 : ℂ) * z + -2 ≠ 0 := by
  refine ⟨by norm_num, ?_⟩
  intro z hz h
  have h2 : z = 2 := by linear_combination h
  rw [← range_pts] at hz
  obtain ⟨i, rfl⟩ := hz
  have h3 := congrArg Complex.re h2
  fin_cases i <;> simp [pts, ω] at h3 <;> norm_num at h3

/-- The hypotheses of the statement are satisfiable. -/
theorem statement_witness :
    (∃ (c : ℝ) (_ : c ∈ spectrumConstants bipyramidSet 5), True) ∧
    (∃ (a b c d : ℂ) (_ : a * d - b * c ≠ 0) (_ : ∀ z ∈ bipyramidSet, c * z + d ≠ 0), True) :=
  ⟨⟨t, t_mem 5, trivial⟩, ⟨1, 0, 0, 1, by norm_num, fun _ _ => by norm_num, trivial⟩⟩

end BipyramidFuglede
