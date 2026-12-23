import BorceaDegreeFour.Statement

set_option autoImplicit false

/-!
# The leading form at the regular 4-gon is positive with a linear-quadratic margin

At the regular 4-gon `(z - m)^4 - b` the three critical points coincide; near it they are written
`m + |b|^{1/4} ω t_j` with `t₁ + t₂ + t₃ = 0`. The leading term of
`(σ_1 - δ)/|b|^{1/4}` is
`Λ(t) = max_j (Re t_j - (Im t_j)^2/2) + Re(t₁t₂ + t₁t₃ + t₂t₃)/2`.
`lambda_lower` proves, for zero-sum triples with `‖t_j‖ ≤ 1/32`,
`(1/48) (max_j Re t_j + Σ_j ‖t_j‖²) ≤ Λ(t)`. Certificate: the weights `11/24, 13/48, 13/48` on the
three branches of the maximum (the largest at an index of largest real part) give
`3X/16 + y₁²/48 + 11(y₂² + y₃²)/96 - Σ x_j²/4`, and `x_j ∈ [-2X, X]` bounds `Σ x_j² ≤ 9X²`.
-/

namespace BorceaDegreeFour

/-- One branch of the leading form: `Re t - (Im t)^2/2`. -/
noncomputable def lsBranch (t : ℂ) : ℝ := t.re - t.im ^ 2 / 2

/-- The leading form `Λ(t)` of `(σ_1 - δ)/|b|^{1/4}` at the regular 4-gon. -/
noncomputable def lsLambda (t₁ t₂ t₃ : ℂ) : ℝ :=
  max (max (lsBranch t₁) (lsBranch t₂)) (lsBranch t₃) + (t₁ * t₂ + t₁ * t₃ + t₂ * t₃).re / 2

/-- The real core of LS1, at an index `1` of largest real part. -/
lemma ls1_core (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) (hx : x₁ + x₂ + x₃ = 0) (hy : y₁ + y₂ + y₃ = 0)
    (h₂ : x₂ ≤ x₁) (h₃ : x₃ ≤ x₁) (hX : x₁ ≤ 1 / 32) :
    (1 / 48) * (x₁ + (x₁ ^ 2 + y₁ ^ 2) + (x₂ ^ 2 + y₂ ^ 2) + (x₃ ^ 2 + y₃ ^ 2)) ≤
      11 / 24 * (x₁ - y₁ ^ 2 / 2) + 13 / 48 * (x₂ - y₂ ^ 2 / 2) + 13 / 48 * (x₃ - y₃ ^ 2 / 2)
        + ((x₁ * x₂ - y₁ * y₂) + (x₁ * x₃ - y₁ * y₃) + (x₂ * x₃ - y₂ * y₃)) / 2 := by
  have hX0 : 0 ≤ x₁ := by linarith
  have b₂ : x₂ ^ 2 ≤ 4 * x₁ ^ 2 := by nlinarith
  have b₃ : x₃ ^ 2 ≤ 4 * x₁ ^ 2 := by nlinarith
  have bx : x₁ ^ 2 ≤ x₁ / 32 := by nlinarith
  have hx₃ : x₃ = -x₁ - x₂ := by linarith
  have hy₃ : y₃ = -y₁ - y₂ := by linarith
  subst hx₃ hy₃
  nlinarith [sq_nonneg y₁, sq_nonneg y₂, sq_nonneg (y₁ + y₂)]

/-- The leading form is positive: for `t₁ + t₂ + t₃ = 0` and `‖t_j‖ ≤ 1/32`,
`(1/48) (max_j Re t_j + Σ_j ‖t_j‖²) ≤ Λ(t)`. -/
theorem lambda_lower (t₁ t₂ t₃ : ℂ) (h0 : t₁ + t₂ + t₃ = 0) (h₁ : ‖t₁‖ ≤ 1 / 32)
    (h₂ : ‖t₂‖ ≤ 1 / 32) (h₃ : ‖t₃‖ ≤ 1 / 32) :
    (1 / 48) * (max (max t₁.re t₂.re) t₃.re + ‖t₁‖ ^ 2 + ‖t₂‖ ^ 2 + ‖t₃‖ ^ 2) ≤
      lsLambda t₁ t₂ t₃ := by
  have hx : t₁.re + t₂.re + t₃.re = 0 := by
    have := congrArg Complex.re h0; simpa using this
  have hy : t₁.im + t₂.im + t₃.im = 0 := by
    have := congrArg Complex.im h0; simpa using this
  have n : ∀ t : ℂ, ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
    intro t; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have r₁ : t₁.re ≤ 1 / 32 := (Complex.re_le_norm t₁).trans h₁
  have r₂ : t₂.re ≤ 1 / 32 := (Complex.re_le_norm t₂).trans h₂
  have r₃ : t₃.re ≤ 1 / 32 := (Complex.re_le_norm t₃).trans h₃
  have he : (t₁ * t₂ + t₁ * t₃ + t₂ * t₃).re = (t₁.re * t₂.re - t₁.im * t₂.im)
      + (t₁.re * t₃.re - t₁.im * t₃.im) + (t₂.re * t₃.re - t₂.im * t₃.im) := by
    simp only [Complex.add_re, Complex.mul_re]
  unfold lsLambda
  rw [he, n t₁, n t₂, n t₃]
  have m₁ : lsBranch t₁ ≤ max (max (lsBranch t₁) (lsBranch t₂)) (lsBranch t₃) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have m₂ : lsBranch t₂ ≤ max (max (lsBranch t₁) (lsBranch t₂)) (lsBranch t₃) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have m₃ : lsBranch t₃ ≤ max (max (lsBranch t₁) (lsBranch t₂)) (lsBranch t₃) :=
    le_max_right _ _
  have q₁ : lsBranch t₁ = t₁.re - t₁.im ^ 2 / 2 := rfl
  have q₂ : lsBranch t₂ = t₂.re - t₂.im ^ 2 / 2 := rfl
  have q₃ : lsBranch t₃ = t₃.re - t₃.im ^ 2 / 2 := rfl
  set M := max (max (lsBranch t₁) (lsBranch t₂)) (lsBranch t₃)
  have key : (t₂.re ≤ t₁.re ∧ t₃.re ≤ t₁.re) ∨ (t₁.re ≤ t₂.re ∧ t₃.re ≤ t₂.re) ∨
      (t₁.re ≤ t₃.re ∧ t₂.re ≤ t₃.re) := by
    rcases le_total t₂.re t₁.re with a₁ | a₁ <;> rcases le_total t₃.re t₁.re with a₂ | a₂ <;>
      rcases le_total t₃.re t₂.re with a₃ | a₃
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  rcases key with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩
  · rw [max_eq_left a₁, max_eq_left a₂]
    have c := ls1_core t₁.re t₁.im t₂.re t₂.im t₃.re t₃.im hx hy a₁ a₂ r₁
    linarith
  · rw [max_eq_right a₁, max_eq_left a₂]
    have c := ls1_core t₂.re t₂.im t₁.re t₁.im t₃.re t₃.im (by linarith) (by linarith) a₁ a₂ r₂
    linarith
  · rw [max_eq_right (max_le a₁ a₂)]
    have c := ls1_core t₃.re t₃.im t₁.re t₁.im t₂.re t₂.im (by linarith) (by linarith) a₁ a₂ r₃
    linarith

end BorceaDegreeFour
