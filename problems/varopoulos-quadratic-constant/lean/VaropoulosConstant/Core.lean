import VaropoulosConstant.Statement

set_option autoImplicit false

/-!
# Three pairs of points of the torus

The central estimate for scalars: `form a₁ a₂ a₃ b₁ b₂ b₃` is the quadratic polynomial with
diagonal coefficients `a_i` and mixed coefficients `2 b_i` (`b_i` is opposite to the index `i`).
-/

namespace VaropoulosConstant

open Complex

/-- The quadratic polynomial `∑ a_i z_i² + 2 (b₁ z₂ z₃ + b₂ z₁ z₃ + b₃ z₁ z₂)`. -/
def form (a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃ : ℂ) : ℂ :=
  a₁ * (z₁ * z₁) + a₂ * (z₂ * z₂) + a₃ * (z₃ * z₃) +
    2 * (b₁ * (z₂ * z₃) + b₂ * (z₁ * z₃) + b₃ * (z₁ * z₂))

/-- The bound of a form on the torus. -/
def TorusBound (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) (M : ℝ) : Prop :=
  ∀ z₁ z₂ z₃ : ℂ, ‖z₁‖ = 1 → ‖z₂‖ = 1 → ‖z₃‖ = 1 → ‖form a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃‖ ≤ M

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {M : ℝ}

/-- The value of the linear functional `form` on the real part of `z zᵀ`. -/
def reForm (a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃ : ℂ) : ℂ :=
  a₁ * (z₁ * z₁).re + a₂ * (z₂ * z₂).re + a₃ * (z₃ * z₃).re +
    2 * (b₁ * (z₂ * z₃).re + b₂ * (z₁ * z₃).re + b₃ * (z₁ * z₂).re)

lemma reForm_eq (z₁ z₂ z₃ : ℂ) :
    reForm a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃ =
      (form a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃ +
        form a₁ a₂ a₃ b₁ b₂ b₃ (starRingEnd ℂ z₁) (starRingEnd ℂ z₂) (starRingEnd ℂ z₃)) / 2 := by
  simp only [reForm, form, Complex.re_eq_add_conj, map_mul]
  ring

lemma norm_reForm_le (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {z₁ z₂ z₃ : ℂ} (h₁ : ‖z₁‖ = 1)
    (h₂ : ‖z₂‖ = 1) (h₃ : ‖z₃‖ = 1) : ‖reForm a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃‖ ≤ M := by
  rw [reForm_eq, norm_div, Complex.norm_ofNat]
  have h₄ := h z₁ z₂ z₃ h₁ h₂ h₃
  have h₅ := h (starRingEnd ℂ z₁) (starRingEnd ℂ z₂) (starRingEnd ℂ z₃) (by simpa using h₁)
    (by simpa using h₂) (by simpa using h₃)
  have h₆ := norm_add_le (form a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃)
    (form a₁ a₂ a₃ b₁ b₂ b₃ (starRingEnd ℂ z₁) (starRingEnd ℂ z₂) (starRingEnd ℂ z₃))
  linarith

lemma re_expI (x : ℝ) : (exp (x * I)).re = Real.cos x := exp_ofReal_mul_I_re x

lemma expI_mul (x y : ℝ) : exp (x * I) * exp (y * I) = exp ((x + y : ℝ) * I) := by
  rw [← Complex.exp_add]; push_cast; ring_nf

/-- The polar form of `u + v i`. -/
lemma exists_polar (u v : ℝ) :
    ∃ θ : ℝ, √(u ^ 2 + v ^ 2) * Real.cos θ = u ∧ √(u ^ 2 + v ^ 2) * Real.sin θ = v := by
  refine ⟨arg ⟨u, v⟩, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg (⟨u, v⟩ : ℂ)
    rwa [Complex.norm_eq_sqrt_sq_add_sq] at this
  · have := Complex.norm_mul_sin_arg (⟨u, v⟩ : ℂ)
    rwa [Complex.norm_eq_sqrt_sq_add_sq] at this

/-- The three pairs of points of the torus: the weighted real parts of `z zᵀ` for the angles
`σ`, `θ₁`, `θ₂`, `θ₃` have the prescribed entries. -/
lemma three_pairs (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) (σ θ₁ θ₂ θ₃ : ℝ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) :
    ‖a₁ * (w₁ * Real.cos (σ + θ₁) + w₂ * Real.cos (σ - θ₂) + w₃ * Real.cos (σ - θ₃) : ℝ) +
      a₂ * (w₁ * Real.cos (σ - θ₁) + w₂ * Real.cos (σ + θ₂) + w₃ * Real.cos (σ - θ₃) : ℝ) +
      a₃ * (w₁ * Real.cos (σ - θ₁) + w₂ * Real.cos (σ - θ₂) + w₃ * Real.cos (σ + θ₃) : ℝ) +
      2 * (b₁ * (w₁ * Real.cos (σ - θ₁) - w₂ * Real.cos θ₂ - w₃ * Real.cos θ₃ : ℝ) +
        b₂ * (w₂ * Real.cos (σ - θ₂) - w₁ * Real.cos θ₁ - w₃ * Real.cos θ₃ : ℝ) +
        b₃ * (w₃ * Real.cos (σ - θ₃) - w₁ * Real.cos θ₁ - w₂ * Real.cos θ₂ : ℝ))‖ ≤
      (w₁ + w₂ + w₃) * M := by
  have key : ∀ θ : ℝ, ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ (a * a).re = Real.cos (σ + θ) ∧
      (b * b).re = Real.cos (σ - θ) ∧ (a * b).re = -Real.cos θ ∧ (b * a).re = -Real.cos θ := by
    intro θ
    refine ⟨exp (((σ + θ) / 2 : ℝ) * I), -exp ((-(σ - θ) / 2 : ℝ) * I),
      norm_exp_ofReal_mul_I _, by rw [norm_neg, norm_exp_ofReal_mul_I], ?_, ?_, ?_, ?_⟩
    · rw [expI_mul, re_expI]; ring_nf
    · rw [neg_mul_neg, expI_mul, re_expI, ← Real.cos_neg]; ring_nf
    · rw [mul_neg, expI_mul, neg_re, re_expI]; ring_nf
    · rw [neg_mul, expI_mul, neg_re, re_expI]; ring_nf
  obtain ⟨p₁, q₁, hp₁, hq₁, e₁, f₁, g₁, _⟩ := key θ₁
  obtain ⟨p₂, q₂, hp₂, hq₂, e₂, f₂, g₂, k₂⟩ := key θ₂
  obtain ⟨p₃, q₃, hp₃, hq₃, e₃, f₃, _, k₃⟩ := key θ₃
  have B₁ := norm_reForm_le h hp₁ hq₁ hq₁
  have B₂ := norm_reForm_le h hq₂ hp₂ hq₂
  have B₃ := norm_reForm_le h hq₃ hq₃ hp₃
  have S : ‖(w₁ : ℂ) * reForm a₁ a₂ a₃ b₁ b₂ b₃ p₁ q₁ q₁ +
      (w₂ : ℂ) * reForm a₁ a₂ a₃ b₁ b₂ b₃ q₂ p₂ q₂ +
      (w₃ : ℂ) * reForm a₁ a₂ a₃ b₁ b₂ b₃ q₃ q₃ p₃‖ ≤ (w₁ + w₂ + w₃) * M := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hw₁, Complex.norm_of_nonneg hw₂,
      Complex.norm_of_nonneg hw₃]
    have := mul_le_mul_of_nonneg_left B₁ hw₁
    have := mul_le_mul_of_nonneg_left B₂ hw₂
    have := mul_le_mul_of_nonneg_left B₃ hw₃
    linarith
  refine le_of_eq_of_le (congrArg _ ?_) S
  simp only [reForm, e₁, f₁, g₁, e₂, f₂, g₂, k₂, e₃, f₃, k₃]
  push_cast
  ring

end VaropoulosConstant
