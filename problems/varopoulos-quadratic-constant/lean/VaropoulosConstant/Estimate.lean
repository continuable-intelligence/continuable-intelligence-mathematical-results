import VaropoulosConstant.Core

set_option autoImplicit false

/-!
# The estimate for correlation matrices of order three

A real symmetric matrix with unit diagonal and entries `s₁ = S₂₃`, `s₂ = S₁₃`, `s₃ = S₁₂` in
`[-1, 1]` and nonnegative determinant pairs with a quadratic polynomial bounded by `M` on the torus
to at most `cStar * M`.
-/

namespace VaropoulosConstant

open Complex

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {M : ℝ}

/-- The pairing of a form with the correlation matrix with entries `s₁ = S₂₃`, `s₂ = S₁₃`,
`s₃ = S₁₂`. -/
def corr (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) (s₁ s₂ s₃ : ℝ) : ℂ :=
  a₁ + a₂ + a₃ + 2 * (b₁ * s₁ + b₂ * s₂ + b₃ * s₃)

lemma TorusBound.nonneg (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) : 0 ≤ M :=
  (norm_nonneg _).trans (h 1 1 1 (by simp) (by simp) (by simp))

/-- Three pairs of points with a common angle `σ` and imaginary part `v`. -/
lemma frame_bound (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {σ κ v e₁ e₂ e₃ : ℝ}
    (hκ : κ * (1 + Real.cos σ) = 1)
    (hv : 1 - κ * Real.cos σ * (e₁ + e₂ + e₃) = Real.sin σ * v) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ (1 - e₂ - e₃) (1 - e₁ - e₃) (1 - e₁ - e₂)‖ ≤
      (√((κ * e₁) ^ 2 + v ^ 2) + √((κ * e₂) ^ 2 + v ^ 2) + √((κ * e₃) ^ 2 + v ^ 2)) * M := by
  obtain ⟨θ₁, hc₁, hs₁⟩ := exists_polar (κ * e₁) v
  obtain ⟨θ₂, hc₂, hs₂⟩ := exists_polar (κ * e₂) v
  obtain ⟨θ₃, hc₃, hs₃⟩ := exists_polar (κ * e₃) v
  have := three_pairs h σ θ₁ θ₂ θ₃ (Real.sqrt_nonneg ((κ * e₁) ^ 2 + v ^ 2))
    (Real.sqrt_nonneg ((κ * e₂) ^ 2 + v ^ 2)) (Real.sqrt_nonneg ((κ * e₃) ^ 2 + v ^ 2))
  refine le_of_eq_of_le (congrArg _ ?_) this
  have P : ∀ w e θ : ℝ, w * Real.cos θ = κ * e → w * Real.sin θ = v →
      w * Real.cos (σ + θ) = Real.cos σ * (κ * e) - Real.sin σ * v := by
    intro w e θ h₁ h₂
    rw [Real.cos_add, ← h₁, ← h₂]; ring
  have Q : ∀ w e θ : ℝ, w * Real.cos θ = κ * e → w * Real.sin θ = v →
      w * Real.cos (σ - θ) = Real.cos σ * (κ * e) + Real.sin σ * v := by
    intro w e θ h₁ h₂
    rw [Real.cos_sub, ← h₁, ← h₂]; ring
  rw [P _ _ _ hc₁ hs₁, P _ _ _ hc₂ hs₂, P _ _ _ hc₃ hs₃, Q _ _ _ hc₁ hs₁, Q _ _ _ hc₂ hs₂,
    Q _ _ _ hc₃ hs₃, hc₁, hc₂, hc₃, ← hv]
  have D₁ : Real.cos σ * (κ * e₁) - (1 - κ * Real.cos σ * (e₁ + e₂ + e₃)) +
      (Real.cos σ * (κ * e₂) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃))) +
      (Real.cos σ * (κ * e₃) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃))) = 1 := by ring
  have D₂ : Real.cos σ * (κ * e₁) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃)) +
      (Real.cos σ * (κ * e₂) - (1 - κ * Real.cos σ * (e₁ + e₂ + e₃))) +
      (Real.cos σ * (κ * e₃) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃))) = 1 := by ring
  have D₃ : Real.cos σ * (κ * e₁) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃)) +
      (Real.cos σ * (κ * e₂) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃))) +
      (Real.cos σ * (κ * e₃) - (1 - κ * Real.cos σ * (e₁ + e₂ + e₃))) = 1 := by ring
  have F₁ : Real.cos σ * (κ * e₁) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃)) - κ * e₂ - κ * e₃ =
      1 - e₂ - e₃ := by linear_combination (-(e₂ + e₃)) * hκ
  have F₂ : Real.cos σ * (κ * e₂) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃)) - κ * e₁ - κ * e₃ =
      1 - e₁ - e₃ := by linear_combination (-(e₁ + e₃)) * hκ
  have F₃ : Real.cos σ * (κ * e₃) + (1 - κ * Real.cos σ * (e₁ + e₂ + e₃)) - κ * e₁ - κ * e₂ =
      1 - e₁ - e₂ := by linear_combination (-(e₁ + e₂)) * hκ
  rw [D₁, D₂, D₃, F₁, F₂, F₃]
  simp [corr]

/-- The cut case: four sign vectors. -/
lemma cut_bound (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {e₁ e₂ e₃ : ℝ} (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂)
    (h₃ : 0 ≤ e₃) (hE : e₁ + e₂ + e₃ ≤ 2) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ (1 - e₂ - e₃) (1 - e₁ - e₃) (1 - e₁ - e₂)‖ ≤ M := by
  have B₀ := h 1 1 1 (by simp) (by simp) (by simp)
  have B₁ := h (-1) 1 1 (by simp) (by simp) (by simp)
  have B₂ := h 1 (-1) 1 (by simp) (by simp) (by simp)
  have B₃ := h 1 1 (-1) (by simp) (by simp) (by simp)
  have e : corr a₁ a₂ a₃ b₁ b₂ b₃ (1 - e₂ - e₃) (1 - e₁ - e₃) (1 - e₁ - e₂) =
      ((1 - (e₁ + e₂ + e₃) / 2 : ℝ) : ℂ) * form a₁ a₂ a₃ b₁ b₂ b₃ 1 1 1 +
      ((e₁ / 2 : ℝ) : ℂ) * form a₁ a₂ a₃ b₁ b₂ b₃ (-1) 1 1 +
      ((e₂ / 2 : ℝ) : ℂ) * form a₁ a₂ a₃ b₁ b₂ b₃ 1 (-1) 1 +
      ((e₃ / 2 : ℝ) : ℂ) * form a₁ a₂ a₃ b₁ b₂ b₃ 1 1 (-1) := by
    simp only [corr, form]; push_cast; ring
  rw [e]
  refine norm_add₄_le.trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith),
    Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg (by linarith),
    Complex.norm_of_nonneg (by linarith)]
  have := mul_le_mul_of_nonneg_left B₀ (show 0 ≤ 1 - (e₁ + e₂ + e₃) / 2 by linarith)
  have := mul_le_mul_of_nonneg_left B₁ (show 0 ≤ e₁ / 2 by linarith)
  have := mul_le_mul_of_nonneg_left B₂ (show 0 ≤ e₂ / 2 by linarith)
  have := mul_le_mul_of_nonneg_left B₃ (show 0 ≤ e₃ / 2 by linarith)
  linarith

/-- The simple estimate: one choice of the angle gives `E - 1`. -/
lemma simple_bound (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {e₁ e₂ e₃ : ℝ} (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂)
    (h₃ : 0 ≤ e₃) (hE : 2 ≤ e₁ + e₂ + e₃) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ (1 - e₂ - e₃) (1 - e₁ - e₃) (1 - e₁ - e₂)‖ ≤
      (e₁ + e₂ + e₃ - 1) * M := by
  set E := e₁ + e₂ + e₃ with hEdef
  have hE1 : (0 : ℝ) < E - 1 := by linarith
  have hE0 : (0 : ℝ) < E := by linarith
  have hcos : Real.cos (Real.arccos (1 / (E - 1))) = 1 / (E - 1) := by
    apply Real.cos_arccos
    · have : 0 ≤ 1 / (E - 1) := by positivity
      linarith
    · rw [div_le_one hE1]; linarith
  have := frame_bound h (σ := Real.arccos (1 / (E - 1))) (κ := 1 - 1 / E) (v := 0)
    (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (by rw [hcos]; field_simp; ring)
    (by rw [hcos, ← hEdef]; field_simp; ring)
  have hκ : 0 ≤ 1 - 1 / E := by
    rw [sub_nonneg, div_le_one hE0]; linarith
  have sq : ∀ e : ℝ, 0 ≤ e → √(((1 - 1 / E) * e) ^ 2 + (0 : ℝ) ^ 2) = (1 - 1 / E) * e := by
    intro e he
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (mul_nonneg hκ he)]
  rw [sq _ h₁, sq _ h₂, sq _ h₃, ← mul_add, ← mul_add, ← hEdef] at this
  convert this using 2
  field_simp

/-- The relation of the triangle. -/
lemma harmonic {e₁ e₂ e₃ : ℝ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃)
    (hE : 2 < e₁ + e₂ + e₃)
    (hd : (e₁ + e₂ + e₃ - 2) * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) ≤ e₁ * e₂ * e₃) :
    1 / e₁ + 1 / e₂ + 1 / e₃ ≤ 1 / (e₁ + e₂ + e₃ - 2) := by
  have hy : 0 < e₁ + e₂ + e₃ - 2 := by linarith
  have : 1 / e₁ + 1 / e₂ + 1 / e₃ = (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) / (e₁ * e₂ * e₃) := by
    field_simp; ring
  rw [this, div_le_div_iff₀ (by positivity) hy]
  linarith

lemma harmonic_le {e₁ e₂ e₃ : ℝ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃)
    (hd : (e₁ + e₂ + e₃ - 2) * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) ≤ e₁ * e₂ * e₃) :
    e₁ + e₂ + e₃ ≤ 9 / 4 := by
  by_contra hc
  push Not at hc
  have hs : 0 < e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := by positivity
  nlinarith [mul_nonneg h₁.le (sq_nonneg (e₂ - e₃)), mul_nonneg h₂.le (sq_nonneg (e₁ - e₃)),
    mul_nonneg h₃.le (sq_nonneg (e₁ - e₂)), mul_pos (sub_pos.2 hc) hs]

lemma sqrt_le_tangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) : √x ≤ (m + x / m) / 2 := by
  have h := sq_nonneg (√x - m)
  have hs := Real.sq_sqrt hx
  rw [le_div_iff₀ two_pos, ← sub_nonneg]
  have : m + x / m - √x * 2 = (√x - m) ^ 2 / m := by
    field_simp
    rw [← hs]; rw [Real.sqrt_sq (Real.sqrt_nonneg x)]; ring
  rw [this]; positivity

/-- `√13`, with its relation and a bracket. -/
lemma sqrt13 : √13 ^ 2 = 13 ∧ (3.6 : ℝ) < √13 ∧ √13 < 3.61 := by
  refine ⟨Real.sq_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `cStar = (11 + √13) √(2 + 2 √13) / 36`. -/
lemma cStar_eq : cStar = (11 + √13) * (√(2 + 2 * √13) / 3) / 12 := by
  obtain ⟨hr, h₁, _⟩ := sqrt13
  have hp : (0 : ℝ) ≤ 2 + 2 * √13 := by positivity
  rw [cStar, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hs := Real.sq_sqrt hp
  have : (11 + √13) * (√(2 + 2 * √13) / 3) / 12 * ((11 + √13) * (√(2 + 2 * √13) / 3) / 12) =
      (11 + √13) ^ 2 * √(2 + 2 * √13) ^ 2 / 1296 := by ring
  rw [this, hs]
  linear_combination (-((2 * √13 + 46) / 1296)) * hr

lemma six_fifths_le_cStar : 6 / 5 ≤ cStar := by
  obtain ⟨_, h₁, _⟩ := sqrt13
  rw [cStar, Real.le_sqrt' (by norm_num)]
  linarith

/-- The quadratic inequality behind the sharp estimate: the roots are `1 / 4` and a number below
`1 / 5`. -/
lemma sharp_quadratic {r y : ℝ} (hr : r ^ 2 = 13) (hr₁ : 3.6 < r) (hr₂ : r < 3.61)
    (hy₁ : 1 / 5 ≤ y) (hy₂ : y ≤ 1 / 4) :
    (11 + 2 * r) / 9 * (2 + y) * y + (2 * r + 5 - 1) ^ 2 / (4 * (2 * r + 5)) * y ^ 2 -
      (2 * r + 5 - 1) / (2 * r + 5) * y + 1 / (2 * r + 5) ≤ (1 + r) * y := by
  have hl0 : 0 < 2 * r + 5 := by linarith
  have hlinv : 1 / (2 * r + 5) = (2 * r - 5) / 27 := by
    rw [div_eq_div_iff hl0.ne' (by norm_num)]; linear_combination (-4) * hr
  have e1 : (2 * r + 5 - 1) ^ 2 / (4 * (2 * r + 5)) = (2 * r + 5 - 2 + 1 / (2 * r + 5)) / 4 := by
    field_simp; ring
  have e2 : (2 * r + 5 - 1) / (2 * r + 5) = 1 - 1 / (2 * r + 5) := by field_simp
  rw [e1, e2, hlinv]
  have hb : 0 ≤ (52 + 20 * r) / 27 * y - 4 * ((2 * r - 5) / 27) := by
    have := mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ (52 + 20 * r) / 27 by linarith)
    linarith
  have := mul_nonneg (sub_nonneg.2 hy₂) hb
  linarith

/-- The value of the estimate in the variable `y = E - 2`. -/
lemma sharp_identity {r s κ l v q E y : ℝ} (hl : l ≠ 0) (hs : s ≠ 0) (hy : y ≠ 0)
    (hs3 : (11 + 2 * r) / 9 = s ^ 2 + 1) (hv2 : v ^ 2 = q ^ 2 * (l + 1) ^ 2 / (4 * l))
    (hq : q = 1 - (l - 1) / (2 * l) * E) (hκ : κ = (l + 1) / (2 * l)) (hE : E = y + 2)
    (hl1 : l + 1 ≠ 0) :
    (s + 1 / s) * κ / 2 * E + v ^ 2 / (2 * s * κ) * (1 / (E - 2)) =
      κ / (2 * s * y) * ((11 + 2 * r) / 9 * (2 + y) * y + (l - 1) ^ 2 / (4 * l) * y ^ 2 -
        (l - 1) / l * y + 1 / l) := by
  rw [hs3, hv2, hq, hκ, hE, add_sub_cancel_right]
  field_simp
  ring

/-- The sharp estimate, near the equilateral triangle. -/
lemma sharp_bound (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {e₁ e₂ e₃ : ℝ} (h₁ : 0 < e₁) (h₂ : 0 < e₂)
    (h₃ : 0 < e₃) (hE : 11 / 5 ≤ e₁ + e₂ + e₃)
    (hd : (e₁ + e₂ + e₃ - 2) * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) ≤ e₁ * e₂ * e₃) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ (1 - e₂ - e₃) (1 - e₁ - e₃) (1 - e₁ - e₂)‖ ≤ cStar * M := by
  obtain ⟨hr, hr₁, hr₂⟩ := sqrt13
  have hM := h.nonneg
  have hE' := harmonic_le h₁ h₂ h₃ hd
  have hH := harmonic h₁ h₂ h₃ (by linarith) hd
  rw [cStar_eq]
  set r := √13 with hrdef
  obtain ⟨E, hEdef⟩ : ∃ E, E = e₁ + e₂ + e₃ := ⟨_, rfl⟩
  rw [← hEdef] at hE hE' hH
  set s := √(2 + 2 * r) / 3 with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = (2 + 2 * r) / 9 := by
    rw [hsdef, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  -- the common angle
  set l := 2 * r + 5 with hl
  have hl0 : 0 < l := by positivity
  have hcos : Real.cos (Real.arccos ((l - 1) / (l + 1))) = (l - 1) / (l + 1) := by
    apply Real.cos_arccos
    · have : 0 ≤ (l - 1) / (l + 1) := div_nonneg (by linarith) (by linarith)
      linarith
    · rw [div_le_one (by linarith)]; linarith
  have hsin2 : Real.sin (Real.arccos ((l - 1) / (l + 1))) ^ 2 = 4 * l / (l + 1) ^ 2 := by
    rw [Real.sin_sq, hcos]; field_simp; ring
  set σ := Real.arccos ((l - 1) / (l + 1)) with hσ
  have hsin0 : Real.sin σ ≠ 0 := by
    intro h0
    rw [h0] at hsin2
    have : (0 : ℝ) < 4 * l / (l + 1) ^ 2 := by positivity
    simp at hsin2
    linarith
  set κ := (l + 1) / (2 * l) with hκdef
  have hκ0 : 0 < κ := by positivity
  set q := 1 - κ * Real.cos σ * E with hq
  set v := q / Real.sin σ with hvdef
  have B := frame_bound h (σ := σ) (κ := κ) (v := v) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃)
    (by rw [hcos, hκdef]; field_simp; ring) (by rw [← hEdef, ← hq, hvdef]; field_simp)
  refine B.trans (mul_le_mul_of_nonneg_right ?_ hM)
  have T : ∀ e : ℝ, 0 < e → √((κ * e) ^ 2 + v ^ 2) ≤
      (s + 1 / s) * κ / 2 * e + v ^ 2 / (2 * s * κ) * (1 / e) := by
    intro e he
    refine (sqrt_le_tangent (m := s * (κ * e)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hv2 : v ^ 2 = q ^ 2 * (l + 1) ^ 2 / (4 * l) := by
    rw [hvdef, div_pow, hsin2]; field_simp
  have hqE : q = 1 - (l - 1) / (2 * l) * E := by
    rw [hq, hcos, hκdef]; field_simp
  have hy : 0 < E - 2 := by linarith
  have hv0 : 0 ≤ v ^ 2 / (2 * s * κ) := by positivity
  have step : √((κ * e₁) ^ 2 + v ^ 2) + √((κ * e₂) ^ 2 + v ^ 2) + √((κ * e₃) ^ 2 + v ^ 2) ≤
      (s + 1 / s) * κ / 2 * E + v ^ 2 / (2 * s * κ) * (1 / (E - 2)) := by
    have := mul_le_mul_of_nonneg_left hH hv0
    have := T e₁ h₁
    have := T e₂ h₂
    have := T e₃ h₃
    rw [hEdef]
    rw [hEdef] at *
    linarith
  refine step.trans ?_
  -- a quadratic inequality in `E - 2`
  obtain ⟨y, hydef⟩ : ∃ y, y = E - 2 := ⟨_, rfl⟩
  have hEy : E = y + 2 := by linarith
  have hy0 : 0 < y := by linarith
  have quadr := sharp_quadratic hr hr₁ hr₂ (y := y) (by linarith) (by linarith)
  rw [← hl] at quadr
  have fin := sharp_identity (E := E) hl0.ne' hs0.ne' hy0.ne'
    (show (11 + 2 * r) / 9 = s ^ 2 + 1 by rw [hs2]; ring) hv2 hqE hκdef hEy (by positivity)
  rw [fin]
  have hpos : 0 ≤ κ / (2 * s * y) := by positivity
  refine (mul_le_mul_of_nonneg_left quadr hpos).trans (le_of_eq ?_)
  have hκr : κ = (11 + r) / 27 := by
    rw [hκdef, div_eq_div_iff (by positivity) (by norm_num), hl]; linear_combination (-4) * hr
  have h1r : 1 + r = 9 / 2 * s ^ 2 := by rw [hs2]; ring
  rw [h1r, hκr]
  field_simp
  ring

/-- Case of nonnegative `e₁`, `e₂`, `e₃`. -/
lemma corr_bound_of_nonneg (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {e₁ e₂ e₃ : ℝ} (h₁ : 0 ≤ e₁)
    (h₂ : 0 ≤ e₂) (h₃ : 0 ≤ e₃) (k₁ : e₂ + e₃ ≤ 2) (k₂ : e₁ + e₃ ≤ 2) (k₃ : e₁ + e₂ ≤ 2)
    (hd : (e₁ + e₂ + e₃ - 2) * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) ≤ e₁ * e₂ * e₃) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ (1 - e₂ - e₃) (1 - e₁ - e₃) (1 - e₁ - e₂)‖ ≤ cStar * M := by
  have hM := h.nonneg
  have hc := six_fifths_le_cStar
  rcases le_total (e₁ + e₂ + e₃) 2 with hE | hE
  · refine (cut_bound h h₁ h₂ h₃ hE).trans ?_
    nlinarith
  rcases le_total (e₁ + e₂ + e₃) (11 / 5) with hE' | hE'
  · refine (simple_bound h h₁ h₂ h₃ hE).trans (mul_le_mul_of_nonneg_right ?_ hM)
    linarith
  · have p₁ : 0 < e₁ := by linarith
    have p₂ : 0 < e₂ := by linarith
    have p₃ : 0 < e₃ := by linarith
    exact sharp_bound h p₁ p₂ p₃ hE' hd

end VaropoulosConstant
