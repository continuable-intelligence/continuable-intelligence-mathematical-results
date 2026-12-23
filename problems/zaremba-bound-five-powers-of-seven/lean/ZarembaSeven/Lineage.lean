import ZarembaSeven.Junction

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The lineage laws of carried fold systems.

A fold `F = X [[x, -1], [1, 0]] Yᵀ` inherits its two end values from the forward values of its
halves:

* `fold_ends`: `F.a X.q = X.a F.q + det X · Y.q` and `F.b Y.q = Y.a F.q - det Y · X.q`, that is
  `α_F = α_X + det X · q_Y / (q_X q_F)` and `ρ_F = α_Y - det Y · q_X / (q_Y q_F)`.
* `production_rigidity`: let `τ₁ = F(X₁, x₁, Y₁)`, `τ₂ = F(X₂, x₂, Y₂)` be folds of words of the
  level `R` (`q = s R`) with the denominators `s₁ 7 R²`, `s₂ 7 R²`, and let their fold
  `F(τ₁, x, τ₂)` have the denominator `s_σ 7 (7 R²)²`. Then `7 R` divides
  `C = s₂ det Y₁ s_X₁ s_Y₂ - s₁ det Y₂ s_X₂ s_Y₁`, and if `|C| < 7 R` then `C = 0` (the two halves
  carry the same `λ = det Y · s_X / (s_Y s)`) and the forward values of `Y₁`, `Y₂` differ by
  exactly `7 s_σ / (s₁ s₂) - x`.
* `lineage_forward`: an exact relation `c₁ (s_V a_U - s_U a_V) = c₂ R` between the forward values
  of two folds `U`, `V` of the level `R'` (`R = 7 R'²`) descends: `7 R'` divides
  `C' = c₁ (s_V s_XV det X_U s_YU - s_U s_XU det X_V s_YV)`, and if `|C'| < 7 R'` then `C' = 0`
  (the same `κ = det X · s_Y / (s_X s)`) and `c₁ s_U s_V (s_XV a_XU - s_XU a_XV) = c₂ R' s_XU s_XV`.
* `linked_cofactor`: two types with the same `κ` and the same `λ` have the same cofactor and the
  same determinant (`κ λ = det / s²`). -/

/-- The end values of a fold. -/
theorem fold_ends (X Y : Mat) (x : ℤ) :
    (junctionMat X x (-1) Y).a * X.q = X.a * (junctionMat X x (-1) Y).q + det X * Y.q ∧
      (junctionMat X x (-1) Y).b * Y.q = Y.a * (junctionMat X x (-1) Y).q - det Y * X.q := by
  constructor <;> simp only [junctionMat, junction, mul, tr, det] <;> ring

/-- The reversed end of a fold of two words of the level `R` with the denominator `s 7 R²`:
`b s_Y = 7 s R a_Y - det Y · s_X`. -/
theorem fold_b_level (X Y : Mat) (x R s sX sY : ℤ) (hR : R ≠ 0) (hX : X.q = sX * R)
    (hY : Y.q = sY * R) (hF : (junctionMat X x (-1) Y).q = s * (7 * R ^ 2)) :
    (junctionMat X x (-1) Y).b * sY = 7 * s * R * Y.a - det Y * sX := by
  have h := (fold_ends X Y x).2
  rw [hY, hF, hX] at h
  have : R * ((junctionMat X x (-1) Y).b * sY - (7 * s * R * Y.a - det Y * sX)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hR
  · linear_combination h0

/-- The forward end of a fold of two words of the level `R` with the denominator `s 7 R²`:
`a s_X = 7 s R a_X + det X · s_Y`. -/
theorem fold_a_level (X Y : Mat) (x R s sX sY : ℤ) (hR : R ≠ 0) (hX : X.q = sX * R)
    (hY : Y.q = sY * R) (hF : (junctionMat X x (-1) Y).q = s * (7 * R ^ 2)) :
    (junctionMat X x (-1) Y).a * sX = 7 * s * R * X.a + det X * sY := by
  have h := (fold_ends X Y x).1
  rw [hY, hF, hX] at h
  have : R * ((junctionMat X x (-1) Y).a * sX - (7 * s * R * X.a + det X * sY)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hR
  · linear_combination h0

/-- The production rigidity law (exact form above). -/
theorem production_rigidity (X₁ Y₁ X₂ Y₂ : Mat) (x₁ x₂ x R s₁ s₂ sσ sX₁ sY₁ sX₂ sY₂ : ℤ)
    (hR : 0 < R) (hX₁ : X₁.q = sX₁ * R) (hY₁ : Y₁.q = sY₁ * R) (hX₂ : X₂.q = sX₂ * R)
    (hY₂ : Y₂.q = sY₂ * R) (h₁ : (junctionMat X₁ x₁ (-1) Y₁).q = s₁ * (7 * R ^ 2))
    (h₂ : (junctionMat X₂ x₂ (-1) Y₂).q = s₂ * (7 * R ^ 2))
    (hσ : (junctionMat (junctionMat X₁ x₁ (-1) Y₁) x (-1) (junctionMat X₂ x₂ (-1) Y₂)).q =
      sσ * (7 * (7 * R ^ 2) ^ 2)) :
    7 * R ∣ s₂ * det Y₁ * sX₁ * sY₂ - s₁ * det Y₂ * sX₂ * sY₁ ∧
      (|s₂ * det Y₁ * sX₁ * sY₂ - s₁ * det Y₂ * sX₂ * sY₁| < 7 * R →
        s₂ * det Y₁ * sX₁ * sY₂ = s₁ * det Y₂ * sX₂ * sY₁ ∧
          s₁ * s₂ * (sY₂ * Y₁.a - sY₁ * Y₂.a) = (7 * sσ - x * s₁ * s₂) * R * sY₁ * sY₂) := by
  set τ₁ := junctionMat X₁ x₁ (-1) Y₁ with hτ₁
  set τ₂ := junctionMat X₂ x₂ (-1) Y₂ with hτ₂
  have b₁ := fold_b_level X₁ Y₁ x₁ R s₁ sX₁ sY₁ hR.ne' hX₁ hY₁ h₁
  have b₂ := fold_b_level X₂ Y₂ x₂ R s₂ sX₂ sY₂ hR.ne' hX₂ hY₂ h₂
  rw [← hτ₁] at b₁
  rw [← hτ₂] at b₂
  rw [junctionMat_q, h₁, h₂] at hσ
  -- the bracket: `x s₁ s₂ Q + s₂ b₁ - s₁ b₂ = 7 s_σ Q`, `Q = 7 R²`
  have hQ : (7 * R ^ 2) * (x * s₁ * s₂ * (7 * R ^ 2) + s₂ * τ₁.b - s₁ * τ₂.b -
      7 * sσ * (7 * R ^ 2)) = 0 := by linear_combination hσ
  have hbr : x * s₁ * s₂ * (7 * R ^ 2) + s₂ * τ₁.b - s₁ * τ₂.b = 7 * sσ * (7 * R ^ 2) := by
    rcases mul_eq_zero.1 hQ with h0 | h0
    · nlinarith
    · linear_combination h0
  set K := x * s₁ * s₂ * R * sY₁ * sY₂ + s₁ * s₂ * (sY₂ * Y₁.a - sY₁ * Y₂.a) -
    7 * sσ * R * sY₁ * sY₂ with hK
  have hC : s₂ * det Y₁ * sX₁ * sY₂ - s₁ * det Y₂ * sX₂ * sY₁ = 7 * R * K := by
    rw [hK]
    linear_combination (-(sY₁ * sY₂)) * hbr + s₂ * sY₂ * b₁ - s₁ * sY₁ * b₂
  refine ⟨⟨K, hC⟩, fun hlt => ?_⟩
  have hK0 : K = 0 := by
    by_contra hne
    have h1 : 1 ≤ |K| := Int.one_le_abs hne
    have : 7 * R ≤ |7 * R * K| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 7 * R)]
      nlinarith
    rw [← hC] at this
    linarith
  rw [hK0, mul_zero] at hC
  refine ⟨by linear_combination hC, ?_⟩
  rw [hK] at hK0
  linear_combination hK0

/-- The lineage law one level down (exact form above). -/
theorem lineage_forward (XU YU XV YV : Mat) (xU xV R' sU sV sXU sYU sXV sYV c₁ c₂ : ℤ)
    (hR : 0 < R') (hXU : XU.q = sXU * R') (hYU : YU.q = sYU * R') (hXV : XV.q = sXV * R')
    (hYV : YV.q = sYV * R') (hU : (junctionMat XU xU (-1) YU).q = sU * (7 * R' ^ 2))
    (hV : (junctionMat XV xV (-1) YV).q = sV * (7 * R' ^ 2))
    (hrel : c₁ * (sV * (junctionMat XU xU (-1) YU).a - sU * (junctionMat XV xV (-1) YV).a) =
      c₂ * (7 * R' ^ 2)) :
    7 * R' ∣ c₁ * (sV * sXV * det XU * sYU - sU * sXU * det XV * sYV) ∧
      (|c₁ * (sV * sXV * det XU * sYU - sU * sXU * det XV * sYV)| < 7 * R' →
        c₁ * (sV * sXV * det XU * sYU - sU * sXU * det XV * sYV) = 0 ∧
          c₁ * sU * sV * (sXV * XU.a - sXU * XV.a) = c₂ * R' * sXU * sXV) := by
  have aU := fold_a_level XU YU xU R' sU sXU sYU hR.ne' hXU hYU hU
  have aV := fold_a_level XV YV xV R' sV sXV sYV hR.ne' hXV hYV hV
  set U := junctionMat XU xU (-1) YU
  set V := junctionMat XV xV (-1) YV
  set K := c₂ * R' * sXU * sXV - c₁ * sU * sV * (sXV * XU.a - sXU * XV.a) with hK
  have hC : c₁ * (sV * sXV * det XU * sYU - sU * sXU * det XV * sYV) = 7 * R' * K := by
    rw [hK]
    linear_combination (sXU * sXV) * hrel - c₁ * sV * sXV * aU + c₁ * sU * sXU * aV
  refine ⟨⟨K, hC⟩, fun hlt => ?_⟩
  have hK0 : K = 0 := by
    by_contra hne
    have h1 : 1 ≤ |K| := Int.one_le_abs hne
    have : 7 * R' ≤ |7 * R' * K| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < 7 * R')]
      nlinarith
    rw [← hC] at this
    linarith
  rw [hK0, mul_zero] at hC
  refine ⟨hC, ?_⟩
  rw [hK] at hK0
  linear_combination -hK0

/-- Two fold types with the same `κ = ε_X s_Y / (s_X s)` and the same `λ = ε_Y s_X / (s_Y s)`
(written without division) have the same determinant `ε_X ε_Y` and the same cofactor:
`κ λ = ε_X ε_Y / s²`. -/
theorem linked_cofactor (s s' sX sY sX' sY' εX εY εX' εY' : ℤ) (hs : 0 < s) (hs' : 0 < s')
    (hsX : 0 < sX) (hsY : 0 < sY) (hsX' : 0 < sX') (hsY' : 0 < sY')
    (hεX : εX = 1 ∨ εX = -1) (hεY : εY = 1 ∨ εY = -1) (hεX' : εX' = 1 ∨ εX' = -1)
    (hεY' : εY' = 1 ∨ εY' = -1)
    (hkap : εX * sY * (sX' * s') = εX' * sY' * (sX * s))
    (hlam : εY * sX * (sY' * s') = εY' * sX' * (sY * s)) :
    s = s' ∧ εX * εY = εX' * εY' := by
  have hprod : (εX * εY) * (sX * sY * sX' * sY') * s' ^ 2 =
      (εX' * εY') * (sX * sY * sX' * sY') * s ^ 2 := by
    linear_combination (εX * sY * (sX' * s')) * hlam + (εY' * sX' * (sY * s)) * hkap
  have hP : 0 < sX * sY * sX' * sY' := by positivity
  have hε : ∀ e f : ℤ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) → e * f = 1 ∨ e * f = -1 := by
    intro e f he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> norm_num
  rcases hε _ _ hεX hεY with h1 | h1 <;> rcases hε _ _ hεX' hεY' with h2 | h2 <;>
    rw [h1, h2] at hprod
  · have h3 : (sX * sY * sX' * sY') * ((s' - s) * (s' + s)) = 0 := by
      linear_combination hprod
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hP.ne'
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact ⟨by linarith, by rw [h1, h2]⟩
    · exfalso
      linarith
  · exfalso
    nlinarith [sq_nonneg s, sq_nonneg s', mul_pos hP (pow_pos hs 2), mul_pos hP (pow_pos hs' 2)]
  · exfalso
    nlinarith [sq_nonneg s, sq_nonneg s', mul_pos hP (pow_pos hs 2), mul_pos hP (pow_pos hs' 2)]
  · have h3 : (sX * sY * sX' * sY') * ((s' - s) * (s' + s)) = 0 := by
      linear_combination -hprod
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hP.ne'
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact ⟨by linarith, by rw [h1, h2]⟩
    · exfalso
      linarith

end ZarembaSeven
