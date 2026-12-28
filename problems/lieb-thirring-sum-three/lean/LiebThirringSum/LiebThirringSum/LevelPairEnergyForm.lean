import LiebThirringSum.SquareWellPairShift

set_option autoImplicit false

/-!
# The pair coefficient of a level in the energy form

For a level `E₀ = -q ^ 2` of a well let `F = D - q` be the secular function in the energy, `D`
the outward logarithmic derivative at a matching point beyond which the potential vanishes, and
`F₁ = F'(E₀)`, `F₂ = F''(E₀)`. Two copies of the well at gap `g` split the level; the first-order
shifts cancel in the pair, and the energy of the pair moves by `e^{-2x}` times
`levelPairCoeff q F₁ F₂ x = 4 q / F₁ + 4 (x - 1) / F₁ ^ 2 - 4 q ^ 2 F₂ / F₁ ^ 3`, `x = q g`.

* `levelPairCoeff_eq`: it is `2 ρ₀ ^ 2 (2 x + κ)` with `ρ₀ = 1 / F₁` and
  `κ = levelPairKappa q F₁ F₂ = 2 q F₁ - 2 - 2 q ^ 2 F₂ / F₁`;
* `levelPairCoeff_pos_iff`, `levelPairCoeff_neg_iff`: the pair repels iff `2 x + κ > 0` and
  attracts iff `2 x + κ < 0`;
* `levelPairKappa_shift`, `levelPairCoeff_shift`: moving the matching point outward by `δ`
  replaces `F` by `u F / (1 - w F)`, `u = e^{2 q δ}`, `w = (u - 1) / (2 q)`, so `F₁` by `u F₁`
  and `F₂` by `u F₂ - 2 δ u F₁ / q + u (u - 1) F₁ ^ 2 / q`; then `κ` becomes `κ + 4 q δ` and
  the term `e^{-2x}` times the coefficient, with `x` lowered by `2 q δ`, does not change;
* `levelPairCoeff_angle`: in an angle `β` with `E = -v ^ 2 cos β ^ 2` the energy form with the
  chain-rule derivatives is the angle form of the second-order pair expansion;
* `wellPairCoeff_eq_levelPairCoeff`, `levelPairKappa_well`: for the square well the energy form is
  `wellPairCoeff`, and its `κ` is `Q (1 - cot α ^ 2) + cot α ^ 2 - 2 / (Q + 2)`, `Q = v ℓ cos α`.
-/

open Real

namespace LiebThirringSum

/-- The coefficient of `e^{-2x}` in the energy of the pair split from a level, in the energy
form: `F₁`, `F₂` the first and second energy derivatives of the secular function at the level,
`q` the decay rate. -/
noncomputable def levelPairCoeff (q F₁ F₂ x : ℝ) : ℝ :=
  4 * q / F₁ + 4 * (x - 1) / F₁ ^ 2 - 4 * q ^ 2 * F₂ / F₁ ^ 3

/-- The edge constant `κ = 2 q F₁ - 2 - 2 q ^ 2 F₂ / F₁` of a level. -/
noncomputable def levelPairKappa (q F₁ F₂ : ℝ) : ℝ :=
  2 * q * F₁ - 2 - 2 * q ^ 2 * F₂ / F₁

/-- The energy form is `2 ρ₀ ^ 2 (2 x + κ)` with `ρ₀ = 1 / F₁`. -/
theorem levelPairCoeff_eq {q F₁ F₂ x : ℝ} (hF : F₁ ≠ 0) :
    levelPairCoeff q F₁ F₂ x = 2 * (1 / F₁) ^ 2 * (2 * x + levelPairKappa q F₁ F₂) := by
  unfold levelPairCoeff levelPairKappa
  field_simp
  ring

/-- The pair repels iff `2 x + κ > 0`. -/
theorem levelPairCoeff_pos_iff {q F₁ F₂ x : ℝ} (hF : F₁ ≠ 0) :
    0 < levelPairCoeff q F₁ F₂ x ↔ 0 < 2 * x + levelPairKappa q F₁ F₂ := by
  rw [levelPairCoeff_eq hF]
  have h0 : 0 < 2 * (1 / F₁) ^ 2 := by
    have : 1 / F₁ ≠ 0 := one_div_ne_zero hF
    positivity
  exact mul_pos_iff_of_pos_left h0

/-- The pair attracts iff `2 x + κ < 0`. -/
theorem levelPairCoeff_neg_iff {q F₁ F₂ x : ℝ} (hF : F₁ ≠ 0) :
    levelPairCoeff q F₁ F₂ x < 0 ↔ 2 * x + levelPairKappa q F₁ F₂ < 0 := by
  rw [levelPairCoeff_eq hF]
  have h0 : 0 < 2 * (1 / F₁) ^ 2 := by
    have : 1 / F₁ ≠ 0 := one_div_ne_zero hF
    positivity
  exact ⟨fun h => neg_of_mul_neg_right h h0.le, fun h => mul_neg_of_pos_of_neg h0 h⟩

/-- Moving the matching point outward by `δ` adds `4 q δ` to `κ`. -/
theorem levelPairKappa_shift {q δ F₁ F₂ : ℝ} (hq : q ≠ 0) (hF : F₁ ≠ 0) :
    levelPairKappa q (exp (2 * q * δ) * F₁)
        (exp (2 * q * δ) * F₂ - 2 * δ * exp (2 * q * δ) * F₁ / q
          + exp (2 * q * δ) * (exp (2 * q * δ) - 1) * F₁ ^ 2 / q)
      = levelPairKappa q F₁ F₂ + 4 * q * δ := by
  unfold levelPairKappa
  have hu : exp (2 * q * δ) ≠ 0 := (exp_pos _).ne'
  field_simp
  ring

/-- The shifted term `e^{-2x}` times the pair coefficient does not depend on the matching point. -/
theorem levelPairCoeff_shift {q δ F₁ F₂ x : ℝ} (hq : q ≠ 0) (hF : F₁ ≠ 0) :
    levelPairCoeff q (exp (2 * q * δ) * F₁)
        (exp (2 * q * δ) * F₂ - 2 * δ * exp (2 * q * δ) * F₁ / q
          + exp (2 * q * δ) * (exp (2 * q * δ) - 1) * F₁ ^ 2 / q) (x - 2 * q * δ)
        * exp (-2 * (x - 2 * q * δ))
      = levelPairCoeff q F₁ F₂ x * exp (-2 * x) := by
  have hu : exp (2 * q * δ) ≠ 0 := (exp_pos _).ne'
  rw [levelPairCoeff_eq (mul_ne_zero hu hF), levelPairCoeff_eq hF, levelPairKappa_shift hq hF]
  have he : exp (-2 * (x - 2 * q * δ)) = exp (-2 * x) * (exp (2 * q * δ) * exp (2 * q * δ)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  rw [he]
  field_simp
  ring

/-- With `E = -v ^ 2 cos β ^ 2`, `e' = 2 v ^ 2 s c`, `e'' = 2 v ^ 2 (c ^ 2 - s ^ 2)` and the
chain-rule energy derivatives `v F₁ / e'`, `(v F₂ - (v F₁ / e') e'') / e' ^ 2` of `v F`, the
energy form is the angle form of the second-order pair expansion. -/
theorem levelPairCoeff_angle {v s c F₁ F₂ x : ℝ} (hv : v ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0)
    (hF : F₁ ≠ 0) :
    levelPairCoeff (v * c) (v * F₁ / (2 * v ^ 2 * s * c))
        ((v * F₂ - v * F₁ / (2 * v ^ 2 * s * c) * (2 * v ^ 2 * (c ^ 2 - s ^ 2)))
          / (2 * v ^ 2 * s * c) ^ 2) x
      = 2 * v ^ 2 * s * c * (4 * c / F₁ + 8 * s * c * (x - 1) / F₁ ^ 2 - 4 * c ^ 2 * F₂ / F₁ ^ 3)
        + v ^ 2 * (c ^ 2 - s ^ 2) * (8 * c ^ 2 / F₁ ^ 2) := by
  unfold levelPairCoeff
  field_simp
  ring

/-- At a level of the square well the angle phase has `sin θ ≠ 0`. -/
theorem sin_wellAnglePhase_ne_zero {v ℓ α : ℝ} {n : ℕ} (hs : sin α ≠ 0)
    (hlev : v * ℓ * sin α + 2 * α = n * π) : sin (v * ℓ * sin α + α) ≠ 0 := by
  rw [sin_wellAnglePhase_level hlev, cos_nat_mul_pi]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> simpa using hs

/-- For the square well the energy form with the chain-rule derivatives is `wellPairCoeff`. -/
theorem wellPairCoeff_eq_levelPairCoeff {v ℓ α x : ℝ} {n : ℕ} (hv : v ≠ 0) (hs : sin α ≠ 0)
    (hc : cos α ≠ 0) (hQ : v * ℓ * cos α + 2 ≠ 0) (hlev : v * ℓ * sin α + 2 * α = n * π) :
    levelPairCoeff (v * cos α)
        (v * deriv (wellSecularAngle v ℓ) α / (2 * v ^ 2 * sin α * cos α))
        ((v * deriv (wellSecularAngleDeriv v ℓ) α
            - v * deriv (wellSecularAngle v ℓ) α / (2 * v ^ 2 * sin α * cos α)
              * (2 * v ^ 2 * (cos α ^ 2 - sin α ^ 2)))
          / (2 * v ^ 2 * sin α * cos α) ^ 2) x
      = wellPairCoeff v ℓ α x := by
  have hF : deriv (wellSecularAngle v ℓ) α ≠ 0 := by
    rw [(hasDerivAt_wellSecularAngle v ℓ α (sin_wellAnglePhase_ne_zero hs hlev)).deriv,
      wellSecularAngleDeriv_level hs hlev]
    exact div_ne_zero hQ hs
  rw [levelPairCoeff_angle hv hs hc hF]
  exact wellPairExpansion_level hs hc hQ hlev

/-- The energy-form `κ` of a square-well level is `Q (1 - cot α ^ 2) + cot α ^ 2 - 2 / (Q + 2)`. -/
theorem levelPairKappa_well {v ℓ α : ℝ} {n : ℕ} (hv : v ≠ 0) (hs : sin α ≠ 0)
    (hc : cos α ≠ 0) (hQ : v * ℓ * cos α + 2 ≠ 0) (hlev : v * ℓ * sin α + 2 * α = n * π) :
    levelPairKappa (v * cos α)
        (v * deriv (wellSecularAngle v ℓ) α / (2 * v ^ 2 * sin α * cos α))
        ((v * deriv (wellSecularAngleDeriv v ℓ) α
            - v * deriv (wellSecularAngle v ℓ) α / (2 * v ^ 2 * sin α * cos α)
              * (2 * v ^ 2 * (cos α ^ 2 - sin α ^ 2)))
          / (2 * v ^ 2 * sin α * cos α) ^ 2)
      = v * ℓ * cos α * (1 - cos α ^ 2 / sin α ^ 2) + cos α ^ 2 / sin α ^ 2
          - 2 / (v * ℓ * cos α + 2) := by
  have h0 := wellPairCoeff_eq_levelPairCoeff (x := 0) hv hs hc hQ hlev
  have hF1 : v * deriv (wellSecularAngle v ℓ) α / (2 * v ^ 2 * sin α * cos α)
      = (v * ℓ * cos α + 2) / (2 * v * sin α ^ 2 * cos α) := by
    rw [(hasDerivAt_wellSecularAngle v ℓ α (sin_wellAnglePhase_ne_zero hs hlev)).deriv,
      wellSecularAngleDeriv_level hs hlev]
    field_simp
  have hne : (v * ℓ * cos α + 2) / (2 * v * sin α ^ 2 * cos α) ≠ 0 := by
    have : sin α ^ 2 ≠ 0 := pow_ne_zero 2 hs
    positivity
  rw [hF1] at h0 ⊢
  rw [levelPairCoeff_eq hne, wellPairCoeff_eq_edgeDensity hs, one_div_div] at h0
  have hB : 2 * (2 * v * sin α ^ 2 * cos α / (v * ℓ * cos α + 2)) ^ 2 ≠ 0 := by
    have : sin α ^ 2 ≠ 0 := pow_ne_zero 2 hs
    positivity
  have h1 := mul_left_cancel₀ hB h0
  linarith

end LiebThirringSum
