import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

/-!
# The second-order pair shift of a level of the double square well

A square well of width `ℓ` and depth `v ^ 2` has, in the angle `β` (wave number `v sin β`
inside, decay rate `v cos β` outside), the secular function `F β = -sin β cot θ - cos β`,
`θ = v ℓ sin β + β`; a level `v ℓ sin α + 2 α = n π` is a zero of `F`. Two such wells at gap
`g` split the level into an even and an odd level, `F = ∓ 2 cos β e^{-x} + 2 cos β e^{-2x}`,
`x = v g cos β`; the first-order shifts cancel in the pair, and the energy `-v ^ 2 cos β ^ 2`
of the pair moves by `e^{-2x}` times `wellPairCoeff`.

* `hasDerivAt_wellSecularAngle`: `F' = wellSecularAngleDeriv` wherever `sin θ ≠ 0`;
* `wellSecularAngle_level`, `wellSecularAngleDeriv_level`,
  `hasDerivAt_wellSecularAngleDeriv_level`: at a level `F = 0`, `F' = (Q + 2) / sin α` and
  `F'' = 2 cos α (Q + 1) (Q + 2) / sin α ^ 2 - v ℓ`, `Q = v ℓ cos α`;
* `wellPairExpansion_level`: with `s = sin α`, `c = cos α`, `e' = 2 v ^ 2 s c` and
  `e'' / 2 = v ^ 2 (c ^ 2 - s ^ 2)`, the second-order pair coefficient
  `e' (4 c / F' + 8 s c (x - 1) / F' ^ 2 - 4 c ^ 2 F'' / F' ^ 3) + (e'' / 2) 8 c ^ 2 / F' ^ 2` is
  `8 v ^ 2 s ^ 2 c ^ 2 (Q (s ^ 2 - c ^ 2) + c ^ 2 + 2 s ^ 2 x - 2 s ^ 2 / (Q + 2)) / (Q + 2) ^ 2`;
* `wellPairCoeff_eq_edgeDensity`: it is `2 ρ₀ ^ 2 (2 x + κ)`, `ρ₀ = 2 v s ^ 2 c / (Q + 2)` the
  edge density of the normalised orbital, `κ = Q (1 - c ^ 2 / s ^ 2) + c ^ 2 / s ^ 2 - 2 / (Q + 2)`;
* `wellPairCoeff_pos_iff`, `wellPairCoeff_neg_iff`, `wellPairCoeff_pos_of_cos_le_sin`: the
  pair repels iff `2 x + κ > 0`, attracts iff `2 x + κ < 0`; a level with `c ≤ s` repels at
  every `x ≥ 1 / 2`.
-/

open Real

namespace LiebThirringSum

/-- The secular function of the square well in the angle `β`: `-sin β cot θ - cos β`,
`θ = v ℓ sin β + β`. -/
noncomputable def wellSecularAngle (v ℓ β : ℝ) : ℝ :=
  -(sin β * (cos (v * ℓ * sin β + β) / sin (v * ℓ * sin β + β))) - cos β

/-- The derivative of `wellSecularAngle`:
`-cos β cot θ + sin β (v ℓ cos β + 1) / sin θ ^ 2 + sin β`. -/
noncomputable def wellSecularAngleDeriv (v ℓ β : ℝ) : ℝ :=
  -(cos β * (cos (v * ℓ * sin β + β) / sin (v * ℓ * sin β + β)))
    + sin β * (v * ℓ * cos β + 1) / sin (v * ℓ * sin β + β) ^ 2 + sin β

/-- The coefficient of `e^{-2x}` in the energy of the pair split from the level `α`. -/
noncomputable def wellPairCoeff (v ℓ α x : ℝ) : ℝ :=
  8 * v ^ 2 * sin α ^ 2 * cos α ^ 2 *
    (v * ℓ * cos α * (sin α ^ 2 - cos α ^ 2) + cos α ^ 2 + 2 * sin α ^ 2 * x
      - 2 * sin α ^ 2 / (v * ℓ * cos α + 2)) / (v * ℓ * cos α + 2) ^ 2

/-- The phase `θ = v ℓ sin β + β` has derivative `v ℓ cos β + 1`. -/
theorem hasDerivAt_wellAnglePhase (v ℓ β : ℝ) :
    HasDerivAt (fun b => v * ℓ * sin b + b) (v * ℓ * cos β + 1) β :=
  ((hasDerivAt_sin β).const_mul (v * ℓ)).add (hasDerivAt_id' β)

/-- `cot θ` has derivative `-(v ℓ cos β + 1) / sin θ ^ 2` where `sin θ ≠ 0`. -/
theorem hasDerivAt_cot_wellAnglePhase (v ℓ β : ℝ) (hs : sin (v * ℓ * sin β + β) ≠ 0) :
    HasDerivAt (fun b => cos (v * ℓ * sin b + b) / sin (v * ℓ * sin b + b))
      (-(v * ℓ * cos β + 1) / sin (v * ℓ * sin β + β) ^ 2) β := by
  have hθ := hasDerivAt_wellAnglePhase v ℓ β
  refine (hθ.cos.div hθ.sin hs).congr_deriv ?_
  have h := sin_sq_add_cos_sq (v * ℓ * sin β + β)
  congr 1
  linear_combination (-(v * ℓ * cos β + 1)) * h

/-- `wellSecularAngleDeriv` is the derivative of the secular function where `sin θ ≠ 0`. -/
theorem hasDerivAt_wellSecularAngle (v ℓ β : ℝ) (hs : sin (v * ℓ * sin β + β) ≠ 0) :
    HasDerivAt (wellSecularAngle v ℓ) (wellSecularAngleDeriv v ℓ β) β := by
  have h := (((hasDerivAt_sin β).mul (hasDerivAt_cot_wellAnglePhase v ℓ β hs)).neg).sub
    (hasDerivAt_cos β)
  refine h.congr_deriv ?_
  unfold wellSecularAngleDeriv
  ring

/-- At a level `v ℓ sin α + 2 α = n π` the phase is `n π - α`: `sin θ = -cos (n π) sin α`. -/
theorem sin_wellAnglePhase_level {v ℓ α : ℝ} {n : ℕ} (hlev : v * ℓ * sin α + 2 * α = n * π) :
    sin (v * ℓ * sin α + α) = -(cos (n * π) * sin α) := by
  have h : v * ℓ * sin α + α = n * π - α := by linarith
  rw [h, sin_sub, sin_nat_mul_pi]
  ring

/-- At a level `cos θ = cos (n π) cos α`. -/
theorem cos_wellAnglePhase_level {v ℓ α : ℝ} {n : ℕ} (hlev : v * ℓ * sin α + 2 * α = n * π) :
    cos (v * ℓ * sin α + α) = cos (n * π) * cos α := by
  have h : v * ℓ * sin α + α = n * π - α := by linarith
  rw [h, cos_sub, sin_nat_mul_pi]
  ring

/-- A level is a zero of the secular function. -/
theorem wellSecularAngle_level {v ℓ α : ℝ} {n : ℕ} (hs : sin α ≠ 0)
    (hlev : v * ℓ * sin α + 2 * α = n * π) : wellSecularAngle v ℓ α = 0 := by
  unfold wellSecularAngle
  rw [sin_wellAnglePhase_level hlev, cos_wellAnglePhase_level hlev, cos_nat_mul_pi]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> field_simp <;> ring

/-- At a level `F' = (Q + 2) / sin α`, `Q = v ℓ cos α`. -/
theorem wellSecularAngleDeriv_level {v ℓ α : ℝ} {n : ℕ} (hs : sin α ≠ 0)
    (hlev : v * ℓ * sin α + 2 * α = n * π) :
    wellSecularAngleDeriv v ℓ α = (v * ℓ * cos α + 2) / sin α := by
  have hsc := sin_sq_add_cos_sq α
  have e : wellSecularAngleDeriv v ℓ α
      = (sin α ^ 2 + cos α ^ 2 + v * ℓ * cos α + 1) / sin α := by
    unfold wellSecularAngleDeriv
    rw [sin_wellAnglePhase_level hlev, cos_wellAnglePhase_level hlev, cos_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> field_simp <;> ring
  rw [e, hsc]
  ring

/-- At a level `F'' = 2 cos α (Q + 1) (Q + 2) / sin α ^ 2 - v ℓ`, `Q = v ℓ cos α`. -/
theorem hasDerivAt_wellSecularAngleDeriv_level {v ℓ α : ℝ} {n : ℕ} (hs : sin α ≠ 0)
    (hlev : v * ℓ * sin α + 2 * α = n * π) :
    HasDerivAt (wellSecularAngleDeriv v ℓ)
      (2 * cos α * (v * ℓ * cos α + 1) * (v * ℓ * cos α + 2) / sin α ^ 2 - v * ℓ) α := by
  have hθs : sin (v * ℓ * sin α + α) ≠ 0 := by
    rw [sin_wellAnglePhase_level hlev, cos_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> simpa using hs
  have hθ := hasDerivAt_wellAnglePhase v ℓ α
  have hP : HasDerivAt (fun b => v * ℓ * cos b + 1) (v * ℓ * -sin α) α :=
    ((hasDerivAt_cos α).const_mul (v * ℓ)).add_const 1
  have hS2 := hθ.sin.pow 2
  have h2 := ((hasDerivAt_sin α).mul hP).div hS2 (pow_ne_zero 2 hθs)
  have h := (((hasDerivAt_cos α).mul (hasDerivAt_cot_wellAnglePhase v ℓ α hθs)).neg.add h2).add
    (hasDerivAt_sin α)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [sin_wellAnglePhase_level hlev, cos_wellAnglePhase_level hlev, cos_nat_mul_pi]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> field_simp <;> ring

/-- The second-order pair coefficient built from `F'` and `F''` at a level, with
`e' = 2 v ^ 2 sin α cos α` and `e'' / 2 = v ^ 2 (cos α ^ 2 - sin α ^ 2)`, is `wellPairCoeff`. -/
theorem wellPairExpansion_level {v ℓ α x : ℝ} {n : ℕ} (hs : sin α ≠ 0) (hc : cos α ≠ 0)
    (hQ : v * ℓ * cos α + 2 ≠ 0) (hlev : v * ℓ * sin α + 2 * α = n * π) :
    2 * v ^ 2 * sin α * cos α *
        (4 * cos α / deriv (wellSecularAngle v ℓ) α
          + 8 * sin α * cos α * (x - 1) / deriv (wellSecularAngle v ℓ) α ^ 2
          - 4 * cos α ^ 2 * deriv (wellSecularAngleDeriv v ℓ) α
            / deriv (wellSecularAngle v ℓ) α ^ 3)
      + v ^ 2 * (cos α ^ 2 - sin α ^ 2) * (8 * cos α ^ 2 / deriv (wellSecularAngle v ℓ) α ^ 2)
      = wellPairCoeff v ℓ α x := by
  have hθs : sin (v * ℓ * sin α + α) ≠ 0 := by
    rw [sin_wellAnglePhase_level hlev, cos_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> simpa using hs
  rw [(hasDerivAt_wellSecularAngle v ℓ α hθs).deriv, wellSecularAngleDeriv_level hs hlev,
    (hasDerivAt_wellSecularAngleDeriv_level hs hlev).deriv]
  have hL : v * ℓ = v * ℓ * cos α / cos α := (mul_div_cancel_right₀ _ hc).symm
  rw [show 2 * cos α * (v * ℓ * cos α + 1) * (v * ℓ * cos α + 2) / sin α ^ 2 - v * ℓ
      = 2 * cos α * (v * ℓ * cos α + 1) * (v * ℓ * cos α + 2) / sin α ^ 2
        - v * ℓ * cos α / cos α from by rw [← hL]]
  unfold wellPairCoeff
  generalize v * ℓ * cos α = Q at hQ ⊢
  have e1 : 2 * v ^ 2 * sin α * cos α *
        (4 * cos α / ((Q + 2) / sin α)
          + 8 * sin α * cos α * (x - 1) / ((Q + 2) / sin α) ^ 2
          - 4 * cos α ^ 2 * (2 * cos α * (Q + 1) * (Q + 2) / sin α ^ 2 - Q / cos α)
            / ((Q + 2) / sin α) ^ 3)
      + v ^ 2 * (cos α ^ 2 - sin α ^ 2) * (8 * cos α ^ 2 / ((Q + 2) / sin α) ^ 2)
      = 8 * v ^ 2 * sin α ^ 2 * cos α ^ 2 *
          ((Q + 2) + 2 * sin α ^ 2 * (x - 1) - 2 * cos α ^ 2 * (Q + 1)
            + sin α ^ 2 * Q / (Q + 2) + cos α ^ 2 - sin α ^ 2) / (Q + 2) ^ 2 := by
    field_simp
    ring
  have e2 : ((Q + 2) + 2 * sin α ^ 2 * (x - 1) - 2 * cos α ^ 2 * (Q + 1)
            + sin α ^ 2 * Q / (Q + 2) + cos α ^ 2 - sin α ^ 2)
          - (Q * (sin α ^ 2 - cos α ^ 2) + cos α ^ 2 + 2 * sin α ^ 2 * x
            - 2 * sin α ^ 2 / (Q + 2))
        = (Q + 2) * (1 - (sin α ^ 2 + cos α ^ 2)) := by
    field_simp
    ring
  rw [sin_sq_add_cos_sq, sub_self, mul_zero, sub_eq_zero] at e2
  rw [e1, e2]

/-- `wellPairCoeff = 2 ρ₀ ^ 2 (2 x + κ)` with the edge density `ρ₀ = 2 v sin α ^ 2 cos α / (Q + 2)`
and `κ = Q (1 - cot α ^ 2) + cot α ^ 2 - 2 / (Q + 2)`. -/
theorem wellPairCoeff_eq_edgeDensity {v ℓ α x : ℝ} (hs : sin α ≠ 0) :
    wellPairCoeff v ℓ α x
      = 2 * (2 * v * sin α ^ 2 * cos α / (v * ℓ * cos α + 2)) ^ 2 *
          (2 * x + (v * ℓ * cos α * (1 - cos α ^ 2 / sin α ^ 2) + cos α ^ 2 / sin α ^ 2
            - 2 / (v * ℓ * cos α + 2))) := by
  unfold wellPairCoeff
  field_simp
  ring

/-- The pair repels iff `2 x + κ > 0`. -/
theorem wellPairCoeff_pos_iff {v ℓ α x : ℝ} (hv : v ≠ 0) (hs : sin α ≠ 0) (hc : cos α ≠ 0)
    (hQ : v * ℓ * cos α + 2 ≠ 0) :
    0 < wellPairCoeff v ℓ α x ↔
      0 < 2 * x + (v * ℓ * cos α * (1 - cos α ^ 2 / sin α ^ 2) + cos α ^ 2 / sin α ^ 2
        - 2 / (v * ℓ * cos α + 2)) := by
  rw [wellPairCoeff_eq_edgeDensity hs]
  have h0 : 0 < 2 * (2 * v * sin α ^ 2 * cos α / (v * ℓ * cos α + 2)) ^ 2 := by
    have : 2 * v * sin α ^ 2 * cos α / (v * ℓ * cos α + 2) ≠ 0 := by
      have : sin α ^ 2 ≠ 0 := pow_ne_zero 2 hs
      positivity
    positivity
  exact mul_pos_iff_of_pos_left h0

/-- The pair attracts iff `2 x + κ < 0`. -/
theorem wellPairCoeff_neg_iff {v ℓ α x : ℝ} (hv : v ≠ 0) (hs : sin α ≠ 0) (hc : cos α ≠ 0)
    (hQ : v * ℓ * cos α + 2 ≠ 0) :
    wellPairCoeff v ℓ α x < 0 ↔
      2 * x + (v * ℓ * cos α * (1 - cos α ^ 2 / sin α ^ 2) + cos α ^ 2 / sin α ^ 2
        - 2 / (v * ℓ * cos α + 2)) < 0 := by
  rw [wellPairCoeff_eq_edgeDensity hs]
  have h0 : 0 < 2 * (2 * v * sin α ^ 2 * cos α / (v * ℓ * cos α + 2)) ^ 2 := by
    have : 2 * v * sin α ^ 2 * cos α / (v * ℓ * cos α + 2) ≠ 0 := by
      have : sin α ^ 2 ≠ 0 := pow_ne_zero 2 hs
      positivity
    positivity
  exact ⟨fun h => neg_of_mul_neg_right h h0.le, fun h => mul_neg_of_pos_of_neg h0 h⟩

/-- A level with `cos α ≤ sin α` repels at every `x ≥ 1 / 2`. -/
theorem wellPairCoeff_pos_of_cos_le_sin {v ℓ α x : ℝ} (hv : v ≠ 0) (hs : 0 < sin α)
    (hc : 0 < cos α) (hcs : cos α ≤ sin α) (hQ : 0 ≤ v * ℓ * cos α) (hx : 1 / 2 ≤ x) :
    0 < wellPairCoeff v ℓ α x := by
  rw [wellPairCoeff_pos_iff hv hs.ne' hc.ne' (by linarith)]
  have h1 : cos α ^ 2 / sin α ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ hc.le hcs 2
  have h2 : 2 / (v * ℓ * cos α + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h3 : 0 < cos α ^ 2 / sin α ^ 2 := by positivity
  have h4 : 0 ≤ v * ℓ * cos α * (1 - cos α ^ 2 / sin α ^ 2) := mul_nonneg hQ (by linarith)
  linarith

end LiebThirringSum
