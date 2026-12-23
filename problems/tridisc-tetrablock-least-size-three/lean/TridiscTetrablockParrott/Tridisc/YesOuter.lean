import Mathlib

/-!
# The outer set at three slices of one curve

For a function `f` bounded by one on `Γ₃` with `f(0) = 0`, gradient `a = (a₁, a₂, a₃)` and
weighted-homogeneous coefficients `b` (of `s₁²`), `c` (of `s₁ s₂`), `d` (of `s₁³`), the slice
`ζ ↦ f(ζ s₁, ζ² s₂, ζ³ s₃)` at `s = π₃(1, 1, p) = (2 + p, 1 + 2p, p)` has the Taylor coefficients
`h₁ = a₁ (2 + p)`, `h₂ = a₂ (1 + 2p) + b (2 + p)²`, `h₃ = a₃ p + c (2 + p)(1 + 2p) + d (2 + p)³`,
and `schur_three` gives the two inequalities `SchurCoeff h₁ h₂ h₃` (`CurveCond`).

**The inequality `star`.** Take the three points `p = 1, e, ē` with `e = (−4 + 3i)/5` (`eS`). If
`9|a₁|² < 1`, then with `δ = 5 − 9|a₁|²`

`|4δ a₃ − 108 ā₁ a₂²| ≤ √5 (δ² − 36 |a₂|²) + δ (δ − 4)`.

The free coefficients `b, c, d` are eliminated exactly: the combination
`(2 + ē) ē Q_e − (2 + e) e Q_ē` of the two quantities `Q_p = h₃ (1 − |h₁|²) + h̄₁ h₂²` bounded by
`schur_three` equals `(ē − e) Z` with `25 Z = 20 U a₃ − 108 ā₁ a₂² + Q₁ + 4 h₃(1)`
(`U = 1 − 9|a₁|²/5`; `d` cancels, and `b` enters only through `Q₁` and the cross identity
`|h₂(e)|² + |h₂(ē)|² = (72/25)|a₂|² + (2/25)|h₂(1)|²`, whose mixed term vanishes because
`8 + 10 Re e = 0`). The point `e` is the rational point of the unit circle next to `e^{4πi/5}`,
the angle that a numerical exploration selected; the two polynomial identities were reduced
modulo `e² + (8/5) e + 1` in exact rational arithmetic, and are checked here by
`linear_combination`.
-/

set_option autoImplicit false

open scoped ComplexConjugate

namespace TridiscTetrablockParrott.Tridisc

/-- The two inequalities of `schur_three` for a coefficient triple `(h₁, h₂, h₃)`. -/
def SchurCoeff (h₁ h₂ h₃ : ℂ) : Prop :=
  ‖h₂‖ ≤ 1 - ‖h₁‖ ^ 2 ∧
    ‖h₃ * ((1 - ‖h₁‖ ^ 2 : ℝ) : ℂ) + conj h₁ * h₂ ^ 2‖ ≤ (1 - ‖h₁‖ ^ 2) ^ 2 - ‖h₂‖ ^ 2

/-- The slice condition at `π₃(1, 1, p) = (2 + p, 1 + 2p, p)` for the gradient `(a₁, a₂, a₃)` and
the weighted-homogeneous coefficients `b, c, d`. -/
def CurveCond (a₁ a₂ a₃ b c d p : ℂ) : Prop :=
  SchurCoeff (a₁ * (2 + p)) (a₂ * (1 + 2 * p) + b * (2 + p) ^ 2)
    (a₃ * p + c * ((2 + p) * (1 + 2 * p)) + d * (2 + p) ^ 3)

/-- The slice point `e = (−4 + 3i)/5` of the unit circle. -/
noncomputable def eS : ℂ := ⟨-4 / 5, 3 / 5⟩

theorem eS_rel : eS ^ 2 + 8 / 5 * eS + 1 = 0 := by
  apply Complex.ext <;> norm_num [eS, sq]

theorem conj_eS : conj eS = -8 / 5 - eS := by
  apply Complex.ext <;> norm_num [eS]

theorem norm_eS : ‖eS‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one]
  simp [eS, Complex.normSq_apply]
  norm_num

theorem sq_norm_two_add_eS : ‖2 + eS‖ ^ 2 = 9 / 5 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [eS]
  norm_num

theorem norm_two_add_eS : ‖2 + eS‖ = 3 * Real.sqrt 5 / 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [sq_norm_two_add_eS, div_pow, mul_pow, h5]
  norm_num

theorem norm_conj_sub_eS : ‖conj eS - eS‖ = 6 / 5 := by
  rw [conj_eS]
  have : (-8 / 5 - eS - eS : ℂ) = ⟨0, -6 / 5⟩ := by
    apply Complex.ext <;> norm_num [eS]
  rw [this, Complex.norm_def, Complex.normSq_apply]
  simp only
  rw [show (0 : ℝ) * 0 + -6 / 5 * (-6 / 5) = (6 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- `‖z‖²` as a complex number is `z z̄`. -/
theorem ofReal_sq_norm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.sq_norm]

/-- The mixed term of `|h₂(e)|² + |h₂(ē)|²` vanishes at `e = (−4 + 3i)/5`. -/
theorem cross_identity (a₂ b : ℂ) :
    ‖a₂ * (1 + 2 * eS) + b * (2 + eS) ^ 2‖ ^ 2 +
        ‖a₂ * (1 + 2 * conj eS) + b * (2 + conj eS) ^ 2‖ ^ 2 =
      72 / 25 * ‖a₂‖ ^ 2 + 2 / 25 * ‖a₂ * (1 + 2 * 1) + b * (2 + 1) ^ 2‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, ofReal_sq_norm, map_add, map_mul, map_pow, map_ofNat,
    map_one, Complex.conj_conj]
  rw [conj_eS]
  linear_combination ((-26 / 5 : ℂ) * b * (conj b) + (16 / 5 : ℂ) * b * (conj b) * eS +
    (2 : ℂ) * b * (conj b) * eS ^ 2 + (-54 / 5 : ℂ) * (conj a₂) * b +
    (-54 / 5 : ℂ) * a₂ * (conj b) + (-8 : ℂ) * a₂ * (conj a₂)) * eS_rel

/-- The elimination of `c` and `d`: the combination of the two slice quantities at `e` and `ē`. -/
theorem star_identity (a₁ a₂ a₃ b c d : ℂ) :
    (2 + conj eS) * conj eS *
        ((a₃ * eS + c * ((2 + eS) * (1 + 2 * eS)) + d * (2 + eS) ^ 3) *
            (1 - 9 / 5 * (a₁ * conj a₁)) +
          conj a₁ * (2 + conj eS) * (a₂ * (1 + 2 * eS) + b * (2 + eS) ^ 2) ^ 2) -
      (2 + eS) * eS *
        ((a₃ * conj eS + c * ((2 + conj eS) * (1 + 2 * conj eS)) + d * (2 + conj eS) ^ 3) *
            (1 - 9 / 5 * (a₁ * conj a₁)) +
          conj a₁ * (2 + eS) * (a₂ * (1 + 2 * conj eS) + b * (2 + conj eS) ^ 2) ^ 2) =
      (conj eS - eS) / 25 *
        (20 * (1 - 9 / 5 * (a₁ * conj a₁)) * a₃ - 108 * conj a₁ * a₂ ^ 2 +
          ((a₃ * 1 + c * ((2 + 1) * (1 + 2 * 1)) + d * (2 + 1) ^ 3) * (1 - 9 * (a₁ * conj a₁)) +
            conj a₁ * (2 + 1) * (a₂ * (1 + 2 * 1) + b * (2 + 1) ^ 2) ^ 2) +
          4 * (a₃ * 1 + c * ((2 + 1) * (1 + 2 * 1)) + d * (2 + 1) ^ 3)) := by
  rw [conj_eS]
  linear_combination ((88 / 25 : ℂ) * d + (174 / 25 : ℂ) * d * eS + (24 / 5 : ℂ) * d * eS ^ 2 +
    (2 : ℂ) * d * eS ^ 3 + (8 / 5 : ℂ) * c + (2 : ℂ) * c * eS + (8 / 5 : ℂ) * a₃ +
    (2 : ℂ) * a₃ * eS + (1432 / 125 : ℂ) * (conj a₁) * b ^ 2 +
    (1342 / 125 : ℂ) * (conj a₁) * b ^ 2 * eS + (-1352 / 125 : ℂ) * (conj a₁) * b ^ 2 * eS ^ 2 +
    (-326 / 25 : ℂ) * (conj a₁) * b ^ 2 * eS ^ 3 + (-8 : ℂ) * (conj a₁) * b ^ 2 * eS ^ 4 +
    (-2 : ℂ) * (conj a₁) * b ^ 2 * eS ^ 5 + (208 / 25 : ℂ) * (conj a₁) * a₂ * b +
    (132 / 25 : ℂ) * (conj a₁) * a₂ * b * eS + (-48 / 5 : ℂ) * (conj a₁) * a₂ * b * eS ^ 2 +
    (-4 : ℂ) * (conj a₁) * a₂ * b * eS ^ 3 + (-136 / 25 : ℂ) * (conj a₁) * a₂ ^ 2 +
    (-426 / 25 : ℂ) * (conj a₁) * a₂ ^ 2 * eS + (-96 / 5 : ℂ) * (conj a₁) * a₂ ^ 2 * eS ^ 2 +
    (-8 : ℂ) * (conj a₁) * a₂ ^ 2 * eS ^ 3 + (-792 / 125 : ℂ) * a₁ * (conj a₁) * d +
    (-1566 / 125 : ℂ) * a₁ * (conj a₁) * d * eS + (-216 / 25 : ℂ) * a₁ * (conj a₁) * d * eS ^ 2 +
    (-18 / 5 : ℂ) * a₁ * (conj a₁) * d * eS ^ 3 + (-72 / 25 : ℂ) * a₁ * (conj a₁) * c +
    (-18 / 5 : ℂ) * a₁ * (conj a₁) * c * eS + (-72 / 25 : ℂ) * a₁ * (conj a₁) * a₃ +
    (-18 / 5 : ℂ) * a₁ * (conj a₁) * a₃ * eS) * eS_rel

/-- **The inequality of Proposition 8 of the note.** The slice conditions at `π₃(1, 1, 1)`,
`π₃(1, 1, e)` and `π₃(1, 1, ē)`, `e = (−4 + 3i)/5`, imply, for `9|a₁|² < 1` and `δ = 5 − 9|a₁|²`,
`|4δ a₃ − 108 ā₁ a₂²| ≤ √5 (δ² − 36|a₂|²) + δ (δ − 4)`; the coefficients `b, c, d` are
eliminated. -/
theorem star {a₁ a₂ a₃ b c d : ℂ} (ha₁ : 9 * ‖a₁‖ ^ 2 < 1)
    (H1 : CurveCond a₁ a₂ a₃ b c d 1) (He : CurveCond a₁ a₂ a₃ b c d eS)
    (Hb : CurveCond a₁ a₂ a₃ b c d (conj eS)) :
    ‖((4 * (5 - 9 * ‖a₁‖ ^ 2) : ℝ) : ℂ) * a₃ - 108 * conj a₁ * a₂ ^ 2‖ ≤
      Real.sqrt 5 * ((5 - 9 * ‖a₁‖ ^ 2) ^ 2 - 36 * ‖a₂‖ ^ 2) +
        (5 - 9 * ‖a₁‖ ^ 2) * (1 - 9 * ‖a₁‖ ^ 2) := by
  obtain ⟨-, H1⟩ := H1
  obtain ⟨-, He⟩ := He
  obtain ⟨-, Hb⟩ := Hb
  have n1 : ‖a₁ * (2 + 1)‖ ^ 2 = 9 * ‖a₁‖ ^ 2 := by
    rw [norm_mul, mul_pow, show (2 + 1 : ℂ) = 3 by norm_num]
    norm_num
    ring
  have hce : (2 + conj eS : ℂ) = conj (2 + eS) := by rw [map_add, map_ofNat]
  have ne : ‖a₁ * (2 + eS)‖ ^ 2 = 9 / 5 * ‖a₁‖ ^ 2 := by
    rw [norm_mul, mul_pow, sq_norm_two_add_eS]
    ring
  have nb : ‖a₁ * (2 + conj eS)‖ ^ 2 = 9 / 5 * ‖a₁‖ ^ 2 := by
    rw [norm_mul, mul_pow, hce, Complex.norm_conj, sq_norm_two_add_eS]
    ring
  rw [n1] at H1
  rw [ne] at He
  rw [nb] at Hb
  have hXc : (‖a₁‖ : ℂ) ^ 2 = a₁ * conj a₁ := by
    have := ofReal_sq_norm a₁
    push_cast at this
    exact this
  have key := star_identity a₁ a₂ a₃ b c d
  -- the three slice quantities in the form of `star_identity`
  have eqe : (a₃ * eS + c * ((2 + eS) * (1 + 2 * eS)) + d * (2 + eS) ^ 3) *
        ((1 - 9 / 5 * ‖a₁‖ ^ 2 : ℝ) : ℂ) +
      conj (a₁ * (2 + eS)) * (a₂ * (1 + 2 * eS) + b * (2 + eS) ^ 2) ^ 2 =
      (a₃ * eS + c * ((2 + eS) * (1 + 2 * eS)) + d * (2 + eS) ^ 3) *
          (1 - 9 / 5 * (a₁ * conj a₁)) +
        conj a₁ * (2 + conj eS) * (a₂ * (1 + 2 * eS) + b * (2 + eS) ^ 2) ^ 2 := by
    simp only [map_mul, map_add, map_ofNat]
    push_cast
    rw [hXc]
  have eqb : (a₃ * conj eS + c * ((2 + conj eS) * (1 + 2 * conj eS)) + d * (2 + conj eS) ^ 3) *
        ((1 - 9 / 5 * ‖a₁‖ ^ 2 : ℝ) : ℂ) +
      conj (a₁ * (2 + conj eS)) * (a₂ * (1 + 2 * conj eS) + b * (2 + conj eS) ^ 2) ^ 2 =
      (a₃ * conj eS + c * ((2 + conj eS) * (1 + 2 * conj eS)) + d * (2 + conj eS) ^ 3) *
          (1 - 9 / 5 * (a₁ * conj a₁)) +
        conj a₁ * (2 + eS) * (a₂ * (1 + 2 * conj eS) + b * (2 + conj eS) ^ 2) ^ 2 := by
    simp only [map_mul, map_add, map_ofNat, Complex.conj_conj]
    push_cast
    rw [hXc]
  have eq1 : (a₃ * 1 + c * ((2 + 1) * (1 + 2 * 1)) + d * (2 + 1) ^ 3) *
        ((1 - 9 * ‖a₁‖ ^ 2 : ℝ) : ℂ) +
      conj (a₁ * (2 + 1)) * (a₂ * (1 + 2 * 1) + b * (2 + 1) ^ 2) ^ 2 =
      (a₃ * 1 + c * ((2 + 1) * (1 + 2 * 1)) + d * (2 + 1) ^ 3) * (1 - 9 * (a₁ * conj a₁)) +
        conj a₁ * (2 + 1) * (a₂ * (1 + 2 * 1) + b * (2 + 1) ^ 2) ^ 2 := by
    simp only [map_mul, map_add, map_ofNat, map_one]
    push_cast
    rw [hXc]
  rw [eqe] at He
  rw [eqb] at Hb
  rw [eq1] at H1
  have hcross := cross_identity a₂ b
  -- the norm of the combination
  have nm : ‖(2 + conj eS) * conj eS‖ = 3 * Real.sqrt 5 / 5 := by
    rw [norm_mul, Complex.norm_conj, norm_eS, hce, Complex.norm_conj, norm_two_add_eS, mul_one]
  have nm' : ‖(2 + eS) * eS‖ = 3 * Real.sqrt 5 / 5 := by
    rw [norm_mul, norm_eS, norm_two_add_eS, mul_one]
  set Qe := (a₃ * eS + c * ((2 + eS) * (1 + 2 * eS)) + d * (2 + eS) ^ 3) *
          (1 - 9 / 5 * (a₁ * conj a₁)) +
        conj a₁ * (2 + conj eS) * (a₂ * (1 + 2 * eS) + b * (2 + eS) ^ 2) ^ 2 with hQe
  set Qb := (a₃ * conj eS + c * ((2 + conj eS) * (1 + 2 * conj eS)) + d * (2 + conj eS) ^ 3) *
          (1 - 9 / 5 * (a₁ * conj a₁)) +
        conj a₁ * (2 + eS) * (a₂ * (1 + 2 * conj eS) + b * (2 + conj eS) ^ 2) ^ 2 with hQb
  set κ := a₃ * 1 + c * ((2 + 1) * (1 + 2 * 1)) + d * (2 + 1) ^ 3 with hκ
  set h20 := a₂ * (1 + 2 * 1) + b * (2 + 1) ^ 2 with hh20
  set Q1 := κ * (1 - 9 * (a₁ * conj a₁)) + conj a₁ * (2 + 1) * h20 ^ 2 with hQ1
  set T := 20 * (1 - 9 / 5 * (a₁ * conj a₁)) * a₃ - 108 * conj a₁ * a₂ ^ 2 with hT
  set W := T + Q1 + 4 * κ with hW
  have hZ : 6 / 5 / 25 * ‖W‖ ≤ 3 * Real.sqrt 5 / 5 * ‖Qe‖ + 3 * Real.sqrt 5 / 5 * ‖Qb‖ := by
    have h : ‖(2 + conj eS) * conj eS * Qe - (2 + eS) * eS * Qb‖ = 6 / 5 / 25 * ‖W‖ := by
      rw [key, norm_mul, norm_div, norm_conj_sub_eS]
      norm_num
    have h2 := norm_sub_le ((2 + conj eS) * conj eS * Qe) ((2 + eS) * eS * Qb)
    rw [norm_mul ((2 + conj eS) * conj eS) Qe, norm_mul ((2 + eS) * eS) Qb, nm, nm', h] at h2
    exact h2
  -- the bound on `κ` from the slice at `π₃(1, 1, 1)`
  have hX0 : 0 ≤ ‖a₁‖ := norm_nonneg _
  have h3a : 3 * ‖a₁‖ ≤ 1 := by nlinarith
  have hε : 0 < 1 - 9 * ‖a₁‖ ^ 2 := by linarith
  have hκb : ‖κ‖ ≤ 1 - 9 * ‖a₁‖ ^ 2 := by
    have e1 : κ * (1 - 9 * (a₁ * conj a₁)) = Q1 - conj a₁ * (2 + 1) * h20 ^ 2 := by
      rw [hQ1]; ring
    have e2 : ‖κ * (1 - 9 * (a₁ * conj a₁))‖ = ‖κ‖ * (1 - 9 * ‖a₁‖ ^ 2) := by
      rw [norm_mul, ← hXc]
      congr 1
      rw [show (1 - 9 * (‖a₁‖ : ℂ) ^ 2) = ((1 - 9 * ‖a₁‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    have e3 : ‖conj a₁ * (2 + 1) * h20 ^ 2‖ = 3 * ‖a₁‖ * ‖h20‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, show (2 + 1 : ℂ) = 3 by norm_num,
        show ‖(3 : ℂ)‖ = 3 by norm_num]
      ring
    have e4 := norm_sub_le Q1 (conj a₁ * (2 + 1) * h20 ^ 2)
    rw [← e1, e2, e3] at e4
    have e6 : 3 * ‖a₁‖ * ‖h20‖ ^ 2 ≤ ‖h20‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) h3a
    have e5 : ‖κ‖ * (1 - 9 * ‖a₁‖ ^ 2) ≤ (1 - 9 * ‖a₁‖ ^ 2) * (1 - 9 * ‖a₁‖ ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_right e5 hε
  -- assembly
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have htarget : ((4 * (5 - 9 * ‖a₁‖ ^ 2) : ℝ) : ℂ) * a₃ - 108 * conj a₁ * a₂ ^ 2 =
      W - Q1 - 4 * κ := by
    rw [hW, hT]
    push_cast
    rw [hXc]
    ring
  rw [htarget]
  have t1 := norm_sub_le (W - Q1) (4 * κ)
  have t2 := norm_sub_le W Q1
  rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at t1
  have hQQ : ‖Qe‖ + ‖Qb‖ ≤
      2 * (1 - 9 / 5 * ‖a₁‖ ^ 2) ^ 2 - 72 / 25 * ‖a₂‖ ^ 2 - 2 / 25 * ‖h20‖ ^ 2 := by
    linarith
  have hW' : ‖W‖ ≤ 25 / 2 * Real.sqrt 5 *
      (2 * (1 - 9 / 5 * ‖a₁‖ ^ 2) ^ 2 - 72 / 25 * ‖a₂‖ ^ 2 - 2 / 25 * ‖h20‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hQQ hs5
    linarith
  have hh20 : 0 ≤ Real.sqrt 5 * ‖h20‖ ^ 2 := mul_nonneg hs5 (sq_nonneg _)
  have hh20' : 0 ≤ ‖h20‖ ^ 2 := sq_nonneg _
  linarith

end TridiscTetrablockParrott.Tridisc
