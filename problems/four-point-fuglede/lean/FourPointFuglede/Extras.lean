import FourPointFuglede.Main

set_option autoImplicit false

/-!
# Further facts

* `ptolemyConstant_eq_one_iff`: the constant of four points is one exactly when their cross-ratio
  is real (four points on a circle or a line).
* `ptolemyConstant_eq_three_halves_iff`: it is `3 / 2` exactly when the Ptolemy triangle is
  equilateral.
* `extremal_commutators`: an explicit matrix with ratio `3 / 2`.
-/

namespace FourPointFuglede

open ComplexConjugate Complex
open scoped Matrix.Norms.L2Operator

/-- The constant of four points through the directions of the sides of the triangle. -/
theorem ptolemyConstant_eq {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ptolemyConstant a =
      (‖conj (side a 0) / (‖side a 0‖ : ℂ) + conj (side a 1) / (‖side a 1‖ : ℂ)‖ +
        ‖conj (side a 1) / (‖side a 1‖ : ℂ) + conj (side a 2) / (‖side a 2‖ : ℂ)‖ +
          ‖conj (side a 2) / (‖side a 2‖ : ℂ) + conj (side a 0) / (‖side a 0‖ : ℂ)‖) / 2 := by
  have hs := side_ne_zero ha
  rw [ptolemyConstant, sin_half_angle (hs 0) (hs 1), sin_half_angle (hs 1) (hs 2),
    sin_half_angle (hs 2) (hs 0)]
  ring

/-- The square roots of the directions, with the relation to the sides. -/
theorem exists_directions {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ∃ α β γ : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖γ‖ = 1 ∧ (α * conj β).re ≤ 0 ∧ (β * conj γ).re ≤ 0 ∧
      (γ * conj α).re ≤ 0 ∧ ptolemyConstant a = halfSum α β γ ∧
      (‖side a 0‖ : ℂ) * α ^ 2 = conj (side a 0) ∧ (‖side a 1‖ : ℂ) * β ^ 2 = conj (side a 1) ∧
      (‖side a 2‖ : ℂ) * γ ^ 2 = conj (side a 2) := by
  have hs := side_ne_zero ha
  have hn : ∀ k, 0 < ‖side a k‖ := fun k => norm_pos_iff.2 (hs k)
  have hd : ∀ k, ((‖side a k‖ : ℝ) : ℂ) * (conj (side a k) / (‖side a k‖ : ℂ)) =
      conj (side a k) := fun k => mul_div_cancel₀ _ (ofReal_ne_zero.2 (hn k).ne')
  obtain ⟨α, β, γ, hα, hβ, hγ, hαs, hβs, hγs, h₁, h₂, h₃⟩ :=
    exists_roots (norm_direction (hs 0)) (norm_direction (hs 1)) (norm_direction (hs 2))
      (hn 0) (hn 1) (hn 2) (by rw [hd, hd, hd, ← map_add, ← map_add, side_sum, map_zero])
  refine ⟨α, β, γ, hα, hβ, hγ, h₁, h₂, h₃, ?_, by rw [hαs, hd], by rw [hβs, hd], by rw [hγs, hd]⟩
  rw [ptolemyConstant, sin_half_of_roots (hs 0) (hs 1) hα hβ hαs hβs h₁,
    sin_half_of_roots (hs 1) (hs 2) hβ hγ hβs hγs h₂,
    sin_half_of_roots (hs 2) (hs 0) hγ hα hγs hαs h₃, halfSum]
  ring

/-- For three unimodular numbers with pairwise nonpositive inner products the half-angle sum is one
exactly when two of the numbers are opposite. -/
theorem halfSum_eq_one_iff {α β γ : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    (hu : (α * conj β).re ≤ 0) (hv : (β * conj γ).re ≤ 0) :
    halfSum α β γ = 1 ↔ (α * conj β).re = -1 ∨ (β * conj γ).re = -1 ∨ (γ * conj α).re = -1 := by
  have huv : (γ * conj α).re =
      (α * conj β).re * (β * conj γ).re - (α * conj β).im * (β * conj γ).im := by
    have h := re_sq_add_im_sq hβ
    simp only [mul_re, mul_im, conj_re, conj_im]
    linear_combination (-(γ.re * α.re + γ.im * α.im)) * h
  have h₁ := re_sq_add_im_sq (show ‖α * conj β‖ = 1 by rw [norm_mul, norm_conj, hα, hβ, one_mul])
  have h₂ := re_sq_add_im_sq (show ‖β * conj γ‖ = 1 by rw [norm_mul, norm_conj, hβ, hγ, one_mul])
  rw [halfSum, huv]
  generalize (α * conj β).re = p at *
  generalize (β * conj γ).re = q at *
  generalize (α * conj β).im = p' at *
  generalize (β * conj γ).im = q' at *
  constructor
  · intro h
    have e : (1 + p) * (1 + q) = p' * q' := by linarith
    have e₂ : (1 + p) * ((1 + q) * (p + q)) = 0 := by
      have : ((1 + p) * (1 + q)) ^ 2 = (1 - p ^ 2) * (1 - q ^ 2) := by
        rw [e, mul_pow]
        linear_combination (1 - p ^ 2) * h₂ + q' ^ 2 * h₁
      linear_combination this / 2
    rcases mul_eq_zero.1 e₂ with h | h
    · exact Or.inl (by linarith)
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (by linarith))
    · have hp : p = 0 := by linarith
      have hq : q = 0 := by linarith
      subst hp hq
      exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | h)
    · have : p' = 0 := by nlinarith
      subst this
      ring
    · have : q' = 0 := by nlinarith
      subst this
      ring
    · have e : p' * q' = 1 + p * q := by linarith
      have e₂ : (p + q) ^ 2 = 0 := by
        have : (1 + p * q) ^ 2 = (1 - p ^ 2) * (1 - q ^ 2) := by
          rw [← e, mul_pow]
          linear_combination (1 - p ^ 2) * h₂ + q' ^ 2 * h₁
        linear_combination this
      have e₃ : p + q = 0 := pow_eq_zero_iff two_ne_zero |>.1 e₂
      linarith

theorem im_side {s s' α β : ℂ} (h : (‖s‖ : ℂ) * α ^ 2 = conj s)
    (h' : (‖s'‖ : ℂ) * β ^ 2 = conj s') :
    (s * conj s').im = -2 * (‖s‖ * ‖s'‖) * ((α * conj β).re * (α * conj β).im) := by
  have e : s = (‖s‖ : ℂ) * conj α ^ 2 := by
    rw [← map_pow, ← conj_ofReal, ← map_mul, h, conj_conj]
  have e₂ : s * conj s' = ((‖s‖ * ‖s'‖ : ℝ) : ℂ) * conj (α * conj β) ^ 2 := by
    rw [← h']
    conv_lhs => rw [e]
    push_cast
    rw [map_mul, conj_conj]
    ring
  rw [e₂, im_ofReal_mul, pow_two, mul_im, conj_re, conj_im]
  ring

/-- The constant of four points is one exactly when `(a₀ - a₁)(a₂ - a₃) / ((a₀ - a₂)(a₁ - a₃))` is
real. -/
theorem ptolemyConstant_eq_one_iff {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ptolemyConstant a = 1 ↔ (side a 0 * conj (side a 1)).im = 0 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h₁, h₂, h₃, hP, hs₀, hs₁, hs₂⟩ := exists_directions ha
  have hn : ∀ k, 0 < ‖side a k‖ := fun k => norm_pos_iff.2 (side_ne_zero ha k)
  have e₂ : side a 2 = -side a 0 - side a 1 := by linear_combination side_sum a
  have t₁ := im_side hs₀ hs₁
  have t₂ := im_side hs₁ hs₂
  have t₃ := im_side hs₂ hs₀
  have c₂ : (side a 1 * conj (side a 2)).im = (side a 0 * conj (side a 1)).im := by
    rw [e₂]; simp; ring
  have c₃ : (side a 2 * conj (side a 0)).im = (side a 0 * conj (side a 1)).im := by
    rw [e₂]; simp; ring
  rw [c₂] at t₂
  rw [c₃] at t₃
  have u₁ := re_sq_add_im_sq (show ‖α * conj β‖ = 1 by rw [norm_mul, norm_conj, hα, hβ, one_mul])
  have u₂ := re_sq_add_im_sq (show ‖β * conj γ‖ = 1 by rw [norm_mul, norm_conj, hβ, hγ, one_mul])
  have u₃ := re_sq_add_im_sq (show ‖γ * conj α‖ = 1 by rw [norm_mul, norm_conj, hγ, hα, one_mul])
  have im0 : ∀ {p q : ℝ}, p ^ 2 + q ^ 2 = 1 → p = -1 → q = 0 := by
    intro p q h hp
    subst hp
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  rw [hP]
  constructor
  · intro h
    rcases (halfSum_eq_one_iff hα hβ hγ h₁ h₂).1 h with h | h | h
    · rw [t₁, im0 u₁ h]; ring
    · rw [t₂, im0 u₂ h]; ring
    · rw [t₃, im0 u₃ h]; ring
  · intro h
    have re : ∀ {p q x : ℝ}, p ^ 2 + q ^ 2 = 1 → p ≤ 0 → 0 < x → 0 = -2 * x * (p * q) →
        p = 0 ∨ p = -1 := by
      intro p q x h₁ h₂ hx h₃
      have : p * q = 0 := by
        rcases mul_eq_zero.1 h₃.symm with h | h
        · linarith
        · exact h
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · subst h
        exact Or.inr (by nlinarith)
    rw [h] at t₁ t₂ t₃
    refine (halfSum_eq_one_iff hα hβ hγ h₁ h₂).2 ?_
    rcases re u₁ h₁ (mul_pos (hn 0) (hn 1)) t₁ with r₁ | r₁
    · rcases re u₂ h₂ (mul_pos (hn 1) (hn 2)) t₂ with r₂ | r₂
      · rcases re u₃ h₃ (mul_pos (hn 2) (hn 0)) t₃ with r₃ | r₃
        · have := one_le_halfSum hα hβ hγ h₁ h₂ h₃
          rw [halfSum, r₁, r₂, r₃] at this
          norm_num at this
        · exact Or.inr (Or.inr r₃)
      · exact Or.inr (Or.inl r₂)
    · exact Or.inl r₁

/-- The constant of four points is `3 / 2` exactly when the three products of opposite distances
are equal. -/
theorem ptolemyConstant_eq_three_halves_iff {a : Fin 4 → ℂ} (ha : Function.Injective a) :
    ptolemyConstant a = 3 / 2 ↔ ‖side a 0‖ = ‖side a 1‖ ∧ ‖side a 1‖ = ‖side a 2‖ := by
  refine ⟨fun h => ?_, fun h => ptolemyConstant_of_equilateral ha h.1 h.2⟩
  obtain ⟨α, β, γ, hα, hβ, hγ, h₁, h₂, h₃, hP, hs₀, hs₁, hs₂⟩ := exists_directions ha
  have hn : ∀ k, 0 < ‖side a k‖ := fun k => norm_pos_iff.2 (side_ne_zero ha k)
  have e₂ : side a 2 = -side a 0 - side a 1 := by linear_combination side_sum a
  have t₁ := im_side hs₀ hs₁
  have t₂ := im_side hs₁ hs₂
  have t₃ := im_side hs₂ hs₀
  have c₂ : (side a 1 * conj (side a 2)).im = (side a 0 * conj (side a 1)).im := by
    rw [e₂]; simp; ring
  have c₃ : (side a 2 * conj (side a 0)).im = (side a 0 * conj (side a 1)).im := by
    rw [e₂]; simp; ring
  have hz : α + β + γ = 0 := by
    rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, normSq_add_add hα hβ hγ, ← hP, h]
    norm_num
  have hA := mul_conj_one hα
  have hB := mul_conj_one hβ
  have hC := mul_conj_one hγ
  have v₁ : α * conj β + 1 + conj (β * conj γ) = 0 := by
    rw [map_mul, conj_conj]
    linear_combination conj β * hz - hB
  have v₂ : β * conj γ + 1 + conj (γ * conj α) = 0 := by
    rw [map_mul, conj_conj]
    linear_combination conj γ * hz - hC
  have v₃ : γ * conj α + 1 + conj (α * conj β) = 0 := by
    rw [map_mul, conj_conj]
    linear_combination conj α * hz - hA
  have u₁ := re_sq_add_im_sq (show ‖α * conj β‖ = 1 by rw [norm_mul, norm_conj, hα, hβ, one_mul])
  have r₁ := congrArg Complex.re v₁
  have r₂ := congrArg Complex.re v₂
  have r₃ := congrArg Complex.re v₃
  have i₁ := congrArg Complex.im v₁
  have i₂ := congrArg Complex.im v₂
  rw [c₂] at t₂
  rw [c₃] at t₃
  rw [t₁] at t₂ t₃
  generalize α * conj β = u at *
  generalize β * conj γ = v at *
  generalize γ * conj α = w at *
  simp only [add_re, add_im, one_re, one_im, conj_re, conj_im, zero_re, zero_im] at r₁ r₂ r₃ i₁ i₂
  have ru : u.re = -1 / 2 := by linarith
  have rv : v.re = -1 / 2 := by linarith
  have rw' : w.re = -1 / 2 := by linarith
  have iv : v.im = u.im := by linarith
  have iw : w.im = u.im := by linarith
  have iu : u.im ≠ 0 := by
    intro h0
    rw [h0, ru] at u₁
    norm_num at u₁
  rw [ru, rv, iv] at t₂
  rw [ru, rw', iw] at t₃
  have k₂ : ‖side a 1‖ * u.im * (‖side a 0‖ - ‖side a 2‖) = 0 := by linear_combination t₂
  have k₃ : ‖side a 0‖ * u.im * (‖side a 1‖ - ‖side a 2‖) = 0 := by linear_combination t₃
  have l₂ := (mul_eq_zero.1 k₂).resolve_left (mul_ne_zero (hn 1).ne' iu)
  have l₃ := (mul_eq_zero.1 k₃).resolve_left (mul_ne_zero (hn 0).ne' iu)
  exact ⟨by linarith, by linarith⟩

/-- The matrix with entries `3 (a i - a j)` in the first row and the first column and
`a i - a j` elsewhere, for the points `0, 1, ω, ω²`. -/
noncomputable def extremalX : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -3, -(3 * ω), -(3 * ω ^ 2); 3, 0, 1 - ω, 1 - ω ^ 2; 3 * ω, ω - 1, 0, ω - ω ^ 2;
    3 * ω ^ 2, ω ^ 2 - 1, ω ^ 2 - ω, 0]

theorem omega_conj : conj ω = -1 - ω := by
  apply Complex.ext
  · simp [ω]; norm_num
  · simp [ω]

/-- Equality: `‖AX - XA‖ = 6` and `‖A*X - XA*‖ = 9`. -/
theorem extremal_commutators :
    ‖Matrix.diagonal extremalPoints * extremalX - extremalX * Matrix.diagonal extremalPoints‖ = 6 ∧
      ‖star (Matrix.diagonal extremalPoints) * extremalX -
        extremalX * star (Matrix.diagonal extremalPoints)‖ = 9 := by
  have h := omega_sq
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, -1, -1, -1]
  let G : Matrix (Fin 4) (Fin 4) ℂ := kleinMatrix 0 (-(-ω ^ 2 + -ω) / 2) (-(-ω + -1) / 2)
    (-(-1 + -ω ^ 2) / 2)
  have hG : ‖G‖ ≤ 1 := by
    refine kleinMatrix_norm_le (by simp) (by simp [omega_norm]) (by simp [omega_norm]) ?_
    rw [show (-1 + -ω ^ 2 + -ω : ℂ) = 0 by rw [h]; ring, norm_zero]
    exact zero_le_one
  have hD : ‖D‖ ≤ 1 := diagonal_norm_le fun i => by fin_cases i <;> simp
  have e₁ : Matrix.diagonal extremalPoints * extremalX -
      extremalX * Matrix.diagonal extremalPoints = (6 : ℂ) • (D * G * D) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [extremalPoints, extremalX, G, kleinMatrix, h]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.cons_val_fin_one, smul_eq_mul] <;>
      first | ring1 | linear_combination h | linear_combination (3 : ℂ) * h |
        linear_combination (4 : ℂ) * h
  have e₂ : ∀ i, ∑ j, (star (Matrix.diagonal extremalPoints) * extremalX -
      extremalX * star (Matrix.diagonal extremalPoints)) i j = ((9 : ℝ) : ℂ) := by
    intro i
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.sum_univ_four, extremalPoints, extremalX,
      Pi.star_apply, RCLike.star_def, h]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.cons_val_fin_one, map_zero, map_one, map_sub, map_neg, omega_conj, ofReal_ofNat] <;>
      first | linear_combination (-6 : ℂ) * h | linear_combination (-2 : ℂ) * h |
        linear_combination (-8 : ℂ) * h
  have h₁ : ‖(6 : ℂ) • (D * G * D)‖ ≤ 6 := by
    rw [norm_smul, Complex.norm_ofNat]
    have := (norm_mul_le (D * G) D).trans (mul_le_one₀ ((norm_mul_le _ _).trans
      (mul_le_one₀ hD (norm_nonneg _) hG)) (norm_nonneg _) hD)
    linarith
  have h₂ := norm_le_of_row_sums (by norm_num) e₂
  have h₃ := norm_le_three_halves (isStarNormal_diagonal extremalPoints)
    (isStarNormal_diagonal extremalPoints) (by
      rw [Set.union_self, ← (spectrum_finite _).cast_ncard_eq, spectrum_diagonal, ← Set.image_univ]
      exact_mod_cast (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ]))
    extremalX
  rw [← e₁] at h₁
  exact ⟨by linarith, by linarith⟩

end FourPointFuglede
