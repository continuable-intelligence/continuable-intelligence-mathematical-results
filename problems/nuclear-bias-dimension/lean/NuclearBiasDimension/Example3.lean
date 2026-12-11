import NuclearBiasDimension.Sanity

set_option autoImplicit false

/-!
# The example in dimension three: algebra
-/

namespace NuclearBiasDimension.Example3

open Matrix

/-- The measurement matrices. -/
noncomputable def A : Fin 3 → Mat 3 :=
  ![!![0, 0, 0; 0, 1, 0; 0, 0, -1], !![1, 3 / 2, 0; 3 / 2, 0, 0; 0, 0, 0],
    !![0, 1 / 2, 0; 1 / 2, -1, 0; 0, 0, 0]]

/-- The measured values. -/
def y : Fin 3 → ℝ := ![0, 1, 0]

/-- The limit of the gradient flows. -/
def E : Mat 3 := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- A feasible matrix of smaller trace. -/
noncomputable def Z : Mat 3 := !![1 / 4, 1 / 4, 0; 1 / 4, 1 / 4, 0; 0, 0, 1 / 4]

theorem A_isSymm (i : Fin 3) : (A i).IsSymm := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [A]

theorem observe_apply (X : Mat 3) : observe A X = ![X 1 1 - X 2 2,
    X 0 0 + 3 / 2 * (X 0 1 + X 1 0), (X 0 1 + X 1 0) / 2 - X 1 1] := by
  ext i
  fin_cases i <;> simp [observe, A, Matrix.trace, Fin.sum_univ_three, vecMul, dotProduct] <;> ring

theorem observe_E : observe A E = y := by
  rw [observe_apply]
  ext i
  fin_cases i <;> simp [E, y]

theorem observe_Z : observe A Z = y := by
  rw [observe_apply]
  ext i
  fin_cases i
  · simp [Z, y]
  · simp [Z, y]
    norm_num
  · simp [Z, y]

theorem trace_E : E.trace = 1 := by simp [E, Matrix.trace, Fin.sum_univ_three]

theorem trace_Z : Z.trace = 3 / 4 := by
  simp [Z, Matrix.trace, Fin.sum_univ_three]; norm_num

theorem posSemidef_E : E.PosSemidef := by
  have h : E = vecMulVec ![1, 0, 0] (star ![1, 0, 0]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, vecMulVec_apply]
  rw [h]; exact posSemidef_vecMulVec_self_star _

theorem posSemidef_Z : Z.PosSemidef := by
  have h : Z = vecMulVec ![1 / 2, 1 / 2, 0] (star ![1 / 2, 1 / 2, 0]) +
      vecMulVec ![0, 0, 1 / 2] (star ![0, 0, 1 / 2]) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Z, vecMulVec]
  rw [h]
  exact (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)

/-- `E` fits the measurements and does not have the least nuclear norm. -/
theorem not_least : ¬ ∀ W : Mat 3, W.PosSemidef → observe A W = y →
    nuclearNorm E ≤ nuclearNorm W := by
  intro h
  have := h Z posSemidef_Z observe_Z
  rw [nuclearNorm_eq_trace posSemidef_E, nuclearNorm_eq_trace posSemidef_Z, trace_E,
    trace_Z] at this
  norm_num at this

/-- The residuals of the planar rank one matrices. -/
def r1 (b : ℝ) : ℝ := -b ^ 2

/-- The second residual. -/
def r2 (a b : ℝ) : ℝ := 1 - a ^ 2 - 3 * a * b

/-- The third residual. -/
def r3 (a b : ℝ) : ℝ := b ^ 2 - a * b

theorem force_apply (a b : ℝ) : force A y (vecMulVec ![a, b, 0] ![a, b, 0]) =
    !![r2 a b, (3 * r2 a b + r3 a b) / 2, 0; (3 * r2 a b + r3 a b) / 2, r1 b - r3 a b, 0;
      0, 0, -r1 b] := by
  simp only [force, observe_apply, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, y, vecMulVec, r1, r2, r3] <;> ring

/-- A cubic without roots in `(-1/3, ∞)`. -/
theorem cubic_pos {θ : ℝ} (h : 0 ≤ 1 + 3 * θ) : 0 < 6 * θ ^ 3 + θ ^ 2 - 3 * θ + 1 := by
  nlinarith [mul_nonneg h (sq_nonneg (θ - 5 / 14)), sq_nonneg (θ - 5 / 14), sq_nonneg θ]

/-- The critical points of the planar loss: the origin and `± e₁`. -/
theorem critical {a b : ℝ} (h1 : r2 a b * a + (3 * r2 a b + r3 a b) / 2 * b = 0)
    (h2 : (3 * r2 a b + r3 a b) / 2 * a + (r1 b - r3 a b) * b = 0) :
    b = 0 ∧ (a = 0 ∨ a ^ 2 = 1) := by
  by_cases hb : b = 0
  · subst hb
    refine ⟨rfl, ?_⟩
    simp only [r2, r3] at h1
    have : a * (1 - a ^ 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · exfalso
    have ha : a ≠ 0 := by
      rintro rfl
      simp only [r1, r2, r3] at h2
      have : b ^ 3 = 0 := by linear_combination (-1 / 2) * h2
      exact hb (pow_eq_zero_iff (by norm_num) |>.1 this)
    obtain ⟨θ, rfl⟩ : ∃ θ, b = θ * a := ⟨b / a, by field_simp⟩
    have hθ : θ ≠ 0 := fun h => hb (by rw [h, zero_mul])
    -- `r₂ (1 - r₂) = r₁² + r₃²`
    have e1 : r2 a (θ * a) * (1 - r2 a (θ * a)) = r1 (θ * a) ^ 2 + r3 a (θ * a) ^ 2 := by
      simp only [r1, r2, r3] at h1 h2 ⊢
      linear_combination a * h1 + θ * a * h2
    have hr1 : 0 < r1 (θ * a) ^ 2 := by
      have : r1 (θ * a) ≠ 0 := by simp [r1, hb]
      positivity
    have hr2 : r2 a (θ * a) < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg (r3 a (θ * a))]
    have ha2 : 0 < a ^ 2 := by positivity
    have h3 : 0 < 1 + 3 * θ := by
      have e2 : 1 - r2 a (θ * a) = a ^ 2 * (1 + 3 * θ) := by simp only [r2]; ring
      have : 0 < a ^ 2 * (1 + 3 * θ) := by rw [← e2]; linarith
      exact (mul_pos_iff_of_pos_left ha2).1 this
    have e3 : 3 * r2 a (θ * a) = a ^ 2 * (θ * (1 - 3 * θ + 4 * θ ^ 2)) := by
      have : a * (3 * r2 a (θ * a) - a ^ 2 * (θ * (1 - 3 * θ + 4 * θ ^ 2))) = 0 := by
        simp only [r1, r2, r3] at h2 ⊢
        linear_combination 2 * h2
      have := (mul_eq_zero.1 this).resolve_left ha
      linarith
    have e4 : r2 a (θ * a) = a ^ 2 * (θ ^ 3 * (1 - 2 * θ)) := by
      have h4 : a * (r2 a (θ * a) + (3 * r2 a (θ * a) + r3 a (θ * a)) / 2 * θ) = 0 := by
        linear_combination h1
      have h5 := (mul_eq_zero.1 h4).resolve_left ha
      have h6 : r3 a (θ * a) = a ^ 2 * (θ ^ 2 - θ) := by simp only [r3]; ring
      rw [h6, e3] at h5
      linear_combination h5
    have e5 : a ^ 2 * (θ * (6 * θ ^ 3 + θ ^ 2 - 3 * θ + 1)) = 0 := by
      rw [e4] at e3
      linear_combination -e3
    have h7 := cubic_pos h3.le
    rcases mul_eq_zero.1 e5 with h | h
    · exact ha2.ne' h
    · rcases mul_eq_zero.1 h with h | h
      · exact hθ h
      · exact h7.ne' h

end NuclearBiasDimension.Example3
