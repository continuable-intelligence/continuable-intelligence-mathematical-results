import FivePointFuglede.Statement

set_option autoImplicit false

/-!
# The lower bound `(1 + √33) / 4` for five points

For `A = diag(0, 1, -1, i√3, -i√3)` and a complex conference matrix `Y` of order five
(`Y* Y = 4`), the matrix `X = Y / (a_i - a_j)` has `AX - XA = Y` and `A*X - XA* = M`, a real
symmetric matrix with entries `0, ±1` and the eigenvalue `-(1 + √33) / 2`.
-/

namespace FivePointFuglede

open ComplexConjugate Complex
open scoped Matrix.Norms.L2Operator

/-- An eigenvalue of `M` is at most `‖M‖` in modulus. -/
theorem norm_le_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    {v : ι → ℂ} {μ : ℂ} (hv : v ≠ 0) (h : M.mulVec v = μ • v) : ‖μ‖ ≤ ‖M‖ := by
  have h₁ := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have h₂ : ‖WithLp.toLp 2 v‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    exact hv (by simpa using congrArg WithLp.ofLp h0)
  have h₃ : (EuclideanSpace.equiv ι ℂ).symm (M.mulVec (WithLp.ofLp (WithLp.toLp 2 v))) =
      μ • WithLp.toLp 2 v := by
    rw [WithLp.ofLp_toLp, h]; rfl
  rw [h₃, norm_smul] at h₁
  exact le_of_mul_le_mul_right h₁ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₂))

theorem commutator_diagonal {n : ℕ} (a : Fin n → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (Matrix.diagonal a * X - X * Matrix.diagonal a) i j = (a i - a j) * X i j := by
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem star_diagonal {n : ℕ} (a : Fin n → ℂ) :
    star (Matrix.diagonal a) = Matrix.diagonal fun i => conj (a i) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  rfl

/-- The point `i√3`. -/
noncomputable def r₃ : ℂ := √3 * I

theorem r₃_sq : r₃ ^ 2 = -3 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [r₃, mul_pow, h, I_sq]; ring

theorem conj_r₃ : conj r₃ = -r₃ := by
  rw [r₃, map_mul, conj_ofReal, conj_I]; ring

/-- A complex conference matrix of order five: `Y* Y = 4`. -/
noncomputable def confY : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, -1, -1, 1, 1;
    -1, 0, 1, (1 + r₃) / 2, (1 - r₃) / 2;
    -1, 1, 0, (1 - r₃) / 2, (1 + r₃) / 2;
    1, (1 + r₃) / 2, (1 - r₃) / 2, 0, 1;
    1, (1 - r₃) / 2, (1 + r₃) / 2, 1, 0]

/-- The matrix `conj (a i - a j) / (a i - a j) * Y i j`. -/
def confM : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, -1, -1, -1, -1;
    -1, 0, 1, -1, -1;
    -1, 1, 0, -1, -1;
    -1, -1, -1, 0, -1;
    -1, -1, -1, -1, 0]

theorem bipyramid_eq : bipyramid = ![0, 1, -1, r₃, -r₃] := rfl

theorem conj_mul_confY (i j : Fin 5) :
    conj (bipyramid i - bipyramid j) * confY i j = confM i j * (bipyramid i - bipyramid j) := by
  have h := r₃_sq
  have hc := conj_r₃
  rw [bipyramid_eq]
  fin_cases i <;> fin_cases j <;>
    simp [confY, confM, hc, map_sub, map_neg, map_one] <;> ring_nf <;> simp only [h] <;> ring_nf

theorem confY_conj_mul : star confY * confY = Matrix.diagonal fun _ => 4 := by
  have h := r₃_sq
  have hc := conj_r₃
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [confY, Matrix.star_apply, hc] <;>
      ring_nf <;> simp only [h] <;> ring_nf

theorem norm_confY : ‖confY‖ ≤ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self confY
  rw [← Matrix.star_eq_conjTranspose, confY_conj_mul, Matrix.l2_opNorm_diagonal] at h
  have h4 : ‖(fun _ : Fin 5 => (4 : ℂ))‖ = 4 := by
    rw [pi_norm_const]; norm_num
  rw [h4] at h
  nlinarith [norm_nonneg confY]

/-- The eigenvector of `confM` of the eigenvalue `-(1 + √33) / 2`. -/
noncomputable def confV : Fin 5 → ℂ :=
  ![1, ((√33 - 3) / 4 : ℝ), ((√33 - 3) / 4 : ℝ), 1, 1]

theorem confM_mulVec : confM.mulVec confV = ((-(1 + √33) / 2 : ℝ) : ℂ) • confV := by
  have h : ((√33 : ℝ) : ℂ) ^ 2 = 33 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  funext i
  fin_cases i <;>
    simp [confM, confV, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      ring_nf <;> simp only [h] <;> ring_nf

theorem norm_confM : (1 + √33) / 2 ≤ ‖confM‖ := by
  have h := norm_le_of_mulVec_eq (by
    intro h0
    have := congrFun h0 0
    simp [confV] at this) confM_mulVec
  have h0 : -(1 + √33) / 2 ≤ 0 := by have := Real.sqrt_nonneg 33; linarith
  rwa [norm_real, Real.norm_eq_abs, abs_of_nonpos h0, neg_div, neg_neg] at h

/-- The matrix `X` with `AX - XA = Y` and `A*X - XA* = M` for `A = diagonal bipyramid`. -/
noncomputable def confX : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => confY i j / (bipyramid i - bipyramid j)

theorem bipyramid_injective : Function.Injective bipyramid := by
  have h3 : (0 : ℝ) < √3 := by positivity
  intro i j hij
  have h₁ := congrArg Complex.re hij
  have h₂ := congrArg Complex.im hij
  fin_cases i <;> fin_cases j <;> simp [bipyramid] at h₁ h₂ ⊢ <;> linarith

theorem confX_commutators :
    Matrix.diagonal bipyramid * confX - confX * Matrix.diagonal bipyramid = confY ∧
      star (Matrix.diagonal bipyramid) * confX - confX * star (Matrix.diagonal bipyramid) =
        confM := by
  constructor
  · ext i j
    rw [commutator_diagonal, confX]
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [confY]
    · exact mul_div_cancel₀ _ (sub_ne_zero.2 (bipyramid_injective.ne hij))
  · ext i j
    rw [star_diagonal, commutator_diagonal, confX]
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [confM]
    · have hd := sub_ne_zero.2 (bipyramid_injective.ne hij)
      rw [← map_sub, mul_div_assoc', conj_mul_confY, mul_div_cancel_right₀ _ hd]

/-- The lower bound for the bipyramid. -/
theorem bipyramid_le {c : ℝ} (hc : c ∈ matrixConstants (Matrix.diagonal bipyramid)) :
    (1 + √33) / 4 ≤ c := by
  have h := hc confX
  rw [confX_commutators.1, confX_commutators.2] at h
  have h₁ := norm_confM
  have h₂ := norm_confY
  have h₃ : (0 : ℝ) < (1 + √33) / 2 := by positivity
  rcases le_total c 0 with hc0 | hc0
  · nlinarith [norm_nonneg confY]
  · nlinarith

end FivePointFuglede
