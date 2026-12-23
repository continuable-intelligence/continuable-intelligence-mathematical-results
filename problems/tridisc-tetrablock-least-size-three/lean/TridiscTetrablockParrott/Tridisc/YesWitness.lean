import TridiscTetrablockParrott.Sanity

/-!
# The witness in its canonical basis

The candidate, found by a numerical exploration, is built from a `2 × 2` inner matrix
polynomial `p(λ) = P₀ + λ P₁ + λ² P₂` with `P₀, P₂` of rank one, `det p(λ) = λ²`. In orthonormal
bases adapted to `P₀` and `P₂` it becomes

`p(λ) = [[√(2/3), λ/√3], [−λ/√3, √(2/3) λ²]]` (`innerPoly`),

and the core triple `A = (3P₀, −(3/2)P₁, P₂)` (`witnessCore`) satisfies
`(1/3) A₀ − (2μ/3) A₁ + μ² A₂ = p(μ)` (`costara_combo`): the gradient at the origin of Costara's
function `f_μ` pairs `A` into `p(μ)`. The defect `1 − p(λ)ᴴ p(λ)` is `(1 − |λ|²)` times an explicit
positive matrix (`innerPoly_gram`), so `p` is unitary on the circle and contractive on the disc.
A Parrott triple built from unitarily rotated matrices `W A_j W'` is unitarily equivalent to the one
built from `A_j`, so the canonical basis loses nothing.
-/

set_option autoImplicit false

open scoped ComplexConjugate Matrix

namespace TridiscTetrablockParrott.Tridisc

/-- `√(2/3)`. -/
noncomputable def cA : ℝ := Real.sqrt 6 / 3

/-- `1/√3`. -/
noncomputable def cB : ℝ := Real.sqrt 3 / 3

theorem cA_sq : cA ^ 2 = 2 / 3 := by
  unfold cA; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem cB_sq : cB ^ 2 = 1 / 3 := by
  unfold cB; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The inner polynomial of the witness in its canonical basis. -/
noncomputable def innerPoly (l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(cA : ℂ), (cB : ℂ) * l; -((cB : ℂ) * l), (cA : ℂ) * l ^ 2]

/-- The core triple `(3P₀, −(3/2)P₁, P₂)` in the canonical basis (coordinates `s₁, s₂, s₃` numbered
`0, 1, 2`). -/
noncomputable def witnessCore : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![3 * (cA : ℂ), 0; 0, 0], !![0, -(3 / 2) * (cB : ℂ); (3 / 2) * (cB : ℂ), 0],
    !![0, 0; 0, (cA : ℂ)]]

/-- The Costara gradient `(1/3, −2μ/3, μ²)` pairs the core triple into the inner polynomial. -/
theorem costara_combo (μ : ℂ) :
    ((1 / 3 : ℂ) • witnessCore 0 + (-(2 / 3) * μ) • witnessCore 1 +
        (μ ^ 2) • witnessCore 2) =
      innerPoly μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessCore, innerPoly] <;> ring

/-- The determinant of the inner polynomial is `λ²`. -/
theorem det_innerPoly (l : ℂ) : (innerPoly l).det = l ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [innerPoly, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have h1 : ((cA : ℂ)) ^ 2 = 2 / 3 := by rw [← Complex.ofReal_pow, cA_sq]; push_cast; ring
  have h2 : ((cB : ℂ)) ^ 2 = 1 / 3 := by rw [← Complex.ofReal_pow, cB_sq]; push_cast; ring
  linear_combination l ^ 2 * h1 + l ^ 2 * h2

/-- The Gram defect of the inner polynomial:
`1 − p(λ)ᴴ p(λ) = (1 − |λ|²) [[1/3, −√2 λ/3], [−√2 λ̄/3, (3 + 2|λ|²)/3]]`. -/
theorem innerPoly_gram (l : ℂ) :
    1 - (innerPoly l)ᴴ * innerPoly l =
      ((1 - Complex.normSq l : ℝ) : ℂ) •
        !![(1 / 3 : ℂ), -((cA * cB : ℝ) : ℂ) * l;
          -((cA * cB : ℝ) : ℂ) * conj l, ((3 + 2 * Complex.normSq l : ℝ) : ℂ) / 3] := by
  have hA := cA_sq
  have hB := cB_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [innerPoly, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.sub_apply, Nat.reduceAdd, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_eq, Matrix.one_apply_ne, zero_sub, Complex.ofReal_sub,
      Complex.ofReal_one, one_div, Complex.ofReal_mul, neg_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_neg,
      neg_inj, Matrix.conjTranspose_apply, Complex.star_def] <;>
    apply Complex.ext <;>
    simp [Complex.normSq_apply, pow_two] <;>
    ring_nf <;> simp only [hA, hB] <;> ring_nf

end TridiscTetrablockParrott.Tridisc
