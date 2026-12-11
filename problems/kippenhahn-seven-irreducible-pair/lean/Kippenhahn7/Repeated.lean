import Kippenhahn7.Witness

/-!
# `z₀²` divides the characteristic polynomial of `W7`

The exact identity `charPoly wA₁ wA₂ = z₀ ^ 2 * G7` with an explicit quintic `G7`
(`charPoly_W7`). Certificate: with `N := 2 (z₀ I + z₁ wA₁ + z₂ wA₂)` (integer entries) and the
lower triangular `L` of determinant `(2 z₀)²` (fraction-free elimination of columns `0, …, 3` from
rows `4, 5`), `L N = T`, where `T` has the block form `[[2 z₀ I₄, *], [0, S]]`; four Laplace steps
along the first column give `det T = (2 z₀)⁴ det S`, and `det S = 32 G7` for the `3 × 3` block `S`.
Every step is an identity of one fixed matrix over `ℂ[z₀, z₁, z₂]`.
-/

set_option autoImplicit false

open Matrix MvPolynomial

namespace Kippenhahn7

/-- Laplace expansion along a first column whose only non-zero entry is the top one. -/
theorem det_eq_mul_det_submatrix_of_col_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (h : ∀ i : Fin n, M i.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

/-- The pencil `z₀ I + z₁ wA₁ + z₂ wA₂` over `ℂ[z₀, z₁, z₂]`. -/
noncomputable def pencil : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 3) ℂ) :=
  (X 0 : MvPolynomial (Fin 3) ℂ) • (1 : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 3) ℂ)) +
    (X 1 : MvPolynomial (Fin 3) ℂ) • wA₁.map (C : ℂ →+* MvPolynomial (Fin 3) ℂ) +
    (X 2 : MvPolynomial (Fin 3) ℂ) • wA₂.map (C : ℂ →+* MvPolynomial (Fin 3) ℂ)

theorem charPoly_eq_det_pencil : charPoly wA₁ wA₂ = pencil.det := rfl

/-- `2 (z₀ I + z₁ wA₁ + z₂ wA₂)`, integer entries. -/
noncomputable def pencilTwo : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 3) ℂ) :=
  !![2 * X 0, 0, 0, 0, 3 * X 2, X 2, 0;
     0, 2 * X 0, 0, 0, X 2, 3 * X 2, 0;
     0, 0, 2 * X 0, 0, 2 * X 1, 0, 0;
     0, 0, 0, 2 * X 0, 0, 4 * X 1, 0;
     3 * X 2, X 2, 2 * X 1, 0, 2 * X 0, 0, 2 * X 1;
     X 2, 3 * X 2, 0, 4 * X 1, 0, 2 * X 0, 0;
     0, 0, 0, 0, 2 * X 1, 0, 2 * X 0 + 2 * X 2]

/-- `2 · C (1/2) = 1` in `ℂ[z₀, z₁, z₂]`. -/
theorem two_mul_C_half : (2 : MvPolynomial (Fin 3) ℂ) * C (2⁻¹ : ℂ) = 1 := by
  rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
  norm_num

theorem C_three_halves : (C (3 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 3 * C (2⁻¹ : ℂ) := by
  rw [show (3 : MvPolynomial (Fin 3) ℂ) = C 3 from (map_ofNat C 3).symm, ← C_mul]
  norm_num

theorem two_smul_pencil : (2 : MvPolynomial (Fin 3) ℂ) • pencil = pencilTwo := by
  have h := two_mul_C_half
  have h2 : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [C_0, C_1, C_three_halves, Fin.isValue, Fin.mk_one, Fin.reduceEq,
      Fin.reduceFinMk, Fin.zero_eta, Matrix.add_apply, Matrix.smul_apply, Nat.reduceAdd,
      add_zero, cons_val, cons_val',
      cons_val_fin_one, cons_val_one, cons_val_zero, h2, map_apply, mul_one, mul_zero, ne_eq,
      not_false_eq_true, of_apply, one_apply_eq, one_apply_ne, one_div, one_ne_zero, pencil,
      pencilTwo, smul_eq_mul, wA₁, wA₂, zero_add, zero_ne_one] <;>
    first
    | ring1
    | linear_combination (X 2 : MvPolynomial (Fin 3) ℂ) * h
    | linear_combination 3 * (X 2 : MvPolynomial (Fin 3) ℂ) * h

/-- The elimination matrix: rows `4` and `5` are `2 z₀ · row - (combination of rows 0..3)`. -/
noncomputable def elim : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 3) ℂ) :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0;
     -3 * X 2, -X 2, -2 * X 1, 0, 2 * X 0, 0, 0;
     -X 2, -3 * X 2, 0, -4 * X 1, 0, 2 * X 0, 0;
     0, 0, 0, 0, 0, 0, 1]

/-- The block upper triangular result `elim * pencilTwo`. -/
noncomputable def tri : Matrix (Fin 7) (Fin 7) (MvPolynomial (Fin 3) ℂ) :=
  !![2 * X 0, 0, 0, 0, 3 * X 2, X 2, 0;
     0, 2 * X 0, 0, 0, X 2, 3 * X 2, 0;
     0, 0, 2 * X 0, 0, 2 * X 1, 0, 0;
     0, 0, 0, 2 * X 0, 0, 4 * X 1, 0;
     0, 0, 0, 0, 4 * X 0 ^ 2 - 4 * X 1 ^ 2 - 10 * X 2 ^ 2, -6 * X 2 ^ 2, 4 * X 0 * X 1;
     0, 0, 0, 0, -6 * X 2 ^ 2, 4 * X 0 ^ 2 - 16 * X 1 ^ 2 - 10 * X 2 ^ 2, 0;
     0, 0, 0, 0, 2 * X 1, 0, 2 * X 0 + 2 * X 2]

theorem elim_mul_pencilTwo : elim * pencilTwo = tri := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.default_eq_zero, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_succ,
      Fin.zero_eta, Finset.card_singleton, Finset.sum_const,
      Finset.univ_unique, Matrix.mul_apply, add_zero, cons_val, cons_val', cons_val_fin_one,
      cons_val_one, cons_val_succ, cons_val_zero, elim, mul_zero, neg_mul, of_apply, one_mul,
      one_smul, pencilTwo, smul_add, tri, zero_add, zero_mul] <;> ring1

theorem det_elim : elim.det = (2 * X 0) ^ 2 := by
  rw [det_of_isLowerTriangular elim ?_]
  · simp [elim, Fin.prod_univ_succ]
    ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [elim]; done)
      | exact absurd hij (by decide)

/-- The quintic cofactor: `charPoly wA₁ wA₂ = z₀ ^ 2 * G7`. -/
noncomputable def G7 : MvPolynomial (Fin 3) ℂ :=
  C (2⁻¹ : ℂ) *
    (8 * X 2 ^ 5 + 25 * X 1 ^ 2 * X 2 ^ 3 + 8 * X 1 ^ 4 * X 2 +
      X 0 * (8 * X 2 ^ 4 + 30 * X 1 ^ 2 * X 2 ^ 2 + 16 * X 1 ^ 4) -
      X 0 ^ 2 * (10 * X 2 ^ 3 + 10 * X 1 ^ 2 * X 2) -
      X 0 ^ 3 * (10 * X 2 ^ 2 + 12 * X 1 ^ 2) + 2 * X 0 ^ 4 * X 2 + 2 * X 0 ^ 5)

theorem det_tri : tri.det = (2 * X 0) ^ 4 * (32 * G7) := by
  have h := two_mul_C_half
  rw [det_eq_mul_det_submatrix_of_col_zero, det_eq_mul_det_submatrix_of_col_zero,
    det_eq_mul_det_submatrix_of_col_zero, det_eq_mul_det_submatrix_of_col_zero, det_fin_three]
  · simp only [tri, Fin.isValue, neg_mul, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      Nat.reduceAdd, submatrix_apply, Fin.succ_zero_eq_one, cons_val_one, Fin.succ_one_eq_two,
      cons_val, submatrix_submatrix, Function.comp_apply, Fin.reduceSucc, mul_zero, sub_zero,
      mul_neg, neg_neg, zero_mul, add_zero]
    unfold G7
    linear_combination
      (-16 * (8 * X 2 ^ 5 + 25 * X 1 ^ 2 * X 2 ^ 3 + 8 * X 1 ^ 4 * X 2 +
        X 0 * (8 * X 2 ^ 4 + 30 * X 1 ^ 2 * X 2 ^ 2 + 16 * X 1 ^ 4) -
        X 0 ^ 2 * (10 * X 2 ^ 3 + 10 * X 1 ^ 2 * X 2) -
        X 0 ^ 3 * (10 * X 2 ^ 2 + 12 * X 1 ^ 2) + 2 * X 0 ^ 4 * X 2 + 2 * X 0 ^ 5) *
        (2 * X 0) ^ 4 : MvPolynomial (Fin 3) ℂ) * h
  all_goals intro i; fin_cases i <;> simp [tri]

/-- The exact factorisation `charPoly wA₁ wA₂ = z₀ ^ 2 * G7`. -/
theorem charPoly_W7 : charPoly wA₁ wA₂ = X 0 ^ 2 * G7 := by
  have h1 : pencilTwo.det = 2 ^ 7 * pencil.det := by
    rw [← two_smul_pencil, det_smul, Fintype.card_fin]
  have h2 := congrArg Matrix.det elim_mul_pencilTwo
  rw [det_mul, det_elim, det_tri, h1] at h2
  have hX : (X 0 : MvPolynomial (Fin 3) ℂ) ≠ 0 := X_ne_zero 0
  have h512 : (512 * X 0 ^ 2 : MvPolynomial (Fin 3) ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hX)
  rw [charPoly_eq_det_pencil]
  apply mul_left_cancel₀ h512
  linear_combination h2

/-- `z₀` is not a unit. -/
theorem not_isUnit_X0 : ¬ IsUnit (X 0 : MvPolynomial (Fin 3) ℂ) :=
  (MvPolynomial.X_prime (i := (0 : Fin 3)) (R := ℂ)).not_isUnit

/-- In the form of `HasRepeatedFactor`: `charPoly wA₁ wA₂` has the repeated factor `z₀`. -/
theorem hasRepeatedFactor_W7 : HasRepeatedFactor (charPoly wA₁ wA₂) :=
  ⟨X 0, not_isUnit_X0, ⟨G7, charPoly_W7⟩⟩

end Kippenhahn7
