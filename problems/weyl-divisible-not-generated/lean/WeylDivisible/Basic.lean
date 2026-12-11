import WeylDivisible.Statement

/-! # Exponentials of superoperators, conjugations and Weyl matrices -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-! ### Exponentials -/

theorem mul_app (S T : Superop) (A : M3) : (S * T) A = S (T A) := rfl

theorem add_app (S T : Superop) (A : M3) : (S + T) A = S A + T A := rfl

theorem sub_app (S T : Superop) (A : M3) : (S - T) A = S A - T A := rfl

theorem smul_app (c : ℂ) (T : Superop) (A : M3) : (c • T) A = c • T A := rfl

theorem one_app (A : M3) : (1 : Superop) A = A := rfl

theorem sum_app {ι : Type} (s : Finset ι) (T : ι → Superop) (A : M3) :
    (∑ i ∈ s, T i) A = ∑ i ∈ s, T i A := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_app, ih]

theorem exp_add {x y : Superop} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  let _ : NormedAlgebra ℚ Superop := NormedAlgebra.restrictScalars ℚ ℂ Superop
  exact NormedSpace.exp_add_of_commute h

theorem exp_continuous : Continuous (NormedSpace.exp : Superop → Superop) := by
  let _ : NormedAlgebra ℚ Superop := NormedAlgebra.restrictScalars ℚ ℂ Superop
  exact NormedSpace.exp_continuous

/-- The exponential of a multiple of an idempotent. -/
theorem exp_smul_idempotent {P : Superop} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  let f : ℂ × ℂ →+* Superop :=
    { toFun := fun z => z.1 • P + z.2 • (1 - P)
      map_one' := by simp
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_mul' := by
        intro x y
        have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
        have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
        have h3 : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, h2, sub_zero]
        simp only [add_mul, mul_add, smul_mul_smul_comm, hP, h1, h2, h3, smul_zero, add_zero,
          zero_add, Prod.fst_mul, Prod.snd_mul] }
  have hf : Continuous f := by
    change Continuous fun z : ℂ × ℂ => z.1 • P + z.2 • (1 - P)
    fun_prop
  have h := NormedSpace.map_exp f hf ((c, 0) : ℂ × ℂ)
  have e1 : f (c, 0) = c • P := by change c • P + (0 : ℂ) • (1 - P) = _; simp
  have e2 : f (NormedSpace.exp ((c, 0) : ℂ × ℂ)) = Complex.exp c • P + (1 - P) := by
    change (NormedSpace.exp ((c, 0) : ℂ × ℂ)).1 • P +
      (NormedSpace.exp ((c, 0) : ℂ × ℂ)).2 • (1 - P) = _
    rw [Prod.fst_exp, Prod.snd_exp, NormedSpace.exp_zero, one_smul,
      ← Complex.exp_eq_exp_ℂ]
  rw [← e1, ← h, e2, sub_smul, one_smul]
  abel

/-- An eigenvector of a generator is an eigenvector of its exponential. -/
theorem exp_apply_eigen {L : Superop} {A : M3} {c : ℂ} (h : L A = c • A) :
    NormedSpace.exp L A = Complex.exp c • A := by
  let _ : NormedAlgebra ℚ Superop := NormedAlgebra.restrictScalars ℚ ℂ Superop
  have hpow : ∀ n : ℕ, (L ^ n) A = c ^ n • A := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_app, h, map_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have h1 := (NormedSpace.expSeries_div_hasSum_exp c).smul_const A
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) L).mapL
    (ContinuousLinearMap.apply ℂ M3 A)
  have h3 : (fun n : ℕ => (ContinuousLinearMap.apply ℂ M3 A) ((n.factorial⁻¹ : ℂ) • L ^ n)) =
      fun n : ℕ => (c ^ n / n.factorial) • A := by
    funext n
    simp [hpow, smul_smul, div_eq_inv_mul]
  rw [h3] at h2
  rw [Complex.exp_eq_exp_ℂ]
  exact h2.unique h1

/-! ### Conjugations -/

@[simp] theorem ad_apply (A ρ : M3) : ad A ρ = A * ρ * Aᴴ := by
  simp [ad, mul_assoc]

theorem ad_mul (A B : M3) : ad (A * B) = ad A * ad B := by
  ext1 ρ
  simp [Matrix.conjTranspose_mul, mul_assoc]

@[simp] theorem ad_one : ad (1 : M3) = 1 := by
  ext1 ρ
  simp

theorem ad_pow (A : M3) (n : ℕ) : ad (A ^ n) = ad A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ad_mul, ih, pow_succ]

theorem ad_smul (c : ℂ) (A : M3) : ad (c • A) = (c * star c) • ad A := by
  ext1 ρ
  simp [Matrix.conjTranspose_smul, smul_smul, mul_comm]

/-! ### The root of unity -/

theorem ω_primitive : IsPrimitiveRoot ω 3 := by
  have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [ω] using this

theorem ω_cube : ω ^ 3 = 1 := ω_primitive.pow_eq_one

theorem ω_sum : 1 + ω + ω ^ 2 = 0 := by
  have := ω_primitive.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using this

theorem ω_sq : ω ^ 2 = -1 - ω := by linear_combination ω_sum

theorem ω_mul_self : ω * ω = -1 - ω := by linear_combination ω_sum

theorem ω_mul_conj : ω * star ω = 1 := by
  have : ‖ω‖ = 1 := ω_primitive.norm'_eq_one (by norm_num)
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]; simp

theorem star_ω : star ω = ω ^ 2 := by
  linear_combination (-star ω) * ω_cube + ω ^ 2 * ω_mul_conj

/-! ### Weyl matrices -/

theorem X_cube : X ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, pow_succ, Matrix.mul_apply]

theorem Z_cube : Z ^ 3 = 1 := by
  simp only [Z, Matrix.diagonal_pow]
  rw [← Matrix.diagonal_one]
  congr 1
  funext j
  change (ω ^ (j : ℕ)) ^ 3 = 1
  rw [← pow_mul, mul_comm, pow_mul, ω_cube, one_pow]

theorem X_unitary : X * Xᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Matrix.mul_apply, Fin.sum_univ_three]

theorem Z_unitary : Z * Zᴴ = 1 := by
  rw [Z, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  simp only [Pi.star_apply, star_pow, ← mul_pow, ω_mul_conj, one_pow]

theorem Z_mul_X : Z * X = ω • (X * Z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Z, Matrix.mul_apply, Matrix.diagonal_apply, ← pow_succ', ω_cube, ← pow_two]

end WeylDivisible
