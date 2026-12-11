import RationalPlateauGap.Main
import RationalPlateauGap.Regression

/-!
# Sanity: the definitions are the objects of the source, witnesses, the regression instance

* `perronRoot_eq_root`, `one_lt_perronRoot`, `charpoly_eval_perronRoot`: for `det A = 1`,
  `tr A > 2`, `perronRoot A` is the larger eigenvalue of `A`, hence its spectral radius.
* `perronProj_mul_self`, `mul_perronProj`, `perronProj_mul`, `tendsto_perronProj`: `perronProj A`
  is the idempotent with `A P = P A = ρ P`, and `ρ⁻ⁿ Aⁿ → P`, the definition of `P` in the source.
* `det_mul_perronProj`, `trace_mul_perronProj_pos`: `B₁ P` has determinant zero and positive
  trace, so its eigenvalues are `0` and `tr (B₁ P)` and its spectral radius is `tr (B₁ P)`.
* `leftEndpoint_two_fifths`, `leftEndpoint_two_fifths_lt`: the exact value for the slope `2/5`.
* `statement_witness`: every hypothesis of `Statement` is satisfiable.
-/

set_option autoImplicit false

namespace RationalPlateauGap

open Matrix Filter Topology

/-! ## The Perron root -/

theorem perronRoot_eq_root (A : Mat) :
    perronRoot A ^ 2 - A.trace * perronRoot A + 1 = 0 ∨ ((A.trace : ℝ) ^ 2 < 4) := by
  by_cases h : (A.trace : ℝ) ^ 2 < 4
  · exact Or.inr h
  · left
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (A.trace : ℝ) ^ 2 - 4 by linarith)
    unfold perronRoot
    linear_combination (1 / 4 : ℝ) * hs

/-- `ρ > 1`, so `ρ > ρ⁻¹`: the larger of the two roots `ρ, ρ⁻¹` of `X² - T X + 1`. -/
theorem one_lt_perronRoot (A : Mat) (hT : 2 < A.trace) : 1 < perronRoot A := by
  have hT' : (2 : ℝ) < A.trace := by exact_mod_cast hT
  have := Real.sqrt_nonneg ((A.trace : ℝ) ^ 2 - 4)
  unfold perronRoot
  linarith

theorem perronRoot_inv_lt (A : Mat) (hT : 2 < A.trace) : (perronRoot A)⁻¹ < perronRoot A := by
  have h1 := one_lt_perronRoot A hT
  exact (inv_lt_one_of_one_lt₀ h1).trans h1

/-- For `det A = 1` the characteristic polynomial of `A` vanishes at `perronRoot A`. -/
theorem charpoly_eval_perronRoot (A : Mat) (hdet : A.det = 1) (hT : 2 < A.trace) :
    (A.charpoly.map (Int.castRingHom ℝ)).eval (perronRoot A) = 0 := by
  have hT' : (2 : ℝ) < A.trace := by exact_mod_cast hT
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (A.trace : ℝ) ^ 2 - 4 by nlinarith)
  unfold perronRoot
  simp [Matrix.charpoly_fin_two, hdet]
  linear_combination (1 / 4 : ℝ) * hs

/-! ## The Perron projection -/

section Proj

variable (N : Matrix (Fin 2) (Fin 2) ℝ) (ρ μ : ℝ)

theorem proj_facts (hne : ρ ≠ μ) (hKL : (N - μ • 1) * (N - ρ • 1) = 0)
    (hLK : (N - ρ • 1) * (N - μ • 1) = 0) :
    ((ρ - μ)⁻¹ • (N - μ • 1)) * ((ρ - μ)⁻¹ • (N - μ • 1)) = (ρ - μ)⁻¹ • (N - μ • 1) ∧
    N * ((ρ - μ)⁻¹ • (N - μ • 1)) = ρ • ((ρ - μ)⁻¹ • (N - μ • 1)) ∧
    ((ρ - μ)⁻¹ • (N - μ • 1)) * N = ρ • ((ρ - μ)⁻¹ • (N - μ • 1)) := by
  have hc : ρ - μ ≠ 0 := sub_ne_zero.2 hne
  have e2 : N * (N - μ • 1) = ρ • (N - μ • 1) := by
    have h := hLK
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  have e3 : (N - μ • 1) * N = ρ • (N - μ • 1) := by
    have h := hKL
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at h
    exact h
  have e1 : (N - μ • 1) * (N - μ • 1) = (ρ - μ) • (N - μ • 1) := by
    rw [Matrix.mul_sub (N - μ • 1) N, Matrix.mul_smul, Matrix.mul_one, e3, sub_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, e1, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [Matrix.mul_smul, e2, smul_comm]
  · rw [Matrix.smul_mul, e3, smul_comm]

theorem proj_pow (P : Matrix (Fin 2) (Fin 2) ℝ) (hNP : N * P = ρ • P)
    (hN : N = μ • 1 + (ρ - μ) • P) (n : ℕ) :
    N ^ n = ρ ^ n • P + μ ^ n • (1 - P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.mul_one, hNP]
    rw [show N - ρ • P = μ • (1 - P) by rw [hN]; module]
    module

end Proj

/-- The algebraic relations `ρ + ρ⁻¹ = T`, `ρ ≠ ρ⁻¹`. -/
theorem perronRoot_add_inv (A : Mat) (hT : 2 < A.trace) :
    perronRoot A + (perronRoot A)⁻¹ = A.trace := by
  rw [perronRoot_inv A hT]; unfold perronRoot; ring

/-- `(A - μ)(A - ρ) = 0` and `(A - ρ)(A - μ) = 0` for `det A = 1`: Cayley-Hamilton. -/
theorem cayley_pair (A : Mat) (hdet : A.det = 1) (hT : 2 < A.trace) :
    (A.map (Int.cast : ℤ → ℝ) - (perronRoot A)⁻¹ • 1) *
        (A.map (Int.cast : ℤ → ℝ) - perronRoot A • 1) = 0 ∧
    (A.map (Int.cast : ℤ → ℝ) - perronRoot A • 1) *
        (A.map (Int.cast : ℤ → ℝ) - (perronRoot A)⁻¹ • 1) = 0 := by
  have hsum := perronRoot_add_inv A hT
  have hprod : perronRoot A * (perronRoot A)⁻¹ = 1 :=
    mul_inv_cancel₀ (by linarith [one_lt_perronRoot A hT])
  have hd : ((A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0) = 1 := by
    rw [Matrix.det_fin_two] at hdet; exact_mod_cast hdet
  rw [Matrix.trace_fin_two] at hsum
  push_cast at hsum
  set ρ := perronRoot A
  set μ := (perronRoot A)⁻¹
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination (-(A 0 0 : ℝ)) * hsum + hprod - hd
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination (-(A 0 1 : ℝ)) * hsum
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination (-(A 1 0 : ℝ)) * hsum
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      linear_combination (-(A 1 1 : ℝ)) * hsum + hprod - hd

/-! ## The Perron projection of `A` -/

theorem perronProj_facts (A : Mat) (hdet : A.det = 1) (hT : 2 < A.trace) :
    perronProj A * perronProj A = perronProj A ∧
    A.map (Int.cast : ℤ → ℝ) * perronProj A = perronRoot A • perronProj A ∧
    perronProj A * A.map (Int.cast : ℤ → ℝ) = perronRoot A • perronProj A :=
  proj_facts _ _ _ (perronRoot_inv_lt A hT).ne' (cayley_pair A hdet hT).1 (cayley_pair A hdet hT).2

/-- `ρ(A)⁻ⁿ Aⁿ → P`: `perronProj A` is the Perron projection `lim ρ(A)⁻ⁿ Aⁿ` of the source. -/
theorem tendsto_perronProj (A : Mat) (hdet : A.det = 1) (hT : 2 < A.trace) :
    Tendsto (fun n : ℕ => (perronRoot A ^ n)⁻¹ • (A.map (Int.cast : ℤ → ℝ)) ^ n) atTop
      (𝓝 (perronProj A)) := by
  have h1 := one_lt_perronRoot A hT
  have hne := (perronRoot_inv_lt A hT).ne'
  have hc : perronRoot A - (perronRoot A)⁻¹ ≠ 0 := sub_ne_zero.2 hne
  set N := A.map (Int.cast : ℤ → ℝ)
  set ρ := perronRoot A
  set μ := (perronRoot A)⁻¹ with hμ
  set P := perronProj A with hP
  have hN : N = μ • 1 + (ρ - μ) • P := by
    rw [hP, perronProj, smul_smul, mul_inv_cancel₀ hc, one_smul]; abel
  have hpow := proj_pow N ρ μ P (perronProj_facts A hdet hT).2.1 hN
  have hμ0 : 0 < μ := inv_pos.2 (by linarith)
  have hμ1 : μ < 1 := inv_lt_one_of_one_lt₀ h1
  have hform : (fun n : ℕ => (ρ ^ n)⁻¹ • N ^ n) = fun n => P + (μ * μ) ^ n • (1 - P) := by
    funext n
    rw [hpow n, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      ← inv_pow, mul_pow]
  rw [hform]
  have h0 : Tendsto (fun n : ℕ => (μ * μ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)
  simpa using tendsto_const_nhds.add (h0.smul_const (1 - P))

/-- `det P = 0`, hence `det (B P) = 0`: `B P` has eigenvalues `0` and `tr (B P)`. -/
theorem det_mul_perronProj (A B : Mat) (hdet : A.det = 1) (hT : 2 < A.trace) :
    (B.map (Int.cast : ℤ → ℝ) * perronProj A).det = 0 := by
  have hsum := perronRoot_add_inv A hT
  have hprod : perronRoot A * (perronRoot A)⁻¹ = 1 :=
    mul_inv_cancel₀ (by linarith [one_lt_perronRoot A hT])
  have hd : ((A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0) = 1 := by
    rw [Matrix.det_fin_two] at hdet; exact_mod_cast hdet
  rw [Matrix.trace_fin_two] at hsum
  push_cast at hsum
  have hK : (A.map (Int.cast : ℤ → ℝ) - (perronRoot A)⁻¹ • 1).det = 0 := by
    rw [Matrix.det_fin_two]
    simp
    linear_combination hd - hprod + (perronRoot A)⁻¹ * hsum
  rw [Matrix.det_mul, perronProj, Matrix.det_smul, hK, mul_zero, mul_zero]

/-- `tr B₁ ≤ tr (B₁ A)` and `2 ≤ tr B₁` for `B₁, B₂ ≥ I`, `A = B₁ B₂`. -/
theorem trace_le_trace_mul (B₁ B₂ : Mat) (h₁ : ∀ i j, (1 : Mat) i j ≤ B₁ i j)
    (h₂ : ∀ i j, (1 : Mat) i j ≤ B₂ i j) :
    2 ≤ B₁.trace ∧ B₁.trace ≤ (B₁ * (B₁ * B₂)).trace := by
  have a00 : 1 ≤ B₁ 0 0 := by simpa using h₁ 0 0
  have a01 : 0 ≤ B₁ 0 1 := by simpa using h₁ 0 1
  have a10 : 0 ≤ B₁ 1 0 := by simpa using h₁ 1 0
  have a11 : 1 ≤ B₁ 1 1 := by simpa using h₁ 1 1
  have b00 : 1 ≤ B₂ 0 0 := by simpa using h₂ 0 0
  have b01 : 0 ≤ B₂ 0 1 := by simpa using h₂ 0 1
  have b10 : 0 ≤ B₂ 1 0 := by simpa using h₂ 1 0
  have b11 : 1 ≤ B₂ 1 1 := by simpa using h₂ 1 1
  set A := B₁ * B₂ with hA
  have e00 : A 0 0 = B₁ 0 0 * B₂ 0 0 + B₁ 0 1 * B₂ 1 0 := by simp [hA, Matrix.mul_apply]
  have e01 : A 0 1 = B₁ 0 0 * B₂ 0 1 + B₁ 0 1 * B₂ 1 1 := by simp [hA, Matrix.mul_apply]
  have e10 : A 1 0 = B₁ 1 0 * B₂ 0 0 + B₁ 1 1 * B₂ 1 0 := by simp [hA, Matrix.mul_apply]
  have e11 : A 1 1 = B₁ 1 0 * B₂ 0 1 + B₁ 1 1 * B₂ 1 1 := by simp [hA, Matrix.mul_apply]
  have c00 : 1 ≤ A 0 0 := by rw [e00]; nlinarith
  have c01 : 0 ≤ A 0 1 := by rw [e01]; nlinarith
  have c10 : 0 ≤ A 1 0 := by rw [e10]; nlinarith
  have c11 : 1 ≤ A 1 1 := by rw [e11]; nlinarith
  have hm : (B₁ * A).trace =
      B₁ 0 0 * A 0 0 + B₁ 0 1 * A 1 0 + B₁ 1 0 * A 0 1 + B₁ 1 1 * A 1 1 := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply]; ring
  rw [hm, Matrix.trace_fin_two]
  have p1 : B₁ 0 0 * 1 ≤ B₁ 0 0 * A 0 0 := mul_le_mul_of_nonneg_left c00 (by linarith)
  have p4 : B₁ 1 1 * 1 ≤ B₁ 1 1 * A 1 1 := mul_le_mul_of_nonneg_left c11 (by linarith)
  have p2 := mul_nonneg a01 c10
  have p3 := mul_nonneg a10 c01
  constructor <;> linarith

/-- `tr (B₁ P) > 0`, so the spectral radius of the rank-one matrix `B₁ P` is its trace. -/
theorem trace_mul_perronProj_pos (B₁ B₂ : Mat) (h₁ : ∀ i j, (1 : Mat) i j ≤ B₁ i j)
    (h₂ : ∀ i j, (1 : Mat) i j ≤ B₂ i j) (hT : 2 < (B₁ * B₂).trace) :
    0 < (B₁.map (Int.cast : ℤ → ℝ) * perronProj (B₁ * B₂)).trace := by
  obtain ⟨hτ2, hτm⟩ := trace_le_trace_mul B₁ B₂ h₁ h₂
  have hτ2' : (2 : ℝ) ≤ B₁.trace := by exact_mod_cast hτ2
  have hτm' : (B₁.trace : ℝ) ≤ (B₁ * (B₁ * B₂)).trace := by exact_mod_cast hτm
  have hμ1 : (perronRoot (B₁ * B₂))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_perronRoot _ hT)
  have hT' : (2 : ℝ) < (B₁ * B₂).trace := by exact_mod_cast hT
  rw [trace_mul_perronProj _ _ hT, ← perronRoot_inv _ hT]
  apply div_pos _ (Real.sqrt_pos.2 (by nlinarith))
  nlinarith

/-! ## The regression instance: the plateau of `2/5` -/

theorem leftEndpoint_two_fifths :
    leftEndpoint !![2, 3; 1, 2] !![2, 1; 1, 1] 5 3 =
      18577 / 18432 - 23339 / 221184 * Real.sqrt 6 := by
  have hT : (!![2, 3; 1, 2] * !![2, 1; 1, 1] : Mat).trace = 10 := by
    simp [Matrix.trace_fin_two]
  have hm : (!![2, 3; 1, 2] * (!![2, 3; 1, 2] * !![2, 1; 1, 1]) : Mat).trace = 37 := by
    simp [Matrix.trace_fin_two]
  have hτ : (!![2, 3; 1, 2] : Mat).trace = 4 := by simp [Matrix.trace_fin_two]
  have hle := leftEndpoint_mul !![2, 3; 1, 2] !![2, 1; 1, 1] (by rw [hT]; norm_num) 5 3
  rw [hT, hm, hτ] at hle
  have hs : Real.sqrt (((10 : ℤ) : ℝ) ^ 2 - 4) = 4 * Real.sqrt 6 := by
    rw [show (((10 : ℤ) : ℝ) ^ 2 - 4) = 4 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs] at hle
  set r := Real.sqrt 6
  have hr : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have key : (18577 / 18432 - 23339 / 221184 * r) * (2 ^ (5 + 3) * (((10 : ℤ) : ℝ) ^ 2 - 4) ^ 5) =
      (2 * ((37 : ℤ) : ℝ) - ((4 : ℤ) : ℝ) * ((10 : ℤ) : ℝ) + ((4 : ℤ) : ℝ) * (4 * r)) ^ 5 *
        (((10 : ℤ) : ℝ) - 4 * r) ^ 3 * (4 * r) ^ 5 := by
    push_cast
    linear_combination (-((350629134336 : ℝ)
      - 36709072896 * r + 58438189056 * r ^ 2 - 6118178816 * r ^ 3 + 9739698176 * r ^ 4
      - 7755332059136 * r ^ 5 - 8938642735104 * r ^ 6 - 292275879936 * r ^ 7
      + 2774280437760 * r ^ 8 + 672162381824 * r ^ 9 - 214748364800 * r ^ 10
      - 68719476736 * r ^ 11)) * hr
  have hM : (2 : ℝ) ^ (5 + 3) * (((10 : ℤ) : ℝ) ^ 2 - 4) ^ 5 ≠ 0 := by norm_num
  have h0 : (leftEndpoint !![2, 3; 1, 2] !![2, 1; 1, 1] 5 3 -
        (18577 / 18432 - 23339 / 221184 * r)) *
      ((2 : ℝ) ^ (5 + 3) * (((10 : ℤ) : ℝ) ^ 2 - 4) ^ 5) = 0 := by
    linear_combination hle - key
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hM)

/-- The left endpoint of the plateau of `2/5` is less than `3/4`. -/
theorem leftEndpoint_two_fifths_lt : leftEndpoint !![2, 3; 1, 2] !![2, 1; 1, 1] 5 3 < 3 / 4 := by
  rw [leftEndpoint_two_fifths]; exact plateau_two_fifths_left_lt

/-! ## Witnesses -/

/-- The left endpoint for `B₁ = I`, `q = 1`, `q₁ = 0` is `tr P = 1`. -/
theorem leftEndpoint_one (B₂ : Mat) (hT : 2 < B₂.trace) : leftEndpoint 1 B₂ 1 0 = 1 := by
  have hT1 : 2 < ((1 : Mat) * B₂).trace := by rwa [Matrix.one_mul]
  have hT' : (2 : ℝ) < B₂.trace := by exact_mod_cast hT
  have hs : 0 < Real.sqrt ((B₂.trace : ℝ) ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  unfold leftEndpoint
  rw [trace_mul_perronProj _ _ hT1]
  simp only [Matrix.one_mul, pow_one, pow_zero, div_one, Matrix.trace_one, Fintype.card_fin]
  field_simp
  push_cast
  ring

/-- `B₁ = [[2,3],[1,2]]`, `B₂ = [[2,1],[1,1]]` satisfy the hypotheses (slope `2/5`). -/
theorem ge_one_two_three : ∀ i j, (1 : Mat) i j ≤ !![(2 : ℤ), 3; 1, 2] i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp

theorem ge_one_two_one : ∀ i j, (1 : Mat) i j ≤ !![(2 : ℤ), 1; 1, 1] i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp

/-- Every hypothesis of `Statement` is satisfiable. -/
theorem statement_witness :
    (∃ (A B C a : ℤ) (b : ℕ) (_ : 0 < b) (e e' : ℝ)
        (_ : ∀ x : ℝ, (A : ℝ) * x ^ 2 + B * x + C = A * (x - e) * (x - e'))
        (_ : A * a ^ 2 + B * a * b + C * b ^ 2 ≠ 0), True) ∧
    (∃ (B₁ B₂ : Mat) (_ : ∀ i j, (1 : Mat) i j ≤ B₁ i j) (_ : ∀ i j, (1 : Mat) i j ≤ B₂ i j)
        (_ : B₁.det = 1) (_ : B₂.det = 1) (_ : 2 < (B₁ * B₂).trace) (q q₁ : ℕ) (_ : q₁ ≤ q),
        True) ∧
    (∃ (B₁ B₂ : Mat) (_ : ∀ i j, (1 : Mat) i j ≤ B₁ i j) (_ : ∀ i j, (1 : Mat) i j ≤ B₂ i j)
        (_ : B₁.det = 1) (_ : B₂.det = 1) (_ : 2 < (B₁ * B₂).trace) (q q₁ : ℕ) (_ : q₁ ≤ q)
        (a : ℤ) (b : ℕ) (_ : 0 < b)
        (_ : |(a : ℝ) / b - leftEndpoint B₁ B₂ q q₁| <
          1 / (3 * (b : ℝ) ^ 2 * (heightScale (B₁ * B₂) q : ℝ) ^ 2)), True) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hT : 2 < (!![(2 : ℤ), 3; 1, 2] * !![(2 : ℤ), 1; 1, 1] : Mat).trace := by
    simp [Matrix.trace_fin_two]
  have hT1 : 2 < ((1 : Mat) * !![(2 : ℤ), 1; 1, 1]).trace := by
    simp [Matrix.trace_fin_two]
  have hT2 : 2 < (!![(2 : ℤ), 1; 1, 1] : Mat).trace := by
    simp [Matrix.trace_fin_two]
  have hH : (heightScale ((1 : Mat) * !![(2 : ℤ), 1; 1, 1]) 1 : ℝ) = 5000 := by
    simp [heightScale, entrySum]
  refine ⟨⟨1, 0, -2, 1, 1, one_pos, Real.sqrt 2, -Real.sqrt 2,
      fun x => by push_cast; linear_combination h2, by norm_num, trivial⟩,
    ⟨_, _, ge_one_two_three, ge_one_two_one, by simp [Matrix.det_fin_two],
      by simp [Matrix.det_fin_two], hT, 5, 3, by norm_num, trivial⟩,
    ⟨1, _, fun i j => le_refl _, ge_one_two_one, by simp, by simp [Matrix.det_fin_two], hT1,
      1, 0, zero_le_one, 1, 1, one_pos, ?_, trivial⟩⟩
  rw [leftEndpoint_one _ hT2, hH]
  norm_num

end RationalPlateauGap
