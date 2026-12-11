import TetrablockParrott.Statement

/-!
# The witness: a contraction `ℓ¹₂ ⊕∞ ℂ → M₂` which is not `2`-contractive

`A₁ = (3/4) E₁₂`, `A₂ = (3/4) E₂₁`, `A₃ = (1/2) I` and `B₁ = E₁₂`, `B₂ = E₂₁`, `B₃ = I`.

* (a) `‖c₁ A₁ + c₂ A₂ + c₃ A₃‖ ≤ 1` whenever `|c₁| + |c₂| ≤ 1` and `|c₃| ≤ 1`; in particular
  `‖A₁ + λ A₃‖ ≤ 1` and `‖A₂ + λ A₃‖ ≤ 1` for `|λ| = 1`. At `|c₁| = 1`, `c₂ = 0`, `|c₃| = 1` the
  defect is the rank-one form `I - M* M = (3/4) w w*`, `w = (1, -c₃ conj c₁ / 2)` up to phases:
  the bound is attained and holds uniformly, with no grid in `λ`.
* (b) `‖B₁ + λ B₂‖ = 1` for `|λ| = 1` (a unitary) and `‖B₃‖ = 1`.
* (c) `(∑ B_j ⊗ A_j) (e₁ ⊗ e₁ + e₂ ⊗ e₂) = (3/4 + 1/2) (e₁ ⊗ e₁ + e₂ ⊗ e₂)`, so
  `‖∑ B_j ⊗ A_j‖ ≥ 5/4 > 1`.
-/

set_option autoImplicit false

open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TetrablockParrott

/-- The witness `A`: `A₁ = (3/4) E₁₂`, `A₂ = (3/4) E₂₁`, `A₃ = (1/2) I`. -/
noncomputable def witnessA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 3 / 4; 0, 0], !![0, 0; 3 / 4, 0], !![1 / 2, 0; 0, 1 / 2]]

/-- The dual witness `B`: `B₁ = E₁₂`, `B₂ = E₂₁`, `B₃ = I`. -/
noncomputable def witnessB : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 1]]

/-- A `2 × 2` matrix has operator norm at most `C ≥ 0` once the quadratic bound holds for every
vector. -/
theorem norm_le_of_sq {M : Matrix (Fin 2) (Fin 2) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin 2 → ℂ,
      ‖(M.mulVec v) 0‖ ^ 2 + ‖(M.mulVec v) 1‖ ^ 2 ≤ C ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) :
    ‖M‖ ≤ C := by
  refine (Matrix.l2_opNorm_def _).trans_le ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simpa [Matrix.ofLp_toEuclideanCLM] using h y.ofLp

/-- The real inequality behind (a): a nonnegative matrix `[[x, y], [z, x]]` with `x ≤ 1/2` and
`y + z ≤ 3/4` is a contraction. -/
theorem real_bound {x y z r s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y + z ≤ 3 / 4) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (x * r + y * s) ^ 2 + (z * r + x * s) ^ 2 ≤ r ^ 2 + s ^ 2 := by
  have h1 : (x * r + y * s) ^ 2 ≤ (r / 2 + y * s) ^ 2 := by
    have : x * r + y * s ≤ r / 2 + y * s := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have h2 : (z * r + x * s) ^ 2 ≤ (z * r + s / 2) ^ 2 := by
    have : z * r + x * s ≤ z * r + s / 2 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have hy' : y ≤ 3 / 4 := by linarith
  have hz' : z ≤ 3 / 4 := by linarith
  nlinarith [mul_nonneg (mul_nonneg hy (sub_nonneg.2 hyz)) (mul_nonneg hs hs),
    mul_nonneg (mul_nonneg hz (sub_nonneg.2 hyz)) (mul_nonneg hr hr),
    mul_nonneg (sub_nonneg.2 hyz) (mul_nonneg hr hs), sq_nonneg (r - s / 2), sq_nonneg (s - r / 2),
    mul_nonneg hy (sq_nonneg (r - s / 2)), mul_nonneg hz (sq_nonneg (s - r / 2)),
    mul_nonneg hy hz, mul_nonneg (mul_nonneg hy hz) (sq_nonneg (r - s))]

/-- `∑ c_j A_j = [[c₃/2, 3c₁/4], [3c₂/4, c₃/2]]`. -/
theorem witnessA_combo (c : Fin 3 → ℂ) :
    ∑ j, c j • witnessA j = !![c 2 / 2, 3 * c 0 / 4; 3 * c 1 / 4, c 2 / 2] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [witnessA, Fin.sum_univ_three] <;> ring

/-- **(a), the contraction.** `‖c₁ A₁ + c₂ A₂ + c₃ A₃‖ ≤ D` whenever `|c₁| + |c₂| ≤ D` and
`|c₃| ≤ D`: the map `ℓ¹₂ ⊕∞ ℂ → M₂`, `c ↦ ∑ c_j A_j`, is a contraction. -/
theorem norm_witnessA_combo_le {c : Fin 3 → ℂ} {D : ℝ} (h01 : ‖c 0‖ + ‖c 1‖ ≤ D)
    (h2 : ‖c 2‖ ≤ D) : ‖∑ j, c j • witnessA j‖ ≤ D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans h2
  rw [witnessA_combo]
  refine norm_le_of_sq hD fun v => ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rcases hD.eq_or_lt with h0 | hpos
  · subst h0
    have e0 : c 0 = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (c 0), norm_nonneg (c 1)])
    have e1 : c 1 = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg (c 0), norm_nonneg (c 1)])
    have e2 : c 2 = 0 := norm_le_zero_iff.1 h2
    simp [e0, e1, e2]
  -- scale to `D = 1`
  set x := ‖c 2‖ / 2 / D
  set y := 3 * ‖c 0‖ / 4 / D
  set z := 3 * ‖c 1‖ / 4 / D
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 1 / 2 := by
    simp only [x]; rw [div_le_iff₀ hpos]; linarith
  have hy : 0 ≤ y := by positivity
  have hz : 0 ≤ z := by positivity
  have hyz : y + z ≤ 3 / 4 := by
    simp only [y, z]; rw [← add_div, div_le_iff₀ hpos]; linarith
  have key := real_bound hx0 hx hy hz hyz (norm_nonneg (v 0)) (norm_nonneg (v 1))
  have n0 : ‖c 2 / 2 * v 0 + 3 * c 0 / 4 * v 1‖ ≤ D * (x * ‖v 0‖ + y * ‖v 1‖) := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [x, y, norm_mul, norm_div, Complex.norm_ofNat]
    field_simp
  have n1 : ‖3 * c 1 / 4 * v 0 + c 2 / 2 * v 1‖ ≤ D * (z * ‖v 0‖ + x * ‖v 1‖) := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [x, z, norm_mul, norm_div, Complex.norm_ofNat]
    field_simp
  have s0 := pow_le_pow_left₀ (norm_nonneg _) n0 2
  have s1 := pow_le_pow_left₀ (norm_nonneg _) n1 2
  rw [mul_pow] at s0 s1
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg D)]

/-- **(a)** at the extreme points: `‖A₁ + λ A₃‖ ≤ 1` for `|λ| = 1`. -/
theorem norm_witnessA_one (l : ℂ) (hl : ‖l‖ = 1) : ‖witnessA 0 + l • witnessA 2‖ ≤ 1 := by
  have h := norm_witnessA_combo_le (c := ![1, 0, l]) (D := 1) (by simp) (by simp [hl])
  simpa [Fin.sum_univ_three] using h

/-- **(a)** at the extreme points: `‖A₂ + λ A₃‖ ≤ 1` for `|λ| = 1`. -/
theorem norm_witnessA_two (l : ℂ) (hl : ‖l‖ = 1) : ‖witnessA 1 + l • witnessA 2‖ ≤ 1 := by
  have h := norm_witnessA_combo_le (c := ![0, 1, l]) (D := 1) (by simp) (by simp [hl])
  simpa [Fin.sum_univ_three] using h

/-- **(b)** `‖B₁ + λ B₂‖ ≤ 1` for `|λ| ≤ 1` (for `|λ| = 1` it is a unitary). -/
theorem norm_witnessB_le (l : ℂ) (hl : ‖l‖ ≤ 1) : ‖witnessB 0 + l • witnessB 1‖ ≤ 1 := by
  refine norm_le_of_sq zero_le_one fun v => ?_
  simp only [witnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  simp only [mul_zero, add_zero, zero_mul, zero_add, mul_one, one_mul, norm_mul]
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg l) hl 2) (sq_nonneg ‖v 0‖)
  nlinarith [sq_nonneg ‖v 1‖, mul_pow ‖l‖ ‖v 0‖ 2]

/-- **(b)** `‖B₃‖ ≤ 1`. -/
theorem norm_witnessB_three : ‖witnessB 2‖ ≤ 1 := by
  refine norm_le_of_sq zero_le_one fun v => ?_
  simp [witnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The level-two element `∑ B_j ⊗ A_j` on `ℂ² ⊗ ℂ²`. -/
noncomputable def witnessW : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ j, Matrix.kroneckerMap (· * ·) (witnessB j) (witnessA j)

/-- The vector `e₁ ⊗ e₁ + e₂ ⊗ e₂`. -/
def witnessVec : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- **(c)** `(∑ B_j ⊗ A_j) (e₁ ⊗ e₁ + e₂ ⊗ e₂) = (5/4) (e₁ ⊗ e₁ + e₂ ⊗ e₂)`. -/
theorem witnessW_mulVec : witnessW.mulVec witnessVec = (5 / 4 : ℂ) • witnessVec := by
  ext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    simp [witnessW, witnessVec, witnessA, witnessB, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.kroneckerMap_apply] <;>
    norm_num

/-- **(c)** `‖∑ B_j ⊗ A_j‖ ≥ 5/4 > 1`. -/
theorem one_lt_norm_witnessW : 1 < ‖witnessW‖ := by
  let v : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 witnessVec
  have hv : v ≠ 0 := by
    intro h
    have := congrArg (fun u : EuclideanSpace ℂ (Fin 2 × Fin 2) => u.ofLp (0, 0)) h
    simp [v, witnessVec] at this
  have hWv : Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) witnessW v = (5 / 4 : ℂ) • v := by
    ext p
    simp only [Matrix.ofLp_toEuclideanCLM, v, witnessW_mulVec, PiLp.smul_apply]
    rfl
  have hle := (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) witnessW).le_opNorm v
  rw [hWv, norm_smul] at hle
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h5 : ‖(5 / 4 : ℂ)‖ = 5 / 4 := by norm_num
  rw [h5] at hle
  have h54 : (5 / 4 : ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) witnessW‖ :=
    le_of_mul_le_mul_right hle hn
  rw [Matrix.l2_opNorm_def]
  exact lt_of_lt_of_le (by norm_num) h54

/-- **Node C0 (n = 2).** An exact witness of a contraction `MIN(ℓ¹₂ ⊕∞ ℂ) → M₂` which is not
completely contractive: (a), (b), (c) of the decision rule. -/
theorem c0_witness :
    (∀ l : ℂ, ‖l‖ = 1 → ‖witnessA 0 + l • witnessA 2‖ ≤ 1 ∧ ‖witnessA 1 + l • witnessA 2‖ ≤ 1) ∧
      (∀ l : ℂ, ‖l‖ = 1 → ‖witnessB 0 + l • witnessB 1‖ ≤ 1) ∧ ‖witnessB 2‖ ≤ 1 ∧
      1 < ‖∑ j, Matrix.kroneckerMap (· * ·) (witnessB j) (witnessA j)‖ :=
  ⟨fun l hl => ⟨norm_witnessA_one l hl, norm_witnessA_two l hl⟩,
    fun l hl => norm_witnessB_le l hl.le, norm_witnessB_three, one_lt_norm_witnessW⟩

end TetrablockParrott
