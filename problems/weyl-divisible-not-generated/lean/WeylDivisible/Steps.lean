import WeylDivisible.Sanity

/-! # Exponentials of a jump with dephasing -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-- The matrix unit `|i><j|`. -/
noncomputable def unit (i j : Fin 3) : M3 := Matrix.single i j 1

theorem unit_mul (i j k : Fin 3) : unit i j * unit j k = unit i k := by
  simp [unit]

theorem unit_conjTranspose (i j : Fin 3) : (unit i j)ᴴ = unit j i := by
  simp [unit]

theorem unit_mul_mul (i j k l : Fin 3) (ρ : M3) : unit i j * ρ * unit k l = ρ j k • unit i l := by
  simp [unit]

/-- `ρ ↦ ρ_ii (|i><i| - |j><j|)`. -/
noncomputable def move (i j : Fin 3) : Superop :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.mulLeft ℂ (unit i i) ∘ₗ LinearMap.mulRight ℂ (unit i i)) -
      (LinearMap.mulLeft ℂ (unit j i) ∘ₗ LinearMap.mulRight ℂ (unit i j)))

theorem move_apply (i j : Fin 3) (ρ : M3) : move i j ρ = ρ i i • (unit i i - unit j j) := by
  change unit i i * (ρ * unit i i) - unit j i * (ρ * unit i j) = _
  rw [← mul_assoc, ← mul_assoc, unit_mul_mul, unit_mul_mul, smul_sub]

/-- The projection of `ρ` to the coherences of the state `i`. -/
noncomputable def coh (i : Fin 3) : Superop :=
  LinearMap.toContinuousLinearMap
    (LinearMap.mulLeft ℂ (unit i i) + LinearMap.mulRight ℂ (unit i i) -
      (2 : ℂ) • (LinearMap.mulLeft ℂ (unit i i) ∘ₗ LinearMap.mulRight ℂ (unit i i)))

theorem coh_apply (i : Fin 3) (ρ : M3) :
    coh i ρ = unit i i * ρ + ρ * unit i i - (2 * ρ i i) • unit i i := by
  change unit i i * ρ + ρ * unit i i - (2 : ℂ) • (unit i i * (ρ * unit i i)) = _
  rw [← mul_assoc, unit_mul_mul, smul_smul]

theorem unit_diag (i a : Fin 3) : unit i i a a = if a = i then 1 else 0 := by
  simp only [unit, Matrix.single_apply]
  by_cases h : a = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem coh_diag (i : Fin 3) (ρ : M3) : coh i ρ i i = 0 := by
  rw [coh_apply]
  simp [unit]
  ring

theorem move_diag {i j : Fin 3} (hij : i ≠ j) (ρ : M3) : move i j ρ i i = ρ i i := by
  rw [move_apply, Matrix.smul_apply, Matrix.sub_apply, unit_diag, unit_diag, if_pos rfl,
    if_neg hij]
  simp

theorem move_mul_move {i j : Fin 3} (hij : i ≠ j) : move i j * move i j = move i j := by
  ext1 ρ
  rw [mul_app, move_apply, move_diag hij, move_apply]

theorem move_mul_coh (i j : Fin 3) : move i j * coh i = 0 := by
  ext1 ρ
  rw [mul_app, move_apply, coh_diag, zero_smul]
  rfl

theorem coh_unit (i j : Fin 3) : coh i (unit j j) = 0 := by
  rw [coh_apply, unit_diag]
  by_cases h : i = j
  · subst h
    rw [unit_mul, if_pos rfl]
    module
  · have h1 : unit i i * unit j j = 0 := by simp [unit, h]
    have h2 : unit j j * unit i i = 0 := by simp [unit, Ne.symm h]
    rw [h1, h2, if_neg h]
    simp

theorem coh_mul_move (i j : Fin 3) : coh i * move i j = 0 := by
  ext1 ρ
  rw [mul_app, move_apply, map_smul, map_sub, coh_unit, coh_unit, sub_zero, smul_zero]
  rfl

theorem coh_mul_coh (i : Fin 3) : coh i * coh i = coh i := by
  ext1 ρ
  rw [mul_app, coh_apply i (coh i ρ), coh_diag, mul_zero, zero_smul, sub_zero]
  have e1 : unit i i * coh i ρ = unit i i * ρ - ρ i i • unit i i := by
    rw [coh_apply, mul_sub, mul_add, ← mul_assoc, unit_mul, ← mul_assoc, unit_mul_mul,
      mul_smul_comm, unit_mul]
    module
  have e2 : coh i ρ * unit i i = ρ * unit i i - ρ i i • unit i i := by
    rw [coh_apply, sub_mul, add_mul, unit_mul_mul, mul_assoc, unit_mul, smul_mul_assoc, unit_mul]
    module
  rw [e1, e2, coh_apply]
  module

/-- The map which moves the fraction `1 - x` of the population of `i` to `j` and multiplies the
coherences of `i` by `y`. -/
noncomputable def step (i j : Fin 3) (x y : ℝ) : Superop :=
  1 + ((x : ℂ) - 1) • move i j + ((y : ℂ) - 1) • coh i

/-- The generator with jump operators `√γ |j><i|` and `√(2δ-γ) |i><i|`. -/
theorem isGKSL_jump (i j : Fin 3) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : γ ≤ 2 * δ) :
    IsGKSL ((-γ : ℂ) • move i j + (-δ : ℂ) • coh i) := by
  refine isGKSL_of_jumps (ι := Fin 2)
    ![((Real.sqrt γ : ℝ) : ℂ) • unit j i, ((Real.sqrt (2 * δ - γ) : ℝ) : ℂ) • unit i i]
    fun ρ => ?_
  have hs1 : ((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  have hs2 : ((Real.sqrt (2 * δ - γ) : ℝ) : ℂ) * ((Real.sqrt (2 * δ - γ) : ℝ) : ℂ) =
      2 * (δ : ℂ) - γ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast
    ring
  have hst : ∀ r : ℝ, star ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := fun r => Complex.conj_ofReal _
  rw [Fin.sum_univ_two, add_app, smul_app, smul_app, move_apply, coh_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_smul, hst,
    smul_mul_assoc, mul_smul_comm, smul_smul, hs1, hs2, unit_conjTranspose, unit_mul, unit_mul_mul]
  match_scalars <;>
    first | ring1 | linear_combination (-ρ i i) * hs2 | linear_combination (-ρ i i) * hs1

/-- Every step with `0 < x ≤ 1`, `0 < y`, `y² ≤ x` is the exponential of a GKSL generator. -/
theorem step_eq_exp {i j : Fin 3} (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y)
    (hxy : y ^ 2 ≤ x) : ∃ L, IsGKSL L ∧ NormedSpace.exp L = step i j x y := by
  refine ⟨_, isGKSL_jump i j (γ := -Real.log x) (δ := -Real.log y)
    (neg_nonneg.mpr (Real.log_nonpos hx.le hx1)) ?_, ?_⟩
  · have := Real.log_le_log (by positivity) hxy
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  · have hc : Commute ((-((-Real.log x : ℝ) : ℂ)) • move i j)
        ((-((-Real.log y : ℝ) : ℂ)) • coh i) := by
      change _ * _ = _ * _
      rw [smul_mul_smul_comm, smul_mul_smul_comm, move_mul_coh, coh_mul_move, smul_zero, smul_zero]
    have ex : ∀ r : ℝ, 0 < r → Complex.exp (-((-Real.log r : ℝ) : ℂ)) = r := fun r hr => by
      rw [Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp, Real.exp_log hr]
    rw [exp_add hc, exp_smul_idempotent (move_mul_move hij), exp_smul_idempotent (coh_mul_coh i),
      ex x hx, ex y hy, mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, move_mul_coh,
      smul_zero, add_zero, step]

/-- Entries of a step. -/
theorem step_apply (i j : Fin 3) (x y : ℝ) (ρ : M3) : step i j x y ρ =
    ρ + ((x : ℂ) - 1) • (ρ i i • (unit i i - unit j j)) +
      ((y : ℂ) - 1) • (unit i i * ρ + ρ * unit i i - (2 * ρ i i) • unit i i) := by
  rw [step, add_app, add_app, smul_app, smul_app, one_app, move_apply, coh_apply]

end WeylDivisible
