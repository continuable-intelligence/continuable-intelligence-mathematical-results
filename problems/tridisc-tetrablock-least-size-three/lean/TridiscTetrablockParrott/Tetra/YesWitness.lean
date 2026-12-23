import TridiscTetrablockParrott.Tetra.Shape

/-!
# The witness: a row contraction on the ball of `ℓ¹₂ ⊕∞ ℂ`

`a₁ = (0, 4/5)`, `a₂ = (2/5, 0)`, `a₃ = (3/5, 0)` (rows `ℂ² → ℂ`).

* `∑ c_j a_j = ((2c₂ + 3c₃)/5, 4c₁/5)` (`witnessRow_combo`).
* If `|c₁| + |c₂| ≤ D` and `|c₃| ≤ D`, then `|∑ c_j a_j w| ≤ D ‖w‖` for every `w ∈ ℂ²`
  (`norm_rowMap_witness_le`): with `u = |c₁|`, `(2(D - u) + 3D)² + 16u² = 25D² - 20u(D - u) ≤ 25D²`.
  So `c ↦ ∑ c_j a_j` is a contraction from the ball of `ℓ¹₂ ⊕∞ ℂ` into the rows.
* `norm_le_of_sq` is the quadratic test for the norm of a `2 × 2` matrix.
-/

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

namespace TridiscTetrablockParrott.Tetra

/-- The witness rows `a₁ = (0, 4/5)`, `a₂ = (2/5, 0)`, `a₃ = (3/5, 0)`. -/
noncomputable def witnessRow : Fin 3 → Matrix (Fin 1) (Fin 2) ℂ :=
  ![!![0, 4 / 5], !![2 / 5, 0], !![3 / 5, 0]]

/-- The action of a row `M ∈ ℂ^{1×2}` as a map `ℂ² → ℂ¹`. -/
noncomputable def rowMap (M : Matrix (Fin 1) (Fin 2) ℂ) (w : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 1) :=
  WithLp.toLp 2 (M.mulVec w.ofLp)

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

/-- Cauchy-Schwarz in `ℂ²`: `|α a + β b|² ≤ (|α|² + |β|²)(|a|² + |b|²)`. -/
theorem norm_sq_add_le (α β a b : ℂ) :
    ‖α * a + β * b‖ ^ 2 ≤ (‖α‖ ^ 2 + ‖β‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le (α * a) (β * b)
  rw [norm_mul, norm_mul] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖α‖ * ‖b‖ - ‖β‖ * ‖a‖)]

/-- A row has `|M w| ≤ D ‖w‖` once the quadratic bound holds for every vector. -/
theorem norm_rowMap_le_of_sq {M : Matrix (Fin 1) (Fin 2) ℂ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ w0 w1 : ℂ, ‖M 0 0 * w0 + M 0 1 * w1‖ ^ 2 ≤ D ^ 2 * (‖w0‖ ^ 2 + ‖w1‖ ^ 2))
    (w : EuclideanSpace ℂ (Fin 2)) : ‖rowMap M w‖ ≤ D * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
  simpa [rowMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h (w.ofLp 0) (w.ofLp 1)

/-- `∑ c_j a_j = ((2c₂ + 3c₃)/5, 4c₁/5)`. -/
theorem witnessRow_combo (c : Fin 3 → ℂ) :
    ∑ j, c j • witnessRow j = !![(2 * c 1 + 3 * c 2) / 5, 4 * c 0 / 5] := by
  ext i k
  fin_cases i
  fin_cases k <;> simp [witnessRow, Fin.sum_univ_three] <;> ring

/-- The real inequality behind the contraction: `((2w + 3y)/5)² + (4u/5)² ≤ D²` when
`u + w ≤ D`, `y ≤ D` and `u, w, y ≥ 0`. -/
theorem real_witness {D u w y : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hy : 0 ≤ y) (huw : u + w ≤ D)
    (hyD : y ≤ D) : ((2 * w + 3 * y) / 5) ^ 2 + (4 * u / 5) ^ 2 ≤ D ^ 2 := by
  have h1 : 2 * w + 3 * y ≤ 5 * D - 2 * u := by linarith
  have h2 : (2 * w + 3 * y) ^ 2 ≤ (5 * D - 2 * u) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 0 ≤ u * (D - u) := mul_nonneg hu (by linarith)
  have e : (5 * D - 2 * u) ^ 2 + 16 * u ^ 2 = 25 * D ^ 2 - 20 * (u * (D - u)) := by ring
  have e2 : ((2 * w + 3 * y) / 5) ^ 2 + (4 * u / 5) ^ 2 =
      ((2 * w + 3 * y) ^ 2 + 16 * u ^ 2) / 25 := by
    ring
  rw [e2, div_le_iff₀ (by norm_num)]
  linarith

/-- **The row map is a contraction on the ball of `ℓ¹₂ ⊕∞ ℂ`.** If `|c₁| + |c₂| ≤ D` and
`|c₃| ≤ D`, then `|∑ c_j a_j w| ≤ D ‖w‖`. -/
theorem norm_rowMap_witness_le {c : Fin 3 → ℂ} {D : ℝ} (h01 : ‖c 0‖ + ‖c 1‖ ≤ D)
    (h2 : ‖c 2‖ ≤ D) (w : EuclideanSpace ℂ (Fin 2)) :
    ‖rowMap (∑ j, c j • witnessRow j) w‖ ≤ D * ‖w‖ := by
  have hD : 0 ≤ D := (norm_nonneg _).trans h2
  refine norm_rowMap_le_of_sq hD (fun w0 w1 => ?_) w
  rw [witnessRow_combo]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have hcs := norm_sq_add_le ((2 * c 1 + 3 * c 2) / 5) (4 * c 0 / 5) w0 w1
  have hα : ‖(2 * c 1 + 3 * c 2) / 5‖ ≤ (2 * ‖c 1‖ + 3 * ‖c 2‖) / 5 := by
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
  have hβ : ‖4 * c 0 / 5‖ = 4 * ‖c 0‖ / 5 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
  have hα2 : ‖(2 * c 1 + 3 * c 2) / 5‖ ^ 2 ≤ ((2 * ‖c 1‖ + 3 * ‖c 2‖) / 5) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hα 2
  have hr := real_witness (norm_nonneg (c 0)) (norm_nonneg (c 1)) (norm_nonneg (c 2)) h01 h2
  rw [hβ] at hcs
  have hsum : ‖(2 * c 1 + 3 * c 2) / 5‖ ^ 2 + (4 * ‖c 0‖ / 5) ^ 2 ≤ D ^ 2 := by linarith
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum (by positivity))

end TridiscTetrablockParrott.Tetra
