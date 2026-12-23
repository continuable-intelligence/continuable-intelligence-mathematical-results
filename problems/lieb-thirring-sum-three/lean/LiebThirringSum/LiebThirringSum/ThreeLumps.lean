import Mathlib

set_option autoImplicit false

/-!
# Three lumps: the rotation defect of a pair without an exchange term

For a real pair `(u₁, u₂)` the rotation by an angle with `c = cos θ`, `s = sin θ` keeps the density
`u₁² + u₂²` and the total kinetic energy; its quartic sum loses exactly
`2 ((c² - s²) u₁ u₂ - c s (u₁² - u₂²))²`, which equals `(ρ²/2) sin²(2(φ - θ))` in polar form.

* `rotation_quartic`: when `c² + s² = 1`,
  `(c a + s b)⁴ + (c b - s a)⁴ = (a² + b²)² - 2 ((c² - s²) a b - c s (a² - b²))²`.
* `triad_frame`: the unit directions `(1, 0)`, `(1/2, √3/2)`, `(-1/2, √3/2)` with weight `2/3`
  form a tight frame of the plane.
* `triad_rotation`: for every rotation the quartic sum over the three directions is `9/4`, three
  quarters of `Σₖ (aₖ² + bₖ²)² = 3`.
* `lump_exchange_zero`: where at most one lump `fₖ` (with gradient `Gₖ`) is nonzero, the current
  `u₁ ∇u₂ - u₂ ∇u₁` of `u₁ = Σ aₖ fₖ`, `u₂ = Σ bₖ fₖ` vanishes.

Three disjoint translates of one bump of mass `2/3` placed along the triad give an orthonormal pair
with zero exchange term whose rotation defect is a quarter of `∫ ρ²` for every angle.
-/

namespace LiebThirringSum

/-- The quartic sum of a rotated pair. -/
theorem rotation_quartic {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (a b : ℝ) :
    (c * a + s * b) ^ 4 + (c * b - s * a) ^ 4 =
      (a ^ 2 + b ^ 2) ^ 2 - 2 * ((c ^ 2 - s ^ 2) * a * b - c * s * (a ^ 2 - b ^ 2)) ^ 2 := by
  linear_combination (c ^ 2 + s ^ 2 + 1) * (a ^ 2 + b ^ 2) ^ 2 * h

/-- First coordinates of the triad. -/
noncomputable def triadX : Fin 3 → ℝ := ![1, 1 / 2, -1 / 2]

/-- Second coordinates of the triad. -/
noncomputable def triadY : Fin 3 → ℝ := ![0, √3 / 2, √3 / 2]

theorem triad_frame :
    (∑ k, 2 / 3 * triadX k ^ 2 = 1) ∧ (∑ k, 2 / 3 * triadY k ^ 2 = 1) ∧
      (∑ k, 2 / 3 * (triadX k * triadY k) = 0) := by
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_three, triadX, triadY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by norm_num, by linear_combination (1 / 3 : ℝ) * hr, by ring⟩

/-- Every rotation recovers exactly three quarters of the quartic mass of the triad. -/
theorem triad_rotation {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∑ k, ((c * triadX k + s * triadY k) ^ 4 + (c * triadY k - s * triadX k) ^ 4) = 9 / 4 := by
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Fin.sum_univ_three, triadX, triadY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination
    ((c ^ 2 + s ^ 2) ^ 2 * ((√3) ^ 2 + 5) / 8 -
        ((c ^ 2 - s ^ 2) ^ 2 + c ^ 2 * s ^ 2 * ((√3) ^ 2 + 1)) / 4) * hr +
      9 / 4 * (c ^ 2 + s ^ 2 + 1) * h

/-- Lumps carry no exchange current: at a point where only the lump `k` is nonzero,
`u₁ ∇u₂ - u₂ ∇u₁ = 0`. -/
theorem lump_exchange_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (a b f : Fin n → ℝ) (G : Fin n → E) (k : Fin n)
    (hf : ∀ i, i ≠ k → f i = 0) (hG : ∀ i, i ≠ k → G i = 0) :
    (∑ i, a i * f i) • (∑ i, b i • G i) - (∑ i, b i * f i) • (∑ i, a i • G i) = 0 := by
  rw [Finset.sum_eq_single k (fun i _ hi ↦ by rw [hf i hi, mul_zero]) (by simp),
    Finset.sum_eq_single k (fun i _ hi ↦ by rw [hG i hi, smul_zero]) (by simp),
    Finset.sum_eq_single k (fun i _ hi ↦ by rw [hf i hi, mul_zero]) (by simp),
    Finset.sum_eq_single k (fun i _ hi ↦ by rw [hG i hi, smul_zero]) (by simp),
    smul_smul, smul_smul, show a k * f k * b k = b k * f k * a k by ring, sub_self]

end LiebThirringSum
