import CirculantCopositiveSix.YesK0

/-!
# The T-arc and its Horn-type identity

The T-arc is `T(t) = circ(1, -t, 2t² - 1, 3t - 4t³, 2t² - 1, -t)`, `t = cos θ ∈ [1/2, 1]`
(consecutive `4 × 4` principal blocks are Gram matrices of unit vectors at angles `k (π - θ)`).
Its endpoints `T(1) = circ(1, -1, 1, -1, 1, -1)` and `T(1/2) = circ(1, -1/2, -1/2, 1, -1/2, -1/2)`
are positive semidefinite. Whether `T(t) ∈ K_6^(1)` for `1/2 < t < 1` is not decided here (an open
question of the note); this file records exact algebra of the arc.

With `τₖ = ∑ⱼ T(t)ₖⱼ xⱼ²` and `κ = 2 (4t² - 1)(1 - t²)`:

* `arc_lam`: the eigenvalues of `T(t)` in factored form.
* `arc_zero_vec`: `T(t) e = κ δ₄` for `e = (1, 2t, 1, 0, 0, 0)` (so the zeros of the form fill the
  cones spanned by consecutive rotations of `e`).
* `arc_hornlike`: `κ² (∑ xᵢ²) Q_T = 4 (1 + t) (κ ∑ᵢ (xᵢ τᵢ)² + S(τ))`, where `S` is the squarefree
  cubic in `τ` whose coefficient on `τᵢ τⱼ τₖ` is the sum over the three pairs of
  `0, 1, 2t` for cyclic distance `1, 2, 3`. This is the analogue of the Horn identity
  (`weight_mul_horn` of the package `copositive-hierarchy-strictness`); the obstruction to
  `K^(1)` is the term `S(τ)`.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

namespace YesArc

open YesK0

/-- The T-arc. -/
noncomputable def arcT (t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  circ6 (-t) (2 * t ^ 2 - 1) (3 * t - 4 * t ^ 3)

/-- `κ = 2 (4t² - 1)(1 - t²)`. -/
def kap (t : ℝ) : ℝ := 2 * (4 * t ^ 2 - 1) * (1 - t ^ 2)

theorem arc_lam (t : ℝ) :
    lam0 (-t) (2 * t ^ 2 - 1) (3 * t - 4 * t ^ 3) = (1 - t) * (2 * t - 1) * (2 * t + 1) ∧
    lam1 (-t) (2 * t ^ 2 - 1) (3 * t - 4 * t ^ 3) = -2 * (1 - t) * (2 * t - 1) * (1 + t) ∧
    lam2 (-t) (2 * t ^ 2 - 1) (3 * t - 4 * t ^ 3) = 2 * (2 * t + 1) * (1 - t) * (1 + t) ∧
    lam3 (-t) (2 * t ^ 2 - 1) (3 * t - 4 * t ^ 3) = (1 + t) * (2 * t - 1) * (2 * t + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [lam0, lam1, lam2, lam3] <;> ring

/-- `T(t) (1, 2t, 1, 0, 0, 0) = κ δ₄`. -/
theorem arc_zero_vec (t : ℝ) :
    arcT t *ᵥ ![1, 2 * t, 1, 0, 0, 0] = ![0, 0, 0, 0, kap t, 0] := by
  ext i
  fin_cases i <;>
    simp [arcT, circ6_eq, kap, mulVec, dotProduct, Fin.sum_univ_six] <;> ring

/-- The rows `τₖ = ∑ⱼ T(t)ₖⱼ xⱼ²`. -/
noncomputable def tau (t : ℝ) (k : Fin 6) : MvPolynomial (Fin 6) ℝ :=
  ∑ j, C (arcT t k j) * X j ^ 2

/-- The squarefree cubic `S(τ)`: coefficient `1` on consecutive triples, `1 + 2t` on triples
with cyclic distances `1, 2, 3`, and `3` on `{0, 2, 4}` and `{1, 3, 5}`. -/
noncomputable def cubS (t : ℝ) : MvPolynomial (Fin 6) ℝ :=
  let τ := tau t
  (τ 0 * τ 1 * τ 2 + τ 1 * τ 2 * τ 3 + τ 2 * τ 3 * τ 4 + τ 3 * τ 4 * τ 5 + τ 4 * τ 5 * τ 0 +
      τ 5 * τ 0 * τ 1) +
    C (1 + 2 * t) * (τ 0 * τ 1 * τ 3 + τ 1 * τ 2 * τ 4 + τ 2 * τ 3 * τ 5 + τ 3 * τ 4 * τ 0 +
      τ 4 * τ 5 * τ 1 + τ 5 * τ 0 * τ 2 + τ 0 * τ 2 * τ 3 + τ 1 * τ 3 * τ 4 + τ 2 * τ 4 * τ 5 +
      τ 3 * τ 5 * τ 0 + τ 4 * τ 0 * τ 1 + τ 5 * τ 1 * τ 2) +
    C 3 * (τ 0 * τ 2 * τ 4 + τ 1 * τ 3 * τ 5)

/-- **Horn-type identity of the T-arc.** -/
theorem arc_hornlike (t : ℝ) :
    C (kap t ^ 2) * (sqNorm 6 * biquadratic (arcT t)) =
      C (4 * (1 + t) * kap t) * ∑ i, (X i * tau t i) ^ 2 + C (4 * (1 + t)) * cubS t := by
  apply MvPolynomial.funext
  intro x
  simp only [cubS, tau, sqNorm, biquadratic, arcT, circ6_eq, kap, Fin.sum_univ_six, map_add,
    map_mul, map_sub, map_pow, eval_C, eval_X, map_ofNat, map_neg, of_apply, cons_val',
    cons_val, cons_val_fin_one, cons_val_zero, cons_val_one, empty_val']
  ring

end YesArc

end CirculantCopositiveSix
