import QutritSuperactivation.Statement

/-! The entropy of a sum of orthogonal rank-one operators. -/

set_option autoImplicit false

open Matrix Polynomial
open scoped ComplexOrder

namespace QutritSuperactivation

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The sum of `-λ log λ` over the real parts of the roots of a polynomial. -/
noncomputable def rootSum (p : ℂ[X]) : ℝ :=
  (p.roots.map fun z => Real.negMulLog z.re).sum

theorem entropy_eq_rootSum {M : Matrix m m ℂ} (h : M.IsHermitian) :
    entropy M = rootSum M.charpoly := by
  rw [entropy, dif_pos h, rootSum, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem rootSum_X_pow_mul (k : ℕ) {p : ℂ[X]} (hp : p ≠ 0) : rootSum (X ^ k * p) = rootSum p := by
  have h0 : (X ^ k * p : ℂ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hp
  rw [rootSum, rootSum, roots_mul h0, Multiset.map_add, Multiset.sum_add, roots_X_pow,
    Multiset.map_nsmul, Multiset.sum_nsmul]
  simp

theorem rootSum_diagonal (d : n → ℝ) :
    rootSum (diagonal fun i => (d i : ℂ)).charpoly = ∑ i, Real.negMulLog (d i) := by
  rw [charpoly_diagonal, rootSum, roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
    X_sub_C_ne_zero _)]
  simp [roots_X_sub_C, Multiset.bind_singleton]

/-- The nonzero spectra of `W W^*` and `W^* W` agree; if `W^* W` is diagonal, the entropy of
`W W^*` is read off its diagonal. -/
theorem entropy_mul_conjTranspose (W : Matrix m n ℂ) (d : n → ℝ)
    (h : Wᴴ * W = diagonal fun i => (d i : ℂ)) :
    entropy (W * Wᴴ) = ∑ i, Real.negMulLog (d i) := by
  rw [entropy_eq_rootSum (isHermitian_mul_conjTranspose_self W), ← rootSum_diagonal, ← h,
    ← rootSum_X_pow_mul (Fintype.card n) (charpoly_monic (W * Wᴴ)).ne_zero,
    charpoly_mul_comm', rootSum_X_pow_mul _ (charpoly_monic (Wᴴ * W)).ne_zero]

theorem entropy_diagonal (d : n → ℝ) :
    entropy (diagonal fun i => (d i : ℂ)) = ∑ i, Real.negMulLog (d i) := by
  rw [entropy_eq_rootSum, rootSum_diagonal]
  rw [isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

end QutritSuperactivation
