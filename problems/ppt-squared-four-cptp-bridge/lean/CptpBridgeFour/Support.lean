import CptpBridgeFour.Statement
import CptpBridgeFour.Psd

/-!
# A linear map through its Choi matrix; the support lemma
-/

set_option autoImplicit false

namespace CptpBridgeFour

open Matrix
open scoped ComplexOrder

/-- `Φ` in terms of its Choi matrix. -/
theorem map_apply_choi (Φ : Mat →ₗ[ℂ] Mat) (Z : Mat) (k l : Fin 4) :
    Φ Z k l = ∑ i, ∑ j, Z i j * choi Φ (i, k) (j, l) := by
  have hZ : Z = ∑ i, ∑ j, Z i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    simp
  conv_lhs => rw [hZ]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choi,
    Matrix.of_apply]

/-- The matrix `A = Φ*(1)` of the trace functional: `tr (Φ Z) = tr (A Z)`. -/
def traceMat (Φ : Mat →ₗ[ℂ] Mat) : Mat :=
  Matrix.of fun i j => ∑ k, choi Φ (j, k) (i, k)

theorem trace_map (Φ : Mat →ₗ[ℂ] Mat) (Z : Mat) : (Φ Z).trace = (traceMat Φ * Z).trace := by
  simp only [Matrix.trace, Matrix.diag, map_apply_choi, Matrix.mul_apply, traceMat,
    Matrix.of_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The test vector `g u k = conj u ⊗ e_k`. -/
def testVec (u : Fin 4 → ℂ) (k : Fin 4) : Fin 4 × Fin 4 → ℂ :=
  fun x => if x.2 = k then star (u x.1) else 0

theorem choi_mulVec_testVec (Φ : Mat →ₗ[ℂ] Mat) (u : Fin 4 → ℂ) (k : Fin 4) (x : Fin 4 × Fin 4) :
    (choi Φ *ᵥ testVec u k) x = ∑ j, choi Φ x (j, k) * star (u j) := by
  simp only [Matrix.mulVec, dotProduct, testVec, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem star_testVec (u : Fin 4 → ℂ) (k : Fin 4) (x : Fin 4 × Fin 4) :
    star (testVec u k x) = if x.2 = k then u x.1 else 0 := by
  unfold testVec
  split_ifs <;> simp

theorem quad_traceMat (Φ : Mat →ₗ[ℂ] Mat) (u : Fin 4 → ℂ) :
    star u ⬝ᵥ (traceMat Φ *ᵥ u) = ∑ k, star (testVec u k) ⬝ᵥ (choi Φ *ᵥ testVec u k) := by
  simp only [dotProduct, choi_mulVec_testVec, Pi.star_apply, star_testVec]
  simp only [Matrix.mulVec, dotProduct, traceMat, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem traceMat_isHermitian (Φ : Mat →ₗ[ℂ] Mat) (hC : (choi Φ).PosSemidef) :
    (traceMat Φ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, traceMat, Matrix.of_apply, star_sum]
  exact Finset.sum_congr rfl fun k _ => (psd_symm hC (i, k) (j, k)).symm

/-- `A = Φ*(1)` is positive semidefinite when `Φ` is completely positive. -/
theorem traceMat_posSemidef (Φ : Mat →ₗ[ℂ] Mat) (hC : (choi Φ).PosSemidef) :
    (traceMat Φ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (traceMat_isHermitian Φ hC) fun u => by
    rw [quad_traceMat]
    exact Finset.sum_nonneg fun k _ => hC.dotProduct_mulVec_nonneg _

/-- The support lemma: a vector in the kernel of `A = Φ*(1)` is killed by the Choi matrix. -/
theorem choi_kernel_right (Φ : Mat →ₗ[ℂ] Mat) (hC : (choi Φ).PosSemidef) (u : Fin 4 → ℂ)
    (hu : traceMat Φ *ᵥ u = 0) (k : Fin 4) (x : Fin 4 × Fin 4) :
    ∑ j, choi Φ x (j, k) * star (u j) = 0 := by
  have h0 : ∑ k, star (testVec u k) ⬝ᵥ (choi Φ *ᵥ testVec u k) = 0 := by
    rw [← quad_traceMat, hu, dotProduct_zero]
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    hC.dotProduct_mulVec_nonneg (testVec u k)).1 h0 k (Finset.mem_univ k)
  have h1 := (hC.dotProduct_mulVec_zero_iff _).1 hk
  rw [← choi_mulVec_testVec, h1]
  rfl

theorem choi_kernel_left (Φ : Mat →ₗ[ℂ] Mat) (hC : (choi Φ).PosSemidef) (u : Fin 4 → ℂ)
    (hu : traceMat Φ *ᵥ u = 0) (k : Fin 4) (y : Fin 4 × Fin 4) :
    ∑ i, u i * choi Φ (i, k) y = 0 := by
  have h := congrArg star (choi_kernel_right Φ hC u hu k y)
  rw [star_sum, star_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, star_star, psd_symm hC (i, k) y, star_star]

/-- `Φ` kills `U diag(q) W` when the columns of `U` with `q ≠ 0` lie in the kernel of `Φ*(1)`. -/
theorem map_kernel_left (Φ : Mat →ₗ[ℂ] Mat) (hC : (choi Φ).PosSemidef) (U : Mat)
    (q : Fin 4 → ℂ) (hq : ∀ s, q s ≠ 0 → traceMat Φ *ᵥ (fun i => U i s) = 0) (W : Mat) :
    Φ (U * Matrix.diagonal q * W) = 0 := by
  ext k l
  rw [map_apply_choi, Matrix.zero_apply, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : q s = 0
  · simp [hs]
  · have h := choi_kernel_left Φ hC _ (hq s hs) k (j, l)
    rw [← mul_zero (q s * W s j), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- `Φ` kills `W diag(q) Uᴴ` under the same condition. -/
theorem map_kernel_right (Φ : Mat →ₗ[ℂ] Mat) (hC : (choi Φ).PosSemidef) (U : Mat)
    (q : Fin 4 → ℂ) (hq : ∀ s, q s ≠ 0 → traceMat Φ *ᵥ (fun i => U i s) = 0) (W : Mat) :
    Φ (W * Matrix.diagonal q * Uᴴ) = 0 := by
  ext k l
  rw [map_apply_choi, Matrix.zero_apply, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : q s = 0
  · simp [hs]
  · have h := choi_kernel_right Φ hC _ (hq s hs) l (i, k)
    rw [← mul_zero (W i s * q s), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end CptpBridgeFour
