import SectorThree.Data
import SectorThree.Phi
import SectorThree.Sector

/-! # The main theorem -/

set_option autoImplicit false

namespace SectorThree

open Matrix Polynomial Real
open scoped ComplexConjugate

/-- The cast of Gaussian integers. -/
noncomputable abbrev toC : GaussianInt →+* ℂ := GaussianInt.toComplex

/-- The matrix `A`. -/
noncomputable def Ac : Matrix (Fin 3) (Fin 3) ℂ := ((1 : ℂ) / 10 ^ 8) • Mz.map toC

/-- The first zero, in the variable `z^8`. -/
noncomputable def g1 : ℂ := toC ⟨244, -191⟩ / 100

/-- The second zero. -/
noncomputable def g2 : ℂ := toC ⟨31, -24⟩ / 100

/-- The numerator `(z^8 - g₁)(z^8 - g₂)`. -/
noncomputable def pA : ℂ[X] := (X ^ 8 - C g1) * (X ^ 8 - C g2)

/-- The denominator `(z^8 + conj g₁)(z^8 + conj g₂)`. -/
noncomputable def qA : ℂ[X] := (X ^ 8 + C (conj g1)) * (X ^ 8 + C (conj g2))

theorem toC_mk (a b : ℤ) : toC ⟨a, b⟩ = a + b * Complex.I := GaussianInt.toComplex_def' a b

theorem Ac_pow : Ac ^ 8 = ((1 : ℂ) / 10 ^ 64) • M8z.map toC := by
  rw [Ac, _root_.smul_pow, ← Mz_pow, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    map_pow]
  norm_num

theorem lin_map (g : GaussianInt) : (lin g).map toC =
    diagonal (fun _ => (100 : ℂ)) * M8z.map toC - diagonal (fun _ => toC g * 10 ^ 64) := by
  rw [lin, ← RingHom.mapMatrix_apply, map_sub, map_mul, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _),
    Matrix.diagonal_map (map_zero _)]
  simp only [map_mul, map_pow, map_ofNat]

theorem factor (g : GaussianInt) : Ac ^ 8 - diagonal (fun _ => toC g / 100) =
    ((1 : ℂ) / (100 * 10 ^ 64)) • (lin g).map toC := by
  rw [lin_map, Ac_pow]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs with h
  · field_simp
  · field_simp
    ring

theorem aeval_pA : aeval Ac pA = ((1 : ℂ) / (100 * 10 ^ 64)) ^ 2 • Pz.map toC := by
  have e : ∀ g : ℂ, algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) g = diagonal fun _ => g := by
    intro g
    rw [Matrix.algebraMap_eq_diagonal]
    rfl
  rw [pA, map_mul, map_sub, map_sub, aeval_X_pow, aeval_C, aeval_C, e, e, g1, g2, factor,
    factor, smul_mul_smul_comm, ← sq, Pz, Matrix.map_mul]

theorem conj_g1 : conj g1 = -(toC ⟨-244, -191⟩ / 100) := by
  simp only [g1, toC_mk, map_div₀, map_add, map_mul, Complex.conj_I,
    map_intCast, map_ofNat]
  push_cast
  ring

theorem conj_g2 : conj g2 = -(toC ⟨-31, -24⟩ / 100) := by
  simp only [g2, toC_mk, map_div₀, map_add, map_mul, Complex.conj_I,
    map_intCast, map_ofNat]
  push_cast
  ring

theorem aeval_qA : aeval Ac qA = ((1 : ℂ) / (100 * 10 ^ 64)) ^ 2 • Qz.map toC := by
  have e : ∀ g : ℂ, algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) g = diagonal fun _ => g := by
    intro g
    rw [Matrix.algebraMap_eq_diagonal]
    rfl
  have hq : qA = (X ^ 8 - C (toC ⟨-244, -191⟩ / 100)) * (X ^ 8 - C (toC ⟨-31, -24⟩ / 100)) := by
    rw [qA, conj_g1, conj_g2, map_neg, map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [hq, map_mul, map_sub, map_sub, aeval_X_pow, aeval_C, aeval_C, e, e, factor, factor,
    smul_mul_smul_comm, ← sq, Qz, Matrix.map_mul]

/-! ### The numerical range -/

theorem toC_star (z : GaussianInt) : toC (star z) = star (toC z) := GaussianInt.toComplex_star z

theorem Bc_herm : (Bz.map toC)ᴴ = Bz.map toC := by
  rw [← Matrix.conjTranspose_map _ (fun z => toC_star z), Bz_herm]

theorem numRange_Ac : numRange Ac ⊆ sector (π / 16) := by
  rintro z ⟨x, -, rfl⟩
  have hM : Mz.map toC = Bz.map toC * diagonal (fun k => toC (ez k)) * Bz.map toC := by
    rw [Mz, ← RingHom.mapMatrix_apply, map_mul, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  set y := Bz.map toC *ᵥ x with hy
  have h1 : star x ⬝ᵥ (Ac *ᵥ x) =
      (1 / 10 ^ 8 : ℂ) * ∑ k, toC (ez k) * (Complex.normSq (y k) : ℂ) := by
    rw [Ac, Matrix.smul_mulVec, dotProduct_smul, hM, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Bc_herm, ← Matrix.star_mulVec,
      Bc_herm, ← hy, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.normSq_eq_conj_mul_self,
      RCLike.star_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  have n0 := Complex.normSq_nonneg (y 0)
  have n1 := Complex.normSq_nonneg (y 1)
  have n2 := Complex.normSq_nonneg (y 2)
  have hr : (1 / 10 ^ 8 : ℂ) = ((1 / 10 ^ 8 : ℝ) : ℂ) := by push_cast; ring
  have hre : ((1 / 10 ^ 8 : ℂ) * ∑ k, toC (ez k) * (Complex.normSq (y k) : ℂ)).re =
      (Complex.normSq (y 0) + Complex.normSq (y 1) + Complex.normSq (y 2)) / 10 ^ 4 := by
    rw [hr, Complex.re_ofReal_mul]
    simp [Fin.sum_univ_three, ez, toC_mk, Complex.mul_re]
    ring
  have him : ((1 / 10 ^ 8 : ℂ) * ∑ k, toC (ez k) * (Complex.normSq (y k) : ℂ)).im =
      1989 * (Complex.normSq (y 0) - Complex.normSq (y 1) - Complex.normSq (y 2)) / 10 ^ 8 := by
    rw [hr, Complex.im_ofReal_mul]
    simp [Fin.sum_univ_three, ez, toC_mk, Complex.mul_im]
    ring
  refine mem_sector_of (by rw [hre]; positivity) ?_
  rw [hre, him, abs_le]
  constructor <;> linarith

/-! ### The rational function -/

theorem eval_pA (z : ℂ) : pA.eval z = (z ^ 8 - g1) * (z ^ 8 - g2) := by
  simp [pA]

theorem eval_qA (z : ℂ) : qA.eval z = (z ^ 8 + conj g1) * (z ^ 8 + conj g2) := by
  simp [qA]

theorem g1_re : g1.re = 244 / 100 := by simp [g1, toC_mk]

theorem g2_re : g2.re = 31 / 100 := by simp [g2, toC_mk]

theorem pq_bound : ∀ z ∈ sector (π / 16), qA.eval z ≠ 0 ∧ ‖pA.eval z‖ ≤ ‖qA.eval z‖ := by
  intro z hz
  have h8 := re_pow_eight_nonneg hz
  have r1 : 0 < g1.re := by rw [g1_re]; norm_num
  have r2 : 0 < g2.re := by rw [g2_re]; norm_num
  rw [eval_pA, eval_qA, norm_mul, norm_mul]
  exact ⟨mul_ne_zero (add_conj_ne_zero h8 r1) (add_conj_ne_zero h8 r2),
    mul_le_mul (norm_sub_le_norm_add h8 r1.le) (norm_sub_le_norm_add h8 r2.le) (norm_nonneg _)
      (norm_nonneg _)⟩

theorem isUnit_qA : IsUnit (aeval Ac qA) := by
  rw [aeval_qA, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  refine mul_ne_zero (by norm_num) ?_
  rw [Ne, GaussianInt.toComplex_eq_zero]
  exact det_Qz

/-! ### Norms -/

theorem l2_smul (c : ℂ) (u : Fin 3 → ℂ) : l2 (c • u) = ‖c‖ * l2 u := by
  simp only [l2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem norm_toC_sq (z : GaussianInt) : ‖toC z‖ ^ 2 = (z.norm : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, GaussianInt.toComplex_def₂, Complex.normSq_mk,
    Zsqrtd.norm_def]
  push_cast
  ring

theorem l2_cast (v : Fin 3 → GaussianInt) : l2 (fun i => toC (v i)) = √(nrm v : ℝ) := by
  rw [l2, Fin.sum_univ_three, norm_toC_sq, norm_toC_sq, norm_toC_sq, nrm]
  push_cast
  rfl

theorem mulVec_cast (M : Matrix (Fin 3) (Fin 3) GaussianInt) (v : Fin 3 → GaussianInt) :
    M.map toC *ᵥ (fun i => toC (v i)) = fun i => toC ((M *ᵥ v) i) := by
  funext i
  rw [RingHom.map_mulVec]
  rfl

/-- The comparison of the square roots. -/
theorem real_key {nQ nP : ℤ} (h : 197 ^ 2 * nQ < 125 ^ 2 * nP) (h0 : 0 < nQ) :
    (197 / 125 : ℝ) * √(nQ : ℝ) < √(nP : ℝ) ∧ 0 < √(nQ : ℝ) := by
  have hQ : (0 : ℝ) < nQ := by exact_mod_cast h0
  have h' : ((197 ^ 2 * nQ : ℤ) : ℝ) < ((125 ^ 2 * nP : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hkey : (197 / 125 : ℝ) ^ 2 * nQ < nP := by nlinarith
  refine ⟨?_, Real.sqrt_pos.2 hQ⟩
  rw [show (197 / 125 : ℝ) * √(nQ : ℝ) = √((197 / 125 : ℝ) ^ 2 * nQ) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by positivity) hkey

/-- **The main theorem.** -/
theorem main : Statement := by
  refine ⟨phi_bddAbove, Ac, pA, qA, numRange_Ac, pq_bound, isUnit_qA, ?_⟩
  set w : Fin 3 → ℂ := fun i => toC (wz i)
  set c : ℂ := ((1 : ℂ) / (100 * 10 ^ 64)) ^ 2 with hc_def
  have hc : 0 < ‖c‖ := norm_pos_iff.2 (by rw [hc_def]; norm_num)
  have hx : aeval Ac qA *ᵥ w = c • fun i => toC ((Qz *ᵥ wz) i) := by
    rw [aeval_qA, Matrix.smul_mulVec, mulVec_cast]
  have hy : (aeval Ac pA * (aeval Ac qA)⁻¹) *ᵥ (aeval Ac qA *ᵥ w) =
      c • fun i => toC ((Pz *ᵥ wz) i) := by
    rw [Matrix.mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 isUnit_qA), mul_one, aeval_pA,
      Matrix.smul_mulVec, mulVec_cast]
  have hlx : l2 (aeval Ac qA *ᵥ w) = ‖c‖ * √(nrm (Qz *ᵥ wz) : ℝ) := by
    rw [hx, l2_smul, l2_cast]
  have hly : l2 ((aeval Ac pA * (aeval Ac qA)⁻¹) *ᵥ (aeval Ac qA *ᵥ w)) =
      ‖c‖ * √(nrm (Pz *ᵥ wz) : ℝ) := by
    rw [hy, l2_smul, l2_cast]
  obtain ⟨hs, hsq⟩ := real_key key_ineq nrm_pos
  refine ⟨aeval Ac qA *ᵥ w, ?_, ?_⟩
  · intro h0
    have := hlx
    rw [h0] at this
    have hl0 : l2 (0 : Fin 3 → ℂ) = 0 := by simp [l2]
    rw [hl0] at this
    have : 0 < ‖c‖ * √(nrm (Qz *ᵥ wz) : ℝ) := mul_pos hc hsq
    linarith
  · rw [hlx, hly]
    have hS := sSup_phi_le
    have h1 : sSup (phi (π / 16) '' Set.Ioi 0) * (‖c‖ * √(nrm (Qz *ᵥ wz) : ℝ)) ≤
        197 / 125 * (‖c‖ * √(nrm (Qz *ᵥ wz) : ℝ)) :=
      mul_le_mul_of_nonneg_right hS (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    have h2 : 197 / 125 * (‖c‖ * √(nrm (Qz *ᵥ wz) : ℝ)) < ‖c‖ * √(nrm (Pz *ᵥ wz) : ℝ) := by
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hs hc
    linarith

end SectorThree
