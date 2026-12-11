import ResetSpeedLimit.Main
import ResetSpeedLimit.Propagator

/-!
# The rotating frame

The propagator of an integrable Hermitian family is unitary, and in its frame the dynamics with a
Hamiltonian is the dynamics without it.
-/

set_option autoImplicit false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

namespace ResetSpeedLimit

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The conjugate transpose as a continuous real-linear map. -/
noncomputable def ctL : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X.conjTranspose
      map_add' := fun X Y => Matrix.conjTranspose_add X Y
      map_smul' := fun c X => by
        rw [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply] }

theorem ctL_apply (X : Matrix n n ℂ) : ctL X = X.conjTranspose := rfl

/-- Primitives of products of matrix curves. -/
theorem IsPrimitive.mul {T : ℝ} (hT : 0 ≤ T) {x X y Y : ℝ → Matrix n n ℂ}
    (h : IsPrimitive T x X) (h' : IsPrimitive T y Y) :
    IsPrimitive T (fun t => x t * Y t + X t * y t) fun t => X t * Y t :=
  h.bilin hT h' (ContinuousLinearMap.mul ℝ (Matrix n n ℂ))

/-- Primitives of conjugate transposes. -/
theorem IsPrimitive.ct {T : ℝ} {x X : ℝ → Matrix n n ℂ} (h : IsPrimitive T x X) :
    IsPrimitive T (fun t => (x t).conjTranspose) fun t => (X t).conjTranspose :=
  h.clm ctL

theorem ct_generator {H U : Matrix n n ℂ} (hH : H.IsHermitian) :
    ((-Complex.I • H) * U).conjTranspose = Complex.I • (U.conjTranspose * H) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hH.eq, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, mul_smul_comm]

/-- The propagator of a Hermitian family is unitary. -/
theorem propagator_unitary {T : ℝ} (hT : 0 ≤ T) {H U : ℝ → Matrix n n ℂ}
    (hH : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) (hU0 : U 0 = 1)
    (hU : IsPrimitive T (fun t => (-Complex.I • H t) * U t) U) :
    ∀ t ∈ Icc 0 T, (U t).conjTranspose * U t = 1 := by
  have p : IsPrimitive T (fun _ => 0) fun t => (U t).conjTranspose * U t := by
    refine (hU.ct.mul hT hU).congr hT ?_
    filter_upwards [hH] with t h ht
    rw [ct_generator (h ht), smul_mul_assoc, smul_mul_assoc, mul_smul_comm, neg_smul, mul_assoc,
      add_neg_cancel]
  intro t ht
  have := p.2 t ht
  simpa [hU0] using this

/-- From the laboratory frame to the rotating frame. -/
theorem frame_forward {T : ℝ} (hT : 0 ≤ T) {H U S r : ℝ → Matrix n n ℂ} {κ : ℝ → ℝ}
    (hH : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian)
    (hU : IsPrimitive T (fun t => (-Complex.I • H t) * U t) U)
    (hr : IsPrimitive T
      (fun s => -Complex.I • (H s * r s - r s * H s) + κ s • (S s - r s)) r) :
    IsPrimitive T (fun s => κ s • ((U s).conjTranspose * S s * U s -
        (U s).conjTranspose * r s * U s))
      fun s => (U s).conjTranspose * r s * U s := by
  refine ((hU.ct.mul hT hr).mul hT hU).congr hT ?_
  filter_upwards [hH] with t h ht
  rw [ct_generator (h ht)]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub,
    neg_smul, neg_mul, mul_neg, mul_assoc]
  abel

/-- From the rotating frame to the laboratory frame. -/
theorem frame_backward {T : ℝ} (hT : 0 ≤ T) {H U S r : ℝ → Matrix n n ℂ} {κ : ℝ → ℝ}
    (hH : ∀ t, (H t).IsHermitian)
    (hU : IsPrimitive T (fun t => (-Complex.I • H t) * U t) U)
    (hr : IsPrimitive T (fun s => κ s • (S s - r s)) r) :
    IsPrimitive T (fun s => -Complex.I • (H s * (U s * r s * (U s).conjTranspose) -
        U s * r s * (U s).conjTranspose * H s) +
          κ s • (U s * S s * (U s).conjTranspose - U s * r s * (U s).conjTranspose))
      fun s => U s * r s * (U s).conjTranspose := by
  refine ((hU.mul hT hr).mul hT hU.ct).congr hT (Eventually.of_forall fun t _ => ?_)
  rw [ct_generator (hH t)]
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub,
    neg_smul, neg_mul, mul_assoc]
  abel

/-- Conjugation of a positive trace-preserving map by a unitary. -/
theorem isPositiveTP_conj {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsPositiveTP Φ)
    {U : Matrix n n ℂ} (hU : U.conjTranspose * U = 1) :
    IsPositiveTP (LinearMap.mulLeft ℂ U.conjTranspose ∘ₗ LinearMap.mulRight ℂ U ∘ₗ Φ ∘ₗ
      LinearMap.mulLeft ℂ U ∘ₗ LinearMap.mulRight ℂ U.conjTranspose) := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  constructor
  · intro X hX
    have a := (hΦ.1 _ (hX.mul_mul_conjTranspose_same U)).conjTranspose_mul_mul_same U
    simpa [mul_assoc] using a
  · intro X
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc, Matrix.trace_mul_cycle, hU', one_mul, hΦ.2, ← mul_assoc,
      Matrix.trace_mul_cycle, hU, one_mul]

/-- Unitary conjugation of a state. -/
theorem isState_conj {X U : Matrix n n ℂ} (hX : IsState X) (hU : U.conjTranspose * U = 1) :
    IsState (U * X * U.conjTranspose) :=
  ⟨hX.1.mul_mul_conjTranspose_same U, by
    rw [Matrix.trace_mul_cycle, hU, one_mul, hX.2]⟩

/-- Every unitary matrix is reached by a constant Hermitian generator in time `T > 0`. The
computation is adapted from Mathlib's `expUnitary_argSelfAdjoint` (Apache 2.0). -/
theorem exists_generator {W : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ)) {T : ℝ}
    (hT : 0 < T) : ∃ H : Matrix n n ℂ, H.IsHermitian ∧
      NormedSpace.exp (T • (-Complex.I • H)) = W := by
  let B : Matrix n n ℂ := cfc (fun z : ℂ => (z.arg : ℂ)) W
  have hB : IsSelfAdjoint B := IsSelfAdjoint.cfc_arg W
  have hc : ContinuousOn (fun z : ℂ => (z.arg : ℂ)) (spectrum ℂ W) :=
    (Matrix.finite_spectrum W).continuousOn _
  have : IsStarNormal W := ⟨by
    rw [commute_iff_eq, (Unitary.mem_iff.1 hW).1, (Unitary.mem_iff.1 hW).2]⟩
  have e : NormedSpace.exp (Complex.I • B) = W := by
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ W]
    refine cfc_congr fun y hy => ?_
    have h1 : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary hW hy
    have h2 : Complex.I * y.arg = Complex.log y :=
      Complex.ext (by simp [Complex.log_re, h1]) (by simp [Complex.log_im])
    have y0 : y ≠ 0 := by rintro rfl; simp at h1
    simpa [← Complex.exp_eq_exp_ℂ, h2] using Complex.exp_log y0
  refine ⟨-(T⁻¹ • B), (hB.isHermitian.smul (star_trivial _)).neg, ?_⟩
  rw [← e]
  congr 1
  rw [smul_neg, neg_smul, neg_neg, smul_comm, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]

/-- The propagator of a constant Hermitian generator. -/
theorem isPrimitive_exp (T : ℝ) (a : Matrix n n ℂ) :
    IsPrimitive T (fun t : ℝ => a * NormedSpace.exp (t • a)) fun t => NormedSpace.exp (t • a) := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • a))
      (a * NormedSpace.exp (t • a)) t := fun t => hasDerivAt_exp_smul_const' a t
  have c : Continuous fun t : ℝ => NormedSpace.exp (t • a) :=
    continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have i : ∀ t, IntervalIntegrable (fun t : ℝ => a * NormedSpace.exp (t • a)) volume 0 t :=
    fun t => (continuous_const.mul c).intervalIntegrable _ _
  refine ⟨i T, fun t _ => ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (i t)]
  abel

end ResetSpeedLimit
