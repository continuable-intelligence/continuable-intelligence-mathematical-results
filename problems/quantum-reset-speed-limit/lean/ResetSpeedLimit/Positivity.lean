import ResetSpeedLimit.Statement
import ResetSpeedLimit.Primitive

/-!
# Trajectories stay above the decayed initial state

The quadratic form of a trajectory satisfies a scalar equation with a nonnegative source, hence
decays at most as `e^{-∫κ}`. For positive trace-preserving maps the trajectory stays positive
semidefinite; the argument halves a lower bound weighted by `e^{2dK}` and uses no measurability of
the family of maps.
-/

set_option autoImplicit false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

namespace ResetSpeedLimit

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### The quadratic form -/

/-- The quadratic form `X ↦ Re ⟨v, X v⟩`. -/
noncomputable def quad (v : n → ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (dotProduct (star v) (X.mulVec v)).re
      map_add' := fun X Y => by simp [Matrix.add_mulVec]
      map_smul' := fun c X => by simp [Matrix.smul_mulVec] }

theorem quad_apply (v : n → ℂ) (X : Matrix n n ℂ) :
    quad v X = (dotProduct (star v) (X.mulVec v)).re := rfl

theorem quad_nonneg {X : Matrix n n ℂ} (hX : X.PosSemidef) (v : n → ℂ) : 0 ≤ quad v X :=
  (Complex.le_def.1 (hX.dotProduct_mulVec_nonneg v)).1

/-- A Hermitian matrix with nonnegative quadratic form is positive semidefinite. -/
theorem posSemidef_of_quad {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (h : ∀ v, 0 ≤ quad v X) : X.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX fun v => ?_
  refine Complex.le_def.2 ⟨h v, ?_⟩
  exact (hX.im_star_dotProduct_mulVec_self v).symm

/-- The squared norm of a vector. -/
noncomputable def sqNorm (v : n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem sqNorm_nonneg (v : n → ℂ) : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem quad_one (v : n → ℂ) : quad v 1 = sqNorm v := by
  rw [quad_apply, Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- A positive semidefinite matrix is bounded by its trace. -/
theorem quad_le_trace {X : Matrix n n ℂ} (hX : X.PosSemidef) (v : n → ℂ) :
    quad v X ≤ X.trace.re * sqNorm v := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hX.nonneg
  have h1 : quad v (star B * B) = sqNorm (B.mulVec v) := by
    rw [← quad_one, quad_apply, quad_apply, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.star_eq_conjTranspose, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  have h2 : (star B * B).trace.re = ∑ k, ∑ j, ‖B k j‖ ^ 2 := by
    rw [Finset.sum_comm, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : ‖B.mulVec v k‖ ≤ ∑ j, ‖B k j‖ * ‖v j‖ := by
    rw [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul_le _ _))
  calc ‖B.mulVec v k‖ ^ 2 ≤ (∑ j, ‖B k j‖ * ‖v j‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-! ### The scalar equation -/

theorem IsRate.primitive {κ : ℝ → ℝ} {T : ℝ} (h : IsRate κ T) :
    IsPrimitive T κ fun t => ∫ s in (0 : ℝ)..t, κ s := ⟨h.1, fun t _ => by simp⟩

/-- A scalar equation with nonnegative source decays at most at its rate. -/
theorem scalar_decay {T : ℝ} (hT : 0 ≤ T) {κ f g : ℝ → ℝ} (hκ : IsRate κ T)
    (hf : IsPrimitive T (fun s => κ s * (g s - f s)) f) (hg : ∀ᵐ t, t ∈ Icc 0 T → 0 ≤ g t) :
    ∀ t ∈ Icc 0 T, Real.exp (-∫ s in (0 : ℝ)..t, κ s) * f 0 ≤ f t := by
  intro t ht
  have e := (hκ.primitive.exp hT).bilin hT hf (ContinuousLinearMap.mul ℝ ℝ)
  have h := e.2 t ht
  have i : 0 ≤ ∫ s in (0 : ℝ)..t,
      (ContinuousLinearMap.mul ℝ ℝ (Real.exp (∫ u in (0 : ℝ)..s, κ u) * κ s) (f s) +
        ContinuousLinearMap.mul ℝ ℝ (Real.exp (∫ u in (0 : ℝ)..s, κ u))
          (κ s * (g s - f s))) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hκ.2, hg] with s h1 h2 hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [ContinuousLinearMap.mul_apply', Pi.zero_apply]
    have : 0 ≤ Real.exp (∫ u in (0 : ℝ)..s, κ u) * (κ s * g s) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (h1 hs') (h2 hs'))
    linarith
  simp only [ContinuousLinearMap.mul_apply', intervalIntegral.integral_same, Real.exp_zero,
    one_mul] at h i
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), h]
  linarith

/-! ### Trajectories with a positive source -/

theorem isTrajectory_iff {κ : ℝ → ℝ} {S : ℝ → Matrix n n ℂ} {T : ℝ}
    {ρ : Matrix n n ℂ} {r : ℝ → Matrix n n ℂ} (hT : 0 ≤ T) :
    IsTrajectory κ S T ρ r ↔ IsPrimitive T (fun s => κ s • (S s - r s)) r ∧ r 0 = ρ := by
  constructor
  · intro h
    have h0 : r 0 = ρ := by simpa using h.2 0 ⟨le_rfl, hT⟩
    exact ⟨⟨h.1, fun t ht => by rw [h0]; exact h.2 t ht⟩, h0⟩
  · rintro ⟨h, rfl⟩
    exact h

/-- The quadratic form along a trajectory with positive semidefinite source. -/
theorem quad_decay {T : ℝ} (hT : 0 ≤ T) {κ : ℝ → ℝ} {S r : ℝ → Matrix n n ℂ} (hκ : IsRate κ T)
    (hr : IsPrimitive T (fun s => κ s • (S s - r s)) r)
    (hS : ∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) (v : n → ℂ) :
    ∀ t ∈ Icc 0 T, Real.exp (-∫ s in (0 : ℝ)..t, κ s) * quad v (r 0) ≤ quad v (r t) := by
  refine scalar_decay (f := fun t => quad v (r t)) (g := fun s => quad v (S s)) hT hκ ?_ ?_
  · simpa using hr.clm (quad v)
  · filter_upwards [hS] with t h ht
    exact quad_nonneg (h ht) v

/-! ### Positive trace-preserving maps -/

theorem IsPositiveTP.map_conjTranspose {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : IsPositiveTP Φ) (X : Matrix n n ℂ) :
    Φ X.conjTranspose = (Φ X).conjTranspose := by
  obtain ⟨y, hy, -, e⟩ := CStarAlgebra.exists_sum_four_nonneg X
  have hs : ∀ i, (y i).conjTranspose = y i := fun i => (Matrix.nonneg_iff_posSemidef.1 (hy i)).1
  have hs' : ∀ i, (Φ (y i)).conjTranspose = Φ (y i) := fun i =>
    (h.1 _ (Matrix.nonneg_iff_posSemidef.1 (hy i))).1
  rw [e]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, map_sum, map_smul, hs, hs']

/-- One halving of the weighted lower bound. -/
theorem halve_bound {T : ℝ} (hT : 0 ≤ T) {κ : ℝ → ℝ} (hκ : IsRate κ T)
    {Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {r : ℝ → Matrix n n ℂ}
    (hΦ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
    (hr : IsPrimitive T (fun s => κ s • (Φ s (r s) - r s)) r)
    (hh : ∀ t ∈ Icc 0 T, (r t).IsHermitian)
    (h0 : (r 0).PosSemidef) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 T, ∀ v, -(M * Real.exp (2 * Fintype.card n * ∫ s in (0 : ℝ)..t, κ s) *
      sqNorm v) ≤ quad v (r t)) :
    ∀ t ∈ Icc 0 T, ∀ v, -(M / 2 * Real.exp (2 * Fintype.card n * ∫ s in (0 : ℝ)..t, κ s) *
      sqNorm v) ≤ quad v (r t) := by
  intro t ht v
  set c : ℝ := 2 * Fintype.card n with hc
  set K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, κ s with hK
  set a : ℝ := M / 2 * sqNorm v with ha
  have pK : IsPrimitive T (fun t => c * κ t) fun t => c * K t := by
    simpa using hκ.primitive.clm (ContinuousLinearMap.mul ℝ ℝ c)
  have pE := (pK.exp hT).clm (ContinuousLinearMap.mul ℝ ℝ a)
  have pq := hr.clm (quad v)
  have p := pq.add pE
  have d := scalar_decay (κ := κ) (f := fun t => quad v (r t) + a * Real.exp (c * K t))
    (g := fun s => quad v (Φ s (r s)) + a * (c + 1) * Real.exp (c * K s)) hT hκ ?_ ?_ t ht
  · have z : 0 ≤ quad v (r 0) + a * Real.exp (c * K 0) :=
      add_nonneg (quad_nonneg h0 v) (mul_nonneg (mul_nonneg (by linarith) (sqNorm_nonneg v))
        (Real.exp_pos _).le)
    have := (mul_nonneg (Real.exp_pos (-K t)).le z).trans d
    have e : M / 2 * Real.exp (c * K t) * sqNorm v = a * Real.exp (c * K t) := by
      rw [ha]; ring
    rw [e]
    linarith
  · refine p.congr hT (Eventually.of_forall fun s _ => ?_)
    simp only [map_smul, map_sub, ContinuousLinearMap.mul_apply', smul_eq_mul]
    ring
  · filter_upwards [hΦ] with s hs hsT
    have P := hs hsT
    set m : ℝ := M * Real.exp (c * K s) with hm
    have m0 : 0 ≤ m := mul_nonneg hM (Real.exp_pos _).le
    have A : (r s + (m : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
      refine posSemidef_of_quad ?_ fun w => ?_
      · refine (hh s hsT).add ?_
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp
      · have := hb s hsT w
        rw [map_add, Complex.coe_smul, map_smul, quad_one, smul_eq_mul]
        linarith
    have B := quad_nonneg (P.1 _ A) v
    rw [map_add, map_smul, map_add, Complex.coe_smul, map_smul, smul_eq_mul] at B
    have C := quad_le_trace (P.1 1 Matrix.PosSemidef.one) v
    rw [P.2, Matrix.trace_one, Complex.natCast_re] at C
    have D := mul_le_mul_of_nonneg_left C m0
    have F : a * (c + 1) * Real.exp (c * K s) = m * (Fintype.card n * sqNorm v) +
        a * Real.exp (c * K s) := by
      rw [ha, hm, hc]; ring
    have G : 0 ≤ a * Real.exp (c * K s) :=
      mul_nonneg (mul_nonneg (by linarith) (sqNorm_nonneg v)) (Real.exp_pos _).le
    linarith

/-- Hermitian trajectories of positive trace-preserving maps stay positive semidefinite. -/
theorem posSemidef_of_hermitian {T : ℝ} (hT : 0 ≤ T) {κ : ℝ → ℝ} (hκ : IsRate κ T)
    {Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {r : ℝ → Matrix n n ℂ}
    (hΦ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
    (hr : IsPrimitive T (fun s => κ s • (Φ s (r s) - r s)) r)
    (hh : ∀ t ∈ Icc 0 T, (r t).IsHermitian)
    (h0 : (r 0).PosSemidef) : ∀ t ∈ Icc 0 T, (r t).PosSemidef := by
  set c : ℝ := 2 * Fintype.card n with hc
  set K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, κ s with hK
  have start : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ v,
      -(M * Real.exp (c * K t) * sqNorm v) ≤ quad v (r t) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hr.continuousOn hT)
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
    refine ⟨M, M0, fun t ht v => ?_⟩
    have K0 : 0 ≤ K t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [hκ.2] with s h1 hs
      exact h1 ⟨hs.1, hs.2.trans ht.2⟩
    have e1 : 1 ≤ Real.exp (c * K t) := Real.one_le_exp (by positivity)
    have q := quad_nonneg (Matrix.le_iff.1
      (IsSelfAdjoint.neg_algebraMap_norm_le_self (hh t ht).isSelfAdjoint)) v
    rw [sub_neg_eq_add, Algebra.algebraMap_eq_smul_one, map_add, map_smul, quad_one,
      smul_eq_mul] at q
    have n0 := sqNorm_nonneg v
    have b1 : ‖r t‖ * sqNorm v ≤ M * Real.exp (c * K t) * sqNorm v :=
      mul_le_mul_of_nonneg_right ((hM t ht).trans (le_mul_of_one_le_right M0 e1)) n0
    linarith
  obtain ⟨M, hM, hb⟩ := start
  have step : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ∀ v,
      -(M * (1 / 2) ^ k * Real.exp (c * K t) * sqNorm v) ≤ quad v (r t) := by
    intro k
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      have := halve_bound hT hκ hΦ hr hh h0 (by positivity) ih
      intro t ht v
      refine le_trans (le_of_eq ?_) (this t ht v)
      rw [pow_succ]
      ring
  intro t ht
  refine posSemidef_of_quad (hh t ht) fun v => ?_
  have l : Tendsto (fun k : ℕ => -(M * (1 / 2 : ℝ) ^ k * Real.exp (c * K t) * sqNorm v)) atTop
      (𝓝 (-(M * 0 * Real.exp (c * K t) * sqNorm v))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      M).mul_const _ |>.mul_const _).neg
  have := le_of_tendsto' l fun k => step k t ht v
  simpa using this

/-- Trajectories of positive trace-preserving maps from a state consist of states. -/
theorem isState_of_positiveTP {T : ℝ} (hT : 0 ≤ T) {κ : ℝ → ℝ} (hκ : IsRate κ T)
    {Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {r : ℝ → Matrix n n ℂ}
    (hΦ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
    (hr : IsPrimitive T (fun s => κ s • (Φ s (r s) - r s)) r) (h0 : IsState (r 0)) :
    ∀ t ∈ Icc 0 T, IsState (r t) := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => Complex.I • (X - X.conjTranspose)
      map_add' := fun X Y => by
        rw [Matrix.conjTranspose_add, ← smul_add]
        congr 1
        abel
      map_smul' := fun c X => by
        rw [Matrix.conjTranspose_smul, star_trivial, ← smul_sub, smul_comm, RingHom.id_apply] }
  have hL : ∀ X, L X = Complex.I • (X - X.conjTranspose) := fun _ => rfl
  have herm : ∀ X, (L X).IsHermitian := fun X => by
    rw [hL, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  have comm : ∀ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ, IsPositiveTP Ψ → ∀ X,
      L (Ψ X) = Ψ (L X) := fun Ψ hΨ X => by
    rw [hL, hL, map_smul, map_sub, hΨ.map_conjTranspose]
  have L0 : L (r 0) = 0 := by rw [hL, h0.1.1, sub_self, smul_zero]
  have pos : ∀ ε : ℝ, ∀ t ∈ Icc 0 T, (ε • L (r t)).PosSemidef := fun ε => by
    refine posSemidef_of_hermitian (r := fun t => ε • L (r t)) hT hκ hΦ ?_ (fun t _ => ?_) ?_
    · refine (hr.clm (ε • L)).congr hT ?_
      filter_upwards [hΦ] with t ht hmem
      simp only [_root_.smul_apply, map_smul, map_sub, comm _ (ht hmem)]
      rw [← Complex.coe_smul ε (L (r t)), map_smul]
      simp only [Complex.coe_smul]
    · exact (herm _).smul (star_trivial ε)
    · simp only [L0, smul_zero]
      exact Matrix.PosSemidef.zero
  have hh : ∀ t ∈ Icc 0 T, (r t).IsHermitian := fun t ht => by
    have p1 := Matrix.nonneg_iff_posSemidef.2 (pos 1 t ht)
    have p2 := Matrix.nonneg_iff_posSemidef.2 (pos (-1) t ht)
    rw [one_smul] at p1
    rw [neg_smul, one_smul] at p2
    have z : L (r t) = 0 := le_antisymm (neg_nonneg.1 p2) p1
    rw [hL, smul_eq_zero] at z
    exact (sub_eq_zero.1 (z.resolve_left Complex.I_ne_zero)).symm
  have tr : ∀ t ∈ Icc 0 T, (r t).trace = 1 := fun t ht => by
    let τ : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ)
    have hτ : ∀ X, τ X = X.trace := fun _ => rfl
    have p : IsPrimitive T (fun _ => 0) fun t => τ (r t) := by
      refine (hr.clm τ).congr hT ?_
      filter_upwards [hΦ] with t ht hmem
      rw [map_smul, map_sub, hτ, hτ, (ht hmem).2, sub_self, smul_zero]
    have := p.2 t ht
    simpa [hτ, h0.2] using this
  exact fun t ht => ⟨posSemidef_of_hermitian hT hκ hΦ hr hh h0.1 t ht, tr t ht⟩

end ResetSpeedLimit
