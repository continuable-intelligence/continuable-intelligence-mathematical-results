import CommutingDilation.Witness

set_option autoImplicit false

/-!
# The constants are infima of nonempty sets

Every tuple has a commuting normal dilation: the real and imaginary parts are put on the diagonal of
disjoint blocks. Hence the constants are infima of nonempty sets bounded below.
-/

namespace CommutingDilation

open Matrix
open scoped InnerProduct InnerProductSpace ComplexOrder

section diag

variable {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The diagonal operator with the entries `X k`. -/
noncomputable def diagOp (X : κ → H →L[ℂ] H) :
    PiLp 2 (fun _ : κ => H) →L[ℂ] PiLp 2 (fun _ : κ => H) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => H)).symm : _ →L[ℂ] _) ∘L
    ContinuousLinearMap.piMap X ∘L
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => H)) : _ →L[ℂ] _)

omit [Fintype κ] in
@[simp] theorem diagOp_apply (X : κ → H →L[ℂ] H) (f : PiLp 2 (fun _ : κ => H)) (k : κ) :
    diagOp X f k = X k (f k) := rfl

omit [Fintype κ] in
theorem diagOp_mul (X Y : κ → H →L[ℂ] H) : diagOp X * diagOp Y = diagOp fun k => X k * Y k := by
  ext f k
  rfl

theorem diagOp_norm_le (X : κ → H →L[ℂ] H) (c : ℝ) (hc : 0 ≤ c) (hX : ∀ k, ‖X k‖ ≤ c) :
    ‖diagOp X‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun f => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow, diagOp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) ((X k).le_of_opNorm_le (hX k) _) 2

variable [CompleteSpace H]

theorem diagOp_star (X : κ → H →L[ℂ] H) : star (diagOp X) = diagOp fun k => star (X k) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  simp only [PiLp.inner_apply, diagOp_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem diagOp_normal (X : κ → H →L[ℂ] H) (hX : ∀ k, IsStarNormal (X k)) :
    IsStarNormal (diagOp X) := by
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, diagOp_star, diagOp_mul, diagOp_mul]
  congr 1
  funext k
  exact (hX k).star_comm_self

/-- The diagonal embedding. -/
noncomputable def diagEmb [Nonempty κ] : H →ₗᵢ[ℂ] PiLp 2 (fun _ : κ => H) where
  toFun h := WithLp.toLp 2 fun _ => ((√(Fintype.card κ))⁻¹ : ℂ) • h
  map_add' x y := by ext k; simp
  map_smul' r x := by ext k; simp [smul_comm r]
  norm_map' x := by
    have hq : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖WithLp.toLp 2 (fun _ : κ => ((√(Fintype.card κ))⁻¹ : ℂ) • x)‖ ^ 2 = ‖x‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_pow, inv_pow, sq_abs, Real.sq_sqrt hq.le]
    field_simp

omit [CompleteSpace H] in
theorem diagEmb_apply [Nonempty κ] (h : H) (k : κ) :
    (diagEmb h : PiLp 2 (fun _ : κ => H)) k = ((√(Fintype.card κ))⁻¹ : ℂ) • h := rfl

theorem diag_compress [Nonempty κ] (X : κ → H →L[ℂ] H) :
    ((diagEmb (κ := κ) (H := H)).toContinuousLinearMap)† ∘L diagOp X ∘L
      (diagEmb (κ := κ) (H := H)).toContinuousLinearMap =
      ((Fintype.card κ : ℂ))⁻¹ • ∑ k, X k := by
  have hq : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  refine ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun h => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, PiLp.inner_apply, _root_.smul_apply,
    _root_.sum_apply, inner_smul_right, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diagOp_apply]
  change ⟪(diagEmb h : PiLp 2 (fun _ : κ => H)) k,
    X k ((diagEmb g : PiLp 2 (fun _ : κ => H)) k)⟫_ℂ = _
  rw [diagEmb_apply, diagEmb_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hq.le, Complex.ofReal_inv, Complex.ofReal_natCast]

end diag

/-- The blocks of the dilation: real and imaginary parts. -/
noncomputable def blockPart {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Fin d → H →L[ℂ] H) (i : Fin d) (k : Fin d × Bool) : H →L[ℂ] H :=
  if k.1 = i then
    (2 * d : ℂ) • (if k.2 then (realPart (T i) : H →L[ℂ] H)
      else Complex.I • (imaginaryPart (T i) : H →L[ℂ] H))
  else 0

theorem isDilationBound_of_norm_le {d : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : Fin d → H →L[ℂ] H) (M : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ M) : IsDilationBound T (2 * d * M) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨H, inferInstance, inferInstance, inferInstance, LinearIsometry.id, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, hd⟩, true)⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hT ⟨0, hd⟩)
  refine ⟨PiLp 2 (fun _ : Fin d × Bool => H), inferInstance, inferInstance, inferInstance,
    diagEmb, fun i => diagOp (blockPart T i), ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact Commute.refl _
    · rw [Commute, SemiconjBy, diagOp_mul, diagOp_mul]
      congr 1
      funext k
      simp only [blockPart]
      by_cases h1 : k.1 = i
      · rw [if_neg (show ¬ k.1 = j from fun h => hij (h1.symm.trans h)), mul_zero, zero_mul]
      · rw [if_neg h1, mul_zero, zero_mul]
  · intro i
    refine diagOp_normal _ fun k => ?_
    rw [blockPart]
    split_ifs
    · have h : IsStarNormal (realPart (T i) : H →L[ℂ] H) := (realPart (T i)).2.isStarNormal
      refine ⟨?_⟩
      rw [star_smul]
      exact (h.star_comm_self.smul_left _).smul_right _
    · have h : IsStarNormal (imaginaryPart (T i) : H →L[ℂ] H) :=
        (imaginaryPart (T i)).2.isStarNormal
      refine ⟨?_⟩
      rw [star_smul, star_smul]
      exact (((h.star_comm_self.smul_left _).smul_right _).smul_left _).smul_right _
    · exact ⟨by rw [star_zero]⟩
  · intro i
    refine diagOp_norm_le _ _ (by positivity) fun k => ?_
    have h2 : ‖(2 * d : ℂ)‖ = 2 * d := by simp
    rw [blockPart]
    split_ifs
    · rw [norm_smul, h2]
      exact mul_le_mul_of_nonneg_left ((realPart.norm_le (T i)).trans (hT i)) (by positivity)
    · rw [norm_smul, h2, norm_smul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_left ((imaginaryPart.norm_le (T i)).trans (hT i)) (by positivity)
    · rw [norm_zero]; positivity
  · intro i
    rw [diag_compress]
    have h : ∑ k, blockPart T i k = (2 * d : ℂ) • T i := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [blockPart, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
        rw [← smul_add, realPart_add_I_smul_imaginaryPart]
      · intro j _ hj
        simp [blockPart, hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h, smul_smul]
    have h3 : ((Fintype.card (Fin d × Bool) : ℂ))⁻¹ * (2 * d) = 1 := by
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      field_simp
    rw [h3, one_smul]

theorem dilationSet_nonempty {d : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : Fin d → H →L[ℂ] H) :
    {c | IsDilationBound T c}.Nonempty :=
  ⟨_, isDilationBound_of_norm_le T (∑ i, ‖T i‖) fun i =>
    Finset.single_le_sum (f := fun i => ‖T i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)⟩

theorem isUniversalBound_two_mul (d : ℕ) : IsUniversalBound d (2 * d) := by
  intro H _ _ _ T hT
  simpa using isDilationBound_of_norm_le T 1 hT

theorem universalSet_nonempty (d : ℕ) : {c | IsUniversalBound d c}.Nonempty :=
  ⟨_, isUniversalBound_two_mul d⟩

theorem universalConstant_zero : universalConstant 0 = 0 := by
  have : {c | IsUniversalBound 0 c} = Set.univ := by
    refine Set.eq_univ_of_forall fun c H _ _ _ T _ => ?_
    exact ⟨H, inferInstance, inferInstance, inferInstance, LinearIsometry.id, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  rw [universalConstant, this, Real.sInf_univ]

end CommutingDilation
