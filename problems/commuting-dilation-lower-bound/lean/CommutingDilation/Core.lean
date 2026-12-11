import CommutingDilation.Statement
set_option autoImplicit false
namespace CommutingDilation
open Matrix
open scoped InnerProduct InnerProductSpace ComplexOrder

/-- A selfadjoint element of a C⋆-algebra whose spectrum has no negative number is a square. -/
theorem exists_eq_star_mul_self_of_isUnit {B : Type*} [CStarAlgebra B] (b : B)
    (hs : IsSelfAdjoint b) (h : ∀ x : ℝ, x < 0 → IsUnit (b - algebraMap ℂ B x)) :
    ∃ g : B, b = star g * g := by
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  rw [← CStarAlgebra.nonneg_iff_eq_star_mul_self,
    StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) b hs]
  intro x hx
  by_contra hneg
  push Not at hneg
  refine hx ?_
  have := (h x hneg).neg
  rw [neg_sub] at this
  exact this

section comm
variable {C : Type*} [CommCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
variable {n : Type*} [Fintype n]

/-- A selfadjoint matrix over a commutative C⋆-algebra, positive semidefinite at every character, is
a square. -/
theorem exists_eq_star_mul_self (F : CStarMatrix n n C) (hs : IsSelfAdjoint F)
    (hF : ∀ φ : WeakDual.characterSpace ℂ C, (Matrix.of fun a b => φ (F a b)).PosSemidef) :
    ∃ G : CStarMatrix n n C, F = star G * G := by
  classical
  refine exists_eq_star_mul_self_of_isUnit F hs fun x hneg => ?_
  have key : IsUnit (Matrix.of fun a b => F a b - if a = b then algebraMap ℂ C x else 0) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra hdet
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hdet
    set M : Matrix n n C := Matrix.of fun a b => F a b - if a = b then algebraMap ℂ C x else 0
      with hM
    let ψ : C →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom φ
    have h1 : φ M.det = (ψ.mapMatrix M).det := AlgHom.map_det ψ M
    have h2 : ψ.mapMatrix M =
        (Matrix.of fun a b => φ (F a b)) + (-x : ℂ) • (1 : Matrix n n ℂ) := by
      ext a b
      have h : ψ (F a b) = φ (F a b) := rfl
      simp only [hM, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub, h,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [sub_eq_add_neg]
    have h3 : ((Matrix.of fun a b => φ (F a b)) + (-x : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
      refine PosDef.posSemidef_add (hF φ) (PosDef.one.smul ?_)
      exact_mod_cast neg_pos.2 hneg
    rw [h1, h2] at hφ
    exact h3.det_pos.ne' hφ
  have e : F - algebraMap ℂ (CStarMatrix n n C) x = CStarMatrix.ofMatrixRingEquiv
      (Matrix.of fun a b => F a b - if a = b then algebraMap ℂ C x else 0) := by
    ext a b
    rw [CStarMatrix.sub_apply, CStarMatrix.algebraMap_apply]
    rfl
  rw [e]
  exact key.map (CStarMatrix.ofMatrixRingEquiv : Matrix n n C ≃+* CStarMatrix n n C)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [PartialOrder C] [StarOrderedRing C] in
/-- The form of a square is nonnegative. -/
theorem quad_nonneg (π : C →⋆ₐ[ℂ] (K →L[ℂ] K)) (G : CStarMatrix n n C) (ξ : n → K) :
    0 ≤ (∑ a, ∑ b, ⟪ξ a, π ((star G * G) a b) (ξ b)⟫_ℂ).re := by
  have h1 : ∀ a b, ⟪ξ a, π ((star G * G) a b) (ξ b)⟫_ℂ =
      ∑ c, ⟪π (G c a) (ξ a), π (G c b) (ξ b)⟫_ℂ := by
    intro a b
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, map_mul, map_star,
      _root_.sum_apply, mul_apply_eq_comp, inner_sum, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have h : ∑ a, ∑ b, ⟪ξ a, π ((star G * G) a b) (ξ b)⟫_ℂ =
      ∑ c, ⟪∑ a, π (G c a) (ξ a), ∑ b, π (G c b) (ξ b)⟫_ℂ := by
    have h2 : ∀ c, ⟪∑ a, π (G c a) (ξ a), ∑ b, π (G c b) (ξ b)⟫_ℂ =
        ∑ a, ∑ b, ⟪π (G c a) (ξ a), π (G c b) (ξ b)⟫_ℂ := by
      intro c
      rw [sum_inner]
      exact Finset.sum_congr rfl fun a _ => inner_sum _ _ _
    simp only [h1, h2]
    rw [Finset.sum_comm (f := fun c a => ∑ b, ⟪π (G c a) (ξ a), π (G c b) (ξ b)⟫_ℂ)]
    exact Finset.sum_congr rfl fun a _ =>
      Finset.sum_comm (f := fun b c => ⟪π (G c a) (ξ a), π (G c b) (ξ b)⟫_ℂ)
  rw [h, Complex.re_sum]
  exact Finset.sum_nonneg fun c _ => inner_self_nonneg (𝕜 := ℂ)

variable {d : Type*} [Fintype d]

/-- The matrix inequality on the polydisc gives the operator inequality. -/
theorem form_le [DecidableEq n] (π : C →⋆ₐ[ℂ] (K →L[ℂ] K)) (x : d → C) (c M : ℝ)
    (hx : ∀ i, ‖x i‖ ≤ c)
    (A : d → Matrix n n ℂ)
    (hA : ∀ z : d → ℂ, (∀ i, ‖z i‖ ≤ c) →
      ((M : ℂ) • (1 : Matrix n n ℂ) -
        (1 / 2 : ℂ) • ((∑ i, z i • A i) + (∑ i, z i • A i)ᴴ)).PosSemidef) (ξ : n → K) :
    (∑ i, ∑ a, ∑ b, A i a b * ⟪ξ b, π (x i) (ξ a)⟫_ℂ).re ≤ M * ∑ a, ‖ξ a‖ ^ 2 := by
  let F : CStarMatrix n n C := CStarMatrix.ofMatrix fun a b =>
    (if a = b then (M : ℂ) • (1 : C) else 0) -
      (1 / 2 : ℂ) • ∑ i, (A i b a • x i + star (A i a b) • star (x i))
  have hFa : ∀ a b, F a b = (if a = b then (M : ℂ) • (1 : C) else 0) -
      (1 / 2 : ℂ) • ∑ i, (A i b a • x i + star (A i a b) • star (x i)) := fun a b => rfl
  have hs : IsSelfAdjoint F := by
    rw [IsSelfAdjoint]
    ext a b
    rw [CStarMatrix.star_apply, hFa, hFa]
    simp only [star_sub, star_smul, star_sum, star_add, star_star]
    congr 1
    · by_cases h : a = b
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h), star_zero]
    · have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [h2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      exact add_comm _ _
  obtain ⟨G, hG⟩ := exists_eq_star_mul_self F hs fun φ => by
    have hφ : ∀ y : C, φ (star y) = star (φ y) := fun y => map_star φ y
    have hn : ∀ i, ‖φ (x i)‖ ≤ c := fun i => by
      refine le_trans ?_ (hx i)
      refine (spectrum.norm_le_norm_mul_of_mem (𝕜 := ℂ)
        (AlgHom.apply_mem_spectrum (WeakDual.CharacterSpace.toAlgHom φ) (x i))).trans ?_
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
      rcases subsingleton_or_nontrivial C with h | h
      · rw [Subsingleton.elim (1 : C) 0, norm_zero]; exact zero_le_one
      · exact (CStarRing.norm_one).le
    have h := (hA (fun i => φ (x i)) hn).transpose
    suffices e : (Matrix.of fun a b => φ (F a b)) = (((M : ℂ) • (1 : Matrix n n ℂ) -
        (1 / 2 : ℂ) • ((∑ i, φ (x i) • A i) + (∑ i, φ (x i) • A i)ᴴ)))ᵀ by
      rw [e]
      exact h
    ext a b
    rw [Matrix.of_apply, hFa]
    simp only [map_sub, map_smul, map_sum, map_add, hφ, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.one_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_add_distrib]
    congr 1
    · by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, if_pos rfl, map_smul, map_one, smul_eq_mul]
      · rw [if_neg hab, if_neg (Ne.symm hab), map_zero, mul_zero]
    · refine congrArg ((1 / 2 : ℂ) * ·) ?_
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
        (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hq := quad_nonneg π G ξ
  rw [← hG] at hq
  have e : (∑ a, ∑ b, ⟪ξ a, π (F a b) (ξ b)⟫_ℂ).re = M * ∑ a, ‖ξ a‖ ^ 2 -
      (∑ i, ∑ a, ∑ b, A i a b * ⟪ξ b, π (x i) (ξ a)⟫_ℂ).re := by
    set Q := ∑ i, ∑ a, ∑ b, A i a b * ⟪ξ b, π (x i) (ξ a)⟫_ℂ with hQ
    have h1 : ∑ a, ∑ b, ⟪ξ a, π (F a b) (ξ b)⟫_ℂ =
        ((M * ∑ a, ‖ξ a‖ ^ 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * (Q + star Q) := by
      have h2 : ∀ a b, ⟪ξ a, π (F a b) (ξ b)⟫_ℂ =
          (if a = b then (M : ℂ) * ((‖ξ a‖ ^ 2 : ℝ) : ℂ) else 0) -
          (1 / 2 : ℂ) * ∑ i, (A i b a * ⟪ξ a, π (x i) (ξ b)⟫_ℂ +
            star (A i a b * ⟪ξ b, π (x i) (ξ a)⟫_ℂ)) := by
        intro a b
        have h3 : ∀ i, ⟪ξ a, π (star (x i)) (ξ b)⟫_ℂ = star ⟪ξ b, π (x i) (ξ a)⟫_ℂ := by
          intro i
          rw [map_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
          rfl
        rw [hFa]
        simp only [map_sub, map_smul, map_sum, map_add, _root_.sub_apply,
          _root_.smul_apply, _root_.sum_apply,
          _root_.add_apply, inner_sub_right, inner_smul_right, inner_sum,
          inner_add_right, h3, star_mul']
        congr 1
        split_ifs with h
        · subst h
          rw [map_smul, map_one]
          change ⟪ξ a, (M : ℂ) • ξ a⟫_ℂ = _
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
          rw [Complex.ofReal_pow]
          rfl
        · rw [map_zero]
          exact inner_zero_right _
      have h4 : star Q = ∑ a, ∑ b, ∑ i, star (A i a b * ⟪ξ b, π (x i) (ξ a)⟫_ℂ) := by
        rw [hQ]
        simp only [star_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
      have h5 : Q = ∑ a, ∑ b, ∑ i, A i b a * ⟪ξ a, π (x i) (ξ b)⟫_ℂ := by
        rw [hQ, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
      simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [h4, ← h5]
      congr 1
      · simp [Finset.mul_sum]
    rw [h1, Complex.sub_re, Complex.ofReal_re]
    congr 1
    have : (Q + star Q) = ((2 * Q.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    rw [this, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [e] at hq
  linarith

end comm
end CommutingDilation
