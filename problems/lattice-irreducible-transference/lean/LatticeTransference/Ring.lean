import LatticeTransference.Dual

set_option autoImplicit false

/-!
# The ring `ℤ[x]/(x^n + 1)`, `n = 2 ^ k`, and its coefficient embedding
-/

namespace LatticeTransference

open Module Submodule Polynomial
open scoped RealInnerProductSpace

variable {k : ℕ}

theorem natDegree_twoPowPoly (k : ℕ) : (twoPowPoly k).natDegree = 2 ^ k :=
  natDegree_X_pow_add_C (R := ℤ) (r := 1)

theorem twoPowPoly_eq_cyclotomic (k : ℕ) : twoPowPoly k = cyclotomic (2 ^ (k + 1)) ℤ := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, twoPowPoly, add_comm]

instance (k : ℕ) : IsDomain (TwoPowRing k) := by
  refine AdjoinRoot.isDomain_of_prime (Irreducible.prime ?_)
  rw [twoPowPoly_eq_cyclotomic]
  exact cyclotomic.irreducible (by positivity)

/-- The class of `x`. -/
noncomputable def xi (k : ℕ) : TwoPowRing k := AdjoinRoot.root (twoPowPoly k)

theorem xi_pow (k : ℕ) : xi k ^ 2 ^ k = -1 := by
  have h := AdjoinRoot.eval₂_root (twoPowPoly k)
  rw [twoPowPoly, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The basis `1, x, …, x^(n-1)`. -/
noncomputable def powBasis (k : ℕ) : Basis (Fin (2 ^ k)) ℤ (TwoPowRing k) :=
  (AdjoinRoot.powerBasis' (twoPowPoly_monic k)).basis.reindex
    (finCongr (natDegree_twoPowPoly k))

theorem powBasis_apply (i : Fin (2 ^ k)) : powBasis k i = xi k ^ (i : ℕ) := by
  rw [powBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

theorem coeffEmbedding_apply (f : TwoPowRing k) (i : Fin (2 ^ k)) :
    coeffEmbedding k f i = ((powBasis k).repr f i : ℝ) := by
  rw [powBasis, Basis.repr_reindex_apply]
  rfl

theorem coeffEmbedding_injective (k : ℕ) : Function.Injective (coeffEmbedding k) := by
  intro f g h
  refine (powBasis k).repr.injective (Finsupp.ext fun i => ?_)
  have := congrFun (congrArg WithLp.ofLp h) i
  rw [coeffEmbedding_apply, coeffEmbedding_apply] at this
  exact_mod_cast this

/-- The standard basis of the Euclidean space. -/
noncomputable abbrev stdBasis (k : ℕ) : Basis (Fin (2 ^ k)) ℝ (EuclideanSpace ℝ (Fin (2 ^ k))) :=
  (EuclideanSpace.basisFun (Fin (2 ^ k)) ℝ).toBasis

theorem coeffEmbedding_powBasis (i : Fin (2 ^ k)) :
    coeffEmbedding k (powBasis k i) = stdBasis k i := by
  ext j
  rw [coeffEmbedding_apply, Basis.repr_self, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem stdBasis_orthonormal (k : ℕ) : Orthonormal ℝ (stdBasis k) := by
  rw [OrthonormalBasis.coe_toBasis]
  exact OrthonormalBasis.orthonormal _

theorem inner_xi_pow {a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    ⟪coeffEmbedding k (xi k ^ a), coeffEmbedding k (xi k ^ b)⟫ = if a = b then (1 : ℝ) else 0 := by
  have h := orthonormal_iff_ite.1 (stdBasis_orthonormal k) ⟨a, ha⟩ ⟨b, hb⟩
  rw [← coeffEmbedding_powBasis, ← coeffEmbedding_powBasis, powBasis_apply, powBasis_apply] at h
  rw [h]
  simp only [Fin.mk.injEq]

/-- A `ℤ`-linear map of the ring that sends the powers of `x` to an orthonormal family extends to
an isometry of the Euclidean space. -/
theorem exists_isometry (T : TwoPowRing k →ₗ[ℤ] TwoPowRing k)
    (h : ∀ a b : ℕ, a < 2 ^ k → b < 2 ^ k →
      ⟪coeffEmbedding k (T (xi k ^ a)), coeffEmbedding k (T (xi k ^ b))⟫ =
        if a = b then (1 : ℝ) else 0) :
    ∃ g : EuclideanSpace ℝ (Fin (2 ^ k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ k)),
      ∀ f, g (coeffEmbedding k f) = coeffEmbedding k (T f) := by
  set F : EuclideanSpace ℝ (Fin (2 ^ k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ k)) :=
    (stdBasis k).constr ℝ fun i => coeffEmbedding k (T (xi k ^ (i : ℕ))) with hF
  have hon : Orthonormal ℝ (F ∘ stdBasis k) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [hF, Function.comp_apply, Basis.constr_basis]
    rw [h i j i.2 j.2]
    simp only [Fin.ext_iff]
  refine ⟨(F.isometryOfOrthonormal (stdBasis_orthonormal k) hon).toLinearIsometryEquiv rfl, ?_⟩
  have hEq : (F.restrictScalars ℤ).comp (coeffEmbedding k) = (coeffEmbedding k).comp T := by
    refine (powBasis k).ext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coeffEmbedding_powBasis,
      LinearMap.restrictScalars_apply, hF, Basis.constr_basis, powBasis_apply]
  intro f
  exact LinearMap.congr_fun hEq f

/-- Multiplication by `x` is an isometry. -/
theorem exists_shift (k : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin (2 ^ k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ k)),
      ∀ f, g (coeffEmbedding k f) = coeffEmbedding k (xi k * f) := by
  refine exists_isometry (LinearMap.mulLeft ℤ (xi k)) fun a b ha hb => ?_
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← pow_succ', ← pow_succ']
  have h0 : 0 < 2 ^ k := by positivity
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt ha) with ha' | ha' <;>
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hb) with hb' | hb'
  · rw [inner_xi_pow ha' hb']
    simp only [Nat.succ_eq_add_one, Nat.add_right_cancel_iff]
  · rw [Nat.succ_eq_add_one] at hb'
    rw [hb', xi_pow, map_neg, inner_neg_right, ← pow_zero (xi k), inner_xi_pow ha' h0,
      if_neg (by omega), if_neg (by omega), neg_zero]
  · rw [Nat.succ_eq_add_one] at ha'
    rw [ha', xi_pow, map_neg, inner_neg_left, ← pow_zero (xi k), inner_xi_pow h0 hb',
      if_neg (by omega), if_neg (by omega), neg_zero]
  · rw [Nat.succ_eq_add_one] at ha' hb'
    rw [ha', hb', xi_pow, map_neg, inner_neg_neg, ← pow_zero (xi k), inner_xi_pow h0 h0,
      if_pos rfl, if_pos (by omega)]

/-- The isometry of multiplication by `x`. -/
noncomputable def shift (k : ℕ) :
    EuclideanSpace ℝ (Fin (2 ^ k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ k)) :=
  (exists_shift k).choose

theorem shift_coeffEmbedding (f : TwoPowRing k) :
    shift k (coeffEmbedding k f) = coeffEmbedding k (xi k * f) := (exists_shift k).choose_spec f

/-- A subgroup of the ring closed under multiplication by `x` is an ideal. -/
theorem smul_mem_of_xi {A : Type*} [AddCommGroup A] [Module (TwoPowRing k) A] (M : AddSubgroup A)
    (h : ∀ a ∈ M, xi k • a ∈ M) (r : TwoPowRing k) {a : A} (ha : a ∈ M) : r • a ∈ M := by
  induction r using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_smul]
      exact M.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, mul_smul]
      have hpow : ∀ n : ℕ, AdjoinRoot.root (twoPowPoly k) ^ n • a ∈ M := by
        intro n
        induction n with
        | zero => rwa [pow_zero, one_smul]
        | succ n ih =>
          rw [pow_succ', mul_smul]
          exact h _ ih
      rw [eq_intCast (AdjoinRoot.of (twoPowPoly k)) c, Int.cast_smul_eq_zsmul]
      exact M.zsmul_mem (hpow n) c

/-- A nonzero ideal has full rank. -/
theorem finrank_ideal (I : Ideal (TwoPowRing k)) (hI : I ≠ ⊥) :
    finrank ℤ (I.restrictScalars ℤ) = 2 ^ k := by
  rw [Ideal.finrank_eq_finrank (powBasis k) I hI, finrank_eq_card_basis (powBasis k),
    Fintype.card_fin]

theorem finrank_idealLattice (I : Ideal (TwoPowRing k)) (hI : I ≠ ⊥) :
    finrank ℤ (idealLattice I) = 2 ^ k := by
  exact (equivMapOfInjective _ (coeffEmbedding_injective k) _).finrank_eq.symm.trans
    (finrank_ideal I hI)

/-- Integral points. -/
theorem coeffEmbedding_mem_span (f : TwoPowRing k) :
    coeffEmbedding k f ∈ span ℤ (Set.range (stdBasis k)) := by
  rw [← (powBasis k).sum_repr f, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, coeffEmbedding_powBasis]
  exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

instance (I : Ideal (TwoPowRing k)) : DiscreteTopology (idealLattice I) := by
  refine discreteTopology_of_le (L := span ℤ (Set.range (stdBasis k))) ?_
  rintro _ ⟨f, -, rfl⟩
  exact coeffEmbedding_mem_span f

theorem isZLattice_of_finrank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (h : finrank ℤ L = finrank ℝ E) : IsZLattice ℝ L :=
  ⟨eq_top_of_finrank_eq (by rw [finrank_span_coe, h])⟩

theorem isZLattice_idealLattice (I : Ideal (TwoPowRing k)) (hI : I ≠ ⊥) :
    IsZLattice ℝ (idealLattice I) :=
  isZLattice_of_finrank _ (by rw [finrank_idealLattice I hI, finrank_euclideanSpace_fin])

theorem preserves_zpowers {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E ≃ₗᵢ[ℝ] E) (M : Submodule ℤ E) (h : ∀ x ∈ M, g x ∈ M) (h' : ∀ x ∈ M, g⁻¹ x ∈ M) :
    Preserves (Subgroup.zpowers g) M := by
  let H : Subgroup (E ≃ₗᵢ[ℝ] E) :=
    { carrier := {a | ∀ x ∈ M, a x ∈ M ∧ a⁻¹ x ∈ M}
      mul_mem' := fun {a b} ha hb x hx => ⟨(ha _ (hb x hx).1).1, by
        rw [mul_inv_rev]
        exact (hb _ (ha x hx).2).2⟩
      one_mem' := fun x hx => ⟨hx, hx⟩
      inv_mem' := fun {a} ha x hx => ⟨(ha x hx).2, by
        rw [inv_inv]
        exact (ha x hx).1⟩ }
  have hle : Subgroup.zpowers g ≤ H :=
    Subgroup.zpowers_le.2 fun x hx => ⟨h x hx, h' x hx⟩
  exact fun a ha x hx => (hle ha x hx).1

/-- The inverse isometry is the multiplication by `x⁻¹ = -x^(n-1)`. -/
theorem shift_inv_coeffEmbedding (f : TwoPowRing k) :
    (shift k)⁻¹ (coeffEmbedding k f) = coeffEmbedding k (-xi k ^ (2 ^ k - 1) * f) := by
  have h : coeffEmbedding k f = shift k (coeffEmbedding k (-xi k ^ (2 ^ k - 1) * f)) := by
    have hp : xi k * xi k ^ (2 ^ k - 1) = -1 := by
      rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, xi_pow]
    rw [shift_coeffEmbedding, ← mul_assoc, mul_neg, hp, neg_neg, one_mul]
  rw [h]
  exact (shift k).symm_apply_apply _

/-- The powers of `x` act irreducibly on the lattice of a nonzero ideal. -/
theorem actsIrreducibly_idealLattice (I : Ideal (TwoPowRing k)) (hI : I ≠ ⊥) :
    ActsIrreducibly (Subgroup.zpowers (shift k)) (idealLattice I) := by
  refine ⟨preserves_zpowers _ _ ?_ ?_, fun M hM hG h0 => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨xi k * f, I.mul_mem_left _ hf, (shift_coeffEmbedding f).symm⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨-xi k ^ (2 ^ k - 1) * f, I.mul_mem_left _ hf, (shift_inv_coeffEmbedding f).symm⟩
  · rw [finrank_idealLattice I hI]
    let J : Ideal (TwoPowRing k) :=
      { M.comap (coeffEmbedding k) with
        smul_mem' := fun r a ha =>
          smul_mem_of_xi (M.comap (coeffEmbedding k)).toAddSubgroup (fun a ha => by
            have := hG _ (Subgroup.mem_zpowers _) _ ha
            rw [shift_coeffEmbedding] at this
            exact this) r ha }
    have hJ : M = idealLattice J := by
      refine le_antisymm (fun x hx => ?_) ?_
      · obtain ⟨f, -, rfl⟩ := hM hx
        exact ⟨f, hx, rfl⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact hf
    rw [hJ]
    refine finrank_idealLattice J fun hbot => h0 ?_
    rw [hJ, hbot, idealLattice]
    exact Submodule.map_bot _

/-- Transference for the ideals of `ℤ[x]/(x^n + 1)`. -/
theorem ideal_main : IdealStatement := by
  intro k I hI
  have := isZLattice_idealLattice I hI
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
  have h := main _ (idealLattice I) _ (actsIrreducibly_idealLattice I hI)
  rwa [finrank_euclideanSpace_fin] at h

end LatticeTransference
