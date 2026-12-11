import LatticeTransference.Ring
import LatticeTransference.Blocks

set_option autoImplicit false

/-!
# NTRU lattices over `ℤ[x]/(x^n + 1)`, `n = 2 ^ k`
-/

namespace LatticeTransference

open Module Submodule Polynomial
open scoped RealInnerProductSpace

variable {k : ℕ}

/-! ### Conjugation -/

/-- The inverse of `x`. -/
noncomputable def xiInv (k : ℕ) : TwoPowRing k := -xi k ^ (2 ^ k - 1)

theorem xi_mul_xiInv (k : ℕ) : xi k * xiInv k = 1 := by
  rw [xiInv, mul_neg, ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, xi_pow, neg_neg]

theorem xiInv_pow (k : ℕ) : xiInv k ^ 2 ^ k = -1 := by
  have h : (xi k * xiInv k) ^ 2 ^ k = 1 := by rw [xi_mul_xiInv, one_pow]
  rw [mul_pow, xi_pow, neg_one_mul] at h
  exact neg_eq_iff_eq_neg.1 h

theorem eval₂_xiInv (k : ℕ) :
    (twoPowPoly k).eval₂ (Int.castRingHom (TwoPowRing k)) (xiInv k) = 0 := by
  have h : (X ^ 2 ^ k + 1 : ℤ[X]).eval₂ (Int.castRingHom (TwoPowRing k)) (xiInv k) = 0 := by
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, xiInv_pow, neg_add_cancel]
  exact h

/-- The conjugation `x ↦ x⁻¹`. -/
noncomputable def conj (k : ℕ) : TwoPowRing k →+* TwoPowRing k :=
  AdjoinRoot.lift (Int.castRingHom _) (xiInv k) (eval₂_xiInv k)

theorem conj_xi (k : ℕ) : conj k (xi k) = xiInv k := AdjoinRoot.lift_root _

theorem conj_xiInv (k : ℕ) : conj k (xiInv k) = xi k := by
  have h : conj k (xi k) * conj k (xiInv k) = 1 := by rw [← map_mul, xi_mul_xiInv, map_one]
  rw [conj_xi] at h
  calc conj k (xiInv k) = xi k * xiInv k * conj k (xiInv k) := by rw [xi_mul_xiInv, one_mul]
    _ = xi k := by rw [mul_assoc, h, mul_one]

theorem conj_conj (f : TwoPowRing k) : conj k (conj k f) = f := by
  have h : (conj k).comp (conj k) = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) ?_
    change conj k (conj k (xi k)) = xi k
    rw [conj_xi, conj_xiInv]
  exact RingHom.congr_fun h f

/-- Multiplication by `h` is adjoint to multiplication by the conjugate of `h`. -/
theorem inner_mul_left (h f w : TwoPowRing k) :
    ⟪coeffEmbedding k (h * f), coeffEmbedding k w⟫ =
      ⟪coeffEmbedding k f, coeffEmbedding k (conj k h * w)⟫ := by
  let A : AddSubgroup (TwoPowRing k) :=
    { carrier := {h | ∀ f w : TwoPowRing k, ⟪coeffEmbedding k (h * f), coeffEmbedding k w⟫ =
        ⟪coeffEmbedding k f, coeffEmbedding k (conj k h * w)⟫}
      add_mem' := fun {a b} ha hb f w => by
        rw [add_mul, map_add, inner_add_left, ha, hb, map_add, add_mul, map_add, inner_add_right]
      zero_mem' := fun f w => by simp
      neg_mem' := fun {a} ha f w => by
        rw [neg_mul, map_neg, inner_neg_left, ha, map_neg, neg_mul, map_neg, inner_neg_right] }
  have h1 : (1 : TwoPowRing k) ∈ A := fun f w => by rw [map_one, one_mul, one_mul]
  have hx : ∀ a ∈ A, xi k • a ∈ A := fun a ha f w => by
    have hw : coeffEmbedding k w = shift k (coeffEmbedding k (xiInv k * w)) := by
      rw [shift_coeffEmbedding, ← mul_assoc, xi_mul_xiInv, one_mul]
    rw [smul_eq_mul, mul_assoc, ← shift_coeffEmbedding, hw, LinearIsometryEquiv.inner_map_map,
      ha, map_mul (conj k), conj_xi]
    congr 2
    ring
  have := smul_mem_of_xi A hx h h1
  rw [smul_eq_mul, mul_one] at this
  exact this f w

theorem inner_conj_left (f w : TwoPowRing k) :
    ⟪coeffEmbedding k (conj k f), coeffEmbedding k w⟫ =
      ⟪coeffEmbedding k 1, coeffEmbedding k (f * w)⟫ := by
  have := inner_mul_left (conj k f) 1 w
  rwa [mul_one, conj_conj] at this

theorem exists_conjugation (k : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin (2 ^ k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ k)),
      ∀ f, g (coeffEmbedding k f) = coeffEmbedding k (conj k f) := by
  refine exists_isometry (conj k).toIntAlgHom.toLinearMap fun a b ha hb => ?_
  have h1 := inner_conj_left (xi k ^ a) (conj k (xi k ^ b))
  have h2 := inner_mul_left (xi k ^ b) 1 (xi k ^ a)
  rw [mul_one, mul_comm (conj k _)] at h2
  change ⟪coeffEmbedding k (conj k (xi k ^ a)), coeffEmbedding k (conj k (xi k ^ b))⟫ = _
  rw [h1, ← h2, inner_xi_pow hb ha]
  simp only [eq_comm (a := a)]

/-- Inner products of coefficient vectors are integers. -/
theorem exists_int_inner (f w : TwoPowRing k) :
    ∃ m : ℤ, ⟪coeffEmbedding k f, coeffEmbedding k w⟫ = m := by
  refine ⟨∑ i, (powBasis k).repr w i * (powBasis k).repr f i, ?_⟩
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffEmbedding_apply, coeffEmbedding_apply]
  rfl

/-- A vector with integral inner products is a coefficient vector. -/
theorem exists_eq_coeffEmbedding {v : EuclideanSpace ℝ (Fin (2 ^ k))}
    (h : ∀ f, ∃ m : ℤ, ⟪v, coeffEmbedding k f⟫ = m) : ∃ w, v = coeffEmbedding k w := by
  choose m hm using fun i => h (powBasis k i)
  refine ⟨∑ i, m i • powBasis k i, ?_⟩
  ext j
  rw [coeffEmbedding_apply, Basis.repr_sum_self, ← hm j, coeffEmbedding_powBasis,
    OrthonormalBasis.coe_toBasis, real_inner_comm]
  exact ((EuclideanSpace.basisFun (Fin (2 ^ k)) ℝ).repr_apply_apply v j)

/-! ### Pairs of vectors -/

/-- The space of pairs. -/
abbrev PairSpace (k : ℕ) : Type := EuclideanSpace ℝ (Fin (2 ^ k) ⊕ Fin (2 ^ k))

/-- The pair of two vectors. -/
noncomputable def join (k : ℕ) :
    (EuclideanSpace ℝ (Fin (2 ^ k)) × EuclideanSpace ℝ (Fin (2 ^ k))) ≃ₗ[ℝ] PairSpace k where
  toFun p := WithLp.toLp 2 (Sum.elim p.1 p.2)
  map_add' p p' := by ext (i | i) <;> simp
  map_smul' c p := by ext (i | i) <;> simp
  invFun x := (WithLp.toLp 2 fun i => x (Sum.inl i), WithLp.toLp 2 fun i => x (Sum.inr i))
  left_inv p := by ext i <;> simp
  right_inv x := by ext (i | i) <;> simp

theorem pairEmbedding_apply (p : TwoPowRing k × TwoPowRing k) :
    pairEmbedding k p = join k (coeffEmbedding k p.1, coeffEmbedding k p.2) := rfl

theorem inner_join (p p' : EuclideanSpace ℝ (Fin (2 ^ k)) × EuclideanSpace ℝ (Fin (2 ^ k))) :
    ⟪join k p, join k p'⟫ = ⟪p.1, p'.1⟫ + ⟪p.2, p'.2⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

/-- The isometry of pairs induced by a linear map of pairs that preserves inner products. -/
theorem exists_pair_isometry
    (F : (EuclideanSpace ℝ (Fin (2 ^ k)) × EuclideanSpace ℝ (Fin (2 ^ k))) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin (2 ^ k)) × EuclideanSpace ℝ (Fin (2 ^ k))))
    (h : ∀ p, ⟪(F p).1, (F p).1⟫ + ⟪(F p).2, (F p).2⟫ = ⟪p.1, p.1⟫ + (⟪p.2, p.2⟫ : ℝ)) :
    ∃ g : PairSpace k ≃ₗᵢ[ℝ] PairSpace k, ∀ p, g (join k p) = join k (F p) := by
  let A : PairSpace k →ₗ[ℝ] PairSpace k :=
    (join k).toLinearMap ∘ₗ F ∘ₗ (join k).symm.toLinearMap
  have hA : ∀ p, A (join k p) = join k (F p) := fun p => by
    simp [A]
  let B : PairSpace k →ₗᵢ[ℝ] PairSpace k :=
    ⟨A, fun x => by
      obtain ⟨p, rfl⟩ := (join k).surjective x
      rw [hA, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_join, inner_join, h]⟩
  exact ⟨B.toLinearIsometryEquiv rfl, hA⟩

theorem exists_pairShift (k : ℕ) : ∃ g : PairSpace k ≃ₗᵢ[ℝ] PairSpace k,
    ∀ p, g (pairEmbedding k p) = pairEmbedding k (xi k • p) := by
  obtain ⟨g, hg⟩ := exists_pair_isometry (k := k)
    ((shift k).toLinearEquiv.toLinearMap.prodMap (shift k).toLinearEquiv.toLinearMap)
    (fun p => by simp)
  refine ⟨g, fun p => ?_⟩
  rw [pairEmbedding_apply, hg, pairEmbedding_apply]
  simp [shift_coeffEmbedding]

/-- Multiplication of pairs by `x`. -/
noncomputable def pairShift (k : ℕ) : PairSpace k ≃ₗᵢ[ℝ] PairSpace k :=
  (exists_pairShift k).choose

theorem pairShift_pairEmbedding (p : TwoPowRing k × TwoPowRing k) :
    pairShift k (pairEmbedding k p) = pairEmbedding k (xi k • p) :=
  (exists_pairShift k).choose_spec p

theorem pairShift_inv_pairEmbedding (p : TwoPowRing k × TwoPowRing k) :
    (pairShift k)⁻¹ (pairEmbedding k p) = pairEmbedding k (xiInv k • p) := by
  have h : pairEmbedding k p = pairShift k (pairEmbedding k (xiInv k • p)) := by
    rw [pairShift_pairEmbedding, ← mul_smul, xi_mul_xiInv, one_smul]
  rw [h]
  exact (pairShift k).symm_apply_apply _

/-- The isometry `(f, g) ↦ (conj g, - conj f)`. -/
theorem exists_isodual (k : ℕ) : ∃ φ : PairSpace k ≃ₗᵢ[ℝ] PairSpace k,
    ∀ p, φ (pairEmbedding k p) = pairEmbedding k (conj k p.2, -conj k p.1) := by
  obtain ⟨c, hc⟩ := exists_conjugation k
  obtain ⟨g, hg⟩ := exists_pair_isometry (k := k)
    (((c.toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ _ _).prod
      (-(c.toLinearEquiv.toLinearMap ∘ₗ LinearMap.fst ℝ _ _))))
    (fun p => by simp [add_comm])
  refine ⟨g, fun p => ?_⟩
  rw [pairEmbedding_apply, hg, pairEmbedding_apply]
  simp [hc]

theorem pairEmbedding_injective (k : ℕ) : Function.Injective (pairEmbedding k) := by
  intro p p' h
  rw [pairEmbedding_apply, pairEmbedding_apply] at h
  have h' := (join k).injective h
  exact Prod.ext (coeffEmbedding_injective k (congrArg Prod.fst h'))
    (coeffEmbedding_injective k (congrArg Prod.snd h'))

/-! ### Ranks -/

/-- The first components of the pairs `(f, 0)` of a module. -/
noncomputable def firstIdeal (P : Submodule (TwoPowRing k) (TwoPowRing k × TwoPowRing k)) :
    Ideal (TwoPowRing k) := P.comap (LinearMap.inl _ _ _)

/-- The second components of a module. -/
noncomputable def secondIdeal (P : Submodule (TwoPowRing k) (TwoPowRing k × TwoPowRing k)) :
    Ideal (TwoPowRing k) := P.map (LinearMap.snd _ _ _)

theorem finrank_module (P : Submodule (TwoPowRing k) (TwoPowRing k × TwoPowRing k)) :
    finrank ℤ (P.restrictScalars ℤ) = finrank ℤ ((firstIdeal P).restrictScalars ℤ) +
      finrank ℤ ((secondIdeal P).restrictScalars ℤ) := by
  let π : P.restrictScalars ℤ →ₗ[ℤ] TwoPowRing k :=
    (LinearMap.snd ℤ (TwoPowRing k) (TwoPowRing k)) ∘ₗ (P.restrictScalars ℤ).subtype
  have hfin : Module.Finite ℤ (TwoPowRing k) := Module.Finite.of_basis (powBasis k)
  rw [← Submodule.finrank_quotient_add_finrank (LinearMap.ker π),
    π.quotKerEquivRange.finrank_eq, add_comm]
  congr 1
  · let e : (firstIdeal P).restrictScalars ℤ ≃ₗ[ℤ] LinearMap.ker π :=
      { toFun := fun f => ⟨⟨(f, 0), f.2⟩, rfl⟩
        map_add' := fun f g => by
          ext <;> simp
        map_smul' := fun c f => by
          ext <;> simp
        invFun := fun p => ⟨p.1.1.1, by
          have h : p.1.1.2 = 0 := p.2
          have h1 := p.1.2
          change (p.1.1.1, (0 : TwoPowRing k)) ∈ P
          rw [← h]
          exact h1⟩
        left_inv := fun f => rfl
        right_inv := fun p => by
          have h : p.1.1.2 = 0 := p.2
          ext
          · rfl
          · exact h.symm }
    exact e.finrank_eq.symm
  · have : LinearMap.range π = (secondIdeal P).restrictScalars ℤ := by
      ext g
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.1, p.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩
    rw [this]

theorem finrank_ideal_cases (I : Ideal (TwoPowRing k)) :
    finrank ℤ (I.restrictScalars ℤ) = 0 ∨ finrank ℤ (I.restrictScalars ℤ) = 2 ^ k := by
  by_cases h : I = ⊥
  · left
    rw [h, restrictScalars_bot, finrank_bot]
  · exact Or.inr (finrank_ideal I h)

theorem finrank_module_cases (P : Submodule (TwoPowRing k) (TwoPowRing k × TwoPowRing k)) :
    finrank ℤ (P.restrictScalars ℤ) = 0 ∨ finrank ℤ (P.restrictScalars ℤ) = 2 ^ k ∨
      finrank ℤ (P.restrictScalars ℤ) = 2 * 2 ^ k := by
  rw [finrank_module]
  rcases finrank_ideal_cases (firstIdeal P) with h | h <;>
    rcases finrank_ideal_cases (secondIdeal P) with h' | h' <;> rw [h, h'] <;> lia

/-- The ranks of the subgroups of the integral pairs closed under multiplication by `x`. -/
theorem finrank_invariant (M : Submodule ℤ (PairSpace k))
    (hM : M ≤ LinearMap.range (pairEmbedding k))
    (hG : Preserves (Subgroup.zpowers (pairShift k)) M) :
    finrank ℤ M = 0 ∨ finrank ℤ M = 2 ^ k ∨ finrank ℤ M = 2 * 2 ^ k := by
  let P : Submodule (TwoPowRing k) (TwoPowRing k × TwoPowRing k) :=
    { M.comap (pairEmbedding k) with
      smul_mem' := fun r a ha =>
        smul_mem_of_xi (M.comap (pairEmbedding k)).toAddSubgroup (fun a ha => by
          have := hG _ (Subgroup.mem_zpowers _) _ ha
          rw [pairShift_pairEmbedding] at this
          exact this) r ha }
  have hP : M = (P.restrictScalars ℤ).map (pairEmbedding k) := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨f, rfl⟩ := hM hx
      exact ⟨f, hx, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact hf
  have h := (equivMapOfInjective _ (pairEmbedding_injective k) (P.restrictScalars ℤ)).finrank_eq
  rw [hP, ← h]
  exact finrank_module_cases P

/-! ### The NTRU lattice -/

theorem mem_ntruModule {q : ℕ} {h : TwoPowRing k} {p : TwoPowRing k × TwoPowRing k} :
    p ∈ ntruModule q h ↔ (q : TwoPowRing k) ∣ p.2 - h * p.1 := Iff.rfl

theorem ntruLattice_le {q : ℕ} (h : TwoPowRing k) :
    ntruLattice q h ≤ LinearMap.range (pairEmbedding k) := by
  rintro _ ⟨p, -, rfl⟩
  exact ⟨p, rfl⟩

theorem discreteTopology_range (k : ℕ) :
    DiscreteTopology (LinearMap.range (pairEmbedding k)) := by
  set b := (EuclideanSpace.basisFun (Fin (2 ^ k) ⊕ Fin (2 ^ k)) ℝ).toBasis with hb
  refine discreteTopology_of_le (L := span ℤ (Set.range b)) ?_
  rintro _ ⟨p, rfl⟩
  rw [Basis.mem_span_iff_repr_mem]
  rintro (i | i)
  · exact ⟨(powBasis k).repr p.1 i, (coeffEmbedding_apply p.1 i).symm⟩
  · exact ⟨(powBasis k).repr p.2 i, (coeffEmbedding_apply p.2 i).symm⟩

instance {q : ℕ} (h : TwoPowRing k) : DiscreteTopology (ntruLattice q h) :=
  have := discreteTopology_range k
  discreteTopology_of_le (ntruLattice_le h)

theorem natCast_ne_zero {q : ℕ} (hq : 1 ≤ q) : (q : TwoPowRing k) ≠ 0 := by
  intro h
  have h1 : (q : ℤ) • powBasis k ⟨0, by positivity⟩ = 0 := by
    rw [zsmul_eq_mul, Int.cast_natCast, h, zero_mul]
  have h2 := congrArg (fun f => (powBasis k).repr f ⟨0, by positivity⟩) h1
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, map_zero,
    Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, mul_one] at h2
  lia

theorem finrank_ntruLattice {q : ℕ} (hq : 1 ≤ q) (h : TwoPowRing k) :
    finrank ℤ (ntruLattice q h) = 2 * 2 ^ k := by
  have h0 : (q : TwoPowRing k) ≠ 0 := natCast_ne_zero hq
  have h1 : firstIdeal (ntruModule q h) ≠ ⊥ := fun hb => h0 (by
    have : (q : TwoPowRing k) ∈ firstIdeal (ntruModule q h) := by
      change (q : TwoPowRing k) ∣ 0 - h * q
      exact (dvd_zero _).sub (dvd_mul_left _ _)
    rwa [hb] at this)
  have h2 : secondIdeal (ntruModule q h) ≠ ⊥ := fun hb => h0 (by
    have : (q : TwoPowRing k) ∈ secondIdeal (ntruModule q h) :=
      ⟨(0, q), by
        change (q : TwoPowRing k) ∣ q - h * 0
        rw [mul_zero, sub_zero], rfl⟩
    rwa [hb] at this)
  have h3 := (equivMapOfInjective _ (pairEmbedding_injective k)
    ((ntruModule q h).restrictScalars ℤ)).finrank_eq
  rw [ntruLattice, ← h3, finrank_module, finrank_ideal _ h1, finrank_ideal _ h2, two_mul]

theorem finrank_pairSpace (k : ℕ) : finrank ℝ (PairSpace k) = 2 * 2 ^ k := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]

theorem isZLattice_ntruLattice {q : ℕ} (hq : 1 ≤ q) (h : TwoPowRing k) :
    IsZLattice ℝ (ntruLattice q h) :=
  isZLattice_of_finrank _ (by rw [finrank_ntruLattice hq, finrank_pairSpace])

theorem ntruLattice_preserves {q : ℕ} (h : TwoPowRing k) :
    Preserves (Subgroup.zpowers (pairShift k)) (ntruLattice q h) := by
  refine preserves_zpowers _ _ ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨xi k • p, (ntruModule q h).smul_mem _ hp, (pairShift_pairEmbedding p).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨xiInv k • p, (ntruModule q h).smul_mem _ hp, (pairShift_inv_pairEmbedding p).symm⟩

/-- The symplectic pairing of two elements of the NTRU module is divisible by `q`. -/
theorem dvd_symplectic {q : ℕ} {h : TwoPowRing k} {p p' : TwoPowRing k × TwoPowRing k}
    (hp : p ∈ ntruModule q h) (hp' : p' ∈ ntruModule q h) :
    (q : TwoPowRing k) ∣ p.2 * p'.1 - p.1 * p'.2 := by
  have h1 := (Dvd.dvd.mul_right hp p'.1).sub (Dvd.dvd.mul_right hp' p.1)
  rwa [show (p.2 - h * p.1) * p'.1 - (p'.2 - h * p'.1) * p.1 = p.2 * p'.1 - p.1 * p'.2 by
    ring] at h1

/-- The dual of the NTRU lattice is an isometric image of the lattice divided by `q`. -/
theorem mem_dual_ntruLattice {q : ℕ} (hq : 1 ≤ q) (h : TwoPowRing k)
    {φ : PairSpace k ≃ₗᵢ[ℝ] PairSpace k}
    (hφ : ∀ p, φ (pairEmbedding k p) = pairEmbedding k (conj k p.2, -conj k p.1))
    (x : PairSpace k) :
    x ∈ dualLattice (ntruLattice q h) ↔ ∃ y ∈ ntruLattice q h, x = (q : ℝ)⁻¹ • φ y := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  constructor
  · intro hx
    obtain ⟨⟨u, v⟩, rfl⟩ := (join k).surjective x
    have hpair : ∀ p ∈ ntruModule q h, ∃ m : ℤ,
        ⟪u, coeffEmbedding k p.1⟫ + ⟪v, coeffEmbedding k p.2⟫ = (m : ℝ) := by
      intro p hp
      obtain ⟨m, hm⟩ := hx _ ⟨p, hp, rfl⟩
      refine ⟨m, ?_⟩
      rw [← hm, pairEmbedding_apply, inner_join]
    obtain ⟨w, hw⟩ : ∃ w, (q : ℝ) • v = coeffEmbedding k w := by
      refine exists_eq_coeffEmbedding fun f => ?_
      obtain ⟨m, hm⟩ := hpair (0, (q : ℤ) • f) (by
        change (q : TwoPowRing k) ∣ (q : ℤ) • f - h * 0
        rw [mul_zero, sub_zero, zsmul_eq_mul, Int.cast_natCast]
        exact dvd_mul_right _ _)
      refine ⟨m, ?_⟩
      rw [← hm, map_zero, inner_zero_right, zero_add, map_smul, ← Int.cast_smul_eq_zsmul ℝ,
        real_inner_smul_left, real_inner_smul_right, Int.cast_natCast]
    obtain ⟨z, hz⟩ : ∃ z, u + (q : ℝ)⁻¹ • coeffEmbedding k (conj k h * w) =
        coeffEmbedding k z := by
      refine exists_eq_coeffEmbedding fun f => ?_
      obtain ⟨m, hm⟩ := hpair (f, h * f) (by
        change (q : TwoPowRing k) ∣ h * f - h * f
        rw [sub_self]
        exact dvd_zero _)
      refine ⟨m, ?_⟩
      rw [← hm, inner_add_left, real_inner_smul_left]
      congr 1
      rw [real_inner_comm, ← inner_mul_left, real_inner_comm, ← hw, real_inner_smul_left,
        inv_mul_cancel_left₀ hq0]
    refine ⟨pairEmbedding k (-conj k w, (q : ℤ) • conj k z - h * conj k w),
      ⟨_, ?_, rfl⟩, ?_⟩
    · change (q : TwoPowRing k) ∣ (q : ℤ) • conj k z - h * conj k w - h * -conj k w
      rw [mul_neg, sub_neg_eq_add, sub_add_cancel, zsmul_eq_mul, Int.cast_natCast]
      exact dvd_mul_right _ _
    · rw [hφ, pairEmbedding_apply, ← map_smul]
      congr 1
      refine Prod.ext ?_ ?_
      · change u = (q : ℝ)⁻¹ • coeffEmbedding k (conj k ((q : ℤ) • conj k z - h * conj k w))
        rw [map_sub, map_zsmul, conj_conj, map_mul, conj_conj, map_sub, map_smul, ← hz,
          ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_sub, inv_smul_smul₀ hq0,
          add_sub_cancel_right]
      · change v = (q : ℝ)⁻¹ • coeffEmbedding k (-conj k (-conj k w))
        rw [map_neg (conj k), conj_conj, neg_neg, ← hw, inv_smul_smul₀ hq0]
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨p', hp', rfl⟩
    obtain ⟨r, hr⟩ := dvd_symplectic hp hp'
    obtain ⟨m, hm⟩ := exists_int_inner (1 : TwoPowRing k) r
    refine ⟨m, ?_⟩
    rw [hφ, real_inner_smul_left, pairEmbedding_apply, pairEmbedding_apply, inner_join]
    simp only
    rw [map_neg, inner_neg_left, inner_conj_left, inner_conj_left, ← sub_eq_add_neg,
      ← inner_sub_right, ← map_sub, hr, ← hm]
    have : (q : TwoPowRing k) * r = (q : ℤ) • r := by rw [zsmul_eq_mul, Int.cast_natCast]
    rw [this, map_smul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, Int.cast_natCast,
      inv_mul_cancel_left₀ hq0]

/-- Transference for NTRU lattices. -/
theorem ntru_main : NTRUStatement := by
  intro k q h hq
  have := isZLattice_ntruLattice hq h
  have : Nonempty (Fin (2 ^ k) ⊕ Fin (2 ^ k)) := ⟨Sum.inl ⟨0, by positivity⟩⟩
  have hpos : 0 < 2 ^ k := by positivity
  have hrank : ∀ M ≤ ntruLattice q h, Preserves (Subgroup.zpowers (pairShift k)) M →
      finrank ℤ M = 0 ∨ finrank ℤ M = 2 ^ k ∨ finrank ℤ M = 2 * 2 ^ k :=
    fun M hM hG => finrank_invariant M (hM.trans (ntruLattice_le h)) hG
  have hshort := fun r => hrank _ (shortSpan_le (ntruLattice q h) r)
    (shortSpan_preserves (ntruLattice_preserves h) r)
  refine ⟨successiveMinimum_congr _ fun r => ?_, successiveMinimum_congr _ fun r => ?_, ?_⟩
  · rcases hshort r with hr | hr | hr <;> rw [hr] <;> lia
  · rcases hshort r with hr | hr | hr <;> rw [hr] <;> lia
  · obtain ⟨φ, hφ⟩ := exists_isodual k
    exact twoBlock_main _ (ntruLattice q h) _ (2 ^ k) φ q (finrank_pairSpace k)
      (ntruLattice_preserves h) hrank (by positivity) (mem_dual_ntruLattice hq h hφ)

end LatticeTransference
