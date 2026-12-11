import LatticeTransference.NTRU

set_option autoImplicit false

/-!
# Sanity checks

The dual of mathlib, successive minima beyond the dimension, the rational form of irreducibility,
the trivial group, the lattice `ℤ^N`, the normalisation `γ_N ≥ 1` and `γ_1 = 1`, and the witnesses
that the hypotheses of the statements are satisfiable.
-/

namespace LatticeTransference

open Module Submodule MeasureTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Beyond the dimension the definition gives the value `0`. -/
theorem successiveMinimum_of_lt (L : Submodule ℤ E) {i : ℕ} (hi : finrank ℝ E < i) :
    successiveMinimum L i = 0 := by
  have : {r : ℝ | i ≤ finrank ℝ (span ℝ {x : E | x ∈ L ∧ ‖x‖ ≤ r})} = ∅ :=
    Set.eq_empty_of_forall_notMem fun r hr => absurd ((hi.trans_le hr).trans_le (finrank_le _))
      (lt_irrefl _)
  rw [successiveMinimum, this, Real.sInf_empty]

/-- The first minimum is attained by a nonzero vector of the lattice. -/
theorem exists_norm_eq [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = successiveMinimum L 1 ∧ ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
  obtain ⟨r, hr⟩ := radii_nonempty L (i := 1) finrank_pos
  obtain ⟨z, hz, hz0, -⟩ := exists_short_vector hr
  have hfin : (Metric.closedBall (0 : E) ‖z‖ ∩ {x | x ∈ L ∧ x ≠ 0}).Finite := by
    obtain ⟨b, hb⟩ := exists_basis L
    refine (ZSpan.setFinite_inter b (s := Metric.closedBall (0 : E) ‖z‖)
      Metric.isBounded_closedBall).subset fun x hx => ⟨hx.1, ?_⟩
    rw [hb]
    exact hx.2.1
  obtain ⟨x, hx, hmin⟩ := hfin.exists_minimalFor (fun x => ‖x‖) _ ⟨z, by simp, hz, hz0⟩
  have hall : ∀ y ∈ L, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
    intro y hy hy0
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact h
    · have hxz : ‖x‖ ≤ ‖z‖ := by simpa using hx.1
      exact hmin ⟨by simpa using h.trans hxz, hy, hy0⟩ h
  exact ⟨x, hx.2.1, hx.2.2, le_antisymm (le_successiveMinimum_one L hall)
    (successiveMinimum_one_le L hx.2.1 hx.2.2), hall⟩

/-- Irreducibility in terms of subspaces: an invariant subspace spanned by vectors of the lattice
is `0` or the whole space. -/
theorem actsIrreducibly_iff (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : ActsIrreducibly G L ↔ Preserves G L ∧
      ∀ W : Submodule ℝ E, (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) →
        span ℝ {x : E | x ∈ L ∧ x ∈ W} = W → W = ⊥ ∨ W = ⊤ := by
  refine and_congr_right fun hL => ⟨fun h W hW hspan => ?_, fun h M hM hG h0 => ?_⟩
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    set M : Submodule ℤ E := L ⊓ W.restrictScalars ℤ with hM
    have hMset : (M : Set E) = {x : E | x ∈ L ∧ x ∈ W} := by
      ext x
      simp [hM]
    have := discreteTopology_of_le (inf_le_left : M ≤ L)
    have hr := h M inf_le_left (fun g hg x hx => ⟨hL g hg x hx.1, hW g hg x hx.2⟩) (fun h1 => by
      rw [← hMset, h1, bot_coe, span_zero_singleton] at hspan
      exact hbot hspan.symm)
    rw [ZLattice.rank ℝ L, ← finrank_span_coe, hMset, hspan] at hr
    exact eq_top_of_finrank_eq hr
  · have := discreteTopology_of_le hM
    have hinv : ∀ g ∈ G, ∀ x ∈ span ℝ (M : Set E), g x ∈ span ℝ (M : Set E) := by
      intro g hg x hx
      have : span ℝ (M : Set E) ≤ (span ℝ (M : Set E)).comap g.toLinearEquiv.toLinearMap :=
        span_le.2 fun y hy => subset_span (hG g hg y hy)
      exact this hx
    have hsp : span ℝ {x : E | x ∈ L ∧ x ∈ span ℝ (M : Set E)} = span ℝ (M : Set E) :=
      le_antisymm (span_le.2 fun x hx => hx.2)
        (span_mono fun x hx => ⟨hM hx, subset_span hx⟩)
    rw [← finrank_span_coe, ZLattice.rank ℝ L]
    rcases h _ hinv hsp with h1 | h1
    · exfalso
      have hp := finrank_pos_of_ne_bot M h0
      rw [← finrank_span_coe, h1, finrank_bot] at hp
      exact absurd hp (lt_irrefl _)
    · rw [h1, finrank_top]

/-- The trivial group acts irreducibly on a full lattice only in dimension at most one. -/
theorem not_actsIrreducibly_bot (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : 2 ≤ finrank ℝ E) : ¬ ActsIrreducibly (⊥ : Subgroup (E ≃ₗᵢ[ℝ] E)) L := by
  intro hirr
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by lia)
  obtain ⟨r, hr⟩ := radii_nonempty L (i := 1) finrank_pos
  obtain ⟨z, hz, hz0, -⟩ := exists_short_vector hr
  have hle : span ℤ {z} ≤ L := by
    rw [span_singleton_le_iff_mem]
    exact hz
  have := discreteTopology_of_le hle
  have h1 := hirr.2 (span ℤ {z}) hle (fun g hg x hx => by
    rw [Subgroup.mem_bot.1 hg]
    exact hx) (by simpa using hz0)
  rw [ZLattice.rank ℝ L, ← finrank_span_coe, span_span_of_tower] at h1
  rw [finrank_span_singleton hz0] at h1
  lia

end

/-! ### The lattice `ℤ^N` -/

/-- The lattice `ℤ^N`. -/
noncomputable def intLattice (N : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin N)) :=
  span ℤ (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis)

instance (N : ℕ) : DiscreteTopology (intLattice N) := by
  unfold intLattice
  infer_instance

instance (N : ℕ) : IsZLattice ℝ (intLattice N) where
  span_top := by
    rw [intLattice, ZSpan.span_top]

theorem mem_intLattice {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ intLattice N ↔ ∀ i, ∃ m : ℤ, x i = m := by
  rw [intLattice, Basis.mem_span_iff_repr_mem]
  refine forall_congr' fun i => exists_congr fun m => ?_
  exact eq_comm

/-- The lattice `ℤ^N` is its own dual. -/
theorem dualLattice_intLattice (N : ℕ) : dualLattice (intLattice N) = intLattice N := by
  ext x
  rw [mem_intLattice]
  constructor
  · intro h i
    obtain ⟨m, hm⟩ := h _ (subset_span ⟨i, rfl⟩)
    refine ⟨m, ?_⟩
    rw [← hm, real_inner_comm, OrthonormalBasis.coe_toBasis]
    exact (EuclideanSpace.basisFun (Fin N) ℝ).repr_apply_apply x i
  · intro h y hy
    choose m hm using h
    choose m' hm' using mem_intLattice.1 hy
    refine ⟨∑ i, m' i * m i, ?_⟩
    rw [PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm, hm']
    rfl

theorem covolume_intLattice (N : ℕ) : ZLattice.covolume (intLattice N) = 1 := by
  have h := covolume_mul_covolume_dualLattice (intLattice N)
  simp only [dualLattice_intLattice] at h
  have h0 := ZLattice.covolume_pos (intLattice N)
  nlinarith

/-- The first minimum of `ℤ^N` is `1`. -/
theorem successiveMinimum_intLattice {N : ℕ} (hN : 1 ≤ N) :
    successiveMinimum (intLattice N) 1 = 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine le_antisymm ?_ (le_successiveMinimum_one _ fun x hx h0 => ?_)
  · have hmem : (EuclideanSpace.basisFun (Fin N) ℝ).toBasis ⟨0, hN⟩ ∈ intLattice N :=
      subset_span ⟨_, rfl⟩
    refine (successiveMinimum_one_le _ hmem (Basis.ne_zero _ _)).trans (le_of_eq ?_)
    rw [OrthonormalBasis.coe_toBasis]
    exact OrthonormalBasis.norm_eq_one _ _
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hcon
      exact h0 (PiLp.ext hcon)
    obtain ⟨m, hm⟩ := mem_intLattice.1 hx i
    have hm0 : m ≠ 0 := fun h => hi (by rw [hm, h, Int.cast_zero])
    calc (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      _ = ‖x i‖ := by rw [hm, Real.norm_eq_abs]
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i

/-- The value of `ℤ^N` gives `γ_N ≥ 1`. -/
theorem one_le_hermiteConstant {N : ℕ} (hN : 1 ≤ N) : 1 ≤ hermiteConstant N := by
  refine le_csSup (bddAbove_hermiteInvariants hN)
    ⟨intLattice N, inferInstance, inferInstance, ?_⟩
  rw [successiveMinimum_intLattice hN, covolume_intLattice, Real.one_rpow, one_pow, div_one]

/-- The normalisation in dimension one; the explicit bound is sharp there. -/
theorem hermiteConstant_one : hermiteConstant 1 = 1 := by
  refine le_antisymm ?_ (one_le_hermiteConstant le_rfl)
  refine (hermite_main 1 le_rfl).2.trans (le_of_eq ?_)
  have h1 : ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 := by norm_num
  have h2 : (2 / (1 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
  rw [h1, h2, Real.rpow_natCast, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    mul_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp
  norm_num

/-! ### Witnesses -/

/-- The hypothesis of the Hermite statement has a model. -/
theorem hermite_witness : ∃ (N : ℕ) (_ : 1 ≤ N), True := ⟨1, le_rfl, trivial⟩

/-- The hypotheses of the irreducible statement have a model in dimension `4`: the integral points
with the group generated by the negacyclic shift. -/
theorem statement_witness : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : Nontrivial E) (L : Submodule ℤ E) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L) (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (_ : ActsIrreducibly G L), True := by
  have : Nonempty (Fin (2 ^ 2)) := ⟨0⟩
  exact ⟨EuclideanSpace ℝ (Fin (2 ^ 2)), inferInstance, inferInstance, inferInstance,
    inferInstance, idealLattice (⊤ : Ideal (TwoPowRing 2)), inferInstance,
    isZLattice_idealLattice _ top_ne_bot, _, actsIrreducibly_idealLattice _ top_ne_bot, trivial⟩

/-- The hypothesis of the ideal statement has a model. -/
theorem ideal_witness : ∃ (k : ℕ) (I : Ideal (TwoPowRing k)) (_ : I ≠ ⊥), True :=
  ⟨2, ⊤, top_ne_bot, trivial⟩

/-- The hypotheses of the two-block statement have a model: an NTRU lattice of rank `4`. -/
theorem twoBlock_witness : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : Nontrivial E) (L : Submodule ℤ E) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L) (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (n : ℕ) (φ : E ≃ₗᵢ[ℝ] E) (q : ℝ)
    (_ : finrank ℝ E = 2 * n) (_ : Preserves G L)
    (_ : ∀ M ≤ L, Preserves G M →
      finrank ℤ M = 0 ∨ finrank ℤ M = n ∨ finrank ℤ M = 2 * n)
    (_ : 0 < q) (_ : ∀ x : E, x ∈ dualLattice L ↔ ∃ y ∈ L, x = q⁻¹ • φ y), True := by
  obtain ⟨φ, hφ⟩ := exists_isodual 1
  have : Nonempty (Fin (2 ^ 1) ⊕ Fin (2 ^ 1)) := ⟨Sum.inl 0⟩
  have h5 : 1 ≤ 5 := by norm_num
  exact ⟨PairSpace 1, inferInstance, inferInstance, inferInstance, inferInstance,
    ntruLattice 5 (xi 1), inferInstance, isZLattice_ntruLattice h5 _, _, 2 ^ 1, φ, ((5 : ℕ) : ℝ),
    finrank_pairSpace 1, ntruLattice_preserves _,
    fun M hM hG => finrank_invariant M (hM.trans (ntruLattice_le _)) hG, by norm_num,
    mem_dual_ntruLattice h5 _ hφ, trivial⟩

/-- The hypothesis of the NTRU statement has a model. -/
theorem ntru_witness : ∃ (k q : ℕ) (_ : TwoPowRing k) (_ : 1 ≤ q), True :=
  ⟨2, 5, 0, by norm_num, trivial⟩

end LatticeTransference
