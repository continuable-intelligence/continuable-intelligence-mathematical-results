import LatticeTransference.Hermite

set_option autoImplicit false

/-!
# The dual lattice
-/

namespace LatticeTransference

open Module Submodule MeasureTheory
open scoped RealInnerProductSpace Matrix

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_dualLattice {L : Submodule ℤ E} {x : E} :
    x ∈ dualLattice L ↔ ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := Iff.rfl

theorem nondegenerate_inner : (innerₗ E : LinearMap.BilinForm ℝ E).Nondegenerate :=
  ⟨fun x h => inner_self_eq_zero.1 (h x), fun x h => inner_self_eq_zero.1 (h x)⟩

/-- The dual lattice is the dual submodule of mathlib for the inner product. -/
theorem dualLattice_eq (L : Submodule ℤ E) :
    dualLattice L = LinearMap.BilinForm.dualSubmodule (innerₗ E) L := by
  ext x
  rw [mem_dualLattice, LinearMap.BilinForm.mem_dualSubmodule]
  refine forall₂_congr fun y _ => ?_
  rw [Submodule.mem_one]
  exact exists_congr fun m => by simp [eq_comm]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem dualLattice_span {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    dualLattice (span ℤ (Set.range b)) =
      span ℤ (Set.range (LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_inner b)) := by
  rw [dualLattice_eq, LinearMap.BilinForm.dualSubmodule_span_of_basis]

/-- A full lattice is the integral span of a basis of the space. -/
theorem exists_basis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, span ℤ (Set.range b) = L := by
  set b := Free.chooseBasis ℤ L
  have e : Free.ChooseBasisIndex ℤ L ≃ Fin (finrank ℝ E) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← ZLattice.rank ℝ L, finrank_eq_card_chooseBasisIndex])
  exact ⟨(b.reindex e).ofZLatticeBasis ℝ, (b.reindex e).ofZLatticeBasis_span ℝ⟩

instance (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dualLattice L) := by
  obtain ⟨b, rfl⟩ := exists_basis L
  rw [dualLattice_span]
  infer_instance

instance (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (dualLattice L) where
  span_top := by
    obtain ⟨b, rfl⟩ := exists_basis L
    rw [dualLattice_span, ZSpan.span_top]

/-- A lattice is the dual of its dual. -/
theorem dualLattice_dualLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    dualLattice (dualLattice L) = L := by
  obtain ⟨b, rfl⟩ := exists_basis L
  rw [dualLattice_eq, dualLattice_eq]
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ nondegenerate_inner
    ⟨fun x y => real_inner_comm y x⟩ b

section Covolume

variable [MeasurableSpace E] [BorelSpace E]

theorem covolume_span (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    ZLattice.covolume (span ℤ (Set.range b)) = |(stdOrthonormalBasis ℝ E).toBasis.det b| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal (span ℤ (Set.range b)) volume
    (b.restrictScalars ℤ) (stdOrthonormalBasis ℝ E).toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _), measureReal_def,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one,
    mul_one]
  congr 2
  ext i
  simp

theorem covolume_mul_covolume_dualLattice (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : ZLattice.covolume L * ZLattice.covolume (dualLattice L) = 1 := by
  obtain ⟨b, rfl⟩ := exists_basis L
  set o := stdOrthonormalBasis ℝ E
  set d := LinearMap.BilinForm.dualBasis (innerₗ E) nondegenerate_inner b with hd
  have hdet : o.toBasis.det b * o.toBasis.det d = 1 := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose (o.toBasis.toMatrix d),
      mul_comm, ← Matrix.det_mul]
    have : (o.toBasis.toMatrix d)ᵀ * o.toBasis.toMatrix b = 1 := by
      ext i j
      have h := LinearMap.BilinForm.apply_dualBasis_left (nondegenerate_inner (E := E)) b i j
      rw [← hd, innerₗ_apply_apply, ← o.sum_inner_mul_inner] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [eq_comm (a := i)]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        o.repr_apply_apply, o.repr_apply_apply, real_inner_comm]
    rw [this, Matrix.det_one]
  simp only [dualLattice_span]
  rw [covolume_span, covolume_span, ← abs_mul, ← hd, hdet, abs_one]

/-- The product of the first minima of a lattice and of its dual. -/
theorem successiveMinimum_mul_le [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : successiveMinimum L 1 * successiveMinimum (dualLattice L) 1 ≤
      hermiteConstant (finrank ℝ E) := by
  have h1 := sq_successiveMinimum_le_hermite L
  have h2 := sq_successiveMinimum_le_hermite (dualLattice L)
  have hc := ZLattice.covolume_pos L
  have hc' := ZLattice.covolume_pos (dualLattice L)
  have hp := Real.rpow_pos_of_pos hc (2 / finrank ℝ E : ℝ)
  have hp' := Real.rpow_pos_of_pos hc' (2 / finrank ℝ E : ℝ)
  have hγ : 0 ≤ hermiteConstant (finrank ℝ E) := by
    by_contra h
    exact absurd ((sq_nonneg _).trans h1) (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 h) hp))
  refine le_of_sq_le_sq ?_ hγ
  calc (successiveMinimum L 1 * successiveMinimum (dualLattice L) 1) ^ 2
      = successiveMinimum L 1 ^ 2 * successiveMinimum (dualLattice L) 1 ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hγ hp.le)
    _ = hermiteConstant (finrank ℝ E) ^ 2 * (ZLattice.covolume L *
          ZLattice.covolume (dualLattice L)) ^ (2 / finrank ℝ E : ℝ) := by
        rw [Real.mul_rpow hc.le hc'.le]
        ring
    _ = hermiteConstant (finrank ℝ E) ^ 2 := by
        rw [covolume_mul_covolume_dualLattice, Real.one_rpow, mul_one]

end Covolume

/-! ### Invariant subgroups of the dual lattice -/

omit [FiniteDimensional ℝ E] in
theorem dualLattice_preserves {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {L : Submodule ℤ E}
    (h : Preserves G L) : Preserves G (dualLattice L) := by
  intro g hg x hx y hy
  obtain ⟨m, hm⟩ := hx (g⁻¹ y) (h _ (G.inv_mem hg) y hy)
  refine ⟨m, ?_⟩
  rw [← hm, ← LinearIsometryEquiv.inner_map_map g x (g⁻¹ y)]
  congr 1
  exact (g.apply_symm_apply y).symm

/-- The vectors of `L` orthogonal to `M`. -/
def annihilator (L M : Submodule ℤ E) : Submodule ℤ E where
  carrier := {x | x ∈ L ∧ ∀ y ∈ M, ⟪x, y⟫ = 0}
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun y hy => by
    rw [inner_add_left, ha.2 y hy, hb.2 y hy, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun y _ => inner_zero_left y⟩
  smul_mem' c a ha := ⟨smul_mem _ c ha.1, fun y hy => by
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ha.2 y hy, mul_zero]⟩

omit [FiniteDimensional ℝ E] in
theorem annihilator_preserves {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {L M : Submodule ℤ E}
    (h : Preserves G L) (hM : Preserves G M) : Preserves G (annihilator L M) := by
  refine fun g hg x hx => ⟨h g hg x hx.1, fun y hy => ?_⟩
  have := hx.2 (g⁻¹ y) (hM _ (G.inv_mem hg) y hy)
  rw [← LinearIsometryEquiv.inner_map_map g x (g⁻¹ y)] at this
  rw [← this]
  congr 1
  exact (g.apply_symm_apply y).symm

/-- Pairing of `L` with a subgroup `M` of the dual lattice. -/
theorem annihilator_ne_bot {L M : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hML : M ≤ dualLattice L) (hlt : finrank ℤ M < finrank ℤ L) : annihilator L M ≠ ⊥ := by
  have := discreteTopology_of_le hML
  have hint : ∀ (x : L) (y : M), ∃ m : ℤ, ⟪(x : E), (y : E)⟫ = m := fun x y => by
    obtain ⟨m, hm⟩ := hML y.2 x x.2
    exact ⟨m, by rw [real_inner_comm, hm]⟩
  choose f hf using hint
  let F : L →ₗ[ℤ] M →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ f
    (fun a b y => by
      have : ((f (a + b) y : ℤ) : ℝ) = f a y + f b y := by
        rw [← hf, ← hf, ← hf, coe_add, inner_add_left]
      exact_mod_cast this)
    (fun c a y => by
      have : ((f (c • a) y : ℤ) : ℝ) = c * f a y := by
        rw [← hf, ← hf, coe_smul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left]
      exact_mod_cast this)
    (fun a y z => by
      have : ((f a (y + z) : ℤ) : ℝ) = f a y + f a z := by
        rw [← hf, ← hf, ← hf, coe_add, inner_add_right]
      exact_mod_cast this)
    (fun c a y => by
      have : ((f a (c • y) : ℤ) : ℝ) = c * f a y := by
        rw [← hf, ← hf, coe_smul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
      exact_mod_cast this)
  have hni : ¬ Function.Injective F := fun hinj => by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_linearMap_self] at h
    exact absurd h (not_le.2 hlt)
  intro hbot
  refine hni ((injective_iff_map_eq_zero F).2 fun x hx => ?_)
  have : (x : E) ∈ annihilator L M := ⟨x.2, fun y hy => by
    have h0 : f x ⟨y, hy⟩ = 0 := LinearMap.congr_fun hx ⟨y, hy⟩
    rw [hf x ⟨y, hy⟩, h0, Int.cast_zero]⟩
  rw [hbot, mem_bot] at this
  exact Subtype.ext this

theorem finrank_annihilator_lt {L M : Submodule ℤ E} [DiscreteTopology L] (hM : M ≠ ⊥) :
    finrank ℤ (annihilator L M) < finrank ℝ E := by
  have : DiscreteTopology (annihilator L M) := discreteTopology_of_le fun x hx => hx.1
  obtain ⟨y, hy, h0⟩ := exists_mem_ne_zero_of_ne_bot hM
  rw [← finrank_span_coe]
  refine (finrank_mono (t := (ℝ ∙ y)ᗮ) (span_le.2 fun x hx => ?_)).trans_lt ?_
  · rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hx.2 y hy
  · have := finrank_add_finrank_orthogonal (ℝ ∙ y)
    rw [finrank_span_singleton h0] at this
    lia

/-- A group that acts irreducibly on a lattice acts irreducibly on the dual lattice. -/
theorem ActsIrreducibly.dualLattice {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] (h : ActsIrreducibly G L) :
    ActsIrreducibly G (dualLattice L) := by
  refine ⟨dualLattice_preserves h.1, fun M hM hG h0 => ?_⟩
  have := discreteTopology_of_le hM
  rw [ZLattice.rank ℝ (LatticeTransference.dualLattice L)]
  by_contra hne
  have hlt : finrank ℤ M < finrank ℤ L := by
    rw [ZLattice.rank ℝ L]
    exact lt_of_le_of_ne (finrank_int_le M) hne
  have h1 := h.2 (annihilator L M) (fun x hx => hx.1) (annihilator_preserves h.1 hG)
    (annihilator_ne_bot hM hlt)
  rw [ZLattice.rank ℝ L] at h1
  exact absurd h1 (finrank_annihilator_lt h0).ne

/-- Under an irreducible group all successive minima coincide. -/
theorem ActsIrreducibly.successiveMinimum_eq [Nontrivial E] {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (h : ActsIrreducibly G L) :
    successiveMinimum L 1 = successiveMinimum L (finrank ℝ E) := by
  refine successiveMinimum_congr L fun r => ⟨fun hr => ?_, fun hr => ?_⟩
  · rw [h.2 _ (shortSpan_le L r) (shortSpan_preserves h.1 r), ZLattice.rank ℝ L]
    intro hbot
    rw [hbot, finrank_bot] at hr
    exact absurd hr (by norm_num)
  · exact (show 1 ≤ finrank ℝ E from finrank_pos).trans hr

end

universe u

/-- Transference for lattices with an irreducible group of isometries. -/
theorem main : Statement.{u} := by
  intro E _ _ _ _ L _ _ G h
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine ⟨h.successiveMinimum_eq, h.dualLattice.successiveMinimum_eq, ?_⟩
  rw [← h.dualLattice.successiveMinimum_eq]
  exact successiveMinimum_mul_le L

end LatticeTransference
