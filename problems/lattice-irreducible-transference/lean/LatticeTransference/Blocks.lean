import LatticeTransference.Dual

set_option autoImplicit false

/-!
# Two blocks of successive minima and an isodual lattice
-/

namespace LatticeTransference

open Module Submodule MeasureTheory
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Covolume

variable [MeasurableSpace E] [BorelSpace E]

/-- Covolume under a linear bijection. -/
theorem covolume_of_linearEquiv (L L' : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : E ≃ₗ[ℝ] E) (hmem : ∀ x, T x ∈ L' ↔ x ∈ L) :
    ZLattice.covolume L' = |LinearMap.det (T : E →ₗ[ℝ] E)| * ZLattice.covolume L := by
  obtain ⟨b, rfl⟩ := exists_basis L
  have hL' : L' = span ℤ (Set.range (b.map T)) := by
    have : Set.range (b.map T) = (T.toLinearMap.restrictScalars ℤ) '' Set.range b := by
      ext y
      simp
    rw [this, ← map_span]
    ext y
    constructor
    · intro hy
      refine ⟨T.symm y, (hmem _).1 ?_, T.apply_symm_apply y⟩
      rwa [T.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).2 hx
  rw [hL', covolume_span, covolume_span, ← abs_mul, ← Basis.det_comp]
  rfl

theorem hermiteConstant_nonneg [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : 0 ≤ hermiteConstant (finrank ℝ E) := by
  by_contra h
  exact absurd ((sq_nonneg _).trans (sq_successiveMinimum_le_hermite L)) (not_le.2
    (mul_neg_of_neg_of_pos (not_le.1 h) (Real.rpow_pos_of_pos (ZLattice.covolume_pos L) _)))

end Covolume

theorem abs_det_isometry (φ : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det (φ.toLinearEquiv : E →ₗ[ℝ] E)| = 1 := by
  set o := stdOrthonormalBasis ℝ E
  have h := o.det_to_matrix_orthonormalBasis_real (o.map φ)
  have h2 : o.toBasis.det (o.map φ) = LinearMap.det (φ.toLinearEquiv : E →ₗ[ℝ] E) := by
    have := o.toBasis.det_comp (φ.toLinearEquiv : E →ₗ[ℝ] E) o.toBasis
    rw [Basis.det_self, mul_one] at this
    rw [← this]
    congr 1
  rw [h2] at h
  rcases h with h | h <;> simp [h]

/-- A linear map with the factor `α` on a subspace and `β` on the orthogonal complement. -/
theorem exists_stretch (V : Submodule ℝ E) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ T : E ≃ₗ[ℝ] E, LinearMap.det (T : E →ₗ[ℝ] E) =
      α ^ finrank ℝ V * β ^ finrank ℝ Vᗮ ∧
      (∀ x ∈ V, T x = α • x) ∧ (∀ x ∈ Vᗮ, T x = β • x) := by
  set P := V.prodEquivOfIsCompl Vᗮ V.isCompl_orthogonal with hP
  set D : (V × Vᗮ) ≃ₗ[ℝ] (V × Vᗮ) :=
    (LinearEquiv.smulOfNeZero ℝ V α hα).prodCongr (LinearEquiv.smulOfNeZero ℝ Vᗮ β hβ) with hD
  refine ⟨P.symm.trans (D.trans P), ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : ((P.symm.trans (D.trans P) : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
        (P : (V × Vᗮ) →ₗ[ℝ] E) ∘ₗ (D : (V × Vᗮ) →ₗ[ℝ] (V × Vᗮ)) ∘ₗ (P.symm : E →ₗ[ℝ] _) := rfl
    have h2 : (D : (V × Vᗮ) →ₗ[ℝ] (V × Vᗮ)) =
        (α • LinearMap.id).prodMap (β • LinearMap.id) := rfl
    rw [h1, LinearMap.det_conj, h2, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
      LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]
  · have h := V.prodEquivOfIsCompl_symm_apply_left Vᗮ V.isCompl_orthogonal ⟨x, hx⟩
    change P (D (P.symm x)) = α • x
    rw [hP, h]
    change α • x + ((β • (0 : Vᗮ) : Vᗮ) : E) = α • x
    simp
  · have h := V.prodEquivOfIsCompl_symm_apply_right Vᗮ V.isCompl_orthogonal ⟨x, hx⟩
    change P (D (P.symm x)) = β • x
    rw [hP, h]
    change ((α • (0 : V) : V) : E) + β • x = β • x
    simp

/-- The image of a full lattice is a full lattice. -/
theorem exists_image_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : E ≃ₗ[ℝ] E) : ∃ (L' : Submodule ℤ E) (_ : DiscreteTopology L') (_ : IsZLattice ℝ L'),
      ∀ x, T x ∈ L' ↔ x ∈ L := by
  refine ⟨ZLattice.comap ℝ L T.symm.toContinuousLinearEquiv.toLinearMap, inferInstance,
    inferInstance, fun x => ?_⟩
  change T.symm (T x) ∈ L ↔ x ∈ L
  rw [T.symm_apply_apply]

/-- Minkowski's second theorem for two blocks, by stretching. -/
theorem two_block_le [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (V : Submodule ℝ E) {n : ℕ} (hn : finrank ℝ V = n)
    (hE : finrank ℝ E = 2 * n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hV : ∀ x ∈ L, x ≠ 0 → a ≤ ‖x‖) (hV' : ∀ x ∈ L, x ∉ V → b ≤ ‖x‖) :
    (a * b) ^ n ≤ hermiteConstant (2 * n) ^ n * ZLattice.covolume L := by
  have hb : 0 < b := ha.trans_le hab
  have hn0 : 0 < n := by
    have : 0 < finrank ℝ E := finrank_pos
    lia
  have hperp : finrank ℝ Vᗮ = n := by
    have := finrank_add_finrank_orthogonal V
    lia
  obtain ⟨T, hdet, hTV, hTV'⟩ := exists_stretch V (inv_ne_zero ha.ne') (inv_ne_zero hb.ne')
  obtain ⟨L', hd, hz, hmem⟩ := exists_image_lattice L T
  have hcov := covolume_of_linearEquiv L L' T hmem
  rw [hdet, hn, hperp, abs_of_pos (by positivity)] at hcov
  -- the stretched lattice has minimum at least one
  have hmin : 1 ≤ successiveMinimum L' 1 := by
    refine le_successiveMinimum_one L' fun y hy hy0 => ?_
    obtain ⟨x, rfl⟩ := T.surjective y
    have hx : x ∈ L := (hmem x).1 hy
    have hx0 : x ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    by_cases hxV : x ∈ V
    · rw [hTV x hxV, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, ← div_eq_inv_mul,
        one_le_div₀ ha]
      exact hV x hx hx0
    · obtain ⟨v, hv, w, hw, rfl⟩ := V.exists_add_mem_mem_orthogonal x
      rw [map_add, hTV v hv, hTV' w hw]
      have horth : ⟪v, w⟫ = 0 := hw v hv
      have h1 : ‖a⁻¹ • v + b⁻¹ • w‖ ^ 2 = a⁻¹ ^ 2 * ‖v‖ ^ 2 + b⁻¹ ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth, norm_smul,
          norm_smul, mul_pow, mul_pow, norm_inv, norm_inv, Real.norm_of_nonneg ha.le,
          Real.norm_of_nonneg hb.le]
        ring
      have h2 : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, horth]
        ring
      have h3 : b ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [← h2]
        exact pow_le_pow_left₀ hb.le (hV' _ hx hxV) 2
      have h4 : b⁻¹ ^ 2 ≤ a⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_pos.2 hb).le (inv_anti₀ ha hab) 2
      have h5 : 1 ≤ ‖a⁻¹ • v + b⁻¹ • w‖ ^ 2 := by
        rw [h1]
        calc (1 : ℝ) = b⁻¹ ^ 2 * b ^ 2 := by field_simp
          _ ≤ b⁻¹ ^ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by gcongr
          _ = b⁻¹ ^ 2 * ‖v‖ ^ 2 + b⁻¹ ^ 2 * ‖w‖ ^ 2 := mul_add _ _ _
          _ ≤ _ := by gcongr
      exact (one_le_sq_iff₀ (norm_nonneg _)).1 h5
  have hγ := sq_successiveMinimum_le_hermite L'
  have hc' : 0 < ZLattice.covolume L' := ZLattice.covolume_pos L'
  rw [hE] at hγ
  have h1 : (1 : ℝ) ≤ hermiteConstant (2 * n) *
      ZLattice.covolume L' ^ (2 / (2 * n : ℕ) : ℝ) :=
    (one_le_pow₀ hmin).trans hγ
  have h2 : (1 : ℝ) ≤ hermiteConstant (2 * n) ^ n * ZLattice.covolume L' := by
    have h3 := one_le_pow₀ h1 (n := n)
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) n, ← Real.rpow_mul hc'.le] at h3
    have h4 : (2 / (2 * n : ℕ) : ℝ) * n = 1 := by
      push_cast
      field_simp
    rwa [h4, Real.rpow_one] at h3
  rw [hcov] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (a * b) ^ n)
  rw [mul_one] at h3
  refine h3.trans (le_of_eq ?_)
  rw [mul_pow, inv_pow, inv_pow]
  field_simp

end

universe u

/-- Transference for two blocks and an isodual lattice. -/
theorem twoBlock_main : TwoBlockStatement.{u} := by
  intro E _ _ _ _ L _ _ G n φ q hE hG hrank hq hdual
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hN : 0 < finrank ℝ E := finrank_pos
  have hn : 0 < n := by lia
  -- the similarity onto the dual lattice
  set T : E ≃ₗ[ℝ] E := φ.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ E q⁻¹ (inv_ne_zero hq.ne'))
    with hT
  have hTapp : ∀ x, T x = q⁻¹ • φ x := fun x => rfl
  have hmem : ∀ x, T x ∈ dualLattice L ↔ x ∈ L := by
    intro x
    rw [hdual]
    constructor
    · rintro ⟨y, hy, h⟩
      rw [← hTapp y] at h
      rwa [T.injective h]
    · exact fun hx => ⟨x, hx, rfl⟩
  have hmin : ∀ i, successiveMinimum (dualLattice L) i = q⁻¹ * successiveMinimum L i := fun i =>
    successiveMinimum_of_similarity L (dualLattice L) T (inv_pos.2 hq) (fun x => by
      rw [hTapp, norm_smul, norm_inv, Real.norm_of_nonneg hq.le, φ.norm_map]) hmem i
  set a := successiveMinimum L 1 with ha
  set b := successiveMinimum L (2 * n) with hb
  have ha0 : 0 ≤ a := successiveMinimum_nonneg L le_rfl
  have hab : a ≤ b := successiveMinimum_mono L le_rfl (by lia) hE.ge
  have hγ := hermiteConstant_nonneg L
  rw [hE] at hγ
  rcases ha0.eq_or_lt with h0 | ha'
  · rw [← h0, zero_mul]
    exact hγ
  -- the span of the vectors shorter than the last minimum
  set s : Set E := {x : E | x ∈ L ∧ ‖x‖ < b} with hs
  have hsL : span ℤ s ≤ L := span_le.2 fun x hx => hx.1
  have hsG : Preserves G (span ℤ s) := by
    intro g hg x hx
    have : span ℤ s ≤ (span ℤ s).comap (g.toLinearEquiv.toLinearMap.restrictScalars ℤ) :=
      span_le.2 fun y hy => subset_span ⟨hG g hg y hy.1, by simpa using hy.2⟩
    exact this hx
  have hsd := discreteTopology_of_le hsL
  have hsr : finrank ℝ (span ℝ s) = finrank ℤ (span ℤ s) := by
    rw [← finrank_span_coe, span_span_of_tower]
  have hlt : finrank ℝ (span ℝ s) < 2 * n := by
    have := finrank_span_lt L
    rwa [hE] at this
  rcases hrank _ hsL hsG with hr | hr | hr
  · -- one block
    have hbot : s ⊆ {0} := by
      intro x hx
      rw [← hsr] at hr
      have h1 : span ℝ s = ⊥ := finrank_eq_zero.1 hr
      have h2 : x ∈ span ℝ s := subset_span hx
      rwa [h1] at h2
    have hba : b ≤ a := le_successiveMinimum_one L fun x hx hx0 => by
      by_contra hlt
      exact hx0 (hbot ⟨hx, not_le.1 hlt⟩)
    have h := successiveMinimum_mul_le L
    rw [hE, hmin, ← ha] at h
    rw [hmin, ← hb, le_antisymm hba hab]
    exact h
  · -- two blocks
    have h1 := two_block_le L (span ℝ s) (hsr.trans hr) hE ha' hab
      (fun x hx h0 => successiveMinimum_one_le L hx h0)
      (fun x hx hxV => not_lt.1 fun h => hxV (subset_span ⟨hx, h⟩))
    have hcov := covolume_of_linearEquiv L (dualLattice L) T hmem
    have hprod := covolume_mul_covolume_dualLattice L
    have hdet : |LinearMap.det (T : E →ₗ[ℝ] E)| = q⁻¹ ^ (2 * n) := by
      have : (T : E →ₗ[ℝ] E) = q⁻¹ • (φ.toLinearEquiv : E →ₗ[ℝ] E) := rfl
      rw [this, LinearMap.det_smul, abs_mul, abs_det_isometry, mul_one, hE, abs_of_pos]
      positivity
    rw [hdet] at hcov
    rw [hcov] at hprod
    have hcpos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L
    have hcq : ZLattice.covolume L = q ^ n := by
      have : ZLattice.covolume L ^ 2 = (q ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2]
        have hq' : q ^ (2 * n) ≠ 0 := by positivity
        rw [inv_pow] at hprod
        field_simp at hprod
        linarith
      exact (pow_left_inj₀ hcpos.le (by positivity) two_ne_zero).1 this
    rw [hcq, ← mul_pow] at h1
    have h2 : a * b ≤ hermiteConstant (2 * n) * q :=
      le_of_pow_le_pow_left₀ hn.ne' (by positivity) h1
    rw [hmin, ← hb, mul_left_comm, ← div_eq_inv_mul, div_le_iff₀ hq]
    exact h2
  · rw [← hsr] at hr
    exact absurd hr hlt.ne

end LatticeTransference
