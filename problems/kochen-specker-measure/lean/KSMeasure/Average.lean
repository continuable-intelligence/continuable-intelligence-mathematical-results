import KSMeasure.Statement

/-! # Averaging over the orthogonal group -/

set_option autoImplicit false

namespace KSMeasure

open MeasureTheory Metric Matrix Set
open scoped Pointwise

/-- The orthogonal group of three-dimensional space. -/
abbrev G := ↥(Matrix.orthogonalGroup (Fin 3) ℝ)

instance : MeasurableSpace G := borel G

instance : BorelSpace G := ⟨rfl⟩

theorem orthogonal_mul (g : G) : (g.1)ᵀ * g.1 = 1 := by
  have := mem_unitaryGroup_iff'.1 g.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

instance : CompactSpace G := by
  have hb : IsCompact (Set.pi univ fun _ : Fin 3 => Set.pi univ fun _ : Fin 3 =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset hb
    (isClosed_unitary (R := Matrix (Fin 3) (Fin 3) ℝ)) ?_)
  intro M hM i _ j _
  have h := orthogonal_mul ⟨M, hM⟩
  have h1 : ∑ k, M k j * M k j = 1 := by
    have := congrFun (congrFun h j) j
    simpa [Matrix.mul_apply] using this
  have h2 : M i j * M i j ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun k => M k j * M k j) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  constructor <;> nlinarith

/-- The action of an orthogonal matrix on vectors. -/
noncomputable def mv (g : G) (x : E3) : E3 := WithLp.toLp 2 (g.1 *ᵥ x.ofLp)

theorem inner_eq_sum (x y : E3) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem inner_mv (g : G) (x y : E3) : inner ℝ (mv g x) (mv g y) = inner ℝ x y := by
  rw [inner_eq_sum, inner_eq_sum]
  change (g.1 *ᵥ x.ofLp) ⬝ᵥ (g.1 *ᵥ y.ofLp) = x.ofLp ⬝ᵥ y.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, orthogonal_mul, Matrix.vecMul_one]

theorem mv_mul (g h : G) (x : E3) : mv (g * h) x = mv g (mv h x) := by
  simp [mv, Matrix.mulVec_mulVec]

theorem mv_one (x : E3) : mv 1 x = x := by simp [mv]

/-- The isometry of an orthogonal matrix. -/
noncomputable def isom (g : G) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearEquiv.isometryOfInner
    { toFun := mv g
      invFun := mv g⁻¹
      map_add' := fun x y => by simp [mv, Matrix.mulVec_add]
      map_smul' := fun c x => by simp [mv, Matrix.mulVec_smul]
      left_inv := fun x => by rw [← mv_mul, inv_mul_cancel, mv_one]
      right_inv := fun x => by rw [← mv_mul, mul_inv_cancel, mv_one] }
    (inner_mv g)

theorem isom_apply (g : G) (x : E3) : isom g x = mv g x := rfl

/-- The action on the sphere. -/
noncomputable def act (g : G) (w : S2) : S2 :=
  ⟨mv g w, by
    have h : ‖isom g (w : E3)‖ = ‖(w : E3)‖ := (isom g).norm_map _
    rw [isom_apply] at h
    rw [mem_sphere_zero_iff_norm, h]
    exact mem_sphere_zero_iff_norm.1 w.2⟩

theorem act_mul (g h : G) (w : S2) : act (g * h) w = act g (act h w) :=
  Subtype.ext (mv_mul g h w)

theorem act_one (w : S2) : act 1 w = w := Subtype.ext (mv_one _)

theorem continuous_act : Continuous fun p : G × S2 => act p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul ?_ ?_
  · exact (continuous_subtype_val.comp continuous_fst).matrix_elem i j
  · exact (EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd)

/-- The orthogonal group acts transitively on the sphere. -/
theorem exists_act (w w' : S2) : ∃ h : G, act h w = w' := by
  have hw : ‖(w : E3)‖ = ‖(w' : E3)‖ := by
    rw [mem_sphere_zero_iff_norm.1 w.2, mem_sphere_zero_iff_norm.1 w'.2]
  let R : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ((w : E3) - w'))ᗮ.reflection
  have hR : R w = w' := Submodule.reflection_sub hw
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => R (EuclideanSpace.single j 1) i
  have hM : ∀ x : E3, ∀ i, R x i = (M *ᵥ x.ofLp) i := by
    intro x i
    have h8 : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [h8, map_sum]
    simp only [map_smul]
    rw [Matrix.mulVec, dotProduct]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, M, Matrix.of_apply,
      WithLp.ofLp_smul, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hMM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h9 : inner ℝ (R (EuclideanSpace.single i 1)) (R (EuclideanSpace.single j 1)) =
        inner ℝ (EuclideanSpace.single i (1 : ℝ) : E3) (EuclideanSpace.single j (1 : ℝ)) :=
      R.inner_map_map _ _
    rw [inner_eq_sum, EuclideanSpace.inner_single_left] at h9
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [h9]
    simp [Matrix.one_apply]
  have hMG : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hMM]
  refine ⟨⟨M, hMG⟩, Subtype.ext ?_⟩
  change mv ⟨M, hMG⟩ (w : E3) = w'
  rw [← hR]
  ext i
  exact (hM w i).symm

/-- The surface measure is invariant. -/
theorem surface_act (g : G) {A : Set S2} (hA : MeasurableSet A) :
    surface (act g ⁻¹' A) = surface A := by
  have hc : Continuous (act g) := continuous_act.comp (Continuous.prodMk_right g)
  have hA' : MeasurableSet (act g ⁻¹' A) := hc.measurable hA
  rw [surface, Measure.toSphere_apply' _ hA, Measure.toSphere_apply' _ hA']
  congr 1
  have h1 : Ioo (0 : ℝ) 1 • ((↑) '' (act g ⁻¹' A) : Set E3) =
      (isom g) ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' A : Set E3)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨act g w, hw, rfl⟩, ?_⟩
      rw [map_smul]
      rfl
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨act g⁻¹ w, ?_, rfl⟩, ?_⟩
      · rw [← act_mul, mul_inv_cancel, act_one]
        exact hw
      · have h2 : isom g (r • ((act g⁻¹ w : S2) : E3)) = isom g x := by
          rw [map_smul, ← hx, isom_apply]
          congr 1
          have h3 : act g (act g⁻¹ w) = w := by rw [← act_mul, mul_inv_cancel, act_one]
          exact congrArg Subtype.val h3
        exact (isom g).injective h2
  rw [h1]
  have hp : MeasurePreserving (isom g).toHomeomorph.toMeasurableEquiv :=
    (isom g).measurePreserving
  exact hp.measure_preimage_equiv _

/-- The normalized Haar measure. -/
noncomputable def haarG : Measure G := Measure.haar

instance : IsFiniteMeasure haarG := by
  unfold haarG
  infer_instance

theorem haarG_univ_ne_zero : haarG univ ≠ 0 := by
  unfold haarG
  exact isOpen_univ.measure_ne_zero _ univ_nonempty

/-- The share of the rotations that move a point into a set. -/
noncomputable def share (A : Set S2) (w : S2) : ENNReal := haarG {g | act g⁻¹ w ∈ A}

theorem share_act (A : Set S2) (h : G) (w : S2) : share A (act h w) = share A w := by
  have e : {g : G | act g⁻¹ (act h w) ∈ A} = (fun g => h⁻¹ * g) ⁻¹' {g | act g⁻¹ w ∈ A} := by
    ext g
    change act g⁻¹ (act h w) ∈ A ↔ act (h⁻¹ * g)⁻¹ w ∈ A
    rw [← act_mul, _root_.mul_inv_rev, inv_inv]
  rw [share, e, haarG, measure_preimage_mul]
  rfl

theorem share_const (A : Set S2) (w w' : S2) : share A w = share A w' := by
  obtain ⟨h, rfl⟩ := exists_act w w'
  exact (share_act A h w).symm

/-- **Averaging.** -/
theorem share_mul (A : Set S2) (hA : MeasurableSet A) (w : S2) :
    share A w * surface univ = haarG univ * surface A := by
  have : IsFiniteMeasure surface := by
    unfold surface
    infer_instance
  let B : Set (G × S2) := {p | act p.1⁻¹ p.2 ∈ A}
  have hB : MeasurableSet B := by
    have hc : Continuous fun p : G × S2 => act p.1⁻¹ p.2 :=
      continuous_act.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
    exact hc.measurable hA
  have h1 : (haarG.prod surface) B = ∫⁻ g, surface A ∂haarG := by
    rw [Measure.prod_apply hB]
    refine lintegral_congr fun g => ?_
    exact surface_act g⁻¹ hA
  have h2 : (haarG.prod surface) B = ∫⁻ _, share A w ∂surface := by
    rw [Measure.prod_apply_symm hB]
    refine lintegral_congr fun w' => ?_
    exact share_const A w' w
  rw [lintegral_const] at h1 h2
  rw [← h2, h1, mul_comm]

end KSMeasure
