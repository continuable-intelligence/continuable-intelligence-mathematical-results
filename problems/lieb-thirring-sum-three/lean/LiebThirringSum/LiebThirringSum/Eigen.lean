import LiebThirringSum.Sanity

set_option autoImplicit false

/-!
# Weak eigenfunctions: the energy identity, orthogonality, and the eigenspace

* energy identity (`eigen_identity`): a weak eigenfunction `u` of `-Δ - V`, eigenvalue `E`, weak
  gradient `G`, satisfies `Σ_i ∫ |G_i|² - ∫ V |u|² = E ∫ |u|²` (test the equation with `φ = u`).
* orthogonality (`l2_orthogonal_of_ne`): weak eigenfunctions of different eigenvalues are
  orthogonal in `L²(ℝ³)` (the form is Hermitian).
* Every element of the eigenspace (the span in `L²(ℝ³)` of the weak eigenfunctions) is itself a
  weak eigenfunction (`isWeakEigenfunction_of_mem_eigenspace`): the weak equation is linear in `u`
  and does not see changes of `u` on a null set.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringSum

theorem conj_mul_self_eq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']
  push_cast
  rfl

/-- The energy identity of a weak eigenfunction: testing the equation with `φ = u` gives
`Σ_i ∫ |G_i|² - ∫ V |u|² = E ∫ |u|²`. -/
theorem eigen_identity {V : E3 → ℝ} {E : ℝ} {u : E3 → ℂ} (h : IsWeakEigenfunction V E u) :
    ∃ G : Fin 3 → E3 → ℂ, IsInFormDomain V u G ∧
      (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) - ∫ x, V x * ‖u x‖ ^ 2 = E * ∫ x, ‖u x‖ ^ 2 := by
  obtain ⟨G, hG, hq⟩ := h
  refine ⟨G, hG, ?_⟩
  have key := hq u G hG
  have h1 : ∀ i : Fin 3, ∫ x, starRingEnd ℂ (G i x) * G i x = ((∫ x, ‖G i x‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ conj_mul_self_eq _)
  have h2 : ∫ x, (V x : ℂ) * (starRingEnd ℂ (u x) * u x) =
      ((∫ x, V x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [conj_mul_self_eq]
    push_cast
    ring
  have h3 : ∫ x, starRingEnd ℂ (u x) * u x = ((∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ conj_mul_self_eq _)
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, h2, h3] at key
  exact_mod_cast key

theorem conj_integral_conj_mul (f g : E3 → ℂ) :
    starRingEnd ℂ (∫ x, starRingEnd ℂ (f x) * g x) = ∫ x, starRingEnd ℂ (g x) * f x := by
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

theorem conj_integral_potential (V : E3 → ℝ) (f g : E3 → ℂ) :
    starRingEnd ℂ (∫ x, (V x : ℂ) * (starRingEnd ℂ (f x) * g x)) =
      ∫ x, (V x : ℂ) * (starRingEnd ℂ (g x) * f x) := by
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- Orthogonality: weak eigenfunctions of different eigenvalues are orthogonal in `L²(ℝ³)`. -/
theorem l2_orthogonal_of_ne {V : E3 → ℝ} {E E' : ℝ} (hne : E ≠ E') {u w : E3 → ℂ}
    (hu : IsWeakEigenfunction V E u) (hw : IsWeakEigenfunction V E' w) :
    ∫ x, starRingEnd ℂ (u x) * w x = 0 := by
  obtain ⟨G, hG, hqu⟩ := hu
  obtain ⟨H, hH, hqw⟩ := hw
  have a := hqw u G hG
  have b := congrArg (starRingEnd ℂ) (hqu w H hH)
  simp only [map_sub, map_sum, map_mul, Complex.conj_ofReal, conj_integral_conj_mul,
    conj_integral_potential] at b
  have hab : (E' : ℂ) * ∫ x, starRingEnd ℂ (u x) * w x = E * ∫ x, starRingEnd ℂ (u x) * w x :=
    a.symm.trans b
  have hz : ((E' : ℂ) - E) * ∫ x, starRingEnd ℂ (u x) * w x = 0 := by
    rw [sub_mul, hab, sub_self]
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd (by exact_mod_cast (sub_eq_zero.1 h).symm) hne
  · exact h

/-! ## The weak equation is linear and does not see null sets -/

theorem isWeakEigenfunction_congr {V : E3 → ℝ} {E : ℝ} {u u' : E3 → ℂ}
    (h : IsWeakEigenfunction V E u) (huu : u =ᵐ[volume] u') : IsWeakEigenfunction V E u' := by
  obtain ⟨G, ⟨⟨hu2, hG⟩, hVu⟩, hq⟩ := h
  have hpot : Integrable (fun x ↦ V x * ‖u' x‖ ^ 2) :=
    hVu.congr (huu.mono fun x hx ↦ by simp only [hx])
  refine ⟨G, ⟨⟨hu2.ae_eq huu, fun i ↦ ⟨(hG i).1, fun φ hφ hφc ↦ ?_⟩⟩, hpot⟩, fun φ H hH ↦ ?_⟩
  · rw [← (hG i).2 φ hφ hφc]
    exact integral_congr_ae (huu.mono fun x hx ↦ by simp only [hx])
  · have e1 : ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u' x) =
        ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x) :=
      integral_congr_ae (huu.mono fun x hx ↦ by simp only [hx])
    have e2 : ∫ x, starRingEnd ℂ (φ x) * u' x = ∫ x, starRingEnd ℂ (φ x) * u x :=
      integral_congr_ae (huu.mono fun x hx ↦ by simp only [hx])
    rw [e1, e2]
    exact hq φ H hH

theorem isWeakEigenfunction_zero (V : E3 → ℝ) (E : ℝ) : IsWeakEigenfunction V E 0 := by
  refine ⟨0, ⟨⟨MemLp.zero, fun i ↦ ⟨MemLp.zero, fun φ _ _ ↦ by simp⟩⟩, by simp⟩, fun φ H _ ↦ ?_⟩
  simp

theorem integrable_potential_add {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V) {u w : E3 → ℂ} (hu : MemLp u 2) (hw : MemLp w 2)
    (hVu : Integrable fun x ↦ V x * ‖u x‖ ^ 2) (hVw : Integrable fun x ↦ V x * ‖w x‖ ^ 2) :
    Integrable (fun x ↦ V x * ‖u x + w x‖ ^ 2) := by
  refine Integrable.mono' ((hVu.add hVw).const_mul 2) ?_ ?_
  · exact hVm.mul ((hu.1.add hw.1).norm.pow 2)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hn : ‖u x + w x‖ ^ 2 ≤ 2 * (‖u x‖ ^ 2 + ‖w x‖ ^ 2) := by
      have := norm_add_le (u x) (w x)
      nlinarith [norm_nonneg (u x + w x), norm_nonneg (u x), norm_nonneg (w x),
        sq_nonneg (‖u x‖ - ‖w x‖)]
    rw [Real.norm_of_nonneg (mul_nonneg (hV0 x) (sq_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left hn (hV0 x)]

theorem isWeakEigenfunction_add {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V) {E : ℝ} {u w : E3 → ℂ} (hu : IsWeakEigenfunction V E u)
    (hw : IsWeakEigenfunction V E w) : IsWeakEigenfunction V E (fun x ↦ u x + w x) := by
  obtain ⟨G, hGd, hqu⟩ := hu
  obtain ⟨H, hHd, hqw⟩ := hw
  obtain ⟨⟨hu2, hG⟩, hVu⟩ := hGd
  obtain ⟨⟨hw2, hH⟩, hVw⟩ := hHd
  refine ⟨fun i x ↦ G i x + H i x, ⟨⟨hu2.add hw2, fun i ↦ ⟨(hG i).1.add (hH i).1,
    fun φ hφ hφc ↦ ?_⟩⟩, integrable_potential_add hV0 hVm hu2 hw2 hVu hVw⟩, fun φ K hK ↦ ?_⟩
  · have a := (hG i).2 φ hφ hφc
    have b := (hH i).2 φ hφ hφc
    have e1 : ∫ x, (u x + w x) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        (∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
          ∫ x, w x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      rw [← integral_add (integrable_weak_left hu2 hφ hφc i) (integrable_weak_left hw2 hφ hφc i)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    have e2 : ∫ x, (G i x + H i x) * φ x = (∫ x, G i x * φ x) + ∫ x, H i x * φ x := by
      rw [← integral_add (integrable_weak_right (hG i).1 hφ hφc)
        (integrable_weak_right (hH i).1 hφ hφc)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    rw [e1, e2, a, b]
    ring
  · have a := hqu φ K hK
    have b := hqw φ K hK
    obtain ⟨⟨hφ2, hK2⟩, hVφ⟩ := hK
    have e1 : ∀ i : Fin 3, ∫ x, starRingEnd ℂ (K i x) * (G i x + H i x) =
        (∫ x, starRingEnd ℂ (K i x) * G i x) + ∫ x, starRingEnd ℂ (K i x) * H i x := by
      intro i
      rw [← integral_add (integrable_l2Inner (hK2 i).1 (hG i).1)
        (integrable_l2Inner (hK2 i).1 (hH i).1)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    have e2 : ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * (u x + w x)) =
        (∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x)) +
          ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * w x) := by
      rw [← integral_add (integrable_potential hV0 hVm hu2 hφ2 hVu hVφ)
        (integrable_potential hV0 hVm hw2 hφ2 hVw hVφ)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    have e3 : ∫ x, starRingEnd ℂ (φ x) * (u x + w x) =
        (∫ x, starRingEnd ℂ (φ x) * u x) + ∫ x, starRingEnd ℂ (φ x) * w x := by
      rw [← integral_add (integrable_l2Inner hφ2 hu2) (integrable_l2Inner hφ2 hw2)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    rw [Finset.sum_congr rfl fun i _ ↦ e1 i, Finset.sum_add_distrib, e2, e3]
    linear_combination a + b

theorem isWeakEigenfunction_smul {V : E3 → ℝ} {E : ℝ} {u : E3 → ℂ}
    (hu : IsWeakEigenfunction V E u) (c : ℂ) : IsWeakEigenfunction V E (fun x ↦ c * u x) := by
  obtain ⟨G, ⟨⟨hu2, hG⟩, hVu⟩, hq⟩ := hu
  have hpot : Integrable (fun x ↦ V x * ‖c * u x‖ ^ 2) := by
    refine (hVu.const_mul (‖c‖ ^ 2)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [norm_mul]
    ring
  refine ⟨fun i x ↦ c * G i x, ⟨⟨hu2.const_mul c, fun i ↦ ⟨(hG i).1.const_mul c,
    fun φ hφ hφc ↦ ?_⟩⟩, hpot⟩, fun φ K hK ↦ ?_⟩
  · have a := (hG i).2 φ hφ hφc
    have e1 : ∫ x, c * u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        c * ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    have e2 : ∫ x, c * G i x * φ x = c * ∫ x, G i x * φ x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    rw [e1, e2, a]
    ring
  · have a := hq φ K hK
    have e1 : ∀ i : Fin 3, ∫ x, starRingEnd ℂ (K i x) * (c * G i x) =
        c * ∫ x, starRingEnd ℂ (K i x) * G i x := by
      intro i
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    have e2 : ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * (c * u x)) =
        c * ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    have e3 : ∫ x, starRingEnd ℂ (φ x) * (c * u x) = c * ∫ x, starRingEnd ℂ (φ x) * u x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only; ring)
    rw [Finset.sum_congr rfl fun i _ ↦ e1 i, ← Finset.mul_sum, e2, e3]
    linear_combination c * a

/-- Every element of the eigenspace of `E` is a weak eigenfunction with eigenvalue `E`: the set of
weak eigenfunctions in `L²(ℝ³)` is already a subspace, so the span adds nothing. -/
theorem isWeakEigenfunction_of_mem_eigenspace {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V) {E : ℝ} {f : Lp ℂ 2 (volume : Measure E3)}
    (hf : f ∈ eigenspace V E) : IsWeakEigenfunction V E f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    exact isWeakEigenfunction_congr (isWeakEigenfunction_zero V E) (Lp.coeFn_zero _ _ _).symm
  | add x y _ _ hx hy =>
    refine isWeakEigenfunction_congr (isWeakEigenfunction_add hV0 hVm hx hy) ?_
    filter_upwards [Lp.coeFn_add x y] with z hz
    rw [hz, Pi.add_apply]
  | smul c x _ hx =>
    refine isWeakEigenfunction_congr (isWeakEigenfunction_smul hx c) ?_
    filter_upwards [Lp.coeFn_smul c x] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul]

end LiebThirringSum
