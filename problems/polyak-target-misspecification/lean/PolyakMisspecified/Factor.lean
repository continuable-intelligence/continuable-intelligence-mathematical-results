import PolyakMisspecified.Sanity

set_option autoImplicit false

/-!
# The one-step factor is attained in dimension at least two
-/

namespace PolyakMisspecified

open scoped RealInnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The maximum of `s ‖x‖` and the linear form given by `g`. -/
noncomputable def coneModel (s : ℝ) (g x : E) : ℝ := max (s * ‖x‖) ⟪g, x⟫

theorem mul_norm_le_coneModel (s : ℝ) (g x : E) : s * ‖x‖ ≤ coneModel s g x := le_max_left _ _

theorem coneModel_zero (s : ℝ) (g : E) : coneModel s g 0 = 0 := by simp [coneModel]

theorem minimizers_coneModel {s : ℝ} (hs : 0 < s) (g : E) : minimizers (coneModel s g) = {0} := by
  ext x
  rw [mem_minimizers, Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 := (mul_norm_le_coneModel s g x).trans (h 0)
    rw [coneModel_zero] at h1
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
  · rintro rfl y
    rw [coneModel_zero]
    exact (by positivity : 0 ≤ s * ‖y‖).trans (mul_norm_le_coneModel s g y)

theorem minValue_coneModel {s : ℝ} (hs : 0 < s) (g : E) : minValue (coneModel s g) = 0 := by
  rw [minValue_eq (x := (0 : E)) (by rw [minimizers_coneModel hs]; rfl), coneModel_zero]

theorem distMin_coneModel {s : ℝ} (hs : 0 < s) (g x : E) : distMin (coneModel s g) x = ‖x‖ := by
  rw [distMin, minimizers_coneModel hs, Metric.infDist_singleton, dist_zero_right]

theorem sharpLipschitz_coneModel {s G : ℝ} (hs : 0 < s) (hG : s ≤ G) {g : E} (hg : ‖g‖ ≤ G) :
    SharpLipschitz s G (coneModel s g) where
  convex := by
    have h1 : ConvexOn ℝ Set.univ (fun x : E => s * ‖x‖) := (convexOn_norm convex_univ).smul hs.le
    have h2 : ConvexOn ℝ Set.univ (fun x : E => ⟪g, x⟫) :=
      (innerₛₗ ℝ g).convexOn convex_univ
    exact h1.sup h2
  lipschitz := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm, coneModel, coneModel]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← mul_sub, abs_mul, abs_of_pos hs]
      exact mul_le_mul hG (abs_norm_sub_norm_le x y) (abs_nonneg _) (hs.le.trans hG)
    · rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  nonempty := ⟨0, by rw [minimizers_coneModel hs]; rfl⟩
  sharp x := by
    rw [distMin_coneModel hs, minValue_coneModel hs, sub_zero]
    exact mul_norm_le_coneModel s g x

/-- In dimension at least two there is an orthonormal pair. -/
theorem exists_orthonormal_pair (h : 1 < Module.rank ℝ E) :
    ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans h)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank h hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set z : E := y - (⟪x, y⟫ / ‖x‖ ^ 2) • x with hz
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 := LinearIndependent.pair_iff.1 hy (-(⟪x, y⟫ / ‖x‖ ^ 2)) 1 (by
      rw [neg_smul, one_smul, add_comm, ← sub_eq_add_neg, ← hz, h0])
    exact one_ne_zero h1.2
  have hxz : ⟪x, z⟫ = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  refine ⟨‖x‖⁻¹ • x, ‖z‖⁻¹ • z, norm_smul_inv_norm hx, norm_smul_inv_norm hz0, ?_⟩
  rw [inner_smul_left, inner_smul_right, hxz]
  simp

theorem factorAttained : FactorAttained.{u} := by
  intro E _ _ hrank s G δ d hs hG hδ hd
  have hG0 : 0 < G := hs.trans_le hG
  have hd0 : 0 < d := (div_nonneg hδ hs.le).trans_lt hd
  obtain ⟨e₁, e₂, h1, h2, h12⟩ := exists_orthonormal_pair hrank
  have hw : 0 ≤ G ^ 2 - s ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hs.le hG 2)
  set w := Real.sqrt (G ^ 2 - s ^ 2) with hwdef
  set g : E := s • e₁ + w • e₂ with hgdef
  have hgsq : ‖g‖ ^ 2 = G ^ 2 := by
    rw [hgdef, norm_add_sq_real, inner_smul_left, inner_smul_right, h12, norm_smul, norm_smul, h1,
      h2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hwdef,
      Real.sq_sqrt hw]
    simp
  have hgn : ‖g‖ = G := by
    rw [← abs_of_pos hG0, ← abs_of_nonneg (norm_nonneg g)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hgsq
  have hge : ⟪g, e₁⟫ = s := by
    rw [hgdef, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, h1,
      real_inner_comm, h12]
    simp
  have hx : ‖d • e₁‖ = d := by rw [norm_smul, h1, mul_one, Real.norm_of_nonneg hd0.le]
  have hgx : ⟪g, d • e₁⟫ = s * d := by rw [inner_smul_right, hge, mul_comm]
  have hfx : coneModel s g (d • e₁) = s * d := by rw [coneModel, hx, hgx, max_self]
  refine ⟨coneModel s g, d • e₁, _, sharpLipschitz_coneModel hs hG hgn.le,
    by rw [distMin_coneModel hs, hx], Or.inr ⟨?_, g, fun y => ?_, rfl⟩, ?_⟩
  · rw [minimizers_coneModel hs, Set.mem_singleton_iff]
    intro h0
    rw [h0, norm_zero] at hx
    exact hd0.ne hx
  · rw [hfx, inner_sub_right, hgx]
    have : ⟪g, y⟫ ≤ coneModel s g y := le_max_right _ _
    linarith
  · rw [distMin_coneModel hs, minValue_coneModel hs, hfx, norm_sub_sq_real, hx,
      inner_smul_right, real_inner_comm, hgx, norm_smul, mul_pow, hgsq, Real.norm_eq_abs, sq_abs]
    field_simp
    ring

end PolyakMisspecified
