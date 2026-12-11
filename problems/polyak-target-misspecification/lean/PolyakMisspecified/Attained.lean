import PolyakMisspecified.Sanity

set_option autoImplicit false

/-!
# The radius is attained

The function is `f x = max (s ‖x‖) (G ‖x‖ - (G / s + 1) δ)`. Its subgradients are radial, the first
step enters the ball of radius `δ / s`, and from there every step lands on the sphere.
-/

namespace PolyakMisspecified

open Filter
open scoped RealInnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial profile. -/
noncomputable def profile (s G δ r : ℝ) : ℝ := max (s * r) (G * r - (G / s + 1) * δ)

/-- The radial function. -/
noncomputable def radialModel (s G δ : ℝ) (x : E) : ℝ := profile s G δ ‖x‖

section Profile

variable {s G δ : ℝ}

theorem mul_le_profile (r : ℝ) : s * r ≤ profile s G δ r := le_max_left _ _

theorem sub_le_profile (r : ℝ) : G * r - (G / s + 1) * δ ≤ profile s G δ r := le_max_right _ _

theorem profile_of_le (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {r : ℝ} (hr : r ≤ δ / s + δ / G) :
    profile s G δ r = s * r := by
  have hG0 : 0 < G := hs.trans_le hG
  refine max_eq_left ?_
  have h1 : (G - s) * r ≤ (G - s) * (δ / s + δ / G) :=
    mul_le_mul_of_nonneg_left hr (sub_nonneg.2 hG)
  have h2 : (G / s + 1) * δ - (G - s) * (δ / s + δ / G) = δ + s * δ / G := by
    field_simp
    ring
  have h3 : 0 ≤ s * δ / G := by positivity
  linarith

theorem profile_zero (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) : profile s G δ 0 = 0 := by
  have hG0 : 0 < G := hs.trans_le hG
  rw [profile_of_le hs hG hδ (by positivity), mul_zero]

theorem abs_profile_sub_le (hs : 0 < s) (hG : s ≤ G) (r t : ℝ) :
    |profile s G δ r - profile s G δ t| ≤ G * |r - t| := by
  have hG0 : 0 < G := hs.trans_le hG
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (le_of_eq ?_))
  · rw [← mul_sub, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right hG (abs_nonneg _)
  · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hG0]

/-- Far out the profile has slope `G`. -/
theorem exists_outer (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 ≤ r ∧ profile s G δ (r + 1) - profile s G δ r = G := by
  have hG0 : 0 < G := hs.trans_le hG
  rcases hG.eq_or_lt with rfl | hlt
  · refine ⟨0, le_rfl, ?_⟩
    have h : ∀ r, profile s s δ r = s * r := fun r =>
      max_eq_left (by have : 0 < (s / s + 1) * δ := by positivity
                      linarith)
    rw [h, h]; ring
  · have hc : 0 < (G / s + 1) * δ := by positivity
    have hGs : 0 < G - s := sub_pos.2 hlt
    have h : ∀ r, (G / s + 1) * δ / (G - s) ≤ r →
        profile s G δ r = G * r - (G / s + 1) * δ := fun r hr => by
      rw [div_le_iff₀ hGs] at hr
      exact max_eq_right (by linarith)
    refine ⟨(G / s + 1) * δ / (G - s), by positivity, ?_⟩
    rw [h _ (by linarith), h _ le_rfl]; ring

end Profile

section Model

variable {s G δ : ℝ}

omit [InnerProductSpace ℝ E] in
theorem minimizers_radialModel (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) :
    minimizers (radialModel s G δ : E → ℝ) = {0} := by
  have h0 : radialModel s G δ (0 : E) = 0 := by rw [radialModel, norm_zero, profile_zero hs hG hδ]
  ext x
  rw [mem_minimizers, Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 := (mul_le_profile (s := s) (G := G) (δ := δ) ‖x‖).trans (h 0)
    rw [h0] at h1
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg x])
  · rintro rfl y
    rw [h0]
    exact (by positivity : 0 ≤ s * ‖y‖).trans (mul_le_profile _)

omit [InnerProductSpace ℝ E] in
theorem minValue_radialModel (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) :
    minValue (radialModel s G δ : E → ℝ) = 0 := by
  rw [minValue_eq (x := (0 : E)) (by rw [minimizers_radialModel hs hG hδ]; rfl), radialModel,
    norm_zero, profile_zero hs hG hδ]

omit [InnerProductSpace ℝ E] in
theorem distMin_radialModel (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) (x : E) :
    distMin (radialModel s G δ : E → ℝ) x = ‖x‖ := by
  rw [distMin, minimizers_radialModel hs hG hδ, Metric.infDist_singleton, dist_zero_right]

theorem sharpLipschitz_radialModel (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) :
    SharpLipschitz s G (radialModel s G δ : E → ℝ) where
  convex := by
    have h1 : ConvexOn ℝ Set.univ (fun x : E => s * ‖x‖) := (convexOn_norm convex_univ).smul hs.le
    have h2 : ConvexOn ℝ Set.univ (fun x : E => G * ‖x‖ - (G / s + 1) * δ) :=
      ((convexOn_norm convex_univ).smul (hs.le.trans hG)).sub (concaveOn_const _ convex_univ)
    exact h1.sup h2
  lipschitz := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_profile_sub_le hs hG _ _).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (hs.le.trans hG))
  nonempty := ⟨0, by rw [minimizers_radialModel hs hG hδ]; rfl⟩
  sharp x := by
    rw [distMin_radialModel hs hG hδ, minValue_radialModel hs hG hδ, sub_zero]
    exact mul_le_profile _

theorem le_of_lipschitzWith (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {e : E} (he : ‖e‖ = 1) {G' : ℝ}
    (h : LipschitzWith G'.toNNReal (radialModel s G δ : E → ℝ)) : G ≤ G' := by
  obtain ⟨r, hr, hrG⟩ := exists_outer hs hG hδ
  have h1 := h.dist_le_mul ((r + 1) • e) (r • e)
  rw [dist_eq_norm ((r + 1) • e), ← sub_smul, add_sub_cancel_left, one_smul, he, mul_one,
    Real.dist_eq,
    radialModel, radialModel, norm_smul, norm_smul, he, mul_one, mul_one,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r + 1), hrG,
    abs_of_pos (hs.trans_le hG), Real.coe_toNNReal'] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd (hs.trans_le hG) (not_lt.2 h2)

theorem le_of_isSharp (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {e : E} (he : ‖e‖ = 1) {s' : ℝ}
    (h : IsSharp s' (radialModel s G δ : E → ℝ)) : s' ≤ s := by
  have hG0 : 0 < G := hs.trans_le hG
  have hρ : 0 < δ / s := div_pos hδ hs
  have h1 := h ((δ / s) • e)
  have hn : ‖(δ / s) • e‖ = δ / s := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hρ.le]
  rw [distMin_radialModel hs hG hδ, minValue_radialModel hs hG hδ, sub_zero, radialModel, hn,
    profile_of_le hs hG hδ (by linarith [div_pos hδ hG0])] at h1
  exact le_of_mul_le_mul_right h1 hρ

/-- Subgradients of a radial function are radial. -/
theorem subgradient_radial {x g : E} (hg : IsSubgradientAt (radialModel s G δ : E → ℝ) x g) :
    ‖x‖ • g = ‖g‖ • x := by
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg0
  have h1 := hg ((‖x‖ / ‖g‖) • g)
  have hn : ‖(‖x‖ / ‖g‖) • g‖ = ‖x‖ := by
    rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ hgn]
  rw [radialModel, radialModel, hn, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  have h2 : ‖x‖ / ‖g‖ * ‖g‖ ^ 2 = ‖g‖ * ‖x‖ := by field_simp
  have h3 : ⟪g, x⟫ = ‖g‖ * ‖x‖ := le_antisymm (real_inner_le_norm g x) (by linarith)
  have h4 := inner_eq_norm_mul_iff_real.1 h3
  rw [h4]

/-- The norm of a subgradient outside the minimizer is a subgradient of the profile. -/
theorem subgradient_bounds {x g : E} (hx : x ≠ 0)
    (hg : IsSubgradientAt (radialModel s G δ : E → ℝ) x g) {t : ℝ} (ht : 0 ≤ t) :
    profile s G δ ‖x‖ + ‖g‖ * (t - ‖x‖) ≤ profile s G δ t := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hrad := subgradient_radial hg
  have hgx : g = (‖g‖ / ‖x‖) • x := by
    rw [div_eq_inv_mul, mul_smul, ← hrad, smul_smul, inv_mul_cancel₀ hxn.ne', one_smul]
  have h1 := hg ((t / ‖x‖) • x)
  have hn : ‖(t / ‖x‖) • x‖ = t := by
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hxn.ne']
  have hin : ⟪g, (t / ‖x‖) • x - x⟫ = ‖g‖ * (t - ‖x‖) := by
    have h2 : ⟪g, x⟫ = ‖g‖ * ‖x‖ := by
      conv_lhs => rw [hgx]
      rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
      field_simp
    rw [inner_sub_right, inner_smul_right, h2]
    field_simp
  rwa [radialModel, radialModel, hn, hin] at h1

/-- The Polyak step is radial, with step length `(f x + δ) / ‖g‖`. -/
theorem step_radial (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {x g : E} (hx : x ≠ 0)
    (hg : IsSubgradientAt (radialModel s G δ : E → ℝ) x g) (hg0 : g ≠ 0) :
    x - ((radialModel s G δ x - (minValue (radialModel s G δ : E → ℝ) - δ)) / ‖g‖ ^ 2) • g =
      ((‖x‖ - (profile s G δ ‖x‖ + δ) / ‖g‖) / ‖x‖) • x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  have hgx : g = (‖g‖ / ‖x‖) • x := by
    rw [div_eq_inv_mul, mul_smul, ← subgradient_radial hg, smul_smul, inv_mul_cancel₀ hxn.ne',
      one_smul]
  rw [minValue_radialModel hs hG hδ, radialModel]
  conv_lhs => rw [show ∀ c : ℝ, c • g = (c * (‖g‖ / ‖x‖)) • x from fun c => by
    rw [mul_smul, ← hgx]]
  conv_lhs => rw [← one_smul ℝ x, smul_smul, mul_one, ← sub_smul, one_smul]
  congr 1
  field_simp
  ring

/-- The first step outside the minimizer enters the ball of radius `δ / s`. -/
theorem norm_step_le (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {x g : E} (hx : x ≠ 0)
    (hg : IsSubgradientAt (radialModel s G δ : E → ℝ) x g) (hg0 : g ≠ 0) :
    |‖x‖ - (profile s G δ ‖x‖ + δ) / ‖g‖| ≤ δ / s := by
  have hG0 : 0 < G := hs.trans_le hG
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  have hρ : 0 < δ / s := div_pos hδ hs
  have hφ := mul_le_profile (s := s) (G := G) (δ := δ) ‖x‖
  have hφ0 : 0 < profile s G δ ‖x‖ := (mul_pos hs hxn).trans_le hφ
  have hlow : profile s G δ ‖x‖ ≤ ‖g‖ * ‖x‖ := by
    have := subgradient_bounds hx hg le_rfl
    rw [profile_zero hs hG hδ] at this
    linarith
  have hup : ‖g‖ ≤ G := by
    have h1 := subgradient_bounds hx hg (t := ‖x‖ + 1) (by linarith)
    have h2 := (le_abs_self _).trans (abs_profile_sub_le (δ := δ) hs hG (‖x‖ + 1) ‖x‖)
    rw [add_sub_cancel_left, abs_one, mul_one] at h2
    rw [add_sub_cancel_left, mul_one] at h1
    linarith
  rw [abs_le]
  constructor
  · have h1 : (profile s G δ ‖x‖ + δ) / ‖g‖ ≤ ‖x‖ + δ / s := by
      rw [div_le_iff₀ hgn]
      have h2 : s ≤ ‖g‖ := by
        by_contra h
        push Not at h
        nlinarith
      have h3 : δ = s * (δ / s) := by field_simp
      have h4 : s * (δ / s) ≤ ‖g‖ * (δ / s) := mul_le_mul_of_nonneg_right h2 hρ.le
      linarith
    linarith
  · have h1 : (profile s G δ ‖x‖ + δ) / G ≤ (profile s G δ ‖x‖ + δ) / ‖g‖ :=
      div_le_div_of_nonneg_left (by linarith) hgn hup
    have h2 : ‖x‖ - δ / s ≤ (profile s G δ ‖x‖ + δ) / G := by
      rw [le_div_iff₀ hG0]
      have h3 := sub_le_profile (s := s) (G := G) (δ := δ) ‖x‖
      have h4 : (G / s + 1) * δ = G * (δ / s) + δ := by ring
      linarith
    linarith

/-- At a point of the punctured ball of radius `δ / s` every subgradient has norm `s`. -/
theorem norm_subgradient_of_le (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {x g : E} (hx : x ≠ 0)
    (hxρ : ‖x‖ ≤ δ / s) (hg : IsSubgradientAt (radialModel s G δ : E → ℝ) x g) : ‖g‖ = s := by
  have hG0 : 0 < G := hs.trans_le hG
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hh : 0 < δ / G := div_pos hδ hG0
  have hx1 : profile s G δ ‖x‖ = s * ‖x‖ := profile_of_le hs hG hδ (by linarith)
  refine le_antisymm ?_ ?_
  · have h1 := subgradient_bounds hx hg (t := ‖x‖ + δ / G) (by linarith)
    rw [hx1, profile_of_le hs hG hδ (by linarith), add_sub_cancel_left] at h1
    exact le_of_mul_le_mul_right (by linarith) hh
  · have h1 := subgradient_bounds hx hg le_rfl
    rw [hx1, profile_zero hs hG hδ] at h1
    exact le_of_mul_le_mul_right (by linarith) hxn

theorem norm_smul_div {x : E} (hx : x ≠ 0) (a : ℝ) : ‖(a / ‖x‖) • x‖ = |a| := by
  rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx), Real.norm_eq_abs]

/-- The norm after a Polyak step from a nonzero point. -/
theorem norm_of_polyakStep (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {x x' : E} (hx : x ≠ 0)
    (h : PolyakStep (radialModel s G δ : E → ℝ)
      (minValue (radialModel s G δ : E → ℝ) - δ) x x') :
    ‖x'‖ ≤ δ / s ∧ (‖x‖ ≤ δ / s → ‖x'‖ = δ / s) := by
  have hxm : x ∉ minimizers (radialModel s G δ : E → ℝ) := by
    rw [minimizers_radialModel hs hG hδ]; exact hx
  obtain ⟨hm, -⟩ | ⟨-, g, hg, rfl⟩ := h
  · exact absurd hm hxm
  have hg0 := hg.ne_zero hxm
  rw [step_radial hs hG hδ hx hg hg0, norm_smul_div hx]
  refine ⟨norm_step_le hs hG hδ hx hg hg0, fun hle => ?_⟩
  have hG0 : 0 < G := hs.trans_le hG
  rw [norm_subgradient_of_le hs hG hδ hx hle hg,
    profile_of_le hs hG hδ (by linarith [div_pos hδ hG0])]
  have : ‖x‖ - (s * ‖x‖ + δ) / s = -(δ / s) := by
    field_simp
    ring
  rw [this, abs_neg, abs_of_pos (div_pos hδ hs)]

/-- From every nonzero point some Polyak step lands at a nonzero point. -/
theorem exists_polyakStep (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) {x : E} (hx : x ≠ 0) :
    ∃ x' : E, PolyakStep (radialModel s G δ : E → ℝ)
      (minValue (radialModel s G δ : E → ℝ) - δ) x x' ∧ x' ≠ 0 := by
  have hG0 : 0 < G := hs.trans_le hG
  have hρ : 0 < δ / s := div_pos hδ hs
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxm : x ∉ minimizers (radialModel s G δ : E → ℝ) := by
    rw [minimizers_radialModel hs hG hδ]; exact hx
  have key : ∀ a b : ℝ, 0 < a → (∀ r, a * r - b ≤ profile s G δ r) →
      profile s G δ ‖x‖ = a * ‖x‖ - b → δ ≠ b →
      ∃ x' : E, PolyakStep (radialModel s G δ : E → ℝ)
        (minValue (radialModel s G δ : E → ℝ) - δ) x x' ∧ x' ≠ 0 := by
    intro a b ha hle heq hne
    have hgn : ‖(a / ‖x‖) • x‖ = a := by rw [norm_smul_div hx, abs_of_pos ha]
    have hg : IsSubgradientAt (radialModel s G δ : E → ℝ) x ((a / ‖x‖) • x) := by
      intro y
      rw [radialModel, radialModel, heq, inner_sub_right]
      have h1 : ⟪(a / ‖x‖) • x, x⟫ = a * ‖x‖ := by
        rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
        field_simp
      have h2 : ⟪(a / ‖x‖) • x, y⟫ ≤ a * ‖y‖ := by
        simpa only [hgn] using real_inner_le_norm ((a / ‖x‖) • x) y
      have h3 := hle ‖y‖
      rw [h1]
      linarith
    have hg0 : (a / ‖x‖) • x ≠ 0 := hg.ne_zero hxm
    refine ⟨_, Or.inr ⟨hxm, _, hg, rfl⟩, ?_⟩
    rw [step_radial hs hG hδ hx hg hg0, hgn, heq]
    refine smul_ne_zero (div_ne_zero ?_ hxn.ne') hx
    have : ‖x‖ - (a * ‖x‖ - b + δ) / a = (b - δ) / a := by
      field_simp
      ring
    rw [this]
    exact div_ne_zero (sub_ne_zero.2 hne.symm) ha.ne'
  rcases le_total (G * ‖x‖ - (G / s + 1) * δ) (s * ‖x‖) with h | h
  · refine key s 0 hs (fun r => ?_) ?_ hδ.ne'
    · rw [sub_zero]; exact mul_le_profile r
    · rw [sub_zero]; exact max_eq_left h
  · refine key G ((G / s + 1) * δ) hG0 sub_le_profile (max_eq_right h) ?_
    have : 0 < G / s * δ := by positivity
    intro heq
    linarith

end Model

theorem attained : Attained.{u} := by
  intro E _ _ _ s G δ hs hG hδ
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hmin := minimizers_radialModel (E := E) hs hG hδ
  have hmem : ∀ x : E, x ∉ minimizers (radialModel s G δ : E → ℝ) ↔ x ≠ 0 := fun x => by
    rw [hmin, Set.mem_singleton_iff]
  refine ⟨radialModel s G δ, sharpLipschitz_radialModel hs hG hδ, hmin,
    fun G' => le_of_lipschitzWith hs hG hδ he, fun s' => le_of_isSharp hs hG hδ he,
    fun x₀ hx₀ => ?_, fun x hx hout => ?_⟩
  · rw [hmem] at hx₀
    choose T hT using fun x : {x : E // x ≠ 0} => exists_polyakStep hs hG hδ x.2
    let S : {x : E // x ≠ 0} → {x : E // x ≠ 0} := fun x => ⟨T x, (hT x).2⟩
    refine ⟨fun k => (S^[k] ⟨x₀, hx₀⟩ : E), rfl, fun k => ?_, fun k => ?_⟩
    · beta_reduce
      rw [Function.iterate_succ_apply']
      exact (hT _).1
    · rw [hmem]
      exact (S^[k] ⟨x₀, hx₀⟩).2
  · have hk : ∀ k, 2 ≤ k → distMin (radialModel s G δ : E → ℝ) (x k) = δ / s := by
      intro k hk2
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      have h0 := (norm_of_polyakStep hs hG hδ ((hmem _).1 (hout j)) (hx j)).1
      rw [distMin_radialModel hs hG hδ]
      exact (norm_of_polyakStep hs hG hδ ((hmem _).1 (hout (j + 1))) (hx (j + 1))).2 h0
    refine ⟨hk, ?_⟩
    refine (Tendsto.limsup_eq ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk2
    exact (hk k hk2).symm

end PolyakMisspecified
