import PolyakMisspecified.Sanity

set_option autoImplicit false

/-!
# The upper bound

One step contracts the positive part of `dist ^ 2 - (δ / s) ^ 2` by `1 - s ^ 2 / G ^ 2`.
-/

namespace PolyakMisspecified

open Filter
open scoped RealInnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem distMin_nonneg (f : E → ℝ) (x : E) : 0 ≤ distMin f x := Metric.infDist_nonneg

/-- Subgradients of a Lipschitz function are bounded. -/
theorem norm_subgradient_le {f : E → ℝ} {G : ℝ} (hG : 0 ≤ G) (hf : LipschitzWith G.toNNReal f)
    {x g : E} (hg : IsSubgradientAt f x g) : ‖g‖ ≤ G := by
  have h1 := hg (x + g)
  have h2 := hf.dist_le_mul (x + g) x
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  rw [Real.dist_eq, Real.coe_toNNReal G hG, dist_eq_norm, add_sub_cancel_left] at h2
  have h3 := (le_abs_self _).trans h2
  by_contra h
  push Not at h
  nlinarith [norm_nonneg g]

/-- The subgradient inequality at a minimizer. -/
theorem excess_le_inner {f : E → ℝ} {x g y : E} (hg : IsSubgradientAt f x g)
    (hy : y ∈ minimizers f) : f x - minValue f ≤ ⟪g, x - y⟫ := by
  have h := hg y
  rw [minValue_eq hy]
  rw [← neg_sub x y, inner_neg_right] at h
  linarith

/-- The one-step inequality at one minimizer. -/
theorem norm_step_sq_le {f : E → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {x g y : E} (hg : IsSubgradientAt f x g)
    (hx : x ∉ minimizers f) (hy : y ∈ minimizers f) :
    ‖x - ((f x - (minValue f - δ)) / ‖g‖ ^ 2) • g - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ((f x - minValue f) ^ 2 - δ ^ 2) / ‖g‖ ^ 2 := by
  have hg0 : 0 < ‖g‖ ^ 2 := by
    have := norm_pos_iff.2 (hg.ne_zero hx)
    positivity
  have hD : 0 ≤ f x - minValue f := by
    rw [minValue_eq hy]
    linarith [mem_minimizers.1 hy x]
  have hin := excess_le_inner hg hy
  set D := f x - minValue f
  have hc : f x - (minValue f - δ) = D + δ := by ring
  rw [hc, sub_right_comm, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, real_inner_comm,
    Real.norm_eq_abs, sq_abs]
  have hkey : (D + δ) / ‖g‖ ^ 2 * D ≤ (D + δ) / ‖g‖ ^ 2 * ⟪g, x - y⟫ :=
    mul_le_mul_of_nonneg_left hin (by positivity)
  have e1 : ((D + δ) / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 = (D + δ) ^ 2 / ‖g‖ ^ 2 := by
    field_simp
  have e2 : (D + δ) ^ 2 / ‖g‖ ^ 2 - 2 * ((D + δ) / ‖g‖ ^ 2 * D) =
      -((D ^ 2 - δ ^ 2) / ‖g‖ ^ 2) := by
    field_simp
    ring
  rw [e1]
  linarith

omit [InnerProductSpace ℝ E] in
/-- A uniform upper bound on the squared distances to the minimizers passes to the infimum. -/
theorem distMin_sq_le_of_forall {f : E → ℝ} (hne : (minimizers f).Nonempty) {x x' : E} {b : ℝ}
    (h : ∀ y ∈ minimizers f, ‖x' - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + b) :
    distMin f x' ^ 2 ≤ distMin f x ^ 2 + b := by
  have h1 : ∀ y ∈ minimizers f, distMin f x' ^ 2 - b ≤ ‖x - y‖ ^ 2 := fun y hy => by
    have h2 : distMin f x' ≤ ‖x' - y‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hy
    have h3 := pow_le_pow_left₀ (distMin_nonneg f x') h2 2
    linarith [h y hy]
  have h2 : Real.sqrt (distMin f x' ^ 2 - b) ≤ distMin f x := by
    refine (Metric.le_infDist hne).2 fun y hy => ?_
    rw [dist_eq_norm]
    exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, h1 y hy⟩
  have h3 := (Real.sqrt_le_left (distMin_nonneg f x)).1 h2
  linarith

/-- Outside the minimizers the subgradient is at least the excess divided by the distance. -/
theorem excess_le_norm_mul_distMin {f : E → ℝ} (hne : (minimizers f).Nonempty) {x g : E}
    (hg : IsSubgradientAt f x g) (hx : x ∉ minimizers f) :
    f x - minValue f ≤ ‖g‖ * distMin f x := by
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 (hg.ne_zero hx)
  rw [← div_le_iff₀' hg0]
  refine (Metric.le_infDist hne).2 fun y hy => ?_
  rw [dist_eq_norm, div_le_iff₀' hg0]
  exact (excess_le_inner hg hy).trans (real_inner_le_norm _ _)

/-- One step contracts the positive part of the excess of the squared distance. -/
theorem step_contracts {f : E → ℝ} {s G δ : ℝ} (hs : 0 < s) (hG : s ≤ G) (hδ : 0 ≤ δ)
    (hf : SharpLipschitz s G f) {x x' : E} (h : PolyakStep f (minValue f - δ) x x') :
    max (distMin f x' ^ 2 - (δ / s) ^ 2) 0 ≤
      (1 - s ^ 2 / G ^ 2) * max (distMin f x ^ 2 - (δ / s) ^ 2) 0 := by
  have hG0 : 0 < G := hs.trans_le hG
  have hq : 0 ≤ 1 - s ^ 2 / G ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hs.le hG 2
  have hR : 0 ≤ (1 - s ^ 2 / G ^ 2) * max (distMin f x ^ 2 - (δ / s) ^ 2) 0 :=
    mul_nonneg hq (le_max_right _ _)
  refine max_le ?_ hR
  rcases h with ⟨hx, rfl⟩ | ⟨hx, g, hg, rfl⟩
  · have h0 : distMin f x' = 0 := Metric.infDist_zero_of_mem hx
    rw [h0] at hR ⊢
    have : 0 ≤ (δ / s) ^ 2 := sq_nonneg _
    exact le_trans (by linarith) hR
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 (hg.ne_zero hx)
  have hstep := distMin_sq_le_of_forall (b := -(((f x - minValue f) ^ 2 - δ ^ 2) / ‖g‖ ^ 2))
    hf.nonempty (x := x) (fun y hy => by
      rw [← sub_eq_add_neg]
      exact norm_step_sq_le hδ hg hx hy)
  have hsh := hf.sharp x
  have hgd := excess_le_norm_mul_distMin hf.nonempty hg hx
  have hgG := norm_subgradient_le hG0.le hf.lipschitz hg
  have hd := distMin_nonneg f x
  set D := f x - minValue f
  set d := distMin f x
  set d' := distMin f (x - ((f x - (minValue f - δ)) / ‖g‖ ^ 2) • g)
  have hsd : 0 ≤ s * d := mul_nonneg hs.le hd
  rcases le_total δ D with hc | hc
  · have h1 : (s ^ 2 * d ^ 2 - δ ^ 2) / G ^ 2 ≤ (D ^ 2 - δ ^ 2) / ‖g‖ ^ 2 := by
      calc (s ^ 2 * d ^ 2 - δ ^ 2) / G ^ 2 ≤ (D ^ 2 - δ ^ 2) / G ^ 2 := by
            gcongr
            rw [← mul_pow]
            exact pow_le_pow_left₀ hsd hsh 2
        _ ≤ (D ^ 2 - δ ^ 2) / ‖g‖ ^ 2 := by
            refine div_le_div_of_nonneg_left ?_ (by positivity)
              (pow_le_pow_left₀ hg0.le hgG 2)
            exact sub_nonneg.2 (pow_le_pow_left₀ hδ hc 2)
    have h2 : d ^ 2 - (s ^ 2 * d ^ 2 - δ ^ 2) / G ^ 2 - (δ / s) ^ 2 =
        (1 - s ^ 2 / G ^ 2) * (d ^ 2 - (δ / s) ^ 2) := by
      field_simp
      ring
    calc d' ^ 2 - (δ / s) ^ 2 ≤ (1 - s ^ 2 / G ^ 2) * (d ^ 2 - (δ / s) ^ 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hq
  · refine le_trans ?_ hR
    have hsd2 : s * d ≤ D := hsh
    have hd0 : 0 < d := by
      by_contra h0
      have h0 : d = 0 := le_antisymm (not_lt.1 h0) hd
      rw [h0, mul_zero] at hgd
      obtain ⟨y, hy⟩ := hf.nonempty
      refine hx (mem_minimizers.2 fun z => ?_)
      have := minValue_eq hy
      have := mem_minimizers.1 hy z
      simp only [D] at hgd
      linarith
    have hD0 : 0 < D := (mul_pos hs hd0).trans_le hsd2
    have h1 : (δ ^ 2 - D ^ 2) / ‖g‖ ^ 2 ≤ (δ ^ 2 - D ^ 2) / (D / d) ^ 2 := by
      refine div_le_div_of_nonneg_left (sub_nonneg.2 (pow_le_pow_left₀ hD0.le hc 2))
        (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
      rwa [div_le_iff₀ hd0]
    have h2 : d ^ 2 + (δ ^ 2 - D ^ 2) / (D / d) ^ 2 = (δ * d / D) ^ 2 := by
      field_simp
      ring
    have h3 : δ * d / D ≤ δ / s := by
      rw [div_le_div_iff₀ hD0 hs]
      nlinarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 : -((D ^ 2 - δ ^ 2) / ‖g‖ ^ 2) = (δ ^ 2 - D ^ 2) / ‖g‖ ^ 2 := by ring
    linarith

theorem upper : Upper.{u} := by
  intro E _ _ s G δ hs hG hδ f x hf hx
  have hG0 : 0 < G := hs.trans_le hG
  have hq : 0 ≤ 1 - s ^ 2 / G ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hs.le hG 2
  have hq1 : 1 - s ^ 2 / G ^ 2 < 1 := sub_lt_self _ (by positivity)
  have hind : ∀ k, max (distMin f (x k) ^ 2 - (δ / s) ^ 2) 0 ≤
      (1 - s ^ 2 / G ^ 2) ^ k * max (distMin f (x 0) ^ 2 - (δ / s) ^ 2) 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine (step_contracts hs hG hδ hf (hx k)).trans ?_
      rw [pow_succ' (1 - s ^ 2 / G ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hq
  have hbound : ∀ k, distMin f (x k) ^ 2 ≤
      (δ / s) ^ 2 + (1 - s ^ 2 / G ^ 2) ^ k * max (distMin f (x 0) ^ 2 - (δ / s) ^ 2) 0 :=
    fun k => by linarith [(le_max_left _ _).trans (hind k)]
  refine ⟨hbound, ?_⟩
  set C := max (distMin f (x 0) ^ 2 - (δ / s) ^ 2) 0
  have hlim : Tendsto (fun k : ℕ => Real.sqrt ((δ / s) ^ 2 + (1 - s ^ 2 / G ^ 2) ^ k * C)) atTop
      (nhds (δ / s)) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const C).const_add ((δ / s) ^ 2)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    rwa [zero_mul, add_zero, Real.sqrt_sq (by positivity)] at h2
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_) ?_ hlim.isBoundedUnder_le
  · exact Real.le_sqrt_of_sq_le (hbound k)
  · exact IsBoundedUnder.isCoboundedUnder_le ⟨0, by
      simp only [eventually_map]
      exact Eventually.of_forall fun k => distMin_nonneg f (x k)⟩

end PolyakMisspecified
