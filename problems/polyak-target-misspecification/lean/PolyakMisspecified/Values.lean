import PolyakMisspecified.Upper
import PolyakMisspecified.Attained

set_option autoImplicit false

/-!
# Complements

The radius in function values, the one-step factor in dimension one, and an orbit of the extremal
function of `Attained` that lands exactly on the minimizer.
-/

namespace PolyakMisspecified

open Filter
open scoped RealInnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The radius in function values -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem excess_nonneg {f : E → ℝ} (hne : (minimizers f).Nonempty) (x : E) :
    0 ≤ f x - minValue f := by
  obtain ⟨y, hy⟩ := hne
  rw [minValue_eq hy]
  linarith [mem_minimizers.1 hy x]

omit [InnerProductSpace ℝ E] in
/-- The excess of a Lipschitz function is at most `G` times the distance to the minimizers. -/
theorem excess_le_mul_distMin {f : E → ℝ} {G : ℝ} (hG : 0 < G) (hf : LipschitzWith G.toNNReal f)
    (hne : (minimizers f).Nonempty) (x : E) : f x - minValue f ≤ G * distMin f x := by
  rw [← div_le_iff₀' hG]
  refine (Metric.le_infDist hne).2 fun y hy => ?_
  rw [div_le_iff₀' hG, minValue_eq hy]
  have h := hf.dist_le_mul x y
  rw [Real.coe_toNNReal G hG.le, Real.dist_eq] at h
  exact (le_abs_self _).trans h

/-- The radius in function values is at most `G * (δ / s)`. -/
theorem value_upper {s G δ : ℝ} (hs : 0 < s) (hG : s ≤ G) (hδ : 0 ≤ δ) {f : E → ℝ} {x : ℕ → E}
    (hf : SharpLipschitz s G f) (hx : IsPolyakOrbit f δ x) :
    limsup (fun k => f (x k) - minValue f) atTop ≤ G * (δ / s) := by
  have hG0 : 0 < G := hs.trans_le hG
  have hq : 0 ≤ 1 - s ^ 2 / G ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hs.le hG 2
  have hq1 : 1 - s ^ 2 / G ^ 2 < 1 := sub_lt_self _ (by positivity)
  have hb := (upper E s G δ hs hG hδ f x hf hx).1
  set C := max (distMin f (x 0) ^ 2 - (δ / s) ^ 2) 0
  have hlim : Tendsto
      (fun k : ℕ => G * Real.sqrt ((δ / s) ^ 2 + (1 - s ^ 2 / G ^ 2) ^ k * C)) atTop
      (nhds (G * (δ / s))) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const C).const_add ((δ / s) ^ 2)
    have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_mul G
    rwa [zero_mul, add_zero, Real.sqrt_sq (by positivity)] at h2
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun k => ?_) ?_ hlim.isBoundedUnder_le
  · exact (excess_le_mul_distMin hG0 hf.lipschitz hf.nonempty (x k)).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hb k)) hG0.le)
  · exact IsBoundedUnder.isCoboundedUnder_le ⟨0, by
      simp only [eventually_map]
      exact Eventually.of_forall fun k => excess_nonneg hf.nonempty (x k)⟩

/-- Two slopes along one direction. -/
noncomputable def slopeModel (s G : ℝ) (e x : E) : ℝ := max (-(s * ⟪e, x⟫)) (G * ⟪e, x⟫)

section Slope

variable {s G : ℝ} {e : E}

theorem mul_abs_le_slopeModel (hG : s ≤ G) (x : E) :
    s * |⟪e, x⟫| ≤ slopeModel s G e x := by
  rcases le_total 0 ⟪e, x⟫ with h | h
  · rw [abs_of_nonneg h]
    exact (mul_le_mul_of_nonneg_right hG h).trans (le_max_right _ _)
  · rw [abs_of_nonpos h, mul_neg]
    exact le_max_left _ _

theorem slopeModel_of_inner_eq_zero {x : E} (h : ⟪e, x⟫ = 0) : slopeModel s G e x = 0 := by
  rw [slopeModel, h]; simp

theorem mem_minimizers_slopeModel (hs : 0 < s) (hG : s ≤ G) {x : E} :
    x ∈ minimizers (slopeModel s G e) ↔ ⟪e, x⟫ = 0 := by
  rw [mem_minimizers]
  constructor
  · intro h
    have h1 := (mul_abs_le_slopeModel hG x).trans (h 0)
    rw [slopeModel_of_inner_eq_zero (inner_zero_right e)] at h1
    exact abs_nonpos_iff.1 (by nlinarith [abs_nonneg ⟪e, x⟫])
  · intro h y
    rw [slopeModel_of_inner_eq_zero h]
    exact (by positivity : 0 ≤ s * |⟪e, y⟫|).trans (mul_abs_le_slopeModel hG y)

theorem minValue_slopeModel (hs : 0 < s) (hG : s ≤ G) : minValue (slopeModel s G e) = 0 := by
  rw [minValue_eq ((mem_minimizers_slopeModel hs hG).2 (inner_zero_right e)),
    slopeModel_of_inner_eq_zero (inner_zero_right e)]

theorem sharpLipschitz_slopeModel (hs : 0 < s) (hG : s ≤ G) (he : ‖e‖ = 1) :
    SharpLipschitz s G (slopeModel s G e) where
  convex := by
    have h1 : ConvexOn ℝ Set.univ (fun x : E => -(s * ⟪e, x⟫)) :=
      (-(s • innerₛₗ ℝ e)).convexOn convex_univ
    have h2 : ConvexOn ℝ Set.univ (fun x : E => G * ⟪e, x⟫) :=
      (G • innerₛₗ ℝ e).convexOn convex_univ
    exact h1.sup h2
  lipschitz := by
    have hG0 : 0 < G := hs.trans_le hG
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm, slopeModel, slopeModel]
    have hi : |⟪e, x⟫ - ⟪e, y⟫| ≤ ‖x - y‖ := by
      rw [← inner_sub_right]
      simpa only [he, one_mul] using abs_real_inner_le_norm e (x - y)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← neg_sub', abs_neg, ← mul_sub, abs_mul, abs_of_pos hs]
      exact mul_le_mul hG hi (abs_nonneg _) hG0.le
    · rw [← mul_sub, abs_mul, abs_of_pos hG0]
      exact mul_le_mul_of_nonneg_left hi hG0.le
  nonempty := ⟨0, (mem_minimizers_slopeModel hs hG).2 (inner_zero_right e)⟩
  sharp x := by
    rw [minValue_slopeModel hs hG, sub_zero]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) (mul_abs_le_slopeModel hG x)
    have hm : x - ⟪e, x⟫ • e ∈ minimizers (slopeModel s G e) := by
      rw [mem_minimizers_slopeModel hs hG, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, he]
      ring
    refine (Metric.infDist_le_dist_of_mem hm).trans (le_of_eq ?_)
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, he, mul_one, Real.norm_eq_abs]

end Slope

/-- The radius `G * (δ / s)` in function values is attained: in every nontrivial space some function
of the class has an orbit outside the minimizers for which the upper limit of the excess is
`G * (δ / s)`; the orbit is a two-cycle. -/
theorem value_attained [Nontrivial E] {s G δ : ℝ} (hs : 0 < s) (hG : s ≤ G) (hδ : 0 < δ) :
    ∃ (f : E → ℝ) (x : ℕ → E), SharpLipschitz s G f ∧ IsPolyakOrbit f δ x ∧
      (∀ k, x k ∉ minimizers f) ∧ (∀ k, f (x (2 * k)) - minValue f = G * (δ / s)) ∧
      limsup (fun k => f (x k) - minValue f) atTop = G * (δ / s) := by
  have hG0 : 0 < G := hs.trans_le hG
  have hρ : 0 < δ / s := div_pos hδ hs
  have hη : 0 < δ / G := div_pos hδ hG0
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hin : ∀ a : ℝ, ⟪e, a • e⟫ = a := fun a => by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
  have hpos : ∀ a : ℝ, 0 ≤ a → slopeModel s G e (a • e) = G * a := fun a ha => by
    rw [slopeModel, hin]
    exact max_eq_right (by nlinarith)
  have hneg : slopeModel s G e ((-(δ / G)) • e) = s * (δ / G) := by
    rw [slopeModel, hin, mul_neg, neg_neg]
    exact max_eq_left (by nlinarith)
  have hf := sharpLipschitz_slopeModel (e := e) hs hG he
  have hm := minValue_slopeModel (e := e) hs hG
  set x : ℕ → E := fun k => (if Even k then δ / s else -(δ / G)) • e with hxdef
  have hxe : ∀ k, Even k → x k = (δ / s) • e := fun k hk => by simp only [hxdef, hk, if_true]
  have hxo : ∀ k, ¬ Even k → x k = (-(δ / G)) • e := fun k hk => by
    simp only [hxdef, hk, if_false]
  have hout : ∀ k, x k ∉ minimizers (slopeModel s G e) := fun k => by
    rw [mem_minimizers_slopeModel hs hG]
    by_cases hk : Even k
    · rw [hxe k hk, hin]; exact hρ.ne'
    · rw [hxo k hk, hin]; exact (neg_neg_of_pos hη).ne
  have horb : IsPolyakOrbit (slopeModel s G e) δ x := fun k => by
    refine Or.inr ⟨hout k, ?_⟩
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      refine ⟨G • e, fun y => ?_, ?_⟩
      · rw [hxe k hk, hpos _ hρ.le, inner_smul_left, conj_trivial, inner_sub_right, hin]
        have : G * ⟪e, y⟫ ≤ slopeModel s G e y := le_max_right _ _
        linarith
      · rw [hxe k hk, hxo _ hk1, hpos _ hρ.le, hm, norm_smul, he, mul_one,
          Real.norm_of_nonneg hG0.le, smul_smul, ← sub_smul]
        congr 1
        field_simp
        ring
    · have hk1 : Even (k + 1) := Nat.even_add_one.2 hk
      refine ⟨(-s) • e, fun y => ?_, ?_⟩
      · rw [hxo k hk, hneg, inner_smul_left, conj_trivial, inner_sub_right, hin]
        have : -(s * ⟪e, y⟫) ≤ slopeModel s G e y := le_max_left _ _
        linarith
      · rw [hxo k hk, hxe _ hk1, hneg, hm, norm_smul, he, mul_one, norm_neg,
          Real.norm_of_nonneg hs.le, smul_smul, ← sub_smul]
        congr 1
        field_simp
        ring
  have heven : ∀ k, slopeModel s G e (x (2 * k)) - minValue (slopeModel s G e) = G * (δ / s) :=
    fun k => by rw [hxe _ (even_two_mul k), hpos _ hρ.le, hm, sub_zero]
  refine ⟨slopeModel s G e, x, hf, horb, hout, heven,
    le_antisymm (value_upper hs hG hδ.le hf horb) ?_⟩
  refine le_limsup_of_frequently_le (frequently_atTop.2 fun n => ⟨2 * n, by lia, (heven n).ge⟩) ?_
  refine ⟨G * (δ / s), ?_⟩
  simp only [eventually_map]
  refine Eventually.of_forall fun k => ?_
  by_cases hk : Even k
  · rw [hxe k hk, hpos _ hρ.le, hm, sub_zero]
  · rw [hxo k hk, hneg, hm, sub_zero]
    exact mul_le_mul hG (div_le_div_of_nonneg_left hδ.le hs hG) hη.le hG0.le

/-! ### The factor in dimension one -/

/-- In dimension one, for `s < G`, every step from a distance `d > δ / s` contracts the excess of
the squared distance strictly better than by the factor `1 - s ^ 2 / G ^ 2`. -/
theorem factor_strict_of_finrank_one (hE : Module.finrank ℝ E = 1) {s G δ : ℝ} (hs : 0 < s)
    (hG : s < G) (hδ : 0 ≤ δ) {f : E → ℝ} (hf : SharpLipschitz s G f) {x x' : E}
    (hd : δ / s < distMin f x) (h : PolyakStep f (minValue f - δ) x x') :
    distMin f x' ^ 2 - (δ / s) ^ 2 <
      (1 - s ^ 2 / G ^ 2) * (distMin f x ^ 2 - (δ / s) ^ 2) := by
  have hG0 : 0 < G := hs.trans hG
  have hρ : 0 ≤ δ / s := div_nonneg hδ hs.le
  have hd0 : 0 < distMin f x := hρ.trans_lt hd
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨hx, -⟩ | ⟨hx, g, hg, rfl⟩ := h
  · have h0 : distMin f x = 0 := Metric.infDist_zero_of_mem hx
    exact absurd h0 hd0.ne'
  have hclosed : IsClosed (minimizers f) := by
    have : minimizers f = ⋂ y, {z | f z ≤ f y} := by
      ext z; simp [mem_minimizers]
    rw [this]
    exact isClosed_iInter fun y => isClosed_le hf.lipschitz.continuous continuous_const
  obtain ⟨p, hp, hpd⟩ := hclosed.exists_infDist_eq_dist hf.nonempty x
  have hvd : ‖x - p‖ = distMin f x := by rw [distMin, hpd, dist_eq_norm]
  have hin := excess_le_inner hg hp
  have hsh := hf.sharp x
  have hgG := norm_subgradient_le hG0.le hf.lipschitz hg
  have hgd := excess_le_norm_mul_distMin hf.nonempty hg hx
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 (hg.ne_zero hx)
  set d := distMin f x
  set D := f x - minValue f with hDdef
  have hD0 : 0 < D := (mul_pos hs hd0).trans_le hsh
  have hv0 : x - p ≠ 0 := norm_pos_iff.1 (hvd ▸ hd0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (x - p) hv0).1 hE g
  have hc0 : 0 < c := by
    rw [← hc, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hvd] at hin
    by_contra h0
    push Not at h0
    nlinarith [sq_nonneg d]
  have hgn : ‖g‖ = c * d := by rw [← hc, norm_smul, hvd, Real.norm_of_nonneg hc0.le]
  set w := (D + δ) / ‖g‖ with hw
  have hstep : distMin f (x - ((f x - (minValue f - δ)) / ‖g‖ ^ 2) • g) ≤ |d - w| := by
    refine (Metric.infDist_le_dist_of_mem hp).trans (le_of_eq ?_)
    have h1 : x - ((f x - (minValue f - δ)) / ‖g‖ ^ 2) • g - p = ((d - w) / d) • (x - p) := by
      have h2 : (d - w) / d = 1 - (f x - (minValue f - δ)) / ‖g‖ ^ 2 * c := by
        rw [hw, hgn, show f x - (minValue f - δ) = D + δ by rw [hDdef]; ring]
        field_simp
      rw [h2, sub_smul, one_smul, mul_smul, hc]
      abel
    rw [dist_eq_norm, h1, norm_smul, hvd, norm_div, Real.norm_of_nonneg hd0.le,
      div_mul_cancel₀ _ hd0.ne', Real.norm_eq_abs]
  have hw1 : d - w ≤ d - (s * d + δ) / G := by
    have h1 : (s * d + δ) / G ≤ (D + δ) / ‖g‖ := div_le_div₀ (by linarith) (by linarith) hg0 hgG
    linarith
  have hw2 : -(δ / s) ≤ d - w := by
    have h1 : w ≤ d + δ / s := by
      rw [hw, div_le_iff₀ hg0]
      have h2 : s ≤ ‖g‖ := le_of_mul_le_mul_right (hsh.trans hgd) hd0
      have h3 : s * (δ / s) ≤ ‖g‖ * (δ / s) := mul_le_mul_of_nonneg_right h2 hρ
      have h4 : s * (δ / s) = δ := by field_simp
      linarith
    linarith
  have hsq := pow_le_pow_left₀ (distMin_nonneg f _) hstep 2
  rw [sq_abs] at hsq
  have hq : 0 < 1 - s ^ 2 / G ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hG hs.le two_ne_zero
  have hex : 0 < (1 - s ^ 2 / G ^ 2) * (d ^ 2 - (δ / s) ^ 2) :=
    mul_pos hq (sub_pos.2 (pow_lt_pow_left₀ hd hρ two_ne_zero))
  rcases le_total (d - w) (δ / s) with hle | hle
  · have h1 : (d - w) ^ 2 ≤ (δ / s) ^ 2 := by
      rw [← sq_abs (d - w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨hw2, hle⟩) 2
    linarith
  · have h1 := pow_le_pow_left₀ (hρ.trans hle) hw1 2
    have h2 : (d - (s * d + δ) / G) ^ 2 - (δ / s) ^ 2 =
        (1 - s ^ 2 / G ^ 2) * (d ^ 2 - (δ / s) ^ 2) -
          2 * d * (s * d + δ) * (G - s) / G ^ 2 := by
      field_simp
      ring
    have h3 : 0 < 2 * d * (s * d + δ) * (G - s) / G ^ 2 := by
      have h4 : 0 < G - s := sub_pos.2 hG
      have h5 : 0 < s * d + δ := by linarith [mul_pos hs hd0]
      positivity
    linarith

/-! ### A step that lands on the minimizer -/

/-- For `s < G` the extremal function `radialModel s G δ` of `attained` has an orbit that starts
outside the minimizer, lands on it in one step and stops, so that its distance is `0` from the first
iterate on: the restriction to orbits outside the minimizer cannot be dropped for this function. -/
theorem exists_orbit_landing [Nontrivial E] {s G δ : ℝ} (hs : 0 < s) (hG : s < G) (hδ : 0 < δ) :
    ∃ x : ℕ → E, IsPolyakOrbit (radialModel s G δ : E → ℝ) δ x ∧
      x 0 ∉ minimizers (radialModel s G δ : E → ℝ) ∧
      (∀ k, 1 ≤ k → x k ∈ minimizers (radialModel s G δ : E → ℝ)) ∧
      limsup (fun k => distMin (radialModel s G δ : E → ℝ) (x k)) atTop = 0 := by
  have hG0 : 0 < G := hs.trans hG
  have hGs : 0 < G - s := sub_pos.2 hG
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hmin := minimizers_radialModel (E := E) hs hG.le hδ
  set M := δ * (G + s) / (s * (G - s)) with hM
  have hM0 : 0 < M := by positivity
  have hkink : G * M - (G / s + 1) * δ = s * M := by
    rw [hM]; field_simp; ring
  set l := s + δ / M with hl
  have hl0 : 0 < l := by positivity
  have hlM : l * M = s * M + δ := by rw [hl]; field_simp
  have hsl : s ≤ l := le_add_of_nonneg_right (by positivity)
  have hlG : l ≤ G := by
    refine le_of_mul_le_mul_right ?_ hM0
    rw [hlM]
    have : 0 < G / s * δ := by positivity
    linarith
  have hMe : ‖M • e‖ = M := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hM0.le]
  have hfM : radialModel s G δ (M • e) = s * M := by
    rw [radialModel, hMe, profile, hkink, max_self]
  have hne : M • e ∉ minimizers (radialModel s G δ : E → ℝ) := by
    rw [hmin, Set.mem_singleton_iff]
    intro h0
    rw [h0, norm_zero] at hMe
    exact hM0.ne hMe
  have h0mem : (0 : E) ∈ minimizers (radialModel s G δ : E → ℝ) := by rw [hmin]; rfl
  have hg : IsSubgradientAt (radialModel s G δ : E → ℝ) (M • e) (l • e) := by
    intro y
    have h1 : ⟪l • e, y - M • e⟫ = l * ⟪e, y⟫ - l * M := by
      rw [inner_smul_left, conj_trivial, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, he]
      ring
    have h2 : l * ⟪e, y⟫ ≤ l * ‖y‖ :=
      mul_le_mul_of_nonneg_left (by simpa only [he, one_mul] using real_inner_le_norm e y) hl0.le
    rw [hfM, h1]
    rcases le_total ‖y‖ M with hy | hy
    · have h3 : s * ‖y‖ ≤ radialModel s G δ y := mul_le_profile _
      nlinarith
    · have h3 : G * ‖y‖ - (G / s + 1) * δ ≤ radialModel s G δ y := sub_le_profile _
      nlinarith
  refine ⟨fun k => if k = 0 then M • e else 0, fun k => ?_, by simpa using hne, fun k hk => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine Or.inr ⟨by simpa using hne, l • e, by simpa using hg, ?_⟩
      simp only [zero_add, one_ne_zero, if_false, if_true]
      rw [hfM, minValue_radialModel hs hG.le hδ, norm_smul, he, mul_one,
        Real.norm_of_nonneg hl0.le, smul_smul, ← sub_smul]
      have h1 : M - (s * M - (0 - δ)) / l ^ 2 * l = 0 := by
        rw [show s * M - (0 - δ) = l * M by rw [hlM]; ring]
        field_simp
        ring
      rw [h1, zero_smul]
    · refine Or.inl ⟨?_, ?_⟩
      · simpa only [hk.ne', if_false] using h0mem
      · simp [hk.ne']
  · have : k ≠ 0 := by lia
    simpa only [this, if_false] using h0mem
  · refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : k ≠ 0 := by lia
    simp only [hk0, if_false]
    exact (Metric.infDist_zero_of_mem h0mem).symm

end PolyakMisspecified
