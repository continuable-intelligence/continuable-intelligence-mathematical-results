import CurveIndex.Tube
import CurveIndex.Cone

/-!
# The junction of a leg with the arc

Setting: a closed curve `γ`, a regular injective `C¹` arc `ρ`, and an interior point `P = ρ s_P` at
which `γ` arrives along a leg and continues along `ρ`. The local contract `hloc`: near `P` every
point of `γ` is either a point `ρ s` of the arc on the side `σ (s - s_P) ≥ 0` (the piece), or lies
in the closed cone of opening `θ` on the side `ε` of the tangent (the leg; `exists_arrival` supplies
`θ` and the side).

`exists_junction`: for small `δ` and smaller `h`,
* the normal segment at `s_P - σ δ` (beyond the piece) misses `γ`, so the indices at its two ends
  agree;
* the points `ρ s - ε h i ρ'(s)` on the side opposite to the leg, `s ∈ [s_P - δ, s_P + δ]`, miss
  `γ`, so the index there is the same at `s_P - δ` and `s_P + δ`;
* the normal segment at `s_P + σ δ` (on the piece) meets `γ` only at its centre. With
  `ind_normal_jump` at `s_P + σ δ` this gives the index on the leg's side across the junction,
  without locating the crossing of the leg with the offset curve.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- **Short normal segments avoid the cones.** For a `C¹` map `ρ` with `ρ'(s₀) ≠ 0` and `θ > 0`
there are `δ₁ > 0` and `c > 0` such that for `|s - s₀| < δ₁` and `|u| ≤ c |s - s₀|` the point
`z = ρ s + u · i ρ'(s)` lies in the cone `θ ‖z - ρ s₀‖ ≤ ε · cross ρ'(s₀) (z - ρ s₀)` (either side)
only if `s = s₀`. The constant is `c = min 1 (θ / (8 ‖ρ'(s₀)‖))`. -/
theorem exists_normal_cone {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) {s₀ : ℝ} (hv : deriv ρ s₀ ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ₁ > 0, ∃ c > 0, ∀ s, |s - s₀| < δ₁ → ∀ u : ℝ, |u| ≤ c * |s - s₀| → ∀ ε : ℝ, |ε| = 1 →
      θ * ‖ρ s + u * I * deriv ρ s - ρ s₀‖ ≤
        ε * cross (deriv ρ s₀) (ρ s + u * I * deriv ρ s - ρ s₀) → s = s₀ := by
  set v := deriv ρ s₀ with hvdef
  set a := ‖v‖ with hadef
  have ha : 0 < a := norm_pos_iff.2 hv
  set κ := min (a / 4) (θ / 8) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ ≤ a / 4 := min_le_left _ _
  have hκ2 : κ ≤ θ / 8 := min_le_right _ _
  set c := min 1 (θ / (8 * a)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hd : HasDerivAt ρ v s₀ := (hρ.differentiable one_ne_zero s₀).hasDerivAt
  obtain ⟨η₁, hη₁, hest⟩ := exists_deriv_bound hd hκ0
  obtain ⟨η₂, hη₂, hcont⟩ := Metric.continuous_iff.1 (hρ.continuous_deriv le_rfl) s₀ κ hκ0
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, c, hc0, fun s hs u hu ε hε hcone => ?_⟩
  have hs1 : |s - s₀| < η₁ := hs.trans_le (min_le_left _ _)
  have hs2 : dist s s₀ < η₂ := by rw [Real.dist_eq]; exact hs.trans_le (min_le_right _ _)
  set d := s - s₀ with hddef
  set E₁ := ρ s - ρ s₀ - d • v with hE₁
  set E₂ := deriv ρ s - v with hE₂
  have hb₁ : ‖E₁‖ ≤ κ * |d| := hest s hs1
  have hb₂ : ‖E₂‖ ≤ κ := by
    have := hcont s hs2; rw [dist_eq_norm] at this; exact this.le
  have hu1 : |u| ≤ |d| := hu.trans (by
    have := mul_le_mul_of_nonneg_right (min_le_left 1 (θ / (8 * a))) (abs_nonneg d)
    rwa [one_mul] at this)
  have hu2 : |u| ≤ θ / (8 * a) * |d| :=
    hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg d))
  have hz : ρ s + u * I * deriv ρ s - ρ s₀ =
      ((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂ := by
    rw [hE₁, hE₂, real_smul]; ring
  rw [hz] at hcone
  clear_value E₁ E₂ c κ
  have hcr : cross v (((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂) =
      u * a ^ 2 + cross v E₁ + cross v ((u : ℂ) * I * E₂) := by
    rw [cross_add, cross_add, cross_mul_self]
  have hX : |cross v E₁| ≤ a * (κ * |d|) :=
    (abs_cross_le v E₁).trans (mul_le_mul_of_nonneg_left hb₁ ha.le)
  have hnY : ‖(u : ℂ) * I * E₂‖ = |u| * ‖E₂‖ := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hY4 : ‖(u : ℂ) * I * E₂‖ ≤ |u| * κ := by
    rw [hnY]; exact mul_le_mul_of_nonneg_left hb₂ (abs_nonneg u)
  have hY : |cross v ((u : ℂ) * I * E₂)| ≤ a * (|u| * κ) :=
    (abs_cross_le v _).trans (mul_le_mul_of_nonneg_left hY4 ha.le)
  have hup : ε * cross v (((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂) ≤
      |u| * a ^ 2 + a * (κ * |d|) + a * (|u| * κ) := by
    have h1 := le_abs_self (ε * cross v (((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂))
    rw [abs_mul, hε, one_mul, hcr] at h1
    have h2 := abs_add_three (u * a ^ 2) (cross v E₁) (cross v ((u : ℂ) * I * E₂))
    have h3 : |u * a ^ 2| = |u| * a ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    rw [hcr]
    linarith
  have hmain : |d| * a ≤ ‖((d : ℂ) + (u : ℂ) * I) * v‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    have h' := abs_re_le_norm ((d : ℂ) + (u : ℂ) * I)
    simpa using h'
  have hlow : |d| * a - κ * |d| - |u| * κ ≤
      ‖((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂‖ := by
    have h1 := norm_sub_le (((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂)
      (E₁ + (u : ℂ) * I * E₂)
    have h2 := norm_add_le E₁ ((u : ℂ) * I * E₂)
    have h3 : ((d : ℂ) + (u : ℂ) * I) * v + E₁ + (u : ℂ) * I * E₂ - (E₁ + (u : ℂ) * I * E₂) =
        ((d : ℂ) + (u : ℂ) * I) * v := by ring
    rw [h3] at h1
    linarith
  have hkey : θ * (|d| * a - κ * |d| - |u| * κ) ≤
      |u| * a ^ 2 + a * (κ * |d|) + a * (|u| * κ) :=
    ((mul_le_mul_of_nonneg_left hlow hθ.le).trans hcone).trans hup
  -- every term on the right and every loss on the left is a fraction of `θ a |d|`
  have h1 : |u| * a ^ 2 ≤ θ * a * |d| / 8 := by
    have := mul_le_mul_of_nonneg_right hu2 (sq_nonneg a)
    calc |u| * a ^ 2 ≤ θ / (8 * a) * |d| * a ^ 2 := this
      _ = θ * a * |d| / 8 := by field_simp
  have h2 : a * (κ * |d|) ≤ θ * a * |d| / 8 := by
    have := mul_le_mul_of_nonneg_right hκ2 (mul_nonneg ha.le (abs_nonneg d))
    have e1 : a * (κ * |d|) = κ * (a * |d|) := by ring
    have e2 : θ / 8 * (a * |d|) = θ * a * |d| / 8 := by ring
    linarith
  have h3 : a * (|u| * κ) ≤ θ * a * |d| / 8 := by
    have e1 : |u| * κ ≤ |d| * (θ / 8) :=
      mul_le_mul hu1 hκ2 hκ0.le (abs_nonneg d)
    have := mul_le_mul_of_nonneg_left e1 ha.le
    have e2 : a * (|d| * (θ / 8)) = θ * a * |d| / 8 := by ring
    linarith
  have h4 : θ * (|u| * κ) ≤ θ * a * |d| / 4 := by
    have e1 : |u| * κ ≤ |d| * (a / 4) :=
      mul_le_mul hu1 hκ1 hκ0.le (abs_nonneg d)
    have := mul_le_mul_of_nonneg_left e1 hθ.le
    have e2 : θ * (|d| * (a / 4)) = θ * a * |d| / 4 := by ring
    linarith
  have h5 : θ * (κ * |d|) ≤ θ * a * |d| / 4 := by
    have := mul_le_mul_of_nonneg_right hκ1 (mul_nonneg hθ.le (abs_nonneg d))
    have e1 : θ * (κ * |d|) = κ * (θ * |d|) := by ring
    have e2 : a / 4 * (θ * |d|) = θ * a * |d| / 4 := by ring
    linarith
  have hexp : θ * (|d| * a - κ * |d| - |u| * κ) =
      θ * a * |d| - θ * (κ * |d|) - θ * (|u| * κ) := by ring
  have h6 : θ * a * |d| / 8 ≤ 0 := by linarith
  have h8 : θ * a / 8 * |d| ≤ 0 := by
    have e1 : θ * a / 8 * |d| = θ * a * |d| / 8 := by ring
    linarith
  have h7 : |d| ≤ 0 := nonpos_of_mul_nonpos_right h8 (by positivity)
  have h9 : d = 0 := abs_eq_zero.1 (le_antisymm h7 (abs_nonneg d))
  rw [hddef] at h9
  linarith

/-- **The junction at an interior end `P = ρ s_P` of the piece.** Let `γ` be a closed curve, `ρ` a `C¹`
 arc injective on `[0, 1]` with nowhere vanishing derivative, `s_P ∈ (0, 1)`, and `ε, σ ∈ {1, -1}`.
 Suppose that near `P` every point of `γ` is a point `ρ s` with `σ (s - s_P) ≥ 0` (the piece) or
 lies in the cone `θ ‖z - P‖ ≤ ε · cross ρ'(s_P) (z - P)` (the leg). Then for every small `δ > 0`
 and every small `h > 0`: 1. the indices at the two ends of the normal segment at `s_P - σ δ` agree;
 2. the index at `ρ s - ε h i ρ'(s)` (the side away from the leg) is the same at `s = s_P - δ` and
 `s = s_P + δ`; 3. the normal segment `{ρ s + u i ρ'(s) : |u| ≤ h}` at `s = s_P + σ δ` meets `γ`
 only at its centre. -/
theorem exists_junction {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) {sP : ℝ} (hsP : sP ∈ Ioo (0 : ℝ) 1)
    {ε σ : ℝ} (hε : |ε| = 1) (hσ : |σ| = 1) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ sP‖ < R →
      (∃ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (s - sP) ∧ γ t = ρ s) ∨
        θ * ‖γ t - ρ sP‖ ≤ ε * cross (deriv ρ sP) (γ t - ρ sP)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, h ∈ Ioc 0 h₀ →
      ind γ (ρ (sP - σ * δ) + (h : ℂ) * I * deriv ρ (sP - σ * δ)) =
          ind γ (ρ (sP - σ * δ) + ((-h : ℝ) : ℂ) * I * deriv ρ (sP - σ * δ)) ∧
        ind γ (ρ (sP - δ) + ((-ε * h : ℝ) : ℂ) * I * deriv ρ (sP - δ)) =
          ind γ (ρ (sP + δ) + ((-ε * h : ℝ) : ℂ) * I * deriv ρ (sP + δ)) ∧
        ∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
          γ t = ρ (sP + σ * δ) + (u : ℂ) * I * deriv ρ (sP + σ * δ) → u = 0 := by
  obtain ⟨hT, hT0, htube⟩ := exists_tube hρ hinj hreg
  have hv := hreg sP (Ioo_subset_Icc_self hsP)
  obtain ⟨δc, hδc, hcc⟩ := exists_collar_cone hρ hv hθ
  obtain ⟨δ₁, hδ₁, c, hc, hnc⟩ := exists_normal_cone hρ hv hθ
  obtain ⟨m, hm, M, hmM⟩ := exists_deriv_norm_bounds hρ hreg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hmM 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨δR, hδR, hcR⟩ := Metric.continuous_iff.1 hρ.continuous sP (R / 2) (by positivity)
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self ε, hε, one_mul]
  obtain ⟨hsP0, hsP1⟩ := hsP
  refine ⟨min (min δc δ₁) (min δR (min sP (1 - sP))), lt_min (lt_min hδc hδ₁)
    (lt_min hδR (lt_min hsP0 (by linarith))), fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδ'⟩ := hδ
  have hδc' : δ < δc := hδ'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₁' : δ < δ₁ := hδ'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδR' : δ < δR := hδ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδs : δ < sP := hδ'.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδs' : δ < 1 - sP := hδ'.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min hT (min (c * δ) (R / (2 * (M + 1)))), lt_min hT0 (lt_min (by positivity)
    (by positivity)), fun h hh => ?_⟩
  obtain ⟨hh0, hh'⟩ := hh
  have hhT : h ≤ hT := hh'.trans (min_le_left _ _)
  have hhc : h ≤ c * δ := hh'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhR : h ≤ R / (2 * (M + 1)) := hh'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem : ∀ s, |s - sP| ≤ δ → s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 hs; exact ⟨by linarith, by linarith⟩
  have hnear : ∀ s, |s - sP| ≤ δ → ∀ u : ℝ, |u| ≤ h →
      ‖ρ s + u * I * deriv ρ s - ρ sP‖ < R := by
    intro s hs u hu
    have h1 : ‖ρ s - ρ sP‖ < R / 2 := by
      have := hcR s (by rw [Real.dist_eq]; exact hs.trans_lt hδR')
      rwa [dist_eq_norm] at this
    have h2 : ‖(u : ℂ) * I * deriv ρ s‖ ≤ h * M := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      exact mul_le_mul hu (hmM s (hmem s hs)).2 (norm_nonneg _) hh0.le
    have h3 : h * M < R / 2 := by
      calc h * M ≤ R / (2 * (M + 1)) * M := mul_le_mul_of_nonneg_right hhR hM0
        _ < R / 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have h4 : ρ s + u * I * deriv ρ s - ρ sP = (ρ s - ρ sP) + (u : ℂ) * I * deriv ρ s := by ring
    rw [h4]
    calc ‖(ρ s - ρ sP) + (u : ℂ) * I * deriv ρ s‖ ≤ ‖ρ s - ρ sP‖ + ‖(u : ℂ) * I * deriv ρ s‖ :=
          norm_add_le _ _
      _ < R := by linarith
  have hcase : ∀ s, |s - sP| ≤ δ → ∀ u : ℝ, |u| ≤ h → ∀ t ∈ Icc (0 : ℝ) 1,
      γ t = ρ s + u * I * deriv ρ s →
      (∃ s' ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (s' - sP) ∧ ρ s + u * I * deriv ρ s = ρ s') ∨
        θ * ‖ρ s + u * I * deriv ρ s - ρ sP‖ ≤
          ε * cross (deriv ρ sP) (ρ s + u * I * deriv ρ s - ρ sP) := by
    intro s hs u hu t ht heq
    have := hloc t ht (by rw [heq]; exact hnear s hs u hu)
    rwa [heq] at this
  have hdist : ∀ τ : ℝ, |τ| = 1 → |sP + τ * δ - sP| = δ := fun τ hτ => by
    rw [add_sub_cancel_left, abs_mul, hτ, one_mul, abs_of_pos hδ0]
  have hσ' : |-σ| = 1 := by rw [abs_neg, hσ]
  have hm1 : sP - σ * δ = sP + -σ * δ := by ring
  have hne : ∀ τ : ℝ, |τ| = 1 → sP + τ * δ ≠ sP := fun τ hτ h' => by
    have := hdist τ hτ; rw [h', sub_self, abs_zero] at this; linarith
  -- 1. the normal segment beyond the piece misses `γ`
  have hA : ∀ s ∈ Icc (sP + -σ * δ) (sP + -σ * δ), ∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ≠ ρ s + u * I * deriv ρ s := by
    intro s hs u hu t ht heq
    have hs' : s = sP + -σ * δ := le_antisymm hs.2 hs.1
    have hsd : |s - sP| = δ := by rw [hs']; exact hdist _ hσ'
    have hu' : |u| ≤ h := abs_le.2 hu
    rcases hcase s hsd.le u hu' t ht heq with ⟨s', hs'm, hσs', heq'⟩ | hcone
    · obtain ⟨-, h2⟩ := htube s (hmem s hsd.le) s' hs'm u (hu'.trans hhT) heq'
      rw [h2, hs'] at hσs'
      have : σ * (sP + -σ * δ - sP) = -δ := by
        have e : σ * (sP + -σ * δ - sP) = -(σ * σ) * δ := by ring
        rw [e, hσσ]; ring
      linarith
    · have := hnc s (hsd.trans_lt hδ₁') u (by rw [hsd]; exact hu'.trans hhc) ε hε hcone
      exact hne _ hσ' (hs' ▸ this)
  have hmemA : sP + -σ * δ ∈ Icc (sP + -σ * δ) (sP + -σ * δ) := ⟨le_rfl, le_rfl⟩
  have c1 := ind_eq_on_strip hγ hcl hρ isPreconnected_Icc hA hmemA hmemA
    (show h ∈ Icc (-h) h from ⟨by linarith, le_rfl⟩)
    (show -h ∈ Icc (-h) h from ⟨le_rfl, by linarith⟩)
  -- 2. the side away from the leg misses `γ` over `[s_P - δ, s_P + δ]`
  have hεh : |-ε * h| = h := by rw [abs_mul, abs_neg, hε, one_mul, abs_of_pos hh0]
  have hB : ∀ s ∈ Icc (sP - δ) (sP + δ), ∀ u ∈ ({-ε * h} : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ≠ ρ s + u * I * deriv ρ s := by
    intro s hs u hu t ht heq
    rw [mem_singleton_iff] at hu
    have hsd : |s - sP| ≤ δ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu' : |u| = h := by rw [hu, hεh]
    rcases hcase s hsd u hu'.le t ht heq with ⟨s', hs'm, -, heq'⟩ | hcone
    · obtain ⟨h1, -⟩ := htube s (hmem s hsd) s' hs'm u (hu'.le.trans hhT) heq'
      rw [h1, abs_zero] at hu'; linarith
    · have hεu : ε * u ≤ 0 := by
        rw [hu]
        have e : ε * (-ε * h) = -(ε * ε) * h := by ring
        rw [e, hεε]; linarith
      obtain ⟨-, h2⟩ := hcc s (hsd.trans_lt hδc') ε u hε hεu hcone
      rw [h2, abs_zero] at hu'; linarith
  have c2 := ind_eq_on_strip hγ hcl hρ isPreconnected_singleton hB
    (show sP - δ ∈ Icc (sP - δ) (sP + δ) from ⟨le_rfl, by linarith⟩)
    (show sP + δ ∈ Icc (sP - δ) (sP + δ) from ⟨by linarith, le_rfl⟩)
    (mem_singleton _) (mem_singleton _)
  refine ⟨by rw [hm1]; exact c1, c2, fun u hu t ht heq => ?_⟩
  -- 3. on the piece the normal segment meets `γ` only at its centre
  have hsd : |sP + σ * δ - sP| = δ := hdist σ hσ
  have hu' : |u| ≤ h := abs_le.2 hu
  rcases hcase _ hsd.le u hu' t ht heq with ⟨s', hs'm, -, heq'⟩ | hcone
  · exact (htube _ (hmem _ hsd.le) s' hs'm u (hu'.trans hhT) heq').1
  · have := hnc _ (hsd.trans_lt hδ₁') u (by rw [hsd]; exact hu'.trans hhc) ε hε hcone
    exact absurd this (hne σ hσ)

end

end CurveIndex
