import Mathlib
import HadwigerNelsonSeven.RealizedAnnulusCover

set_option autoImplicit false

/-!
# The realized annulus

Let `c` be measurable, let `P` satisfy (5.2) at the centre `x`, and let `B = {e | A ⊆ P e}` have
positive measure. At a density point `e0 ∈ B` the colour avoids `A` on almost all of the unit
annulus `N_ρ(y0)` about `y0 = x + u(e0)`: the share of `c⁻¹ (univ \ A)` in `N_ρ(y0)` tends to `1` as
`ρ → 0+` (`tendsto_annulus_share_of_realized`).

The law. Off two discs of radius `δ` about `x` and `x + 2 u(e0)`, every point of the annulus is
`x + u(e) + u(v)` with `|e - e0| ≤ K ρ` (`exists_circleSum_near`). Points with `e ∈ B` and colour
in `A` form the image of a null set (by (5.2), with no Fubini step), points with `e ∉ B` the
image of `(Bᶜ ∩ [e0 - K ρ, e0 + K ρ]) × (0, 2π]`, whose area is at most `8π` times the measure
of `Bᶜ ∩ [e0 - K ρ, e0 + K ρ]`, which is `o(ρ)` at a density point
(`volume_image_circleSum_le`). The two discs meet the annulus in polar sectors of area at most
`36 π δ ρ` each (`volume_annulus_inter_ball_le`, through the `3`-Lipschitz polar map and the
chord law `|t| ≤ (π / 2) |u(t) - u(0)|` on `|t| ≤ π`). The annulus has area `4 π ρ`.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Real Set Metric Topology
open scoped ENNReal NNReal

theorem dist_unitVec_sq (s t : ℝ) : dist (unitVec s) (unitVec t) ^ 2 = 2 - 2 * cos (s - t) := by
  rw [dist_sq, unitVec_coord_zero, unitVec_coord_zero, unitVec_coord_one, unitVec_coord_one,
    cos_sub]
  linear_combination sin_sq_add_cos_sq s + sin_sq_add_cos_sq t

/-- **Chord law.** On `|s - t| ≤ π` the angle is at most `π / 2` times the chord. -/
theorem abs_sub_le_chord {s t : ℝ} (h : |s - t| ≤ π) :
    |s - t| ≤ π / 2 * dist (unitVec s) (unitVec t) := by
  obtain ⟨x, hx⟩ : ∃ x, x = (s - t) / 2 := ⟨_, rfl⟩
  have hst : s - t = 2 * x := by rw [hx]; ring
  have hd : dist (unitVec s) (unitVec t) ^ 2 = (2 * sin x) ^ 2 := by
    rw [dist_unitVec_sq, hst, cos_two_mul, cos_sq']
    ring
  have hxle : |x| ≤ π / 2 := by
    rw [hx, abs_div, abs_two]
    linarith
  have hsin : 2 / π * |x| ≤ |sin x| := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hxle ⊢
      exact (mul_le_sin h0 hxle).trans (le_abs_self _)
    · rw [abs_of_neg h0] at hxle ⊢
      have h1 := mul_le_sin (x := -x) (by linarith) hxle
      rw [sin_neg] at h1
      exact h1.trans (neg_le_abs _)
  have hdist : dist (unitVec s) (unitVec t) = 2 * |sin x| := by
    have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hd
    rwa [abs_of_nonneg dist_nonneg, abs_mul, abs_two] at this
  have habs : |s - t| = 2 * |x| := by rw [hst, abs_mul, abs_two]
  rw [hdist, habs]
  have hπ := pi_pos
  have key : 2 * |x| = π / 2 * (2 * (2 / π * |x|)) := by field_simp
  rw [key]
  gcongr

/-- Every angle has a representative in a window of length `2π`. -/
theorem exists_unitVec_window (θ a : ℝ) :
    ∃ θ', θ' ∈ Ioc a (a + 2 * π) ∧ unitVec θ' = unitVec θ := by
  refine ⟨toIocMod two_pi_pos a θ, toIocMod_mem_Ioc _ _ _, ?_⟩
  rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul, unitVec, unitVec, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi]

/-- **Area of a Lipschitz image of parameters.** -/
theorem volume_image_le_of_lipschitzOnWith {f : (Fin 2 → ℝ) → Plane} {K : ℝ≥0}
    {s : Set (Fin 2 → ℝ)} (hf : LipschitzOnWith K f s) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ 2 * volume s := by
  set e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm with he
  have hp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hF : LipschitzOnWith K (fun p => e (f p)) s := by
    have h := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 2 => ℝ)).comp_lipschitzOnWith hf
    rw [one_mul] at h
    exact h
  have hH := hF.hausdorffMeasure_image_le (d := (Fintype.card (Fin 2) : ℝ)) (by positivity)
  rw [hausdorffMeasure_pi_real] at hH
  have hvol : volume (f '' s) = volume ((fun p => e (f p)) '' s) := by
    rw [show (fun p => e (f p)) '' s = e '' (f '' s) from (image_image _ _ _).symm, ← hp.map_eq,
      e.map_apply, e.preimage_image]
  rw [hvol]
  refine hH.trans (le_of_eq ?_)
  rw [Fintype.card_fin, ENNReal.rpow_natCast]

/-- The polar map about `y0` on the parameter space. -/
noncomputable def polarMap (y0 : Plane) (p : Fin 2 → ℝ) : Plane := y0 + p 0 • unitVec (p 1)

theorem lipschitzOnWith_polarMap (y0 : Plane) :
    LipschitzOnWith 3 (polarMap y0) {p | |p 0| ≤ 2} := by
  refine LipschitzOnWith.of_dist_le_mul fun p _ p' hp' => ?_
  have hp0 : |p 0 - p' 0| ≤ dist p p' := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist p p' 0
  have hp1 : |p 1 - p' 1| ≤ dist p p' := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist p p' 1
  have hu := dist_unitVec_le (p 1) (p' 1)
  have hp'2 : |p' 0| ≤ 2 := hp'
  have key : dist (polarMap y0 p) (polarMap y0 p') ≤
      |p 0 - p' 0| + |p' 0| * dist (unitVec (p 1)) (unitVec (p' 1)) := by
    unfold polarMap
    rw [dist_add_left, dist_eq_norm, dist_eq_norm]
    calc ‖p 0 • unitVec (p 1) - p' 0 • unitVec (p' 1)‖
        = ‖(p 0 - p' 0) • unitVec (p 1) + p' 0 • (unitVec (p 1) - unitVec (p' 1))‖ := by
          rw [sub_smul, smul_sub]
          abel_nf
      _ ≤ ‖(p 0 - p' 0) • unitVec (p 1)‖ + ‖p' 0 • (unitVec (p 1) - unitVec (p' 1))‖ :=
          norm_add_le _ _
      _ = |p 0 - p' 0| + |p' 0| * ‖unitVec (p 1) - unitVec (p' 1)‖ := by
          rw [norm_smul, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 : |p' 0| * dist (unitVec (p 1)) (unitVec (p' 1)) ≤ 2 * dist p p' :=
    calc |p' 0| * dist (unitVec (p 1)) (unitVec (p' 1)) ≤ 2 * |p 1 - p' 1| :=
          mul_le_mul hp'2 hu dist_nonneg (by norm_num)
      _ ≤ 2 * dist p p' := by linarith
  push_cast
  linarith

/-- **Sector law.** A disc of radius `η` about a point of the unit circle about `y0` meets the
annulus `N_ρ(y0)` in area at most `36 π η ρ`. -/
theorem volume_annulus_inter_ball_le {y0 p0 : Plane} (hp0 : dist p0 y0 = 1) {ρ η : ℝ}
    (hρ : 0 < ρ) (hρη : ρ ≤ η) (hη : η ≤ 1 / 2) :
    volume ({q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} ∩ ball p0 η) ≤
      ENNReal.ofReal (36 * π * η * ρ) := by
  have hn : ‖p0 - y0‖ = 1 := by rw [← dist_eq_norm]; exact hp0
  obtain ⟨θp, -, hθp⟩ := exists_unitVec_eq hn
  have hp0' : p0 = y0 + unitVec θp := by rw [hθp]; abel
  set box : Set (Fin 2 → ℝ) :=
    Set.univ.pi ![Icc (1 - ρ) (1 + ρ), Icc (θp - π * η) (θp + π * η)] with hbox
  have hsub : {q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} ∩ ball p0 η ⊆ polarMap y0 '' box := by
    rintro q ⟨⟨h1, h2⟩, hq⟩
    obtain ⟨r, hr⟩ : ∃ r, r = dist q y0 := ⟨_, rfl⟩
    rw [← hr] at h1 h2
    have hr0 : 0 < r := by linarith
    have hw : ‖r⁻¹ • (q - y0)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, ← dist_eq_norm, ← hr,
        inv_mul_cancel₀ hr0.ne']
    obtain ⟨θ, -, hθ⟩ := exists_unitVec_eq hw
    obtain ⟨θ', hθ'I, hθ'⟩ := exists_unitVec_window θ (θp - π)
    have hq' : q = y0 + r • unitVec θ' := by
      rw [hθ', hθ, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
    have e1 : dist (r • unitVec θ') (unitVec θp) < η := by
      have := mem_ball.1 hq
      rwa [hq', hp0', dist_add_left] at this
    have e2 : dist (unitVec θ') (r • unitVec θ') ≤ ρ := by
      rw [dist_comm, dist_eq_norm, show r • unitVec θ' - unitVec θ' = (r - 1) • unitVec θ' by
        rw [sub_smul, one_smul], norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hchord : dist (unitVec θ') (unitVec θp) ≤ 2 * η := by
      have := dist_triangle (unitVec θ') (r • unitVec θ') (unitVec θp)
      linarith
    have hang : |θ' - θp| ≤ π * η := by
      have hw' : |θ' - θp| ≤ π := by
        rw [abs_le]
        constructor <;> linarith [hθ'I.1, hθ'I.2]
      calc |θ' - θp| ≤ π / 2 * dist (unitVec θ') (unitVec θp) := abs_sub_le_chord hw'
        _ ≤ π / 2 * (2 * η) := by gcongr
        _ = π * η := by ring
    rw [abs_le] at hang
    refine ⟨![r, θ'], ?_, ?_⟩
    · rw [hbox, Set.mem_univ_pi]
      intro i
      fin_cases i
      · exact ⟨h1, h2⟩
      · exact ⟨by simp; linarith, by simp; linarith⟩
    · simp only [polarMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hq'.symm
  have hlip : LipschitzOnWith 3 (polarMap y0) box := by
    refine (lipschitzOnWith_polarMap y0).mono fun p hp => ?_
    have h0 := hp 0 (mem_univ _)
    simp only [Matrix.cons_val_zero, mem_Icc] at h0
    change |p 0| ≤ 2
    rw [abs_le]
    constructor <;> linarith
  have hvbox : volume box = ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (2 * (π * η)) := by
    rw [hbox, volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
    congr 2 <;> ring
  have h9 : ((3 : ℝ≥0) : ℝ≥0∞) ^ 2 = ENNReal.ofReal 9 := by norm_num
  calc volume ({q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} ∩ ball p0 η)
      ≤ volume (polarMap y0 '' box) := measure_mono hsub
    _ ≤ ((3 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume box := volume_image_le_of_lipschitzOnWith hlip
    _ = ENNReal.ofReal (36 * π * η * ρ) := by
      rw [hvbox, h9, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- **Area of the unit annulus.** -/
theorem volume_unitAnnulus (y0 : Plane) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    volume {q : Plane | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} = ENNReal.ofReal (4 * π * ρ) := by
  have hset : {q : Plane | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} =
      closedBall y0 (1 + ρ) \ ball y0 (1 - ρ) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mem_closedBall.2 h2, fun h => by rw [mem_ball] at h; linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨not_lt.1 fun h => h2 (mem_ball.2 h), mem_closedBall.1 h1⟩
  have hsub : ball y0 (1 - ρ) ⊆ closedBall y0 (1 + ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [hset, measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

/-- **The `A`-share of the annulus tends to zero at a density point of the realized set.** -/
theorem tendsto_annulus_share_realized_zero {c : Plane → Fin 6} {x : Plane}
    {P : ℝ → Finset (Fin 6)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i)
    {A : Finset (Fin 6)} {e0 : ℝ}
    (he0 : Tendsto (fun r => volume ({e | A ⊆ P e}ᶜ ∩ closedBall e0 r) /
      volume (closedBall e0 r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ =>
      volume ({q | 1 - ρ ≤ dist q (x + unitVec e0) ∧ dist q (x + unitVec e0) ≤ 1 + ρ} ∩
        c ⁻¹' ↑A) /
      volume {q | 1 - ρ ≤ dist q (x + unitVec e0) ∧ dist q (x + unitVec e0) ≤ 1 + ρ})
      (𝓝[>] 0) (𝓝 0) := by
  set B := {e | A ⊆ P e} with hB
  set y0 := x + unitVec e0 with hy0
  set Zb : Set (ℝ × ℝ) :=
    {p | ¬ ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i} with hZb
  have hZb0 : volume Zb = 0 := ae_iff.1 h52
  set Z : Set (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow ⁻¹' Zb with hZ
  have hZ0 : volume Z = 0 :=
    (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.preimage_null hZb0
  have hZimg : volume (circleSum x '' Z) = 0 := volume_image_circleSum_null x hZ0
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ε' / 36) (1 / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε' / 36 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨K, ρ1, hK, hρ1, hcov⟩ := exists_circleSum_near hδ0
  have hKt : Tendsto (fun ρ : ℝ => K * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun ρ : ℝ => K * ρ) (𝓝 0) (𝓝 (K * 0)) :=
        (continuous_const_mul K).tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact mul_pos hK hρ
  have hη : 0 < ENNReal.ofReal (ε' / (8 * K)) := ENNReal.ofReal_pos.2 (by positivity)
  have hdens := hKt.eventually (ENNReal.tendsto_nhds_zero.1 he0 _ hη)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ1 hδ0), hdens] with ρ hρ hρd
  have hρ0 : 0 < ρ := hρ.1
  have hρρ1 : ρ ≤ ρ1 := (hρ.2.trans_le (min_le_left _ _)).le
  have hρδ : ρ ≤ δ := (hρ.2.trans_le (min_le_right _ _)).le
  have hρ1' : ρ ≤ 1 := by linarith
  set N := {q : Plane | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} with hN
  set box : Set (Fin 2 → ℝ) := Set.univ.pi ![Bᶜ ∩ closedBall e0 (K * ρ), Ioc 0 (2 * π)]
    with hbox
  have hsub : N ∩ c ⁻¹' ↑A ⊆ circleSum x '' box ∪ circleSum x '' Z ∪ (N ∩ ball x δ) ∪
      (N ∩ ball (x + (2 : ℝ) • unitVec e0) δ) := by
    rintro q ⟨hqN, hqA⟩
    by_cases h1 : dist q x < δ
    · exact Or.inl (Or.inr ⟨hqN, mem_ball.2 h1⟩)
    by_cases h2 : dist q (x + (2 : ℝ) • unitVec e0) < δ
    · exact Or.inr ⟨hqN, mem_ball.2 h2⟩
    have hann : |dist q (x + unitVec e0) - 1| ≤ ρ := by
      rw [abs_le]
      constructor <;> linarith [hqN.1, hqN.2]
    obtain ⟨p, hp0, hp1, hpq⟩ := hcov x e0 ρ q hρ0 hρρ1 hann (not_lt.1 h1) (not_lt.1 h2)
    have hcA : c q ∈ A := hqA
    by_cases hpB : p 0 ∈ B
    · refine Or.inl (Or.inl (Or.inr ⟨p, ?_, hpq⟩))
      change ¬ ∀ i, i ∈ P (p 0) ∪ P (p 1) → c (x + unitVec (p 0) + unitVec (p 1)) ≠ i
      intro h
      exact h (c q) (Finset.mem_union_left _ (hpB hcA)) (by rw [← hpq]; rfl)
    · refine Or.inl (Or.inl (Or.inl ⟨p, ?_, hpq⟩))
      rw [hbox, Set.mem_univ_pi]
      intro i
      fin_cases i
      · exact ⟨hpB, by rw [mem_closedBall, Real.dist_eq]; exact hp0⟩
      · exact hp1
  have hcB : volume (closedBall e0 (K * ρ)) = ENNReal.ofReal (2 * (K * ρ)) :=
    Real.volume_closedBall _ _
  have hbad : volume (Bᶜ ∩ closedBall e0 (K * ρ)) ≤
      ENNReal.ofReal (ε' / (8 * K) * (2 * (K * ρ))) := by
    have hne : volume (closedBall e0 (K * ρ)) ≠ 0 := by
      rw [hcB]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hnt : volume (closedBall e0 (K * ρ)) ≠ ⊤ := by
      rw [hcB]
      exact ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_mul (by positivity), ← hcB]
    exact (ENNReal.div_le_iff hne hnt).1 hρd
  have hvbox : volume box = volume (Bᶜ ∩ closedBall e0 (K * ρ)) * ENNReal.ofReal (2 * π) := by
    rw [hbox, volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioc, sub_zero]
  have hsec1 : volume (N ∩ ball x δ) ≤ ENNReal.ofReal (36 * π * δ * ρ) :=
    volume_annulus_inter_ball_le (dist_add_unitVec x e0) hρ0 hρδ hδ2
  have hd2 : dist (x + (2 : ℝ) • unitVec e0) y0 = 1 := by
    rw [hy0, dist_add_left, dist_eq_norm,
      show (2 : ℝ) • unitVec e0 - unitVec e0 = unitVec e0 by rw [two_smul, add_sub_cancel_right],
      norm_unitVec]
  have hsec2 : volume (N ∩ ball (x + (2 : ℝ) • unitVec e0) δ) ≤
      ENNReal.ofReal (36 * π * δ * ρ) :=
    volume_annulus_inter_ball_le hd2 hρ0 hρδ hδ2
  have himg : volume (circleSum x '' box) ≤
      4 * (ENNReal.ofReal (ε' / (8 * K) * (2 * (K * ρ))) * ENNReal.ofReal (2 * π)) := by
    calc volume (circleSum x '' box) ≤ 4 * volume box := volume_image_circleSum_le x box
      _ ≤ _ := by
        rw [hvbox]
        gcongr
  have hvolN := volume_unitAnnulus y0 hρ0 hρ1'
  have hreal : 4 * (ε' / (8 * K) * (2 * (K * ρ)) * (2 * π)) + 36 * π * δ * ρ +
      36 * π * δ * ρ ≤ ε' * (4 * π * ρ) := by
    have e1 : 4 * (ε' / (8 * K) * (2 * (K * ρ)) * (2 * π)) = 2 * π * ε' * ρ := by
      field_simp
      ring
    have e2 : 36 * π * δ * ρ ≤ 36 * π * (ε' / 36) * ρ := by gcongr
    linarith
  have hmain : volume (N ∩ c ⁻¹' ↑A) ≤ ENNReal.ofReal ε' * volume N :=
    calc volume (N ∩ c ⁻¹' ↑A)
        ≤ volume (circleSum x '' box ∪ circleSum x '' Z ∪ (N ∩ ball x δ) ∪
          (N ∩ ball (x + (2 : ℝ) • unitVec e0) δ)) := measure_mono hsub
      _ ≤ volume (circleSum x '' box) + volume (circleSum x '' Z) + volume (N ∩ ball x δ) +
          volume (N ∩ ball (x + (2 : ℝ) • unitVec e0) δ) := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
      _ ≤ 4 * (ENNReal.ofReal (ε' / (8 * K) * (2 * (K * ρ))) * ENNReal.ofReal (2 * π)) + 0 +
          ENNReal.ofReal (36 * π * δ * ρ) + ENNReal.ofReal (36 * π * δ * ρ) := by
        rw [hZimg]
        gcongr
      _ = ENNReal.ofReal (4 * (ε' / (8 * K) * (2 * (K * ρ)) * (2 * π)) + 36 * π * δ * ρ +
          36 * π * δ * ρ) := by
        rw [add_zero, ← ENNReal.ofReal_mul (by positivity),
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (ε' * (4 * π * ρ)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ε' * volume N := by rw [hvolN, ENNReal.ofReal_mul hε'0.le]
  exact (ENNReal.div_le_of_le_mul hmain).trans hε'

/-- A label set `A` realized on a set of directions of positive measure at a centre `x` makes the
colour avoid `A` on almost all of a unit annulus: there is `y0` such that the share of
`c⁻¹ (univ \ A)` in `N_ρ(y0)` tends to `1` as `ρ → 0+`. -/
theorem tendsto_annulus_share_of_realized {c : Plane → Fin 6} (hc : Measurable c) {x : Plane}
    {P : ℝ → Finset (Fin 6)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i)
    {A : Finset (Fin 6)} (hB : MeasurableSet {e | A ⊆ P e})
    (hpos : 0 < volume {e | A ⊆ P e}) :
    ∃ y0 : Plane, Tendsto (fun ρ =>
      volume ({q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} ∩ c ⁻¹' ↑(Finset.univ \ A)) /
        volume {q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ}) (𝓝[>] 0) (𝓝 1) := by
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hB.compl
  obtain ⟨e0, he0B, he0⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hd)
  have hind : ({e | A ⊆ P e}ᶜ).indicator (1 : ℝ → ℝ≥0∞) e0 = 0 :=
    Set.indicator_of_notMem (fun h : e0 ∈ ({e | A ⊆ P e}ᶜ : Set ℝ) => h he0B) _
  rw [hind] at he0
  have hzero := tendsto_annulus_share_realized_zero h52 he0
  refine ⟨x + unitVec e0, ?_⟩
  have hA : MeasurableSet (c ⁻¹' (A : Set (Fin 6))) :=
    hc (A : Set (Fin 6)).toFinite.measurableSet
  have hlim := ENNReal.Tendsto.sub tendsto_const_nhds hzero (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ
  set N := {q : Plane | 1 - ρ ≤ dist q (x + unitVec e0) ∧ dist q (x + unitVec e0) ≤ 1 + ρ}
    with hN
  have hvN := volume_unitAnnulus (x + unitVec e0) hρ.1 hρ.2.le
  have hN0 : volume N ≠ 0 := by
    rw [hvN]
    exact (ENNReal.ofReal_pos.2 (by have := hρ.1; positivity)).ne'
  have hNt : volume N ≠ ⊤ := by
    rw [hvN]
    exact ENNReal.ofReal_ne_top
  have hsplit := measure_inter_add_sdiff (μ := volume) N hA
  have hset : N ∩ c ⁻¹' ↑(Finset.univ \ A) = N \ c ⁻¹' ↑A := by
    ext q
    simp
  have hXt : volume (N ∩ c ⁻¹' ↑A) ≠ ⊤ := ne_top_of_le_ne_top hNt (measure_mono inter_subset_left)
  have hdiff : volume (N \ c ⁻¹' ↑A) = volume N - volume (N ∩ c ⁻¹' ↑A) :=
    ENNReal.eq_sub_of_add_eq hXt (by rw [add_comm]; exact hsplit)
  rw [hset, hdiff, ENNReal.sub_div (fun _ _ => hN0), ENNReal.div_self hN0 hNt]

/-- **For the palettes of the palette transfer.** For every measurable palette family with (5.2) at
every centre, every centre `x` and every label set `A` realized on directions of positive measure,
some unit annulus is coloured outside `A` up to a share tending to `0`. -/
theorem realizedAnnulus (c : Plane → Fin 6) (hc : Measurable c)
    (P : Plane → ℝ → Finset (Fin 6)) (hm : ∀ x i, MeasurableSet {s | i ∈ P x s})
    (h52 : ∀ x, ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P x p.1 ∪ P x p.2 →
      c (x + unitVec p.1 + unitVec p.2) ≠ i)
    (x : Plane) (A : Finset (Fin 6)) (hpos : 0 < volume {e | A ⊆ P x e}) :
    ∃ y0 : Plane, Tendsto (fun ρ =>
      volume ({q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} ∩ c ⁻¹' ↑(Finset.univ \ A)) /
        volume {q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ}) (𝓝[>] 0) (𝓝 1) := by
  have hB : MeasurableSet {e | A ⊆ P x e} := by
    have hset : {e | A ⊆ P x e} = ⋂ i ∈ A, {e | i ∈ P x e} := by
      ext e
      simp [Finset.subset_iff]
    rw [hset]
    exact Finset.measurableSet_biInter A fun i _ => hm x i
  exact tendsto_annulus_share_of_realized hc (h52 x) hB hpos

/-- **For a measurable weak 6-colouring.** The palettes of the palette transfer
(`exists_palette_transfer`) are measurable, nonempty almost everywhere and satisfy (5.2); for each
of their realized label sets some unit annulus is coloured outside it up to a vanishing share. -/
theorem IsWeakMeasurableColouring.exists_realizedAnnulus {c : Plane → Fin 6}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) :
    ∃ P : Plane → ℝ → Finset (Fin 6), (∀ x i, MeasurableSet {s | i ∈ P x s}) ∧
      (∀ x, ∀ᵐ s, (P x s).Nonempty) ∧
      (∀ x, ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P x p.1 ∪ P x p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i) ∧
      ∀ (x : Plane) (A : Finset (Fin 6)), 0 < volume {e | A ⊆ P x e} →
        ∃ y0 : Plane, Tendsto (fun ρ =>
          volume ({q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} ∩ c ⁻¹' ↑(Finset.univ \ A)) /
            volume {q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ}) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨P, hm, -, -, hne, -, h52, -, -⟩ := hw.exists_palette_transfer hc
  exact ⟨P, hm, hne, h52, fun x A hpos => realizedAnnulus c hc P hm h52 x A hpos⟩

end HadwigerNelsonSeven
