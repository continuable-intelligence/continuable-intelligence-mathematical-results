import Mathlib
import HadwigerNelsonSeven.RealizedAnnulusTLA
import HadwigerNelsonSeven.SamplingPair
import HadwigerNelsonSeven.TypicalPair

set_option autoImplicit false

/-!
# A finite list certificate gives the three-label annulus law

`ListCert T0`: one finite set `V` of points such that every colouring proper on the unit pairs
of `V` puts some point of `V` on the unit circle about the origin outside the label set `T0`.

`tla_of_listCert`: certificates for every triple give `TLA`. If the share of a triple `T` in the
unit annulus `N_s(y0)` tends to `1`, the rigid motions `g(θ, t) p = y0 + t + R_θ p` with
`(θ, t) ∈ (0, 2π] × ball 0 s` carry the colouring to colourings of `V`: the unit pairs of `V` are
properly coloured for almost every motion (`rigid_edge_null`: typical points at unit distance carry
different colours), and the points of `V` on the unit circle leave `T` on a set of motions of
measure at most `6 π s * volume (N_s(y0) \ c⁻¹ T)` (`rigid_anchor_le`, through the chord law on
arcs, `volume_arc_le`). The box of motions has measure `2π * π s²`, so one motion is good once
`3 |V| * volume (N_s(y0) \ c⁻¹ T) < π s` (`exists_listColouring_of_share`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Real Set Metric Topology
open scoped ENNReal

/-- A list certificate for `T0`: one finite set of points whose colourings, proper on its unit
pairs, all put a point of the unit circle about the origin outside `T0`. -/
def ListCert (T0 : Finset (Fin 6)) : Prop :=
  ∃ V : Finset Plane, ∀ col : Plane → Fin 6,
    (∀ v ∈ V, ∀ w ∈ V, dist v w = 1 → col v ≠ col w) → ∃ v ∈ V, ‖v‖ = 1 ∧ col v ∉ T0

/-- The rotation of the plane by the angle `θ` about the origin. -/
noncomputable def rigidRot (θ : ℝ) (p : Plane) : Plane :=
  p 0 • unitVec θ + p 1 • unitVec (θ + π / 2)

theorem rigidRot_sub (θ : ℝ) (p q : Plane) :
    rigidRot θ p - rigidRot θ q = rigidRot θ (p - q) := by
  simp only [rigidRot, PiLp.sub_apply, sub_smul]
  abel

theorem rigidRot_unitVec (θ φ : ℝ) : rigidRot θ (unitVec φ) = unitVec (θ + φ) := by
  ext j
  fin_cases j
  · simp [rigidRot, unitVec, cos_add]
    ring
  · simp [rigidRot, unitVec, sin_add]
    ring

theorem continuous_rigidRot_left (p : Plane) : Continuous fun θ : ℝ => rigidRot θ p := by
  have hu := continuous_unitVec
  unfold rigidRot
  fun_prop

theorem unitVec_add_two_pi (x : ℝ) : unitVec (x + 2 * π) = unitVec x := by
  simp only [unitVec, cos_add_two_pi, sin_add_two_pi]

theorem unitVec_sub_two_pi (x : ℝ) : unitVec (x - 2 * π) = unitVec x := by
  simp only [unitVec, cos_sub_two_pi, sin_sub_two_pi]

/-- **Edge law of the rigid motions.** For a unit pair `(v, w)`, the motions that give `v` and `w`
the same colour form a null set: the two images are at unit distance, and each section in `t` of
the motions sending a fixed point to a null set is a translate of that null set. -/
theorem rigid_edge_null {c : Plane → Fin 6} (hw : IsWeakMeasurableColouring c) (y0 v w : Plane)
    (hvw : dist v w = 1) :
    ((volume : Measure ℝ).prod (volume : Measure Plane))
      {p : ℝ × Plane | c (y0 + p.2 + rigidRot p.1 v) = c (y0 + p.2 + rigidRot p.1 w)} = 0 := by
  obtain ⟨N, hNsub, hNm, hN0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (ae_isTypical_of_aemeasurable hw.1))
  have hnull : ∀ z : Plane, ((volume : Measure ℝ).prod (volume : Measure Plane))
      {p : ℝ × Plane | y0 + p.2 + rigidRot p.1 z ∈ N} = 0 := by
    intro z
    have hcont : Continuous fun p : ℝ × Plane => y0 + p.2 + rigidRot p.1 z :=
      (continuous_const.add continuous_snd).add ((continuous_rigidRot_left z).comp continuous_fst)
    have hm : MeasurableSet {p : ℝ × Plane | y0 + p.2 + rigidRot p.1 z ∈ N} :=
      hcont.measurable hNm
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun θ => ?_
    change volume (Prod.mk θ ⁻¹' {p : ℝ × Plane | y0 + p.2 + rigidRot p.1 z ∈ N}) = 0
    have hset : Prod.mk θ ⁻¹' {p : ℝ × Plane | y0 + p.2 + rigidRot p.1 z ∈ N} =
        (fun t => (y0 + rigidRot θ z) + t) ⁻¹' N := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq]
      rw [show y0 + t + rigidRot θ z = y0 + rigidRot θ z + t by abel]
    rw [hset, measure_preimage_add]
    exact hN0
  obtain ⟨ψ, -, hψ⟩ := exists_unitVec_eq (w := w - v) (by rw [← dist_eq_norm, dist_comm]; exact hvw)
  refine measure_mono_null (fun p hp => ?_) (measure_union_null (hnull v) (hnull w))
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or] at hno
  have hv : IsTypical c (y0 + p.2 + rigidRot p.1 v) := by
    by_contra h
    exact hno.1 (hNsub h)
  have hw' : IsTypical c (y0 + p.2 + rigidRot p.1 w) := by
    by_contra h
    exact hno.2 (hNsub h)
  have hdist : dist (y0 + p.2 + rigidRot p.1 v) (y0 + p.2 + rigidRot p.1 w) = 1 := by
    have heq : y0 + p.2 + rigidRot p.1 w = (y0 + p.2 + rigidRot p.1 v) + unitVec (p.1 + ψ) := by
      rw [← rigidRot_unitVec, hψ, ← rigidRot_sub]
      abel
    rw [heq]
    exact dist_add_unitVec _ _
  exact hw.ne_of_isTypical hv hw' hdist hp

/-- Two angles whose unit vectors are at chord `< 2 s` and which differ by at most `π` differ by at
most `π s`. -/
theorem abs_sub_le_of_chord_lt {a b s : ℝ} (h : |a - b| ≤ π)
    (hd : dist (unitVec a) (unitVec b) < 2 * s) : |a - b| ≤ π * s := by
  have hc := abs_sub_le_chord h
  have hm : π / 2 * dist (unitVec a) (unitVec b) ≤ π / 2 * (2 * s) :=
    mul_le_mul_of_nonneg_left hd.le (by positivity)
  linarith

/-- **Arc law.** The angles `θ ∈ (0, 2π]` with `y0 + u(θ + φ)` within `s` of a point `q` form
a set of measure at most `6 π s` (three windows of the chord law). -/
theorem volume_arc_le (q y0 : Plane) (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    volume {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ dist q (y0 + unitVec (θ + φ)) < s} ≤
      ENNReal.ofReal (6 * π * s) := by
  rcases ({θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ dist q (y0 + unitVec (θ + φ)) < s}).eq_empty_or_nonempty
    with h | ⟨θ1, hθ1⟩
  · rw [h, measure_empty]
    exact zero_le
  have hsub : {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ dist q (y0 + unitVec (θ + φ)) < s} ⊆
      closedBall (θ1 - 2 * π) (π * s) ∪ closedBall θ1 (π * s) ∪
        closedBall (θ1 + 2 * π) (π * s) := by
    rintro θ ⟨⟨h0a, h0b⟩, hθ⟩
    obtain ⟨⟨h1a, h1b⟩, hθ1'⟩ := hθ1
    have hd : dist (unitVec (θ + φ)) (unitVec (θ1 + φ)) < 2 * s := by
      have h3 : dist (y0 + unitVec (θ + φ)) (y0 + unitVec (θ1 + φ)) < 2 * s := by
        calc dist (y0 + unitVec (θ + φ)) (y0 + unitVec (θ1 + φ))
            ≤ dist (y0 + unitVec (θ + φ)) q + dist q (y0 + unitVec (θ1 + φ)) :=
              dist_triangle _ _ _
          _ < s + s := by
              rw [dist_comm]
              exact add_lt_add hθ hθ1'
          _ = 2 * s := by ring
      rwa [dist_add_left] at h3
    have hpi := pi_pos
    rcases lt_or_ge (θ - θ1) (-π) with hlo | hlo
    · refine Or.inl (Or.inl ?_)
      rw [mem_closedBall, Real.dist_eq]
      have hd' : dist (unitVec (θ + φ)) (unitVec (θ1 - 2 * π + φ)) < 2 * s := by
        rwa [show θ1 - 2 * π + φ = θ1 + φ - 2 * π by ring, unitVec_sub_two_pi]
      have hk := abs_sub_le_of_chord_lt (by rw [abs_le]; constructor <;> linarith) hd'
      rwa [show θ + φ - (θ1 - 2 * π + φ) = θ - (θ1 - 2 * π) by ring] at hk
    rcases le_or_gt (θ - θ1) π with hhi | hhi
    · refine Or.inl (Or.inr ?_)
      rw [mem_closedBall, Real.dist_eq]
      have hk := abs_sub_le_of_chord_lt (a := θ + φ) (b := θ1 + φ)
        (by rw [abs_le]; constructor <;> linarith) hd
      rwa [show θ + φ - (θ1 + φ) = θ - θ1 by ring] at hk
    · refine Or.inr ?_
      rw [mem_closedBall, Real.dist_eq]
      have hd' : dist (unitVec (θ + φ)) (unitVec (θ1 + 2 * π + φ)) < 2 * s := by
        rwa [show θ1 + 2 * π + φ = θ1 + φ + 2 * π by ring, unitVec_add_two_pi]
      have hk := abs_sub_le_of_chord_lt (by rw [abs_le]; constructor <;> linarith) hd'
      rwa [show θ + φ - (θ1 + 2 * π + φ) = θ - (θ1 + 2 * π) by ring] at hk
  calc volume {θ : ℝ | θ ∈ Ioc 0 (2 * π) ∧ dist q (y0 + unitVec (θ + φ)) < s}
      ≤ volume (closedBall (θ1 - 2 * π) (π * s) ∪ closedBall θ1 (π * s) ∪
          closedBall (θ1 + 2 * π) (π * s)) := measure_mono hsub
    _ ≤ volume (closedBall (θ1 - 2 * π) (π * s)) + volume (closedBall θ1 (π * s)) +
          volume (closedBall (θ1 + 2 * π) (π * s)) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = ENNReal.ofReal (6 * π * s) := by
        have h2 : (0 : ℝ) ≤ 2 * (π * s) := by positivity
        rw [Real.volume_closedBall, Real.volume_closedBall, Real.volume_closedBall,
          ← ENNReal.ofReal_add h2 h2, ← ENNReal.ofReal_add (by positivity) h2]
        congr 1
        ring

/-- **Anchor law of the rigid motions.** The motions sending the point `u(φ)` of the unit circle
to a colour outside `T` have measure at most `6 π s` times the area of the part of the annulus
`N_s(y0)` coloured outside `T`. -/
theorem rigid_anchor_le {c : Plane → Fin 6} (hc : Measurable c) (T : Finset (Fin 6)) (y0 : Plane)
    {s : ℝ} (hs : 0 < s) (φ : ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure Plane))
        {p : ℝ × Plane | p.1 ∈ Ioc 0 (2 * π) ∧ p.2 ∈ ball (0 : Plane) s ∧
          c (y0 + p.2 + unitVec (p.1 + φ)) ∉ T} ≤
      ENNReal.ofReal (6 * π * s) *
        volume ({q : Plane | 1 - s ≤ dist q y0 ∧ dist q y0 ≤ 1 + s} \ c ⁻¹' ↑T) := by
  set N : Set Plane := {q : Plane | 1 - s ≤ dist q y0 ∧ dist q y0 ≤ 1 + s} with hN
  set B : Set (ℝ × Plane) := {p : ℝ × Plane | p.1 ∈ Ioc 0 (2 * π) ∧ p.2 ∈ ball (0 : Plane) s ∧
    c (y0 + p.2 + unitVec (p.1 + φ)) ∉ T} with hB
  set S : Set (ℝ × Plane) := {p : ℝ × Plane | p.1 ∈ Ioc 0 (2 * π) ∧ c p.2 ∉ T ∧
    dist p.2 (y0 + unitVec (p.1 + φ)) < s} with hS
  have hT : MeasurableSet (c ⁻¹' (↑T : Set (Fin 6))) := hc (Set.toFinite _).measurableSet
  have hcu : Continuous fun θ : ℝ => y0 + unitVec (θ + φ) :=
    continuous_const.add (continuous_unitVec.comp (continuous_id.add continuous_const))
  have hBm : MeasurableSet B := by
    have hg : Measurable fun p : ℝ × Plane => y0 + p.2 + unitVec (p.1 + φ) :=
      ((continuous_const.add continuous_snd).add
        (continuous_unitVec.comp (continuous_fst.add continuous_const))).measurable
    exact (measurableSet_Ioc.preimage measurable_fst).inter
      ((measurableSet_ball.preimage measurable_snd).inter (hT.preimage hg).compl)
  have hSm : MeasurableSet S :=
    (measurableSet_Ioc.preimage measurable_fst).inter ((hT.preimage measurable_snd).compl.inter
      (measurableSet_lt (continuous_snd.dist (hcu.comp continuous_fst)).measurable
        measurable_const))
  have hsec : ∀ θ : ℝ, volume (Prod.mk θ ⁻¹' B) = volume (Prod.mk θ ⁻¹' S) := by
    intro θ
    have hset : Prod.mk θ ⁻¹' B = (fun t => (y0 + unitVec (θ + φ)) + t) ⁻¹' (Prod.mk θ ⁻¹' S) := by
      ext t
      simp only [hB, hS, mem_preimage, mem_ofPred_eq, mem_ball_zero_iff]
      rw [show y0 + unitVec (θ + φ) + t = y0 + t + unitVec (θ + φ) by abel, dist_eq_norm,
        show y0 + t + unitVec (θ + φ) - (y0 + unitVec (θ + φ)) = t by abel]
      tauto
    rw [hset, measure_preimage_add]
  rw [Measure.prod_apply hBm, lintegral_congr hsec, ← Measure.prod_apply hSm,
    Measure.prod_apply_symm hSm]
  calc ∫⁻ q, volume ((fun θ => (θ, q)) ⁻¹' S)
      ≤ ∫⁻ q, (N \ c ⁻¹' ↑T).indicator (fun _ => ENNReal.ofReal (6 * π * s)) q :=
        lintegral_mono fun q => ?_
    _ ≤ ENNReal.ofReal (6 * π * s) * volume (N \ c ⁻¹' ↑T) := lintegral_indicator_const_le _ _
  by_cases hq : q ∈ N \ c ⁻¹' ↑T
  · rw [indicator_of_mem hq]
    refine le_trans (measure_mono ?_) (volume_arc_le q y0 φ hs)
    intro θ hθ
    exact ⟨hθ.1, hθ.2.2⟩
  · rw [indicator_of_notMem hq]
    refine le_of_eq (measure_mono_null (fun θ hθ => ?_) measure_empty)
    exfalso
    obtain ⟨-, hcq, hdq⟩ := hθ
    have hdq' : dist q (y0 + unitVec (θ + φ)) < s := hdq
    have h1 : dist (y0 + unitVec (θ + φ)) y0 = 1 := by
      rw [dist_comm]
      exact dist_add_unitVec _ _
    apply hq
    refine ⟨⟨?_, ?_⟩, hcq⟩
    · have htri := dist_triangle (y0 + unitVec (θ + φ)) q y0
      rw [dist_comm (y0 + unitVec (θ + φ)) q] at htri
      linarith
    · have htri := dist_triangle q (y0 + unitVec (θ + φ)) y0
      linarith

/-- **Union law of the rigid motions.** If `3 |V| * volume (N_s(y0) \ c⁻¹ T) < π s`, one rigid
motion carries the colouring to a colouring of `V`, proper on its unit pairs, with every point of
`V` on the unit circle about the origin coloured in `T`. -/
theorem exists_listColouring_of_share {c : Plane → Fin 6} (hw : IsWeakMeasurableColouring c)
    (hc : Measurable c) (T : Finset (Fin 6)) (y0 : Plane) {s : ℝ} (hs : 0 < s)
    (V : Finset Plane)
    (hX : 3 * (V.card : ℝ) *
      (volume ({q : Plane | 1 - s ≤ dist q y0 ∧ dist q y0 ≤ 1 + s} \ c ⁻¹' ↑T)).toReal < π * s) :
    ∃ col : Plane → Fin 6, (∀ v ∈ V, ∀ w ∈ V, dist v w = 1 → col v ≠ col w) ∧
      ∀ v ∈ V, ‖v‖ = 1 → col v ∈ T := by
  set μP : Measure (ℝ × Plane) := (volume : Measure ℝ).prod (volume : Measure Plane) with hμP
  set N : Set Plane := {q : Plane | 1 - s ≤ dist q y0 ∧ dist q y0 ≤ 1 + s} with hN
  set X : ℝ≥0∞ := volume (N \ c ⁻¹' ↑T) with hXdef
  have hXt : X ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top (x := y0) (r := 1 + s)).ne
      (measure_mono fun q hq => mem_closedBall.2 hq.1.2)
  set Z : Set (ℝ × Plane) := ⋃ v ∈ V, ⋃ w ∈ V, {p : ℝ × Plane | dist v w = 1 ∧
    c (y0 + p.2 + rigidRot p.1 v) = c (y0 + p.2 + rigidRot p.1 w)} with hZdef
  set Bd : Set (ℝ × Plane) := ⋃ v ∈ V, {p : ℝ × Plane | ‖v‖ = 1 ∧ p.1 ∈ Ioc 0 (2 * π) ∧
    p.2 ∈ ball (0 : Plane) s ∧ c (y0 + p.2 + rigidRot p.1 v) ∉ T} with hBddef
  have hZ : μP Z = 0 := by
    have h0 : ∀ v ∈ V, ∀ w ∈ V, μP {p : ℝ × Plane | dist v w = 1 ∧
        c (y0 + p.2 + rigidRot p.1 v) = c (y0 + p.2 + rigidRot p.1 w)} = 0 := by
      intro v _ w _
      by_cases hvw : dist v w = 1
      · exact measure_mono_null (fun p hp => hp.2) (rigid_edge_null hw y0 v w hvw)
      · exact measure_mono_null (fun p hp => absurd hp.1 hvw) measure_empty
    refine le_antisymm ?_ (zero_le)
    calc μP Z ≤ ∑ v ∈ V, μP (⋃ w ∈ V, {p : ℝ × Plane | dist v w = 1 ∧
          c (y0 + p.2 + rigidRot p.1 v) = c (y0 + p.2 + rigidRot p.1 w)}) :=
          measure_biUnion_finset_le V _
      _ ≤ ∑ v ∈ V, ∑ w ∈ V, μP {p : ℝ × Plane | dist v w = 1 ∧
          c (y0 + p.2 + rigidRot p.1 v) = c (y0 + p.2 + rigidRot p.1 w)} :=
          Finset.sum_le_sum fun v _ => measure_biUnion_finset_le V _
      _ = 0 := Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w hw' => h0 v hv w hw'
  have hBd : μP Bd ≤ V.card * (ENNReal.ofReal (6 * π * s) * X) := by
    calc μP Bd ≤ ∑ v ∈ V, μP {p : ℝ × Plane | ‖v‖ = 1 ∧ p.1 ∈ Ioc 0 (2 * π) ∧
          p.2 ∈ ball (0 : Plane) s ∧ c (y0 + p.2 + rigidRot p.1 v) ∉ T} :=
          measure_biUnion_finset_le V _
      _ ≤ ∑ _v ∈ V, ENNReal.ofReal (6 * π * s) * X := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : ‖v‖ = 1
          · obtain ⟨φ, -, hφ⟩ := exists_unitVec_eq hv
            refine (measure_mono fun p hp => ?_).trans (rigid_anchor_le hc T y0 hs φ)
            obtain ⟨-, h1, h2, h3⟩ := hp
            refine ⟨h1, h2, ?_⟩
            rwa [← hφ, rigidRot_unitVec] at h3
          · exact (measure_mono_null (fun p hp => absurd hp.1 hv) measure_empty).trans_le
              (zero_le)
      _ = V.card * (ENNReal.ofReal (6 * π * s) * X) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hP0 : μP (Ioc 0 (2 * π) ×ˢ ball (0 : Plane) s) =
      ENNReal.ofReal (2 * π * (π * s ^ 2)) := by
    rw [hμP, Measure.prod_prod, Real.volume_Ioc, sub_zero, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (sq_nonneg s),
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * π by positivity)]
    congr 1
    ring
  have hlt : (V.card : ℝ≥0∞) * (ENNReal.ofReal (6 * π * s) * X) <
      ENNReal.ofReal (2 * π * (π * s ^ 2)) := by
    rw [← ENNReal.ofReal_toReal hXt, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 6 * π * s by positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg V.card),
      ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < 2 * π * (π * s ^ 2) by positivity)]
    have hm := mul_lt_mul_of_pos_left hX (show 0 < 2 * π * s by positivity)
    nlinarith
  obtain ⟨p, hp0, hpZ, hpB⟩ : ∃ p ∈ Ioc 0 (2 * π) ×ˢ ball (0 : Plane) s, p ∉ Z ∧ p ∉ Bd := by
    by_contra hne
    push Not at hne
    have hsub : Ioc 0 (2 * π) ×ˢ ball (0 : Plane) s ⊆ Z ∪ Bd := fun p hp => by
      by_cases hz : p ∈ Z
      · exact Or.inl hz
      · exact Or.inr (hne p hp hz)
    have hle := (measure_mono (μ := μP) hsub).trans (measure_union_le Z Bd)
    rw [hZ, zero_add, hP0] at hle
    exact absurd (hle.trans hBd) (not_le.2 hlt)
  refine ⟨fun x => c (y0 + p.2 + rigidRot p.1 x), fun v hv w hw' hvw heq => ?_,
    fun v hv hv1 => ?_⟩
  · exact hpZ (mem_iUnion₂.2 ⟨v, hv, mem_iUnion₂.2 ⟨w, hw', hvw, heq⟩⟩)
  · by_contra hT
    exact hpB (mem_iUnion₂.2 ⟨v, hv, hv1, hp0.1, hp0.2, hT⟩)

/-- List certificates for every triple give `TLA`. -/
theorem tla_of_listCert (h : ∀ T : Finset (Fin 6), T.card = 3 → ListCert T) : TLA := by
  intro c hc hw y0 T hT hlim
  obtain ⟨V, hV⟩ := h T hT
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (12 * ((V.card : ℝ) + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hreal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  rw [ENNReal.toReal_one] at hreal
  have hI : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ρ, hρ, hρI⟩ :=
    ((hreal.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))).and hI).exists
  simp only [Function.comp_apply] at hρ
  set N : Set Plane := {q : Plane | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} with hN
  have hvN : volume N = ENNReal.ofReal (4 * π * ρ) := volume_unitAnnulus y0 hρI.1 hρI.2.le
  have hTm : MeasurableSet (c ⁻¹' (↑T : Set (Fin 6))) := hc (Set.toFinite _).measurableSet
  have hNt : volume N ≠ ⊤ := by
    rw [hvN]
    exact ENNReal.ofReal_ne_top
  have hIt : volume (N ∩ c ⁻¹' ↑T) ≠ ⊤ := ne_top_of_le_ne_top hNt (measure_mono inter_subset_left)
  have hDt : volume (N \ c ⁻¹' ↑T) ≠ ⊤ := ne_top_of_le_ne_top hNt (measure_mono fun x hx => hx.1)
  have hρpos : 0 < 4 * π * ρ := mul_pos (mul_pos (by norm_num) pi_pos) hρI.1
  have hsum : (volume (N ∩ c ⁻¹' ↑T)).toReal + (volume (N \ c ⁻¹' ↑T)).toReal = 4 * π * ρ := by
    rw [← ENNReal.toReal_add hIt hDt, measure_inter_add_sdiff N hTm, hvN,
      ENNReal.toReal_ofReal hρpos.le]
  rw [ENNReal.toReal_div, hvN, ENNReal.toReal_ofReal hρpos.le, lt_div_iff₀ hρpos] at hρ
  have hX : (volume (N \ c ⁻¹' ↑T)).toReal < δ * (4 * π * ρ) := by nlinarith
  have hcore : 3 * (V.card : ℝ) * (volume (N \ c ⁻¹' ↑T)).toReal < π * ρ := by
    have h1 : 3 * (V.card : ℝ) * (volume (N \ c ⁻¹' ↑T)).toReal ≤
        3 * (V.card : ℝ) * (δ * (4 * π * ρ)) := mul_le_mul_of_nonneg_left hX.le (by positivity)
    have h3 : 12 * δ * ((V.card : ℝ) + 1) = 1 := by
      rw [hδ]
      field_simp
    have h5 : π * ρ * (12 * δ * ((V.card : ℝ) + 1)) = π * ρ := by rw [h3, mul_one]
    have h4 : 0 < π * ρ * (12 * δ) := mul_pos (mul_pos pi_pos hρI.1) (by positivity)
    nlinarith
  obtain ⟨col, hcol, hanch⟩ := exists_listColouring_of_share hw hc T y0 hρI.1 V hcore
  obtain ⟨v, hv, hv1, hvT⟩ := hV col hcol
  exact hvT (hanch v hv hv1)

/-- **One triple serves every triple.** A certificate for `T0` relabels to every `T` of the
same size. -/
theorem listCert_relabel {T0 T : Finset (Fin 6)} (hT0 : T0.card = 3) (hT : T.card = 3)
    (h : ListCert T0) : ListCert T := by
  classical
  have hc1 : Fintype.card {x // x ∈ T} = Fintype.card {x // x ∈ T0} := by
    rw [Fintype.card_coe, Fintype.card_coe, hT, hT0]
  have hc2 : Fintype.card {x // ¬ x ∈ T} = Fintype.card {x // ¬ x ∈ T0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hT, hT0]
  set e := Fintype.equivOfCardEq hc1 with he
  set f := Fintype.equivOfCardEq hc2 with hf
  set σ : Equiv.Perm (Fin 6) := Equiv.subtypeCongr e f with hσdef
  have hσ : ∀ i, σ i ∈ T0 ↔ i ∈ T := by
    intro i
    by_cases hi : i ∈ T
    · have h' : σ i = e ⟨i, hi⟩ := by simp [hσdef, Equiv.subtypeCongr, hi]
      rw [h']
      exact ⟨fun _ => hi, fun _ => (e ⟨i, hi⟩).2⟩
    · have h' : σ i = f ⟨i, hi⟩ := by simp [hσdef, Equiv.subtypeCongr, hi]
      rw [h']
      exact ⟨fun h2 => absurd h2 (f ⟨i, hi⟩).2, fun h2 => absurd h2 hi⟩
  obtain ⟨V, hV⟩ := h
  refine ⟨V, fun col hcol => ?_⟩
  obtain ⟨v, hv, hv1, hvT⟩ :=
    hV (fun x => σ (col x)) (fun v hv w hw hvw heq => hcol v hv w hw hvw (σ.injective heq))
  exact ⟨v, hv, hv1, fun hm => hvT ((hσ _).2 hm)⟩

/-- **One certificate gives `TLA`.** -/
theorem tla_of_listCert_triple {T0 : Finset (Fin 6)} (hT0 : T0.card = 3) (h : ListCert T0) :
    TLA :=
  tla_of_listCert fun _ hT => listCert_relabel hT0 hT h

/-- **One certificate gives `M1Realized`** (through `TLA` and `realizedAnnulus`). -/
theorem m1Realized_of_listCert {T0 : Finset (Fin 6)} (hT0 : T0.card = 3) (h : ListCert T0) :
    M1Realized :=
  m1Realized_of_tla (tla_of_listCert_triple hT0 h)

end HadwigerNelsonSeven
