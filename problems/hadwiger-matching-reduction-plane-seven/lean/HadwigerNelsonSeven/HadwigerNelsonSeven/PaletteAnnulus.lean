import HadwigerNelsonSeven.PaletteTransportPair

set_option autoImplicit false

/-!
# The palette of a centre inside the annulus uses only the annulus labels

A trace at `q` (Definition 5.1 of OpenAI, *The Euclidean plane is not five-colorable*, 23
September 2026) is a weak limit of the label indicators on typical circle samplings
`(y n, r n) → (q, 1)`; those circles eventually lie in the open annulus, where every typical point
carries a label of `T`.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set
open scoped RealInnerProductSpace

/-- A typical point of an open set on which the colouring takes values in `T` almost everywhere
has its label in `T`. -/
theorem IsTypical.mem_of_ae_mem_open {k : ℕ} {c : Plane → Fin k} {p : Plane} (hp : IsTypical c p)
    {U : Set Plane} (hU : IsOpen U) (hpU : p ∈ U) {T : Finset (Fin k)}
    (hT : ∀ᵐ x, x ∈ U → c x ∈ T) : c p ∈ T := by
  by_contra hpT
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  have hnull : volume {x | ¬(x ∈ U → c x ∈ T)} = 0 := ae_iff.1 hT
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (0 : ENNReal) = volume (c ⁻¹' {c p} ∩ closedBall p r) / volume (closedBall p r) := by
    filter_upwards [hr] with r hr
    have hsub : c ⁻¹' {c p} ∩ closedBall p r ⊆ {x | ¬(x ∈ U → c x ∈ T)} := by
      intro x hx himp
      have hxU : x ∈ U := hball (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hx.2) hr))
      have hx1 : c x = c p := hx.1
      exact hpT (hx1 ▸ himp hxU)
    rw [measure_mono_null hsub hnull, ENNReal.zero_div]
  have h0 : Tendsto (fun r : ℝ => volume (c ⁻¹' {c p} ∩ closedBall p r) /
      volume (closedBall p r)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr' hev
  exact zero_ne_one (tendsto_nhds_unique h0 hp)

/-- **One trace.** If `dist q y₀ < ρ` and the annulus `|dist p y₀ - 1| < ρ` uses only labels of `T`
almost everywhere, every trace at `q` vanishes almost everywhere at every label outside `T`. -/
theorem trace_coord_eq_zero_of_annulus {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    {q y₀ : Plane} {ρ : ℝ} (hq : dist q y₀ < ρ) {T : Finset (Fin k)}
    (hT : ∀ᵐ p, |dist p y₀ - 1| < ρ → c p ∈ T)
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure} (hbl : bl ∈ traceSet angleMeasure hc q)
    {i : Fin k} (hi : i ∉ T) : ∀ᵐ s ∂angleMeasure, bl s i = 0 := by
  obtain ⟨y, r, hy, hr, htyp, hw⟩ := hbl
  have hη0 : 0 < ρ - dist q y₀ := by linarith
  have hU : IsOpen {p : Plane | |dist p y₀ - 1| < ρ} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : ∀ᶠ n in atTop, dist (y n) q < (ρ - dist q y₀) / 2 ∧
      dist (r n) 1 < (ρ - dist q y₀) / 2 :=
    (Metric.tendsto_nhds.1 hy _ (by positivity)).and (Metric.tendsto_nhds.1 hr _ (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hin : ∀ n, N ≤ n → ∀ θ : ℝ, |dist (y n + r n • unitVec θ) y₀ - 1| < ρ := by
    intro n hn θ
    obtain ⟨h1, h2⟩ := hN n hn
    have hA : dist (y n + r n • unitVec θ) (q + unitVec θ) ≤ dist (y n) q + |r n - 1| := by
      rw [dist_eq_norm, dist_eq_norm,
        show y n + r n • unitVec θ - (q + unitVec θ) = (y n - q) + (r n - 1) • unitVec θ by
          rw [sub_smul, one_smul]; abel]
      calc ‖(y n - q) + (r n - 1) • unitVec θ‖ ≤ ‖y n - q‖ + ‖(r n - 1) • unitVec θ‖ :=
            norm_add_le _ _
        _ = ‖y n - q‖ + |r n - 1| := by rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
    have hu : dist (q + unitVec θ) q = 1 := by rw [dist_comm]; exact dist_add_unitVec q θ
    have hB1 := dist_triangle (q + unitVec θ) q y₀
    have hB2 := dist_triangle (q + unitVec θ) y₀ q
    rw [dist_comm y₀ q] at hB2
    have hC := abs_dist_sub_le (y n + r n • unitVec θ) (q + unitVec θ) y₀
    have hr' : |r n - 1| < (ρ - dist q y₀) / 2 := by rw [← Real.dist_eq]; exact h2
    have hB : |dist (q + unitVec θ) y₀ - 1| ≤ dist q y₀ := by
      rw [abs_le]; constructor <;> linarith
    calc |dist (y n + r n • unitVec θ) y₀ - 1|
        = |(dist (y n + r n • unitVec θ) y₀ - dist (q + unitVec θ) y₀) +
            (dist (q + unitVec θ) y₀ - 1)| := by ring_nf
      _ ≤ |dist (y n + r n • unitVec θ) y₀ - dist (q + unitVec θ) y₀| +
            |dist (q + unitVec θ) y₀ - 1| := abs_add_le _ _
      _ < ρ := by linarith
  have hvan : ∀ n, ∀ᵐ s ∂angleMeasure, ⟪EuclideanSpace.single i (1 : ℝ),
      traceVec angleMeasure hc (y (n + N)) (r (n + N)) s⟫ = 0 := by
    intro n
    filter_upwards [MemLp.coeFn_toLp (memLp_traceFun angleMeasure hc (y (n + N)) (r (n + N))),
      (htyp (n + N)).2] with s hs htypS
    have hmem : c (y (n + N) + r (n + N) • unitVec s) ∈ T :=
      htypS.mem_of_ae_mem_open hU (hin (n + N) (by omega) s) hT
    have hne : i ≠ c (y (n + N) + r (n + N) • unitVec s) := fun h => hi (h ▸ hmem)
    simp only [traceVec, hs, traceFun, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp [hne]
  have hw' : ∀ g, Tendsto (fun n => ⟪traceVec angleMeasure hc (y (n + N)) (r (n + N)), g⟫)
      atTop (𝓝 ⟪bl, g⟫) := fun g => (hw g).comp (tendsto_add_atTop_nat N)
  filter_upwards [ae_eq_inner_of_weak hw' (EuclideanSpace.single i (1 : ℝ)) 0 hvan] with s hs
  simpa [EuclideanSpace.inner_single_left] using hs

/-- Under the annulus condition, a palette at `q` generated by countable families of trace supports
(Definition 5.1) lies in `T` almost everywhere. -/
theorem ae_palette_subset_of_annulus {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    {q y₀ : Plane} {ρ : ℝ} (hq : dist q y₀ < ρ) {T : Finset (Fin k)}
    (hT : ∀ᵐ p, |dist p y₀ - 1| < ρ → c p ∈ T) {P : ℝ → Finset (Fin k)}
    (hgen : ∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc q, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) :
    ∀ᵐ s, ∀ i, i ∈ P s → i ∈ T := by
  have hi : ∀ i, ∀ᵐ s, i ∈ P s → i ∈ T := by
    intro i
    by_cases hiT : i ∈ T
    · exact ae_of_all _ fun _ _ => hiT
    obtain ⟨G, hG, hGt, hP⟩ := hgen i
    have hS : ∀ᵐ s, ∀ S ∈ G, toIocMod two_pi_pos 0 s ∉ S := by
      refine (ae_ball_iff hG).2 fun S hS => ?_
      obtain ⟨bl, hbl, rfl⟩ := hGt S hS
      filter_upwards [ae_comp_toIocMod (trace_coord_eq_zero_of_annulus hc hq hT hbl hiT)]
        with s hs hpos
      rw [hs] at hpos
      exact lt_irrefl _ hpos
    filter_upwards [hS] with s hs hiP
    obtain ⟨S, hSG, hsS⟩ := (hP s).1 hiP
    exact absurd hsS (hs S hSG)
  filter_upwards [ae_all_iff.2 hi] with s hs i hiP
  exact hs i hiP

end HadwigerNelsonSeven
