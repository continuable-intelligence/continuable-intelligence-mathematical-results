import HadwigerNelsonSeven.PalettePolar

set_option autoImplicit false

/-!
# Inner forcing: the inside of a ternary annulus avoids the annulus labels

For a label `t ∈ T` of positive measure inside the disc, Steinhaus gives two typical points `x`,
`y = x + (d, 0)` of that class with `0 < d ≤ 1/40`. Their palettes lie in `T`, omit `t` and are
nonempty, so they are binary for `T.erase t = {i₊, i₋}`; with (5.7) at `x` and the transport
relations this contradicts `palette_transport_tau_false` (the data level of Lemma 5.5).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set
open scoped ENNReal

/-- A palette inside `T`, omitting `t` and nonempty, meets `T.erase t`. -/
theorem ae_palette_meets_erase {k : ℕ} {P : ℝ → Finset (Fin k)} {T : Finset (Fin k)} {t : Fin k}
    (hsub : ∀ᵐ s, ∀ i, i ∈ P s → i ∈ T) (hnot : ∀ᵐ s, t ∉ P s) (hne : ∀ᵐ s, (P s).Nonempty) :
    ∀ᵐ s, (P s ∩ T.erase t).Nonempty := by
  filter_upwards [hsub, hnot, hne] with s hs hn he
  obtain ⟨i, hi⟩ := he
  refine ⟨i, Finset.mem_inter.2 ⟨hi, Finset.mem_erase.2 ⟨fun h => hn (h ▸ hi), hs i hi⟩⟩⟩

/-- For a weak measurable 6-colouring whose annulus `|dist p y₀ - 1| < ρ` uses only the three labels
of `T` almost everywhere, almost every point of the disc `dist q y₀ < ρ` carries a label outside
`T`. -/
theorem IsWeakMeasurableColouring.ae_not_mem_of_annulus {c : Plane → Fin 6}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) {y₀ : Plane} {ρ : ℝ}
    {T : Finset (Fin 6)} (hT3 : T.card = 3) (hT : ∀ᵐ p, |dist p y₀ - 1| < ρ → c p ∈ T) :
    ∀ᵐ q, dist q y₀ < ρ → c q ∉ T := by
  obtain ⟨P, hm, hper, -, hne, hgen, -, hdz, -⟩ := hw.exists_palette_transfer hc
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_isTypical hc))
  have key : ∀ t ∈ T, volume (c ⁻¹' {t} ∩ ball y₀ ρ) = 0 := by
    intro t ht
    by_contra hpos
    set E := (c ⁻¹' {t} ∩ ball y₀ ρ) \ N with hE
    have hEm : MeasurableSet E :=
      ((hc (measurableSet_singleton t)).inter measurableSet_ball).diff hNm
    have hEvol : volume E = volume (c ⁻¹' {t} ∩ ball y₀ ρ) := measure_sdiff_null hN0
    have hEfin : volume E ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ball_lt_top (x := y₀) (r := ρ)).ne
        (measure_mono fun z hz => hz.1.2)
    have hst := Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume E hEm
      (pos_iff_ne_zero.2 (hEvol ▸ hpos)) hEfin
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hst
    set d := min (ε / 2) (1 / 40) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
    have hd40 : d ≤ 1 / 40 := min_le_right _ _
    have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hv : (!₂[d, 0] : Plane) ∈ ball (0 : Plane) ε := by
      rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two]
      simpa [Real.sqrt_sq hd0.le] using hdε
    obtain ⟨y, hy, x, hx, hxy⟩ := Set.mem_sub.1 (hball hv)
    have hyx : y = x + !₂[d, 0] := by rw [← hxy]; abel
    -- the two centres: label t, inside the disc, typical
    have hcen : ∀ z ∈ E, c z = t ∧ dist z y₀ < ρ ∧ IsTypical c z := by
      intro z hz
      refine ⟨hz.1.1, mem_ball.1 hz.1.2, ?_⟩
      by_contra hnt
      exact hz.2 (hNsub hnt)
    obtain ⟨hcx, hdx, htx⟩ := hcen x hx
    obtain ⟨hcy, hdy, hty⟩ := hcen y hy
    obtain ⟨ip, im, -, hTe⟩ := Finset.card_eq_two.1
      (show (T.erase t).card = 2 by rw [Finset.card_erase_of_mem ht, hT3])
    have hbin : ∀ z ∈ E, ∀ᵐ s, (P z s ∩ {ip, im}).Nonempty := by
      intro z hz
      obtain ⟨hcz, hdz', htz⟩ := hcen z hz
      have hnot := htz.ae_not_mem_palette hc (hm z (c z)) (hper z) (hdz z (c z))
      rw [hcz] at hnot
      rw [← hTe]
      exact ae_palette_meets_erase (ae_palette_subset_of_annulus hc hdz' hT (hgen z)) hnot (hne z)
    have h57 := ae_disjoint_palette_sixty hc (hm x) (hdz x) (hgen x)
    obtain ⟨htr1, htr2⟩ := ae_transport_pair_disjoint hc hd0 hd40 (hm x) (hdz x) (hgen _)
    rw [← hyx] at htr1 htr2
    exact palette_transport_tau_false hd0 hd40 (P x) (P y) ip im (hm x ip) (hbin x hx)
      (hbin y hy) h57 htr1 htr2
  have hall : ∀ t : Fin 6, ∀ᵐ q, t ∈ T → q ∉ c ⁻¹' {t} ∩ ball y₀ ρ := by
    intro t
    by_cases ht : t ∈ T
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (key t ht)] with q hq _ using hq
    · exact ae_of_all _ fun _ h => absurd h ht
  filter_upwards [ae_all_iff.2 hall] with q hq hqd hqT
  exact hq (c q) hqT ⟨rfl, mem_ball.2 hqd⟩

end HadwigerNelsonSeven
