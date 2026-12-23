import HadwigerNelsonSeven.PaletteTransfer

set_option autoImplicit false

/-!
# Corollary 5.4 (5.7) for the palette: the palette at `f` and at `f + π / 3` are disjoint

(5.3) of Lemma 5.2 (`ae_palette_transfer_arc`, the palette transfer) at one centre `z = x` and the
representation `x + unitVec f = x + unitVec (f + π / 3) + unitVec (f - π / 3)` of Corollary 5.4
(witness `arc_exclusion_hyps_witness`), on the countable cover of the line by the arcs
`Icc n (n + 1)`. This is the hypothesis `h57` of `palette_transport_tau_false`.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set
open scoped ENNReal

/-- **(Corollary 5.4 (5.7) for the palette).** For a palette at `x` with the density-zero property
of assertion 2 and Definition 5.1's countable generating family at `x`, almost every angle `f` has
`P f` and `P (f + π / 3)` disjoint. -/
theorem ae_disjoint_palette_sixty {k : ℕ} {c : Plane → Fin k} (hc : Measurable c) {x : Plane}
    {P : ℝ → Finset (Fin k)} (hPm : ∀ i, MeasurableSet {s | i ∈ P s})
    (hPd : ∀ i e v, Tendsto (fun h => volume ({s | i ∈ P s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0))
    (hgen : ∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) :
    ∀ᵐ f, Disjoint (P f) (P (f + π / 3)) := by
  have hn : ∀ n : ℤ, ∀ᵐ f, f ∈ Icc (n : ℝ) (n + 1) → ∀ i, i ∈ P f → i ∉ P (f + π / 3) := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := arc_exclusion_hyps_witness x n (n + 1)
    exact ae_palette_transfer_arc hc hPm hPd hgen h1 h2 h3 h4 h5
  filter_upwards [ae_all_iff.2 hn] with f hf
  exact Finset.disjoint_left.2 fun i hi =>
    hf ⌊f⌋ ⟨Int.floor_le f, (Int.lt_floor_add_one f).le⟩ i hi

/-- For the palette family of the palette transfer: `h57` at every centre. -/
theorem IsWeakMeasurableColouring.exists_palette_transfer_sixty {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) :
    ∃ P : Plane → ℝ → Finset (Fin k), (∀ x i, MeasurableSet {s | i ∈ P x s}) ∧
      (∀ x, ∀ᵐ s, (P x s).Nonempty) ∧
      (∀ x, ∀ᵐ f, Disjoint (P x f) (P x (f + π / 3))) ∧
      ∀ (x z : Plane) (a b : ℝ) (s t : ℝ → ℝ),
        ContinuousOn s (Icc a b) → ContinuousOn t (Icc a b) →
        (∀ f ∈ Icc a b, z + unitVec f = x + unitVec (s f) + unitVec (t f)) →
        (∀ f ∈ Icc a b, sin (t f - s f) ≠ 0) → (∀ f ∈ Icc a b, sin (t f - f) ≠ 0) →
        ∀ᵐ f, f ∈ Icc a b → ∀ i, i ∈ P z f → i ∉ P x (s f) := by
  obtain ⟨P, hm, -, -, hne, hgen, -, hdz, h53⟩ := hw.exists_palette_transfer hc
  exact ⟨P, hm, hne, fun x => ae_disjoint_palette_sixty hc (hm x) (hdz x) (hgen x), h53⟩

end HadwigerNelsonSeven
