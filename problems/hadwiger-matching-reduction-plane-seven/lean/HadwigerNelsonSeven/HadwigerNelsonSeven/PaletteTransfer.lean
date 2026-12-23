import HadwigerNelsonSeven.ArcExclusion

set_option autoImplicit false

/-!
# Lemma 5.2 for the whole palette and Lemma 5.2 as one theorem (the palette transfer)

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 5.2:

> 1. For almost every independent-angle pair (e, v) ∈ S × S, c(x + e + v) ∉ Px(e) ∪ Px(v). (5.2)

> 3. Let z be any fixed center, possibly z = x. Suppose on an open angular arc, or locally on a
> union of such arcs, there is a smooth representation z + f = x + s(f) + t(f), s(f), t(f) ∈ S,
> with s(f), t(f) nonparallel and s a local diffeomorphism in the angular coordinate. Then almost
> everywhere on that domain, Pz(f) ∩ Px(s(f)) = ∅. (5.3)

and the closing steps of its proof:

> Taking the countable generating trace families in Definition 5.1, for all five labels, proves
> exclusion of Px(e). Interchanging e, v proves exclusion of Px(v), and gives (5.2).

> Taking a countable generating family of traces at z and the five labels proves (5.3) on this
> arc. A countable cover by smaller arcs proves it on the stated domain.

The countable cover is the family of integer translates of the arc, on which the angle reduction
`toIocMod` of the trace is a translation.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set
open scoped ENNReal

/-- `unitVec` is `2π`-periodic. -/
theorem unitVec_add_int_mul_two_pi (f : ℝ) (m : ℤ) : unitVec (f + m * (2 * π)) = unitVec f := by
  rw [unitVec, unitVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **On the line.** Under the hypotheses of `ae_palette_arc_exclusion` on an arc `Icc a b` of real
angles, for almost every real angle `f` of the arc (Lebesgue measure), label `i` at the reduced
angle of a trace at `z` excludes `i` from the palette at `s f`. -/
theorem ae_palette_arc_exclusion_line {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    {x z : Plane} {P : ℝ → Finset (Fin k)} {i : Fin k} (hPm : MeasurableSet {s | i ∈ P s})
    (hPd : ∀ e v, Tendsto (fun h => volume ({s | i ∈ P s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0))
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure} (hbl : bl ∈ traceSet angleMeasure hc z)
    {a b : ℝ} {s t : ℝ → ℝ} (hs : ContinuousOn s (Icc a b)) (ht : ContinuousOn t (Icc a b))
    (hrep : ∀ f ∈ Icc a b, z + unitVec f = x + unitVec (s f) + unitVec (t f))
    (hst : ∀ f ∈ Icc a b, sin (t f - s f) ≠ 0) (htf : ∀ f ∈ Icc a b, sin (t f - f) ≠ 0) :
    ∀ᵐ f, f ∈ Icc a b → 0 < bl (toIocMod two_pi_pos 0 f) i → i ∉ P (s f) := by
  have htr : ∀ m : ℤ, ∀ᵐ g ∂angleMeasure, g ∈ Icc (a - m * (2 * π)) (b - m * (2 * π)) →
      0 < bl g i → i ∉ P (s (g + m * (2 * π))) := by
    intro m
    have hmaps : MapsTo (fun g : ℝ => g + m * (2 * π)) (Icc (a - m * (2 * π)) (b - m * (2 * π)))
        (Icc a b) := fun g hg => ⟨by linarith [hg.1], by linarith [hg.2]⟩
    have hcont : ContinuousOn (fun g : ℝ => g + m * (2 * π))
        (Icc (a - m * (2 * π)) (b - m * (2 * π))) := by fun_prop
    refine ae_palette_arc_exclusion hc hPm hPd hbl (hs.comp hcont hmaps) (ht.comp hcont hmaps)
      (fun g hg => ?_) (fun g hg => hst _ (hmaps hg)) (fun g hg => ?_)
    · have h := hrep _ (hmaps hg)
      rw [unitVec_add_int_mul_two_pi] at h
      exact h
    · have h := htf _ (hmaps hg)
      have e : t (g + m * (2 * π)) - (g + m * (2 * π)) =
          (t (g + m * (2 * π)) - g) - m * (2 * π) := by ring
      rw [e, Real.sin_sub_int_mul_two_pi] at h
      exact h
  filter_upwards [ae_comp_toIocMod (ae_all_iff.2 htr)] with f hf hfab hpos
  have he : toIocMod two_pi_pos 0 f + (toIocDiv two_pi_pos 0 f : ℝ) * (2 * π) = f := by
    rw [← self_sub_toIocDiv_zsmul two_pi_pos 0 f, zsmul_eq_mul]
    ring
  have h := hf (toIocDiv two_pi_pos 0 f) ⟨by linarith [hfab.1], by linarith [hfab.2]⟩ hpos
  rwa [he] at h

/-- **(5.3) for the whole palette.** Then `Pz f ∩ Px (s f) = ∅` for almost every `f` of the arc. -/
theorem ae_palette_transfer_arc {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    {x z : Plane} {Px Pz : ℝ → Finset (Fin k)} (hPm : ∀ i, MeasurableSet {s | i ∈ Px s})
    (hPd : ∀ i e v, Tendsto (fun h => volume ({s | i ∈ Px s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0))
    (hgen : ∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc z, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ Pz s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S)
    {a b : ℝ} {s t : ℝ → ℝ} (hs : ContinuousOn s (Icc a b)) (ht : ContinuousOn t (Icc a b))
    (hrep : ∀ f ∈ Icc a b, z + unitVec f = x + unitVec (s f) + unitVec (t f))
    (hst : ∀ f ∈ Icc a b, sin (t f - s f) ≠ 0) (htf : ∀ f ∈ Icc a b, sin (t f - f) ≠ 0) :
    ∀ᵐ f, f ∈ Icc a b → ∀ i, i ∈ Pz f → i ∉ Px (s f) := by
  have hi : ∀ i, ∀ᵐ f, f ∈ Icc a b → i ∈ Pz f → i ∉ Px (s f) := by
    intro i
    obtain ⟨G, hG, hGt, hP⟩ := hgen i
    have hS : ∀ᵐ f, ∀ S ∈ G, f ∈ Icc a b → toIocMod two_pi_pos 0 f ∈ S → i ∉ Px (s f) := by
      refine (ae_ball_iff hG).2 fun S hS => ?_
      obtain ⟨bl, hbl, rfl⟩ := hGt S hS
      exact ae_palette_arc_exclusion_line hc (hPm i) (hPd i) hbl hs ht hrep hst htf
    filter_upwards [hS] with f hf hfab hiz
    obtain ⟨S, hSG, hfS⟩ := (hP f).1 hiz
    exact hf S hSG hfab hfS
  filter_upwards [ae_all_iff.2 hi] with f hf hfab i hiz
  exact hf i hfab hiz

/-- **(5.2) for the whole palette.** For a palette at `x` generated by countable families of trace
supports, almost every pair of real angles sends `x + e + v` outside `Px e ∪ Px v`. -/
theorem IsWeakMeasurableColouring.ae_palette_pair_exclusion_union {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) {x : Plane} {P : ℝ → Finset (Fin k)}
    (hgen : ∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) :
    ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i := by
  have h1 : ∀ i, ∀ᵐ p : ℝ × ℝ, i ∈ P p.1 → c (x + unitVec p.1 + unitVec p.2) ≠ i := fun i => by
    obtain ⟨G, hG, hGt, hP⟩ := hgen i
    exact hw.ae_palette_pair_exclusion hc hG hGt hP
  have h2 : ∀ i, ∀ᵐ p : ℝ × ℝ, i ∈ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i := fun i => by
    have h1' : ∀ᵐ p ∂((volume : Measure ℝ).prod volume),
        i ∈ P p.1 → c (x + unitVec p.1 + unitVec p.2) ≠ i := by
      rw [← Measure.volume_eq_prod]
      exact h1 i
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1'
    rw [Measure.volume_eq_prod]
    filter_upwards [h] with p hp hi
    rw [Prod.fst_swap, Prod.snd_swap, add_right_comm x] at hp
    exact hp hi
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with p hp1 hp2 i hi
  rcases Finset.mem_union.1 hi with h | h
  · exact hp1 i h
  · exact hp2 i h

/-- For a weak measurable colouring there is a palette at every centre, `2π`-periodic, measurable,
covering every trace, nonempty almost everywhere and generated by countably many trace supports,
such that (5.2) holds at every centre, the colour class of `i` has density zero at `x + e + v` for
every density-one point `e` of the palette set of `i` and every `v` nonparallel to `e` (assertion
2), and (5.3) holds for every pair of centres and every representation on an arc (assertion 3). -/
theorem IsWeakMeasurableColouring.exists_palette_transfer {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) :
    ∃ P : Plane → ℝ → Finset (Fin k),
      (∀ x i, MeasurableSet {s | i ∈ P x s}) ∧
      (∀ x, Function.Periodic (P x) (2 * π)) ∧
      (∀ x, ∀ bl ∈ traceSet angleMeasure hc x, ∀ᵐ s, ∀ i,
        0 < bl (toIocMod two_pi_pos 0 s) i → i ∈ P x s) ∧
      (∀ x, ∀ᵐ s, (P x s).Nonempty) ∧
      (∀ x i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P x s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) ∧
      (∀ x, ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P x p.1 ∪ P x p.2 →
        c (x + unitVec p.1 + unitVec p.2) ≠ i) ∧
      (∀ x i e v, Tendsto (fun h => volume ({s | i ∈ P x s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ (x z : Plane) (a b : ℝ) (s t : ℝ → ℝ),
        ContinuousOn s (Icc a b) → ContinuousOn t (Icc a b) →
        (∀ f ∈ Icc a b, z + unitVec f = x + unitVec (s f) + unitVec (t f)) →
        (∀ f ∈ Icc a b, sin (t f - s f) ≠ 0) → (∀ f ∈ Icc a b, sin (t f - f) ≠ 0) →
        ∀ᵐ f, f ∈ Icc a b → ∀ i, i ∈ P z f → i ∉ P x (s f) := by
  choose P hm hper hcov hne hgen _ hdz using fun x => hw.exists_palette_density_zero hc x
  exact ⟨P, hm, hper, hcov, hne, hgen,
    fun x => hw.ae_palette_pair_exclusion_union hc (hgen x), hdz,
    fun x z _ _ _ _ hs ht hrep hst htf =>
      ae_palette_transfer_arc hc (hm x) (hdz x) (hgen z) hs ht hrep hst htf⟩

end HadwigerNelsonSeven
