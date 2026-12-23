import Mathlib
import HadwigerNelsonSeven.PaletteTransportPair

set_option autoImplicit false

/-!
# The arc case of palette transport for a colouring is the measurable six-label question

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.3-5.4.
`palette_transport_tau_false` refutes palettes binary for one pair of labels at almost every
direction. Its arc form, with binarity only on a set `J` of directions at `x` and on
`{t | α− d t ∈ J}` at `y = x + !₂[d, 0]`, is satisfiable as data (`PaletteArcWitness`).

Here the arc form is read at the level of a colouring. For every measurable weak 6-colouring, the
palettes of the palette transfer (`exists_palette_transfer`) realize the arc data at every pair of
close centres (`exists_arc_binary_data`: a label of positive measure at `x`, then a label of
positive measure at `y` along `τ = transportTau d`). So the arc form at colouring level, with every
relation known for these palettes as hypothesis (`D7ArcColouring`), is equivalent to the absence of
measurable weak 6-colourings (`d7ArcColouring_iff`): it is the measurable question itself.

What the negation of the palette bound supplies beyond the arc data is a realized triple: by (5.2),
if `A ⊆ P e` then the unit circle about `x + e` avoids `A` almost everywhere
(`ae_circle_avoids_of_realized`, the first step of Proposition 5.6 of the source), so the circles
about the centres of a realized triple sweep a region coloured by the three labels of `Aᶜ`.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Real Set

theorem strictMono_alphaMinus {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    StrictMono (alphaMinus d) := by
  intro t u htu
  have h := alphaMinus_sub_ge hd0 hd htu.le
  linarith

/-- `τ` is a left inverse of `α−` as well: `α−` is strictly increasing. -/
theorem transportTau_alphaMinus {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (t : ℝ) :
    transportTau d (alphaMinus d t) = t := by
  unfold transportTau
  exact Function.leftInverse_invFun (strictMono_alphaMinus hd0 hd).injective t

theorem monotone_transportTau {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    Monotone (transportTau d) := by
  intro s s' hss'
  by_contra hlt
  push Not at hlt
  have h := strictMono_alphaMinus hd0 hd hlt
  rw [alphaMinus_transportTau hd0 hd, alphaMinus_transportTau hd0 hd] at h
  linarith

/-- Finitely many labels: a set of positive measure on which a palette is nonempty almost
everywhere has a label present on a subset of positive measure (no measurability needed). -/
theorem exists_label_inter_pos {k : ℕ} {Q : ℝ → Finset (Fin k)} {S : Set ℝ}
    (hS : 0 < volume S) (hne : ∀ᵐ s, s ∈ S → (Q s).Nonempty) :
    ∃ i, 0 < volume (S ∩ {s | i ∈ Q s}) := by
  by_contra h
  push Not at h
  have hsub : S ⊆ (⋃ i, S ∩ {s | i ∈ Q s}) ∪ {s | ¬ (s ∈ S → (Q s).Nonempty)} := by
    intro s hs
    by_cases hq : (Q s).Nonempty
    · obtain ⟨i, hi⟩ := hq
      exact Or.inl (mem_iUnion.2 ⟨i, hs, hi⟩)
    · exact Or.inr fun h' => hq (h' hs)
  have h0 : volume S = 0 :=
    measure_mono_null hsub (measure_union_null
      (measure_iUnion_null fun i => nonpos_iff_eq_zero.mp (h i)) (ae_iff.1 hne))
  exact hS.ne' h0

theorem exists_ne_label (ip j : Fin 6) :
    ∃ im, ip ≠ im ∧ j ∈ ({ip, im} : Finset (Fin 6)) := by
  by_cases hj : j = ip
  · by_cases h0 : ip = 0
    · refine ⟨1, ?_, by simp [hj]⟩
      rw [h0]
      simp
    · exact ⟨0, h0, by simp [hj]⟩
  · exact ⟨j, Ne.symm hj, by simp⟩

/-- **The arc data are realized by palettes nonempty almost everywhere.** For measurable palettes
nonempty almost everywhere at `x` and at `y = x + !₂[d, 0]`, `0 < d ≤ 1/40`, there are labels
`ip ≠ im` and a measurable `J` of positive measure with `P x` binary for `{ip, im}` on `J` and
`P y` binary for `{ip, im}` where `α− d t ∈ J`. -/
theorem exists_arc_binary_data {P : Plane → ℝ → Finset (Fin 6)}
    (hm : ∀ x i, MeasurableSet {s | i ∈ P x s}) (hne : ∀ x, ∀ᵐ s, (P x s).Nonempty)
    (x : Plane) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 40) :
    ∃ (ip im : Fin 6) (J : Set ℝ), ip ≠ im ∧ MeasurableSet J ∧ 0 < volume J ∧
      (∀ᵐ s, s ∈ J → (P x s ∩ {ip, im}).Nonempty) ∧
      (∀ᵐ t, alphaMinus d t ∈ J → (P (x + !₂[d, 0]) t ∩ {ip, im}).Nonempty) := by
  obtain ⟨ip, hip⟩ := exists_label_inter_pos (Q := P x) (S := univ)
    (by simp) (by filter_upwards [hne x] with s hs _ using hs)
  rw [univ_inter] at hip
  have hτ := ae_comp_of_nullPreimage (nullPreimage_transportTau hd0.le hd)
    (hne (x + !₂[d, 0]))
  obtain ⟨j, hj⟩ := exists_label_inter_pos
    (Q := fun s => P (x + !₂[d, 0]) (transportTau d s))
    (S := {s | ip ∈ P x s}) hip (by filter_upwards [hτ] with s hs _ using hs)
  obtain ⟨im, hpm, hjm⟩ := exists_ne_label ip j
  have hmτ : Measurable (transportTau d) := (monotone_transportTau hd0.le hd).measurable
  refine ⟨ip, im, {s | ip ∈ P x s} ∩ {s | j ∈ P (x + !₂[d, 0]) (transportTau d s)}, hpm,
    (hm x ip).inter (hmτ (hm _ j)), hj, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun s hs => ⟨ip, Finset.mem_inter.2 ⟨hs.1, by simp⟩⟩
  · refine Filter.Eventually.of_forall fun t ht => ⟨j, Finset.mem_inter.2 ⟨?_, hjm⟩⟩
    have h := ht.2
    simp only [Set.mem_ofPred_eq] at h
    rwa [transportTau_alphaMinus hd0.le hd] at h

/-- The arc case of palette transport at the level of a colouring: for every measurable weak
6-colouring and every palette family with the relations known for the palettes of the palette
transfer (measurability, nonemptiness, (5.2), (5.7), the two transport relations at every pair `x`,
`x + !₂[d, 0]`), no pair of close centres carries the arc data. -/
def D7ArcColouring : Prop :=
  ∀ c : Plane → Fin 6, IsWeakMeasurableColouring c → Measurable c →
    ∀ P : Plane → ℝ → Finset (Fin 6), (∀ x i, MeasurableSet {s | i ∈ P x s}) →
      (∀ x, ∀ᵐ s, (P x s).Nonempty) →
      (∀ x, ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P x p.1 ∪ P x p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i) →
      (∀ x, ∀ᵐ f, Disjoint (P x f) (P x (f + π / 3))) →
      (∀ (x : Plane) (d : ℝ), 0 < d → d ≤ 1 / 40 →
        (∀ᵐ s, Disjoint (P x s) (P (x + !₂[d, 0]) (transportTau d s))) ∧
        ∀ᵐ s, Disjoint (P x (transportH d s)) (P (x + !₂[d, 0]) (transportTau d s))) →
      ∀ (x : Plane) (d : ℝ), 0 < d → d ≤ 1 / 40 → ∀ (ip im : Fin 6), ip ≠ im →
      ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
        (∀ᵐ s, s ∈ J → (P x s ∩ {ip, im}).Nonempty) →
        (∀ᵐ t, alphaMinus d t ∈ J → (P (x + !₂[d, 0]) t ∩ {ip, im}).Nonempty) → False

/-- **The arc case of palette transport at colouring level is the measurable six-label question.**
-/
theorem d7ArcColouring_iff :
    D7ArcColouring ↔ ¬ ∃ c : Plane → Fin 6, IsWeakMeasurableColouring c ∧ Measurable c := by
  constructor
  · rintro hD ⟨c, hw, hc⟩
    obtain ⟨P, hm, -, -, hne, hgen, h52, hdz, -⟩ := hw.exists_palette_transfer hc
    have h57 : ∀ x, ∀ᵐ f, Disjoint (P x f) (P x (f + π / 3)) := fun x =>
      ae_disjoint_palette_sixty hc (hm x) (hdz x) (hgen x)
    have htr : ∀ (x : Plane) (d : ℝ), 0 < d → d ≤ 1 / 40 →
        (∀ᵐ s, Disjoint (P x s) (P (x + !₂[d, 0]) (transportTau d s))) ∧
        ∀ᵐ s, Disjoint (P x (transportH d s)) (P (x + !₂[d, 0]) (transportTau d s)) :=
      fun x d hd0 hd => ae_transport_pair_disjoint hc hd0 hd (hm x) (hdz x) (hgen _)
    have hd0 : (0 : ℝ) < 1 / 40 := by norm_num
    obtain ⟨ip, im, J, hpm, hJm, hJ, hbx, hby⟩ := exists_arc_binary_data hm hne 0 hd0 le_rfl
    exact hD c hw hc P hm hne h52 h57 htr 0 (1 / 40) hd0 le_rfl ip im hpm J hJm hJ hbx hby
  · intro h c hw hc
    exact (h ⟨c, hw, hc⟩).elim

/-- **A realized label set makes the circles about its centres avoid it** (first step of the
proof of Proposition 5.6 of the source, from (5.2)): for almost every direction `e` with
`A ⊆ P e`, the colour avoids `A` at almost every point of the unit circle about `x + e`. -/
theorem ae_circle_avoids_of_realized {c : Plane → Fin 6} {x : Plane} {P : ℝ → Finset (Fin 6)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i)
    (A : Finset (Fin 6)) :
    ∀ᵐ e, A ⊆ P e → ∀ᵐ v, c (x + unitVec e + unitVec v) ∉ A := by
  have h52' : ∀ᵐ p ∂((volume : Measure ℝ).prod volume),
      ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i := by
    rw [← Measure.volume_eq_prod]
    exact h52
  filter_upwards [Measure.ae_ae_of_ae_prod h52'] with e he hA
  filter_upwards [he] with v hv hmem
  exact hv _ (Finset.mem_union_left _ (hA hmem)) rfl

end HadwigerNelsonSeven
