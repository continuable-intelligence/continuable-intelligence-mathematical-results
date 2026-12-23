import HadwigerNelsonSeven.PaletteInnerForcing

set_option autoImplicit false

/-!
# Reach of an annulus: the second forcing step and the spray of one centre

The lemma `IsWeakMeasurableColouring.ae_not_mem_of_annulus` needs an annulus `|dist p y₁ - 1| < ρ₁`
coloured almost everywhere by a triple. The law proved here: an annulus that lies almost everywhere
in `closedBall z R` satisfies `dist y₁ z + 1 + ρ₁ ≤ R` (`annulus_reach`). Two consequences.

- `forcing_step_closed`: an annulus supplied by the output of inner forcing at `(y₀, ρ)` (core
  `ball y₀ ρ` and annulus `|dist p y₀ - 1| < ρ`) lies in the first annulus, and its core in the
  first core, so inner forcing iterated on its own output gives nothing new.
- `ae_spray_not_mem` and `not_ae_annulus_subset_closedBall_two`: the refutation hypothesis of the
  second-centre law at one centre `x` (a set `A` inside the palette `P e` for almost every `e ∈ B`)
  gives, through (5.2) of Lemma 5.2, labels outside `A` only on the spray `x + u(e) + u(v)`, which
  lies in `closedBall x 2`, while no annulus about a point of the unit circle of `x` lies there
  almost everywhere. So inner forcing is not fed by one centre.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Real Metric Set

/-- A unit vector `w` with `y₁ - z = dist y₁ z • w`. -/
theorem exists_unit_dir (y₁ z : Plane) : ∃ w : Plane, ‖w‖ = 1 ∧ y₁ - z = dist y₁ z • w := by
  by_cases h : y₁ = z
  · exact ⟨unitVec 0, norm_unitVec 0, by simp [h]⟩
  · have hn : ‖y₁ - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    refine ⟨‖y₁ - z‖⁻¹ • (y₁ - z), ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- **Reach of an annulus.** If almost every point of the annulus `|dist p y₁ - 1| < ρ₁` lies in
`closedBall z R`, then `dist y₁ z + 1 + ρ₁ ≤ R`. -/
theorem annulus_reach {y₁ z : Plane} {ρ₁ R : ℝ} (hρ₁ : 0 < ρ₁)
    (h : ∀ᵐ p, |dist p y₁ - 1| < ρ₁ → dist p z ≤ R) : dist y₁ z + 1 + ρ₁ ≤ R := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨w, hw1, hw⟩ := exists_unit_dir y₁ z
  set δ := dist y₁ z with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  set ε := min ((δ + 1 + ρ₁ - R) / 2) ρ₁ with hε
  have hε0 : 0 < ε := lt_min (by linarith) hρ₁
  have hεa : ε ≤ (δ + 1 + ρ₁ - R) / 2 := min_le_left _ _
  have hεb : ε ≤ ρ₁ := min_le_right _ _
  set t := 1 + ρ₁ - ε with ht
  have ht0 : 0 ≤ t := by linarith
  set q : Plane := y₁ + t • w with hq
  have hqy : dist q y₁ = t := by
    rw [dist_eq_norm, hq, add_sub_cancel_left, norm_smul, hw1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ht0]
  have hqz : dist q z = δ + t := by
    have : q - z = (δ + t) • w := by rw [hq, add_smul, ← hw]; abel
    rw [dist_eq_norm, this, norm_smul, hw1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have hsub : ball q (ε / 2) ⊆ {p | ¬ (|dist p y₁ - 1| < ρ₁ → dist p z ≤ R)} := by
    intro p hp
    have hpq : dist p q < ε / 2 := hp
    change ¬ (|dist p y₁ - 1| < ρ₁ → dist p z ≤ R)
    intro himp
    have h1 := himp (abs_lt.2 ⟨by linarith [dist_triangle q p y₁, dist_comm p q],
      by linarith [dist_triangle p q y₁]⟩)
    linarith [dist_triangle q p z, dist_comm p q]
  have hnull : volume {p | ¬ (|dist p y₁ - 1| < ρ₁ → dist p z ≤ R)} = 0 := ae_iff.1 h
  exact (measure_ball_pos volume q (by linarith)).ne' (measure_mono_null hsub hnull)

/-- **The second forcing step is closed.** -/
theorem forcing_step_closed {y₀ y₁ : Plane} {ρ ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (h : ∀ᵐ p, |dist p y₁ - 1| < ρ₁ → dist p y₀ < ρ ∨ |dist p y₀ - 1| < ρ) :
    dist y₁ y₀ + ρ₁ ≤ ρ ∧ ball y₁ ρ₁ ⊆ ball y₀ ρ ∧
      {p | |dist p y₁ - 1| < ρ₁} ⊆ {p | |dist p y₀ - 1| < ρ} := by
  have hR := annulus_reach (R := 1 + ρ) hρ₁ (h.mono fun p hp ha => by
    rcases hp ha with h1 | h1
    · linarith
    · linarith [(abs_lt.1 h1).2])
  refine ⟨by linarith, fun p hp => ?_, fun p hp => ?_⟩
  · rw [mem_ball] at hp ⊢
    linarith [dist_triangle p y₁ y₀]
  · change |dist p y₁ - 1| < ρ₁ at hp
    change |dist p y₀ - 1| < ρ
    obtain ⟨h1, h2⟩ := abs_lt.1 hp
    refine abs_lt.2 ⟨?_, ?_⟩
    · linarith [dist_triangle p y₀ y₁, dist_comm y₀ y₁]
    · linarith [dist_triangle p y₁ y₀]

/-- The spray `x + u(e) + u(v)` of a centre lies in `closedBall x 2`. -/
theorem spray_dist_le_two (x : Plane) (e v : ℝ) : dist (x + unitVec e + unitVec v) x ≤ 2 := by
  rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
  calc ‖unitVec e + unitVec v‖ ≤ ‖unitVec e‖ + ‖unitVec v‖ := norm_add_le _ _
    _ = 2 := by rw [norm_unitVec, norm_unitVec]; norm_num

/-- **The spray of the refutation hypothesis of the second-centre law.** If (5.2) holds at `x` for
the palette `P` and `A ⊆ P e` for almost every `e ∈ B`, then for almost every pair `(e, v)` with
`e ∈ B` the spray point `x + u(e) + u(v)` has a label outside `A` and lies in `closedBall x 2`. -/
theorem ae_spray_not_mem {k : ℕ} {c : Plane → Fin k} {x : Plane} {P : ℝ → Finset (Fin k)}
    (h52 : ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P p.1 ∪ P p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i)
    {A : Finset (Fin k)} {B : Set ℝ} (hA : ∀ᵐ e, e ∈ B → A ⊆ P e) :
    ∀ᵐ p : ℝ × ℝ, p.1 ∈ B → c (x + unitVec p.1 + unitVec p.2) ∉ A ∧
      dist (x + unitVec p.1 + unitVec p.2) x ≤ 2 := by
  have hA' : ∀ᵐ p : ℝ × ℝ, p.1 ∈ B → A ⊆ P p.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hA
  filter_upwards [h52, hA'] with p hp hpA hB
  exact ⟨fun hmem => hp _ (Finset.mem_union_left _ (hpA hB hmem)) rfl,
    spray_dist_le_two x p.1 p.2⟩

/-- **One centre does not feed inner forcing.** No annulus about a point `y₁` of the unit circle of
`x` lies almost everywhere in `closedBall x 2`, the region of the spray of `x`. -/
theorem not_ae_annulus_subset_closedBall_two {x y₁ : Plane} (hx : dist y₁ x = 1) {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) : ¬ ∀ᵐ p, |dist p y₁ - 1| < ρ₁ → dist p x ≤ 2 := fun h => by
  have := annulus_reach hρ₁ h
  linarith

/-- Satisfiability witness of the hypotheses written by the author in this module (regression
guard): an annulus lies in a ball of radius `2` about its centre, it supplies itself in
`forcing_step_closed`, and the empty set lies in every palette. -/
theorem forcing_reach_hyps_witness (y : Plane) (k : ℕ) (P : ℝ → Finset (Fin k)) (B : Set ℝ) :
    (∀ᵐ p, |dist p y - 1| < 1 → dist p y ≤ 2) ∧
      (∀ᵐ p, |dist p y - 1| < 1 / 2 → dist p y < 1 / 2 ∨ |dist p y - 1| < 1 / 2) ∧
      ∀ᵐ e, e ∈ B → (∅ : Finset (Fin k)) ⊆ P e := by
  refine ⟨ae_of_all _ fun p hp => ?_, ae_of_all _ fun p hp => Or.inr hp,
    ae_of_all _ fun e _ => Finset.empty_subset _⟩
  linarith [(abs_lt.1 hp).2]

end HadwigerNelsonSeven
