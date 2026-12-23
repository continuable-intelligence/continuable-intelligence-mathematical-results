import CurveIndex.KTwo

/-!
# End values of `B` at a corner of the arc

A leg of the path `B` that ends at the corner `y = ρ 1` meets every small circle about `y` once
(`exists_circle_once`). Its point on the circle of radius `r` is `circ y (ρ s') φ` for one angle `φ
∈ (-2π, 0)` measured clockwise from any point `ρ s'` of the arc on that circle
(`exists_circ_angle`); for small `r` that point is off `Â` and the index of `Â` at `B (1 - η)` is
the index at that circle point (`end_value_corner`), which the circle theorems of
`CornerCircle.lean` and `CornerCircleX.lean` evaluate.
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

/-- **Angle of a circle point.** A point `q ≠ q₀` on the circle about `y` through `q₀` is
`circ y q₀ φ` for an angle `φ ∈ (-2π, 0)`. -/
theorem exists_circ_angle {y q₀ q : ℂ} (hq₀ : q₀ - y ≠ 0) (hn : ‖q - y‖ = ‖q₀ - y‖)
    (hne : q ≠ q₀) : ∃ φ ∈ Ioo (-(2 * π)) 0, q = circ y q₀ φ := by
  set z := (q - y) / (q₀ - y) with hz
  have hzn : ‖z‖ = 1 := by rw [hz, norm_div, hn, div_self (norm_ne_zero_iff.2 hq₀)]
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, div_eq_one_iff_eq hq₀] at h
    exact hne (by linear_combination h)
  have hzexp : exp ((arg z : ℂ) * I) = z := by
    have := norm_mul_exp_arg_mul_I z
    rwa [hzn, ofReal_one, one_mul] at this
  have harg0 : arg z ≠ 0 := by
    intro h
    apply hz1
    rw [← hzexp, h, ofReal_zero, zero_mul, exp_zero]
  have hpi := Real.pi_pos
  set ψ : ℝ := if 0 < arg z then arg z - 2 * π else arg z with hψ
  have hψmem : ψ ∈ Ioo (-(2 * π)) 0 := by
    have h1 := neg_pi_lt_arg z
    have h2 := arg_le_pi z
    rw [hψ]
    split_ifs with h
    · constructor <;> linarith
    · exact ⟨by linarith, lt_of_le_of_ne (not_lt.1 h) harg0⟩
  refine ⟨ψ, hψmem, ?_⟩
  have hc : circ y q₀ ψ = circ y q₀ (arg z) := by
    rw [hψ]
    split_ifs
    · exact circ_sub_two_pi y q₀ (arg z)
    · rfl
  rw [hc, circ, hzexp, hz, mul_div_cancel₀ _ hq₀]
  ring

/-- The points of the first leg are points of `Â`. -/
theorem hatCurve_leg1_mem {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ℓ₁ u := by
  refine ⟨u / 4, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  unfold hatCurve
  rw [join_of_le (by linarith [hu.2]), join_of_le (by linarith [hu.2])]
  congr 1
  ring

/-- The points of the second leg are points of `Â`. -/
theorem hatCurve_leg2_mem {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ u : ℝ} (hz : ℓ₁ 1 = ℓ₂ 0)
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ℓ₂ u := by
  refine ⟨(u + 1) / 4, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  unfold hatCurve
  rw [join_of_le (by linarith [hu.2]), join_of_ge hz (by linarith [hu.1])]
  congr 1
  ring

/-- **End value at the corner `y`.** `γ` closed; `σ` a `C¹` path ending at the corner `y = ρ 1`,
regular there, off `y` before, off the arc at interior parameters, and meeting `γ` at interior
parameters only in the finite set `S`. Then for every small `r` and every point `ρ s'` of the arc
at distance `r` from `y`, the one point of `σ` on that circle is `circ y (ρ s') φ` with
`φ ∈ (-2π, 0)`, it is off `γ`, and `ind γ (σ (1 - η)) = ind γ (circ y (ρ s') φ)` for small `η`. -/
theorem end_value_corner {γ ρ σ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hσ : ContDiff ℝ 1 σ) (hσy : σ 1 = ρ 1) (hσmiss : ∀ t ∈ Ico (0 : ℝ) 1, σ t ≠ ρ 1)
    (hσreg : deriv σ 1 ≠ 0) (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, σ s = γ t → s ∈ S) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∀ s' ∈ Icc (0 : ℝ) 1, ‖ρ s' - ρ 1‖ = r →
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 1) (ρ s') φ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ circ (ρ 1) (ρ s') φ) ∧
        ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ind γ (σ (1 - η)) = ind γ (circ (ρ 1) (ρ s') φ) := by
  obtain ⟨r₁, hr₁, Hσ⟩ := exists_circle_once hσ hσy hσmiss hσreg
  obtain ⟨δ, hδ, hδh, hδS⟩ := exists_margin S hS
  obtain ⟨m, hm, hmfar⟩ := exists_sep_arcs
    (hσ.continuous.continuousOn : ContinuousOn σ (Icc 0 (1 - δ)))
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ 1) (Icc 0 0))
    (fun t ht _ _ h => hσmiss t ⟨ht.1, by linarith [ht.2]⟩ h)
  refine ⟨min r₁ m, lt_min hr₁ hm, fun r hr s' hs' hρs' => ?_⟩
  obtain ⟨tr, htr, hσr, -, -⟩ := Hσ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have htrδ : 1 - δ < tr := by
    by_contra hc
    have h' : m ≤ ‖σ tr - ρ 1‖ := hmfar tr ⟨htr.1.le, not_lt.1 hc⟩ 0 ⟨le_rfl, le_rfl⟩
    rw [hσr] at h'
    linarith [hr.2.trans_le (min_le_right _ _)]
  have hfree : ∀ s ∈ Icc tr 1, s < 1 → ∀ t ∈ Icc (0 : ℝ) 1, σ s ≠ γ t := by
    intro s hs hs1 t ht he
    have hsS := hmeet s ⟨by linarith [htr.1, hs.1], hs1⟩ t ht he
    linarith [(hδS s hsS).2, hs.1]
  have hq₀ : ρ s' - ρ 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hρs'
    linarith [hr.1]
  obtain ⟨φ, hφ, hφe⟩ := exists_circ_angle hq₀ (by rw [hσr, hρs']) (hσρ tr htr s' hs')
  refine ⟨φ, hφ, ⟨tr, htr, hφe⟩,
    fun t ht he => hfree tr ⟨le_rfl, htr.2.le⟩ htr.2 t ht (hφe.trans he.symm),
    1 - tr, by linarith [htr.2], fun η hη => ?_⟩
  have hsum := ind_sub_eq_sum hγ hcl (∅ : Finset ℝ) (τ := fun _ => 0) (v := fun _ => 0)
    (w := fun _ => 0) (a := tr) (b := 1 - η) (by linarith [hη.2])
    hσ.continuous.continuousOn (fun s hs => absurd hs (Finset.notMem_empty s))
    (fun s hs t ht he => absurd he (hfree s ⟨hs.1, by linarith [hs.2, hη.1]⟩
      (by linarith [hs.2, hη.1]) t ht))
    (fun s hs => absurd hs (Finset.notMem_empty s))
  rw [Finset.sum_empty] at hsum
  rw [← hφe]
  linarith

end

end CurveIndex
