import BarycenterSupport.Gap
import BarycenterSupport.Points

set_option autoImplicit false

/-!
# No barycenter of the configuration is carried by six points

Let `ν` be a probability measure carried by a finite set `s` of at most six points. The seven
means of the cells of `S` are distinct, so the mean of some cell `e0` of `S` lies at a distance
`r > 0` from `s`. For `u ∈ s` the three squared distances add up to `cost e + 3 ‖mean e - u‖²`,
which is at least `K e = cost e + 3 r² [e = e0]`. Every plan `g` has
`V K g = P + ∑ g f + 3 r² g e0 ≥ P + 3 / 7 · mass g + 3 r² (1 / 9 - 2 mass g)`, so
`V K g ≥ P + min (1 / 84) (r² / 6)`, while the measure of `gstar` on the means costs at most `P`.
-/

namespace BarycenterSupport

open MeasureTheory ENNReal Finset RealInnerProductSpace

/-- The three squared distances to a point split into the cost of the cell and three times the
squared distance from the mean. -/
theorem sum_sq_eq {d : ℕ} (x y z : Fin 3 → E d) (e : Cell) (u : E d) :
    ‖x e.1 - u‖ ^ 2 + ‖y e.2.1 - u‖ ^ 2 + ‖z e.2.2 - u‖ ^ 2 =
      cost x y z e + 3 * ‖mean x y z e - u‖ ^ 2 := by
  unfold cost
  set m := mean x y z e with hm
  have hx : x e.1 - u = (x e.1 - m) + (m - u) := by abel
  have hy : y e.2.1 - u = (y e.2.1 - m) + (m - u) := by abel
  have hz : z e.2.2 - u = (z e.2.2 - m) + (m - u) := by abel
  have h0 : (x e.1 - m) + (y e.2.1 - m) + (z e.2.2 - m) = 0 := by rw [hm, mean]; module
  have hi : ⟪x e.1 - m, m - u⟫ + ⟪y e.2.1 - m, m - u⟫ + ⟪z e.2.2 - m, m - u⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, h0, inner_zero_left]
  rw [hx, hy, hz, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  linarith

theorem mass_nonneg {g : Cell → ℝ} (hg : IsPlan g) : 0 ≤ mass g :=
  sum_nonneg fun e _ => mul_nonneg (hg.1 e) (by unfold off; split_ifs <;> norm_num)

/-- No barycenter of the three uniform measures of the configuration is carried by six points. -/
theorem lower_config :
    ∀ ν, IsBarycenter ![uniform px, uniform py, uniform pz] ν → ¬ CarriedBy ν 6 := by
  intro ν ⟨hprob, hmin⟩ ⟨s, hs, h0⟩
  obtain ⟨e0, he0S, he0s⟩ : ∃ e ∈ S, mean px py pz e ∉ s := by
    by_contra h
    push Not at h
    have hsub : S.image (mean px py pz) ⊆ s := fun v hv => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 hv
      exact h e he
    have hc := card_le_card hsub
    rw [card_image_of_injective _ mean_injective, card_S] at hc
    omega
  have hne : (s : Set (E 18)).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, Set.compl_empty, measure_univ] at h0
    exact one_ne_zero h0
  set r := Metric.infDist (mean px py pz e0) (s : Set (E 18)) with hr_def
  have hr : 0 < r := (s.finite_toSet.isClosed.notMem_iff_infDist_pos hne).1 he0s
  set K : Cell → ℝ := fun e => cost px py pz e + 3 * (if e = e0 then r ^ 2 else 0) with hK_def
  have hK0 : ∀ e, 0 ≤ K e := fun e =>
    add_nonneg (cost_nonneg _ _ _ e) (by split_ifs <;> positivity)
  have hae : ∀ᵐ u ∂ν, u ∈ (s : Set (E 18)) := mem_ae_iff.2 h0
  have hK : ∀ᵐ u ∂ν, ∀ e, ENNReal.ofReal (K e) ≤
      edist (px e.1) u ^ 2 + edist (py e.2.1) u ^ 2 + edist (pz e.2.2) u ^ 2 := by
    filter_upwards [hae] with u hu e
    rw [edist_sq, edist_sq, edist_sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _), sum_sq_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : (if e = e0 then r ^ 2 else 0) ≤ ‖mean px py pz e - u‖ ^ 2 := by
      split_ifs with he
      · rw [he, ← dist_eq_norm]
        exact pow_le_pow_left₀ hr.le (Metric.infDist_le_dist_of_mem hu) 2
      · positivity
    change cost px py pz e + 3 * (if e = e0 then r ^ 2 else 0) ≤ _
    linarith
  set δ : ℝ := min (1 / 84) (r ^ 2 / 6) with hδ_def
  have hc : ∀ g, IsPlan g → P + δ ≤ V K g := by
    intro g hg
    have hsum : ∑ e, g e * (3 * if e = e0 then r ^ 2 else 0) = 3 * r ^ 2 * g e0 := by
      rw [sum_eq_single e0 (fun e _ he => by simp [he]) (fun h => absurd (mem_univ e0) h)]
      simp only [if_pos]
      ring
    have hVK : V K g = V (cost px py pz) g + 3 * r ^ 2 * g e0 := by
      simp only [V, hK_def, mul_add, sum_add_distrib, hsum]
    rw [hVK, V_eq hg]
    have h1 := mass_le_f hg
    have h2 := rigid hg he0S
    have h3 := hg.1 e0
    have h4 := mass_nonneg hg
    have hδ1 : δ ≤ 1 / 84 := min_le_left _ _
    have hδ2 : δ ≤ r ^ 2 / 6 := min_le_right _ _
    have h5 : 0 ≤ r ^ 2 * g e0 := mul_nonneg (sq_nonneg r) h3
    rcases le_or_gt (1 / 36) (mass g) with hm | hm
    · linarith
    · have h6 : r ^ 2 * (1 / 18) ≤ r ^ 2 * g e0 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      linarith
  have hlow := ofReal_le_sum_w2sq px py pz K hK0 ν hK (P + δ) hc
  have hVs : V (cost px py pz) gstar = P := by rw [V_eq isPlan_gstar, sum_gstar_f, add_zero]
  have hP : 0 ≤ P := by
    rw [← hVs]
    exact sum_nonneg fun e _ => mul_nonneg (isPlan_gstar.1 e) (cost_nonneg _ _ _ e)
  have hm := hmin _ (isProbabilityMeasure_meanMeasure (x := px) (y := py) (z := pz) isPlan_gstar)
  have hup := upper px py pz isPlan_gstar
  rw [hVs] at hup
  have hfin := (hlow.trans hm).trans hup
  rw [ENNReal.ofReal_le_ofReal_iff hP] at hfin
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  linarith

/-- The second conjunct of the statement. -/
theorem lower : ∃ (d : ℕ) (x y z : Fin 3 → E d),
    ∀ ν, IsBarycenter ![uniform x, uniform y, uniform z] ν → ¬ CarriedBy ν 6 :=
  ⟨18, px, py, pz, lower_config⟩

end BarycenterSupport
