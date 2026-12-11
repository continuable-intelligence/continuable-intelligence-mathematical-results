import AdversarialRadius.Statement
import AdversarialRadius.Radius

set_option autoImplicit false

/-!
# The worst-case error equals half the largest diameter

`gain H G δ l` is the largest `‖z‖` over pairs `(z, v)` with `‖v‖ ≤ δ` and `H z - G v` supported on
at most `2 * l` sensors. The two-point output built from such a pair has diameter at least
`2 * ‖z‖`, so `gain ≤ sup diam / 2`. Two compatible states with witness noises `w`, `w'` satisfy
`δ * ‖x - x'‖ ≤ gain * ‖w - w'‖`, and radius transfer turns this into a ball of radius `gain`
about every compatible set.
-/

namespace AdversarialRadius

open Finset
open scoped ENNReal

variable {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ) (l : ℕ)

/-- The largest state displacement that a noise of norm at most `δ` explains on all but `2 * l`
sensors. -/
noncomputable def gain : ℝ≥0∞ :=
  ⨆ (z : V n) (v : V m) (_ : ‖v‖ ≤ δ ∧
      (univ.filter fun i => (H.mulVec z.ofLp - G.mulVec v.ofLp) i ≠ 0).card ≤ 2 * l),
    ENNReal.ofReal ‖z‖

/-- The Chebyshev radius of a set is at least half its diameter. -/
theorem ediam_div_two_le_chebRadius (S : Set (V n)) : Metric.ediam S / 2 ≤ chebRadius S := by
  refine le_iInf fun c => ENNReal.div_le_of_le_mul (Metric.ediam_le fun x hx y hy => ?_)
  calc edist x y ≤ edist x c + edist y c := edist_triangle_right x y c
    _ ≤ (⨆ z ∈ S, edist z c) + ⨆ z ∈ S, edist z c :=
        add_le_add (le_iSup₂ (f := fun z (_ : z ∈ S) => edist z c) x hx)
          (le_iSup₂ (f := fun z (_ : z ∈ S) => edist z c) y hy)
    _ = (⨆ z ∈ S, edist z c) * 2 := by rw [mul_two]

variable {H G δ l}

/-- The two-point construction: a pair `(z, v)` gives an output whose compatible set contains
`z` and `-z`. -/
theorem two_mul_le_ediam {z : V n} {v : V m} (hv : ‖v‖ ≤ δ)
    (hs : (univ.filter fun i => (H.mulVec z.ofLp - G.mulVec v.ofLp) i ≠ 0).card ≤ 2 * l) :
    2 * ENNReal.ofReal ‖z‖ ≤ ⨆ y : V m, Metric.ediam (compatible H G δ l y) := by
  classical
  set d : Fin m → ℝ := H.mulVec z.ofLp - G.mulVec v.ofLp with hd
  set T := univ.filter fun i => d i ≠ 0 with hT
  obtain ⟨A, hAT, hA⟩ := exists_subset_card_eq (min_le_right l T.card)
  let a₁ : Fin m → ℝ := fun i => if i ∈ A then 0 else -(2 * d i)
  let a₂ : Fin m → ℝ := fun i => if i ∈ A then 2 * d i else 0
  let y : V m := WithLp.toLp 2 (d + a₁)
  have h₁ : z ∈ compatible H G δ l y := by
    refine ⟨-v, WithLp.toLp 2 a₁, by rwa [norm_neg], ?_, ?_⟩
    · calc (univ.filter fun i => (WithLp.toLp 2 a₁ : V m).ofLp i ≠ 0).card ≤ (T \ A).card := by
            refine card_le_card fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and, a₁, mem_sdiff, hT] at hi ⊢
            split_ifs at hi with h
            · exact absurd rfl hi
            · exact ⟨fun h0 => hi (by rw [h0, mul_zero, neg_zero]), h⟩
        _ ≤ l := by
            rw [card_sdiff_of_subset hAT, hA]
            omega
    · ext i
      simp [y, hd, Matrix.mulVec_neg]
      ring
  have h₂ : -z ∈ compatible H G δ l y := by
    refine ⟨v, WithLp.toLp 2 a₂, hv, ?_, ?_⟩
    · calc (univ.filter fun i => (WithLp.toLp 2 a₂ : V m).ofLp i ≠ 0).card ≤ A.card := by
            refine card_le_card fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and, a₂] at hi
            split_ifs at hi with h
            · exact h
            · exact absurd rfl hi
        _ ≤ l := by rw [hA]; exact min_le_left _ _
    · ext i
      simp only [y, hd, a₁, a₂, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply]
      split_ifs <;> ring
  calc 2 * ENNReal.ofReal ‖z‖ = edist z (-z) := by
        rw [edist_dist, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ z, norm_smul,
          Real.norm_ofNat, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ Metric.ediam (compatible H G δ l y) := Metric.edist_le_ediam_of_mem h₁ h₂
    _ ≤ _ := le_iSup (fun y => Metric.ediam (compatible H G δ l y)) y

theorem gain_le : gain H G δ l ≤ (⨆ y : V m, Metric.ediam (compatible H G δ l y)) / 2 :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun h => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact two_mul_le_ediam h.1 h.2

/-- Two compatible states, scaled: every admissible scale of their difference is a pair counted
by `gain`. -/
theorem ofReal_mul_le_gain {y : V m} {x x' : V n} {w a w' a' : V m}
    (ha : (univ.filter fun i => a.ofLp i ≠ 0).card ≤ l)
    (hy : (y : Fin m → ℝ) = H.mulVec x.ofLp + G.mulVec w.ofLp + a.ofLp)
    (ha' : (univ.filter fun i => a'.ofLp i ≠ 0).card ≤ l)
    (hy' : (y : Fin m → ℝ) = H.mulVec x'.ofLp + G.mulVec w'.ofLp + a'.ofLp)
    {t : ℝ} (ht : 0 ≤ t) (htδ : t * ‖w - w'‖ ≤ δ) :
    ENNReal.ofReal (t * ‖x - x'‖) ≤ gain H G δ l := by
  classical
  have hval : ∀ i, (H.mulVec (t • (x - x')).ofLp - G.mulVec (t • (w' - w)).ofLp) i =
      t * (a'.ofLp i - a.ofLp i) := fun i => by
    have h := congrFun (hy.symm.trans hy') i
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h ⊢
    linear_combination t * h
  have hz : ‖t • (x - x')‖ = t * ‖x - x'‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
  rw [← hz]
  refine le_iSup₂_of_le (t • (x - x')) (t • (w' - w)) (le_iSup_of_le ⟨?_, ?_⟩ le_rfl)
  · rwa [norm_smul, Real.norm_of_nonneg ht, norm_sub_rev]
  · calc (univ.filter fun i =>
          (H.mulVec (t • (x - x')).ofLp - G.mulVec (t • (w' - w)).ofLp) i ≠ 0).card
        ≤ ((univ.filter fun i => a.ofLp i ≠ 0) ∪ univ.filter fun i => a'.ofLp i ≠ 0).card := by
          refine card_le_card fun i hi => ?_
          simp only [mem_filter, mem_univ, true_and, mem_union, hval] at hi ⊢
          by_contra hc
          push Not at hc
          exact hi (by rw [hc.1, hc.2, sub_zero, mul_zero])
      _ ≤ l + l := (card_union_le _ _).trans (add_le_add ha ha')
      _ = 2 * l := by ring

/-- The witness inequality. -/
theorem norm_sub_le {y : V m} {x x' : V n} {w a w' a' : V m} (hδ : 0 ≤ δ)
    (hg : gain H G δ l ≠ ⊤) (hw : ‖w‖ ≤ δ)
    (ha : (univ.filter fun i => a.ofLp i ≠ 0).card ≤ l)
    (hy : (y : Fin m → ℝ) = H.mulVec x.ofLp + G.mulVec w.ofLp + a.ofLp) (hw' : ‖w'‖ ≤ δ)
    (ha' : (univ.filter fun i => a'.ofLp i ≠ 0).card ≤ l)
    (hy' : (y : Fin m → ℝ) = H.mulVec x'.ofLp + G.mulVec w'.ofLp + a'.ofLp) :
    ‖x - x'‖ ≤ (gain H G δ l).toReal / δ * ‖w - w'‖ := by
  have key := fun t ht htδ => (ENNReal.ofReal_le_iff_le_toReal hg).1
    (ofReal_mul_le_gain (H := H) (G := G) ha hy ha' hy' (t := t) ht htδ)
  have hK : 0 ≤ (gain H G δ l).toReal / δ := div_nonneg ENNReal.toReal_nonneg hδ
  rcases (norm_nonneg (w - w')).eq_or_lt with hs | hs
  · -- equal witnesses: the difference of the states is unbounded unless it vanishes
    rw [← hs, mul_zero]
    refine le_of_not_gt fun hpos => ?_
    have h := key (((gain H G δ l).toReal + 1) / ‖x - x'‖)
      (div_nonneg (by positivity) (norm_nonneg _)) (by rw [← hs, mul_zero]; exact hδ)
    rw [div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  · have hδ0 : 0 < δ := by
      refine hδ.lt_of_ne fun h0 => hs.ne' ?_
      have h1 : w = 0 := norm_le_zero_iff.1 (h0 ▸ hw)
      have h2 : w' = 0 := norm_le_zero_iff.1 (h0 ▸ hw')
      rw [h1, h2, sub_zero, norm_zero]
    have h := key (δ / ‖w - w'‖) (div_nonneg hδ hs.le) (by rw [div_mul_cancel₀ _ hs.ne'])
    rw [div_mul_eq_mul_div, div_le_iff₀ hs] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
    linarith

/-- Every compatible set lies in a ball of radius at most half the largest diameter. -/
theorem chebRadius_le (hδ : 0 ≤ δ) (y : V m) :
    chebRadius (compatible H G δ l y) ≤
      (⨆ y : V m, Metric.ediam (compatible H G δ l y)) / 2 := by
  set D := ⨆ y : V m, Metric.ediam (compatible H G δ l y)
  by_cases hD : D = ⊤
  · rw [hD, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
    exact le_top
  have hg : gain H G δ l ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top hD two_ne_zero) gain_le
  set S := compatible H G δ l y
  let u : S → V m := fun x => Classical.choose x.2
  have hu : ∀ x : S, ‖u x‖ ≤ δ := fun x => (Classical.choose_spec x.2).choose_spec.1
  have hxu : ∀ x x' : S, ‖(x : V n) - x'‖ ≤ (gain H G δ l).toReal / δ * ‖u x - u x'‖ :=
    fun x x' => norm_sub_le hδ hg (hu x) (Classical.choose_spec x.2).choose_spec.2.1
      (Classical.choose_spec x.2).choose_spec.2.2 (hu x')
      (Classical.choose_spec x'.2).choose_spec.2.1 (Classical.choose_spec x'.2).choose_spec.2.2
  obtain ⟨c, hc⟩ := exists_center (fun x : S => (x : V n)) u
    (div_nonneg ENNReal.toReal_nonneg hδ) hxu hu
  have hLδ : (gain H G δ l).toReal / δ * δ ≤ (gain H G δ l).toReal := by
    rcases hδ.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact ENNReal.toReal_nonneg
    · rw [div_mul_cancel₀ _ h0.ne']
  refine (iInf_le _ c).trans (iSup₂_le fun x hx => ?_)
  calc edist x c = ENNReal.ofReal ‖x - c‖ := by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (gain H G δ l).toReal :=
        ENNReal.ofReal_le_ofReal ((hc ⟨x, hx⟩).trans hLδ)
    _ = gain H G δ l := ENNReal.ofReal_toReal hg
    _ ≤ D / 2 := gain_le

theorem main : Statement := by
  intro m n l H G δ hδ
  refine le_antisymm (iSup_le fun y => chebRadius_le hδ y) ?_
  rw [ENNReal.iSup_div]
  exact iSup_mono fun y => ediam_div_two_le_chebRadius _

end AdversarialRadius
