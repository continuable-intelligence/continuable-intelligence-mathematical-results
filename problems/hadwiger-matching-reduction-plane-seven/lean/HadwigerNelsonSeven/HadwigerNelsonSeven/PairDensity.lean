import HadwigerNelsonSeven.SamplingPair

set_option autoImplicit false

/-!
# A uniform density bound for the pair map

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), proof of Lemma 5.2, the
change-of-variables proof of (5.5):

> For δ > 0, discard the angular pairs with |sin(arg v − arg e)| ≤ δ. [...] On the remaining set,
> for large n, the Jacobian is bounded below by δ/2. The multiplicity of Gn there is at most two
> [...] It follows that on the retained angular set the pushforwards of angular product measure
> have densities bounded by a constant depending only on δ, uniformly in n.

Here the bound is stated with the Jacobian as a weight, which removes `δ`: for `r > 0` the
pushforward of `r |sin (v - e)| dσ(e) dσ(v)` under `(e, v) ↦ y + r e + v` has density at most
two (`lintegral_angle_prod_pair_le`). Multiplicity two is the injectivity of the pair map on each
of the two sign sets (`injOn_pairMap`); the parallel locus carries weight zero. The cut at `δ`
is then taken once, by `r |sin| ≥ r δ` off the discarded set.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real
open scoped ENNReal

/-- On one sign set, the pushforward of the Jacobian-weighted measure under the pair map is
dominated by Lebesgue measure. -/
theorem lintegral_pairSignSet_le (y : Plane) {r : ℝ} (hr : 0 < r) (ε : ℝ)
    (g : (Fin 2 → ℝ) → ℝ≥0∞) :
    ∫⁻ x in pairSignSet ε, ENNReal.ofReal |r * sin (x 1 - x 0)| * g (pairMap y r x) ≤
      ∫⁻ z, g z := by
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_pairSignSet ε)
    (fun x _ => (hasFDerivAt_pairMap y r x).hasFDerivWithinAt) (injOn_pairMap y hr ε) g
  simp_rw [pairMapDeriv_det] at hcov
  rw [← hcov]
  exact setLIntegral_le_lintegral _ _

/-- The square of angle pairs `(0, 2π]²`, in coordinates. -/
def pairSquare : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Ioc 0 (2 * π) ∧ x 1 ∈ Set.Ioc 0 (2 * π)}

theorem measurableSet_pairSquare : MeasurableSet pairSquare :=
  (measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
    (measurableSet_Ioc.preimage (measurable_pi_apply 1))

/-- On the square of angle pairs the Jacobian-weighted pushforward under the pair map has density
at most two: multiplicity two, one for each sign set. -/
theorem lintegral_pairSquare_le (y : Plane) {r : ℝ} (hr : 0 < r) (g : (Fin 2 → ℝ) → ℝ≥0∞) :
    ∫⁻ x in pairSquare, ENNReal.ofReal |r * sin (x 1 - x 0)| * g (pairMap y r x) ≤
      2 * ∫⁻ z, g z := by
  set F := fun x : Fin 2 → ℝ => ENNReal.ofReal |r * sin (x 1 - x 0)| * g (pairMap y r x)
  set t := pairSignSet 1 ∪ pairSignSet (-1)
  have ht : MeasurableSet t := (measurableSet_pairSignSet 1).union (measurableSet_pairSignSet (-1))
  have hpt : ∀ x ∈ pairSquare, F x ≤ t.indicator F x := by
    intro x hx
    by_cases hxt : x ∈ t
    · rw [Set.indicator_of_mem hxt]
    · have hsin : sin (x 1 - x 0) = 0 := by
        rcases lt_trichotomy (sin (x 1 - x 0)) 0 with h | h | h
        · exact absurd (Or.inr ⟨hx.1, hx.2, by linarith⟩) hxt
        · exact h
        · exact absurd (Or.inl ⟨hx.1, hx.2, by linarith⟩) hxt
      simp [F, hsin]
  calc ∫⁻ x in pairSquare, F x ≤ ∫⁻ x in pairSquare, t.indicator F x :=
        setLIntegral_mono' measurableSet_pairSquare hpt
    _ ≤ ∫⁻ x, t.indicator F x := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x in t, F x := lintegral_indicator ht _
    _ ≤ (∫⁻ x in pairSignSet 1, F x) + ∫⁻ x in pairSignSet (-1), F x :=
        lintegral_union_le _ _ _
    _ ≤ (∫⁻ z, g z) + ∫⁻ z, g z :=
        add_le_add (lintegral_pairSignSet_le y hr 1 g) (lintegral_pairSignSet_le y hr (-1) g)
    _ = 2 * ∫⁻ z, g z := (two_mul _).symm

/-- **Uniform density bound** (the new lemma of (5.5)): for `r > 0` and every measurable
`g ≥ 0` on the plane,
`∫∫ r |sin (v - e)| g (y + r e + v) dσ(e) dσ(v) ≤ 2 ∫ g`, with a constant free of `y` and `r`. -/
theorem lintegral_angle_prod_pair_le (y : Plane) {r : ℝ} (hr : 0 < r) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, ENNReal.ofReal |r * sin (p.2 - p.1)| * g (y + r • unitVec p.1 + unitVec p.2)
      ∂(angleMeasure.prod angleMeasure) ≤ 2 * ∫⁻ z, g z := by
  have hvp := PiLp.volume_preserving_toLp (Fin 2)
  have hmap : (volume.prod volume : Measure (ℝ × ℝ)) =
      Measure.map MeasurableEquiv.finTwoArrow volume :=
    (volume_preserving_finTwoArrow ℝ).map_eq.symm
  have he := MeasurableEquiv.finTwoArrow (α := ℝ) |>.measurableEmbedding
  rw [angleMeasure, Measure.prod_restrict, hmap, he.restrict_map, he.lintegral_map]
  have hset : (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Ioc 0 (2 * π) ×ˢ Set.Ioc 0 (2 * π)) :
      Set (Fin 2 → ℝ)) = pairSquare := by
    ext x
    simp [pairSquare, MeasurableEquiv.finTwoArrow]
  rw [hset, ← hvp.lintegral_comp hg]
  refine (lintegral_congr fun x => ?_).trans_le
    (lintegral_pairSquare_le y hr (fun x => g (WithLp.toLp 2 x)))
  change ENNReal.ofReal |r * sin (x 1 - x 0)| * g (y + r • unitVec (x 0) + unitVec (x 1)) = _
  rw [pairMap, WithLp.toLp_ofLp]

end HadwigerNelsonSeven
