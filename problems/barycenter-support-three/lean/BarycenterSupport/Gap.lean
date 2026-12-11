import BarycenterSupport.Barycenter

set_option autoImplicit false

/-!
# A lower bound for the three transport costs by a cost dominated almost everywhere

`glue` bounds the three transport costs to `ν'` below by the value of a plan against `cost`, from
the pointwise inequality `cost ≤ ‖x a - u‖² + ‖y b - u‖² + ‖z c - u‖²`. The same gluing works for
any cost `K` dominated by the right side for `ν'`-almost every `u`. Hence the sum of the three
squared distances to `ν'` is at least any lower bound of `V K` over plans.
-/

namespace BarycenterSupport

open MeasureTheory ENNReal Finset

variable {d : ℕ}

/-- Three families of parts of `ν'` glue into a plan whose value against a cost `K` dominated
`ν'`-almost everywhere bounds their transport costs to the points `x`, `y`, `z` from below. -/
theorem glue_le (x y z : Fin 3 → E d) (K : Cell → ℝ) (hK0 : ∀ e, 0 ≤ K e)
    {ν' : Measure (E d)} [IsProbabilityMeasure ν']
    (hK : ∀ᵐ u ∂ν', ∀ e, ENNReal.ofReal (K e) ≤
      edist (x e.1) u ^ 2 + edist (y e.2.1) u ^ 2 + edist (z e.2.2) u ^ 2)
    {νx νy νz : Fin 3 → Measure (E d)} (hxs : ∑ a, νx a = ν') (hys : ∑ b, νy b = ν')
    (hzs : ∑ c, νz c = ν') (hxu : ∀ a, νx a Set.univ = 3⁻¹) (hyu : ∀ b, νy b Set.univ = 3⁻¹)
    (hzu : ∀ c, νz c Set.univ = 3⁻¹) :
    ∃ g, IsPlan g ∧ ENNReal.ofReal (V K g) ≤
      ∑ a, ∫⁻ v, edist (x a) v ^ 2 ∂(νx a) + ∑ b, ∫⁻ v, edist (y b) v ^ 2 ∂(νy b) +
        ∑ c, ∫⁻ v, edist (z c) v ^ 2 ∂(νz c) := by
  have hfx := family_finite hxu
  have hfy := family_finite hyu
  have hfz := family_finite hzu
  have iLx : ∀ a, (νx a).HaveLebesgueDecomposition ν' := fun a => by
    have := hfx a
    exact Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have iLy : ∀ a, (νy a).HaveLebesgueDecomposition ν' := fun a => by
    have := hfy a
    exact Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have iLz : ∀ a, (νz a).HaveLebesgueDecomposition ν' := fun a => by
    have := hfz a
    exact Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  set X : Fin 3 → E d → ℝ≥0∞ := fun a => (νx a).rnDeriv ν' with hX
  set Y : Fin 3 → E d → ℝ≥0∞ := fun b => (νy b).rnDeriv ν' with hY
  set Z : Fin 3 → E d → ℝ≥0∞ := fun c => (νz c).rnDeriv ν' with hZ
  have mX : ∀ a, Measurable (X a) := fun a => Measure.measurable_rnDeriv _ _
  have mY : ∀ b, Measurable (Y b) := fun b => Measure.measurable_rnDeriv _ _
  have mZ : ∀ c, Measurable (Z c) := fun c => Measure.measurable_rnDeriv _ _
  have aX := family_ae hxs hxu
  have aY := family_ae hys hyu
  have aZ := family_ae hzs hzu
  set G : Cell → ℝ≥0∞ := fun e => ∫⁻ u, X e.1 u * Y e.2.1 u * Z e.2.2 u ∂ν' with hG
  have mXYZ : ∀ a b c, Measurable fun u => X a u * Y b u * Z c u := fun a b c =>
    ((mX a).mul (mY b)).mul (mZ c)
  have hsum2 : ∀ F : Fin 3 → Fin 3 → E d → ℝ≥0∞, (∀ i j, Measurable (F i j)) →
      ∑ i, ∑ j, ∫⁻ u, F i j u ∂ν' = ∫⁻ u, ∑ i, ∑ j, F i j u ∂ν' := fun F hF => by
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hF i j]
    exact sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => hF i j).symm
  have hGa : ∀ a, ∑ b, ∑ c, G (a, b, c) = 3⁻¹ := fun a => by
    rw [hsum2 _ fun b c => mXYZ a b c, ← hxu a, ← Measure.lintegral_rnDeriv (family_ac hxs a)]
    refine lintegral_congr_ae ?_
    filter_upwards [aY, aZ] with u h1 h2
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    calc _ = X a u * (Y 0 u + Y 1 u + Y 2 u) * (Z 0 u + Z 1 u + Z 2 u) := by ring
      _ = _ := by rw [h1, h2, mul_one, mul_one]
  have hGb : ∀ b, ∑ a, ∑ c, G (a, b, c) = 3⁻¹ := fun b => by
    rw [hsum2 _ fun a c => mXYZ a b c, ← hyu b, ← Measure.lintegral_rnDeriv (family_ac hys b)]
    refine lintegral_congr_ae ?_
    filter_upwards [aX, aZ] with u h1 h2
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    calc _ = Y b u * (X 0 u + X 1 u + X 2 u) * (Z 0 u + Z 1 u + Z 2 u) := by ring
      _ = _ := by rw [h1, h2, mul_one, mul_one]
  have hGc : ∀ c, ∑ a, ∑ b, G (a, b, c) = 3⁻¹ := fun c => by
    rw [hsum2 _ fun a b => mXYZ a b c, ← hzu c, ← Measure.lintegral_rnDeriv (family_ac hzs c)]
    refine lintegral_congr_ae ?_
    filter_upwards [aX, aY] with u h1 h2
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    calc _ = Z c u * (X 0 u + X 1 u + X 2 u) * (Y 0 u + Y 1 u + Y 2 u) := by ring
      _ = _ := by rw [h1, h2, mul_one, mul_one]
  have hGfin : ∀ e, G e ≠ ⊤ := fun e => by
    obtain ⟨a, b, c⟩ := e
    refine ne_top_of_le_ne_top (b := ∑ b, ∑ c, G (a, b, c)) (by rw [hGa a]; simp) ?_
    exact (single_le_sum (f := fun c => G (a, b, c)) (fun _ _ => zero_le) (mem_univ c)).trans
      (single_le_sum (f := fun b => ∑ c, G (a, b, c)) (fun _ _ => zero_le) (mem_univ b))
  refine ⟨fun e => (G e).toReal, ⟨fun e => toReal_nonneg, fun a => toReal_slices (hGa a),
    fun b => toReal_slices (hGb b), fun c => toReal_slices (hGc c)⟩, ?_⟩
  have mE : ∀ (q : Fin 3 → E d) (a : Fin 3), Measurable fun v : E d => edist (q a) v ^ 2 :=
    fun q a => by fun_prop
  calc ENNReal.ofReal (V K fun e => (G e).toReal)
        = ∑ e, G e * ENNReal.ofReal (K e) := by
          rw [V, ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg toReal_nonneg (hK0 e)]
          refine sum_congr rfl fun e _ => ?_
          rw [ENNReal.ofReal_mul toReal_nonneg, ENNReal.ofReal_toReal (hGfin e)]
    _ = ∫⁻ u, ∑ e, X e.1 u * Y e.2.1 u * Z e.2.2 u * ENNReal.ofReal (K e) ∂ν' := by
          rw [lintegral_finsetSum _ fun e _ => (mXYZ e.1 e.2.1 e.2.2).mul_const _]
          exact sum_congr rfl fun e _ => (lintegral_mul_const _ (mXYZ e.1 e.2.1 e.2.2)).symm
    _ ≤ ∫⁻ u, ((∑ a, X a u * edist (x a) u ^ 2 + ∑ b, Y b u * edist (y b) u ^ 2) +
          ∑ c, Z c u * edist (z c) u ^ 2) ∂ν' := by
          refine lintegral_mono_ae ?_
          filter_upwards [aX, aY, aZ, hK] with u h1 h2 h3 h4
          rw [← mix (X · u) (Y · u) (Z · u) (fun a => edist (x a) u ^ 2)
            (fun b => edist (y b) u ^ 2) (fun c => edist (z c) u ^ 2) h1 h2 h3, sum_cell']
          exact sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
            mul_le_mul' le_rfl (h4 (a, b, c))
    _ = _ := by
          have sX : Measurable fun u => ∑ a, X a u * edist (x a) u ^ 2 :=
            Finset.measurable_sum _ fun a _ => (mX a).mul (mE x a)
          have sY : Measurable fun u => ∑ b, Y b u * edist (y b) u ^ 2 :=
            Finset.measurable_sum _ fun b _ => (mY b).mul (mE y b)
          have sXY : Measurable fun u =>
              ∑ a, X a u * edist (x a) u ^ 2 + ∑ b, Y b u * edist (y b) u ^ 2 := sX.add sY
          rw [lintegral_add_left sXY, lintegral_add_left sX,
            lintegral_finsetSum (f := fun a u => X a u * edist (x a) u ^ 2) _
              fun a _ => (mX a).mul (mE x a),
            lintegral_finsetSum (f := fun b u => Y b u * edist (y b) u ^ 2) _
              fun b _ => (mY b).mul (mE y b),
            lintegral_finsetSum (f := fun c u => Z c u * edist (z c) u ^ 2) _
              fun c _ => (mZ c).mul (mE z c)]
          congr 1
          · congr 1
            · exact sum_congr rfl fun a _ =>
                lintegral_rnDeriv_mul (family_ac hxs a) (mE x a).aemeasurable
            · exact sum_congr rfl fun b _ =>
                lintegral_rnDeriv_mul (family_ac hys b) (mE y b).aemeasurable
          · exact sum_congr rfl fun c _ =>
              lintegral_rnDeriv_mul (family_ac hzs c) (mE z c).aemeasurable

/-- If every plan has value at least `c` against a cost `K` dominated `ν'`-almost everywhere, the
sum of the three squared distances to `ν'` is at least `c`. -/
theorem ofReal_le_sum_w2sq (x y z : Fin 3 → E d) (K : Cell → ℝ) (hK0 : ∀ e, 0 ≤ K e)
    (ν' : Measure (E d)) [IsProbabilityMeasure ν']
    (hK : ∀ᵐ u ∂ν', ∀ e, ENNReal.ofReal (K e) ≤
      edist (x e.1) u ^ 2 + edist (y e.2.1) u ^ 2 + edist (z e.2.2) u ^ 2)
    (c : ℝ) (hc : ∀ g, IsPlan g → c ≤ V K g) :
    ENNReal.ofReal c ≤ ∑ i, w2sq (![uniform x, uniform y, uniform z] i) ν' := by
  rw [Fin.sum_univ_three]
  change _ ≤ w2sq (uniform x) ν' + w2sq (uniform y) ν' + w2sq (uniform z) ν'
  refine le_sum_iInf fun π1 h1 π2 h2 π3 h3 => ?_
  obtain ⟨νx, hxu, hxs, hxc⟩ := decompose h1
  obtain ⟨νy, hyu, hys, hyc⟩ := decompose h2
  obtain ⟨νz, hzu, hzs, hzc⟩ := decompose h3
  obtain ⟨g', hg', hV'⟩ := glue_le x y z K hK0 hK hxs hys hzs hxu hyu hzu
  calc ENNReal.ofReal c ≤ ENNReal.ofReal (V K g') := ENNReal.ofReal_le_ofReal (hc g' hg')
    _ ≤ _ := hV'
    _ ≤ _ := add_le_add (add_le_add hxc hyc) hzc

end BarycenterSupport
