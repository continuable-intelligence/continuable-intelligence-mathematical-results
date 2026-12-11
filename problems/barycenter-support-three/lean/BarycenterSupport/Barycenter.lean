import BarycenterSupport.Glue

set_option autoImplicit false

/-!
# The measure of an optimal plan on the means is a barycenter

Three families of parts of `ν'`, each of mass `1 / 3` per index and summing to `ν'`, have
densities `X a`, `Y b`, `Z c` with respect to `ν'` that sum to one almost everywhere. The weight
`G (a, b, c) = ∫⁻ X a * Y b * Z c ∂ν'` is a plan, and the pointwise inequality
`cost ≤ ‖x a - u‖² + ‖y b - u‖² + ‖z c - u‖²` bounds the transport costs of the parts below by its
value. With the decomposition of a coupling and the couplings of `Upper`, the measure of an optimal
plan on the means is a barycenter carried by at most seven points.
-/

namespace BarycenterSupport

open MeasureTheory ENNReal Finset RealInnerProductSpace

variable {d : ℕ}

/-- The sum of the squared distances of three points to a point `u` is at least their sum to the
mean. -/
theorem cost_le (x y z u : E d) :
    ‖x - (1 / 3 : ℝ) • (x + y + z)‖ ^ 2 + ‖y - (1 / 3 : ℝ) • (x + y + z)‖ ^ 2 +
        ‖z - (1 / 3 : ℝ) • (x + y + z)‖ ^ 2 ≤ ‖x - u‖ ^ 2 + ‖y - u‖ ^ 2 + ‖z - u‖ ^ 2 := by
  set m := (1 / 3 : ℝ) • (x + y + z) with hm
  have hx : x - u = (x - m) + (m - u) := by abel
  have hy : y - u = (y - m) + (m - u) := by abel
  have hz : z - u = (z - m) + (m - u) := by abel
  have h0 : (x - m) + (y - m) + (z - m) = 0 := by rw [hm]; module
  have hi : ⟪x - m, m - u⟫ + ⟪y - m, m - u⟫ + ⟪z - m, m - u⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, h0, inner_zero_left]
  rw [hx, hy, hz, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  nlinarith [sq_nonneg ‖m - u‖]

theorem ofReal_cost_le (x y z : Fin 3 → E d) (e : Cell) (u : E d) :
    ENNReal.ofReal (cost x y z e) ≤
      edist (x e.1) u ^ 2 + edist (y e.2.1) u ^ 2 + edist (z e.2.2) u ^ 2 := by
  rw [edist_sq, edist_sq, edist_sq, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (cost_le _ _ _ u)

/-- Mixing three partitions of unity. -/
theorem mix {R : Type*} [CommSemiring R] (X Y Z A B C : Fin 3 → R) (hX : ∑ a, X a = 1)
    (hY : ∑ b, Y b = 1) (hZ : ∑ c, Z c = 1) :
    ∑ a, ∑ b, ∑ c, X a * Y b * Z c * (A a + B b + C c) =
      ∑ a, X a * A a + ∑ b, Y b * B b + ∑ c, Z c * C c := by
  have h : ∑ a, ∑ b, ∑ c, X a * Y b * Z c * (A a + B b + C c) =
      (∑ a, X a * A a) * (∑ b, Y b) * (∑ c, Z c) + (∑ b, Y b * B b) * (∑ a, X a) * (∑ c, Z c) +
        (∑ c, Z c * C c) * (∑ a, X a) * (∑ b, Y b) := by
    simp only [Fin.sum_univ_three]
    ring
  rw [h, hX, hY, hZ]
  ring

theorem toReal_slices {F : Fin 3 → Fin 3 → ℝ≥0∞} (h : ∑ i, ∑ j, F i j = 3⁻¹) :
    ∑ i, ∑ j, (F i j).toReal = 1 / 3 := by
  have hfin : ∀ i j, F i j ≠ ⊤ := fun i j => by
    refine ne_top_of_le_ne_top (b := ∑ i, ∑ j, F i j) (by rw [h]; simp) ?_
    exact (single_le_sum (f := fun j => F i j) (fun _ _ => zero_le) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, F i j) (fun _ _ => zero_le) (mem_univ i))
  rw [← sum_congr rfl fun i _ => ENNReal.toReal_sum fun j _ => hfin i j,
    ← ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.2 fun j _ => hfin i j, h,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

section family

variable {ν' : Measure (E d)} [IsProbabilityMeasure ν'] {ν : Fin 3 → Measure (E d)}

omit [IsProbabilityMeasure ν'] in
theorem family_ac (hsum : ∑ a, ν a = ν') (a : Fin 3) : ν a ≪ ν' := by
  rw [← hsum, Fin.sum_univ_three]
  fin_cases a
  · exact (Measure.AbsolutelyContinuous.rfl.add_right _).add_right _
  · exact (Measure.AbsolutelyContinuous.rfl.add_right' _).add_right _
  · exact Measure.AbsolutelyContinuous.rfl.add_right' _

omit [IsProbabilityMeasure ν'] in
theorem family_finite (huniv : ∀ a, ν a Set.univ = 3⁻¹) (a : Fin 3) : IsFiniteMeasure (ν a) :=
  ⟨by rw [huniv]; simp⟩

theorem family_ae (hsum : ∑ a, ν a = ν') (huniv : ∀ a, ν a Set.univ = 3⁻¹) :
    ∀ᵐ u ∂ν', ∑ a, (ν a).rnDeriv ν' u = 1 := by
  have := family_finite huniv
  have h1 : ∀ᵐ u ∂ν', (ν 0 + ν 1 + ν 2).rnDeriv ν' u =
      (ν 0).rnDeriv ν' u + (ν 1).rnDeriv ν' u + (ν 2).rnDeriv ν' u := by
    filter_upwards [Measure.rnDeriv_add' (ν 0 + ν 1) (ν 2) ν',
      Measure.rnDeriv_add' (ν 0) (ν 1) ν'] with u h h'
    rw [h, Pi.add_apply, h', Pi.add_apply]
  have h2 : ν 0 + ν 1 + ν 2 = ν' := by rw [← hsum, Fin.sum_univ_three]
  rw [h2] at h1
  filter_upwards [h1, Measure.rnDeriv_self ν'] with u hu1 hu2
  rw [Fin.sum_univ_three, ← hu1, hu2]

end family

/-- Three families of parts of `ν'` glue into a plan whose value bounds their transport costs to
the points `x`, `y`, `z` from below. -/
theorem glue (x y z : Fin 3 → E d) {ν' : Measure (E d)} [IsProbabilityMeasure ν']
    {νx νy νz : Fin 3 → Measure (E d)} (hxs : ∑ a, νx a = ν') (hys : ∑ b, νy b = ν')
    (hzs : ∑ c, νz c = ν') (hxu : ∀ a, νx a Set.univ = 3⁻¹) (hyu : ∀ b, νy b Set.univ = 3⁻¹)
    (hzu : ∀ c, νz c Set.univ = 3⁻¹) :
    ∃ g, IsPlan g ∧ ENNReal.ofReal (V (cost x y z) g) ≤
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
  calc ENNReal.ofReal (V (cost x y z) fun e => (G e).toReal)
        = ∑ e, G e * ENNReal.ofReal (cost x y z e) := by
          rw [V, ENNReal.ofReal_sum_of_nonneg fun e _ =>
            mul_nonneg toReal_nonneg (cost_nonneg x y z e)]
          refine sum_congr rfl fun e _ => ?_
          rw [ENNReal.ofReal_mul toReal_nonneg, ENNReal.ofReal_toReal (hGfin e)]
    _ = ∫⁻ u, ∑ e, X e.1 u * Y e.2.1 u * Z e.2.2 u * ENNReal.ofReal (cost x y z e) ∂ν' := by
          rw [lintegral_finsetSum _ fun e _ => (mXYZ e.1 e.2.1 e.2.2).mul_const _]
          exact sum_congr rfl fun e _ => (lintegral_mul_const _ (mXYZ e.1 e.2.1 e.2.2)).symm
    _ ≤ ∫⁻ u, ((∑ a, X a u * edist (x a) u ^ 2 + ∑ b, Y b u * edist (y b) u ^ 2) +
          ∑ c, Z c u * edist (z c) u ^ 2) ∂ν' := by
          refine lintegral_mono_ae ?_
          filter_upwards [aX, aY, aZ] with u h1 h2 h3
          rw [← mix (X · u) (Y · u) (Z · u) (fun a => edist (x a) u ^ 2)
            (fun b => edist (y b) u ^ 2) (fun c => edist (z c) u ^ 2) h1 h2 h3, sum_cell']
          exact sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
            mul_le_mul' le_rfl (ofReal_cost_le x y z (a, b, c) u)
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

theorem le_sum_iInf {α : Type*} {P1 P2 P3 : α → Prop} {F1 F2 F3 : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a1, P1 a1 → ∀ a2, P2 a2 → ∀ a3, P3 a3 → c ≤ F1 a1 + F2 a2 + F3 a3) :
    c ≤ (⨅ a, ⨅ _ : P1 a, F1 a) + (⨅ a, ⨅ _ : P2 a, F2 a) + (⨅ a, ⨅ _ : P3 a, F3 a) := by
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intros
  apply h <;> assumption

/-- For all three uniform three-point measures, the measure of an optimal plan of at most seven
cells on the means is a barycenter carried by at most seven points. -/
theorem first_conjunct (d : ℕ) (x y z : Fin 3 → E d) :
    ∃ ν, IsBarycenter ![uniform x, uniform y, uniform z] ν ∧ CarriedBy ν 7 := by
  obtain ⟨g, hg, hopt, hcard⟩ := exists_optimal_card_le (cost x y z)
  refine ⟨meanMeasure x y z g, ⟨isProbabilityMeasure_meanMeasure hg, fun ν' hν' => ?_⟩, ?_⟩
  · refine (upper x y z hg).trans ?_
    rw [Fin.sum_univ_three]
    change _ ≤ w2sq (uniform x) ν' + w2sq (uniform y) ν' + w2sq (uniform z) ν'
    refine le_sum_iInf fun π1 h1 π2 h2 π3 h3 => ?_
    obtain ⟨νx, hxu, hxs, hxc⟩ := decompose h1
    obtain ⟨νy, hyu, hys, hyc⟩ := decompose h2
    obtain ⟨νz, hzu, hzs, hzc⟩ := decompose h3
    obtain ⟨g', hg', hV'⟩ := glue x y z hxs hys hzs hxu hyu hzu
    calc ENNReal.ofReal (V (cost x y z) g) ≤ ENNReal.ofReal (V (cost x y z) g') :=
          ENNReal.ofReal_le_ofReal (hopt g' hg')
      _ ≤ _ := hV'
      _ ≤ _ := add_le_add (add_le_add hxc hyc) hzc
  · obtain ⟨s, hs, h0⟩ := carriedBy_meanMeasure x y z g
    exact ⟨s, hs.trans hcard, h0⟩

end BarycenterSupport
