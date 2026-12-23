import HadwigerNelsonSeven.BrickSeven

set_option autoImplicit false

/-!
# Weak measurable colourings, circle traces, palettes, binary centres

Definition 1.2 (Sec. 1):

> A weak measurable k-coloring is a Lebesgue measurable function `c : R2 → {1, . . . , k}`, with
> color classes `Ai = c−1({i})`, such that, for every `R > 0`,
> `∑_{i=1}^k ∫_{B(0,R)} ∫_{S1} 1_{Ai}(x) 1_{Ai}(x + u) dσ(u) dx = 0`.

Here `σ` is the normalised arc length; the vanishing of the integral does not depend on the
normalisation, and `IsWeakMeasurableColouring` integrates over the angle `t ∈ (0, 2π]` with
Lebesgue measure. "Lebesgue measurable" is `AEMeasurable` for the Lebesgue measure of the plane.

Sec. 5.1: a point is typical if it has density one of its actual colour; `(y, r)` is a typical
circle sampling if `y + re` is typical for almost every `e ∈ S`. Definition 5.1:

> For each fixed center `x`, let `W_x` be the family of vector functions in `L∞(S; R5)` that can
> be obtained as `b = w∗ − lim (ai(yn + rn e))_i`, `yn → x`, `rn → 1`, where every `(yn, rn)` is a
> typical circle sampling. Constant sequences are permitted. For a label `i`, form the essential
> measurable union `Dx,i = ess union_{b ∈ W_x} {e : bi(e) > 0}`. The maximal palette is the
> measurable set-valued function `Px(e) = {i : e ∈ Dx,i}`, defined up to angular null sets.

`IsPaletteFamily c x D` says that `D i` is such an essential union for every label `i` (an upper
bound up to null sets of every `{b_i > 0}`, below every other such upper bound). The existence of
the essential union is the countable-subfamily argument after Definition 5.1 of the paper; it is
not formalised here, and the propositions below quantify over every family with this property.

Sec. 5.3: a centre is binary for the pair `{i₊, i₋}` if `Px(e) ∩ {i₊, i₋} ≠ ∅` for almost every `e`.
The six-label analogue of Proposition 5.6 is `PaletteBoundSix`: at every centre of every weak
measurable six-colouring, almost every palette has at most two labels.

Non-vacuity of Definition 1.2: a Borel measurable proper colouring is weak measurable
(`isWeakMeasurableColouring_of_proper`), so the brick colouring gives a weak measurable
seven-colouring (`exists_weakMeasurableColouring_seven`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real
open scoped ENNReal

/-- The unit vector at angle `t`. -/
noncomputable def unitVec (t : ℝ) : Plane := !₂[cos t, sin t]

theorem dist_add_unitVec (x : Plane) (t : ℝ) : dist x (x + unitVec t) = 1 := by
  have h : dist x (x + unitVec t) ^ 2 = 1 := by
    rw [dist_sq]
    simp [unitVec]
  have := dist_nonneg (x := x) (y := x + unitVec t)
  nlinarith

/-- The indicator `1_{Ai}` of the colour class of label `i`. -/
noncomputable def classIndicator {k : ℕ} (c : Plane → Fin k) (i : Fin k) (x : Plane) : ℝ≥0∞ :=
  if c x = i then 1 else 0

/-- The angular measure: Lebesgue measure on the angles `(0, 2π]`. -/
noncomputable def angleMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π))

/-- Definition 1.2: a weak measurable `k`-colouring of the plane. -/
def IsWeakMeasurableColouring {k : ℕ} (c : Plane → Fin k) : Prop :=
  AEMeasurable c (volume : Measure Plane) ∧
    ∀ R : ℝ, 0 < R → ∑ i, ∫⁻ x in Metric.ball (0 : Plane) R,
      ∫⁻ t, classIndicator c i x * classIndicator c i (x + unitVec t) ∂angleMeasure = 0

/-- Sec. 5.1: a point is typical if it has density one of its actual colour. -/
def IsTypical {k : ℕ} (c : Plane → Fin k) (p : Plane) : Prop :=
  Tendsto (fun r : ℝ => volume (c ⁻¹' {c p} ∩ Metric.closedBall p r) /
    volume (Metric.closedBall p r)) (𝓝[>] 0) (𝓝 1)

/-- Sec. 5.1: `(y, r)` is a typical circle sampling if `y + re` is typical for almost every
direction `e`. -/
def IsTypicalCircleSampling {k : ℕ} (c : Plane → Fin k) (y : Plane) (r : ℝ) : Prop :=
  ∀ᵐ t ∂angleMeasure, IsTypical c (y + r • unitVec t)

/-- Definition 5.1: `b` (a function of the angle with values in `ℝ^k`) is a circle trace at the
centre `x`: a weak-* limit of the label indicators on typical circle samplings `(yₙ, rₙ)` with
`yₙ → x`, `rₙ → 1`. -/
def IsTrace {k : ℕ} (c : Plane → Fin k) (x : Plane) (b : ℝ → Fin k → ℝ) : Prop :=
  (∀ i, Measurable fun t => b t i) ∧
    ∃ y : ℕ → Plane, ∃ r : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧ Tendsto r atTop (𝓝 1) ∧
      (∀ n, 0 < r n ∧ IsTypicalCircleSampling c (y n) (r n)) ∧
      ∀ (i : Fin k) (φ : ℝ → ℝ), Integrable φ angleMeasure →
        Tendsto (fun n => ∫ t, φ t * (if c (y n + r n • unitVec t) = i then 1 else 0) ∂angleMeasure)
          atTop (𝓝 (∫ t, φ t * b t i ∂angleMeasure))

/-- Definition 5.1: `D i` is the essential union over all traces `b` at `x` of `{b_i > 0}`, for
every label `i`. The maximal palette at the angle `t` is `{i | t ∈ D i}`. -/
def IsPaletteFamily {k : ℕ} (c : Plane → Fin k) (x : Plane) (D : Fin k → Set ℝ) : Prop :=
  ∀ i, MeasurableSet (D i) ∧
    (∀ b, IsTrace c x b → {t | 0 < b t i} ≤ᵐ[angleMeasure] D i) ∧
    ∀ E : Set ℝ, (∀ b, IsTrace c x b → {t | 0 < b t i} ≤ᵐ[angleMeasure] E) →
      D i ≤ᵐ[angleMeasure] E

/-- Sec. 5.3: the centre with palette family `D` is binary for the labels `i₊, i₋`. -/
def IsBinaryCentre {k : ℕ} (D : Fin k → Set ℝ) (iplus iminus : Fin k) : Prop :=
  ∀ᵐ t ∂angleMeasure, t ∈ D iplus ∨ t ∈ D iminus

/-- The six-label palette bound: at every centre of every weak measurable six-colouring, almost
every maximal palette has at most two labels. -/
def PaletteBoundSix : Prop :=
  ∀ c : Plane → Fin 6, IsWeakMeasurableColouring c → ∀ (x : Plane) (D : Fin 6 → Set ℝ),
    IsPaletteFamily c x D → ∀ᵐ t ∂angleMeasure, {i : Fin 6 | t ∈ D i}.ncard ≤ 2

/-- A Borel measurable proper colouring is a weak measurable colouring: the integrand of
Definition 1.2 vanishes at every point. -/
theorem isWeakMeasurableColouring_of_proper {k : ℕ} (c : Plane → Fin k) (hm : Measurable c)
    (hp : IsProperColouring c) : IsWeakMeasurableColouring c := by
  refine ⟨hm.aemeasurable, fun R _ => ?_⟩
  have h0 : ∀ i x t, classIndicator c i x * classIndicator c i (x + unitVec t) = 0 := by
    intro i x t
    simp only [classIndicator]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) (hp x (x + unitVec t) (dist_add_unitVec x t))
    all_goals simp
  simp [h0]

theorem measurable_brickColour : Measurable brickColour := by
  have h1 : Measurable fun p : Plane => p 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have h0 : Measurable fun p : Plane => p 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hrow : Measurable brickRow := Int.measurable_floor.comp (by fun_prop)
  have hcol : Measurable brickCol := Int.measurable_floor.comp (by fun_prop)
  have hsum : Measurable fun p => brickCol p + 5 * brickRow p := by
    exact hcol.add (hrow.const_mul 5)
  exact measurable_from_top.comp hsum

/-- Non-vacuity of Definition 1.2: there is a weak measurable seven-colouring of the plane. -/
theorem exists_weakMeasurableColouring_seven :
    ∃ c : Plane → Fin 7, IsWeakMeasurableColouring c :=
  ⟨brickColour, isWeakMeasurableColouring_of_proper _ measurable_brickColour
    (fun p q h => brickColour_proper p q h)⟩

end HadwigerNelsonSeven
