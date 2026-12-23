import Mathlib
import HadwigerNelsonSeven.RealizedAnnulus

set_option autoImplicit false

/-!
# The three-label annulus law gives the six-label analogue of Proposition 5.6

`TLA`, the three-label unit annulus law: for every measurable weak 6-colouring, every point `y0`
and every triple `T`, the share of `T` in the unit annulus `N_ρ(y0)` does not tend to `1` as
`ρ → 0+`.

`M1Realized`: for every measurable weak 6-colouring and every palette family with the relations of
the palette transfer used here (measurability and (5.2) at every centre), no triple is realized on
a set of directions of positive measure at any centre.

`m1Realized_of_tla`: `TLA` implies `M1Realized`, through `realizedAnnulus` (a realized triple `A`
gives an annulus in the triple `univ \ A`). The hypotheses of `realizedAnnulus` are satisfiable
(`realizedAnnulus_hyps_witness`: a constant colour and the constant palette `{1, 2, 3}`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Real Set Metric Topology
open scoped ENNReal

/-- The three-label unit annulus law. -/
def TLA : Prop :=
  ∀ c : Plane → Fin 6, Measurable c → IsWeakMeasurableColouring c →
    ∀ (y0 : Plane) (T : Finset (Fin 6)), T.card = 3 →
      ¬ Tendsto (fun ρ =>
        volume ({q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ} ∩ c ⁻¹' ↑T) /
          volume {q | 1 - ρ ≤ dist q y0 ∧ dist q y0 ≤ 1 + ρ}) (𝓝[>] 0) (𝓝 1)

/-- The six-label palette bound in realized form: no triple is realized on directions of
positive measure. -/
def M1Realized : Prop :=
  ∀ c : Plane → Fin 6, Measurable c → IsWeakMeasurableColouring c →
    ∀ P : Plane → ℝ → Finset (Fin 6), (∀ x i, MeasurableSet {s | i ∈ P x s}) →
      (∀ x, ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P x p.1 ∪ P x p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i) →
      ∀ (x : Plane) (A : Finset (Fin 6)), A.card = 3 → volume {e | A ⊆ P x e} = 0

/-- The three-label annulus law gives the realized palette bound (through `realizedAnnulus`). -/
theorem m1Realized_of_tla (h : TLA) : M1Realized := by
  intro c hc hw P hm h52 x A hA
  by_contra hne
  obtain ⟨y0, hy0⟩ := realizedAnnulus c hc P hm h52 x A (pos_iff_ne_zero.2 hne)
  refine h c hc hw y0 (Finset.univ \ A) ?_ hy0
  rw [Finset.card_univ_sdiff, hA, Fintype.card_fin]

/-- The hypotheses of `realizedAnnulus` are satisfiable: the constant colour `0` and the
constant palette `{1, 2, 3}` satisfy (5.2) everywhere, and the triple `{1, 2, 3}` is realized at
every direction. -/
theorem realizedAnnulus_hyps_witness :
    ∃ (c : Plane → Fin 6) (P : Plane → ℝ → Finset (Fin 6)) (x : Plane) (A : Finset (Fin 6)),
      Measurable c ∧ (∀ x i, MeasurableSet {s | i ∈ P x s}) ∧
      (∀ x, ∀ᵐ p : ℝ × ℝ, ∀ i, i ∈ P x p.1 ∪ P x p.2 → c (x + unitVec p.1 + unitVec p.2) ≠ i) ∧
      A.card = 3 ∧ 0 < volume {e | A ⊆ P x e} := by
  refine ⟨fun _ => 0, fun _ _ => {1, 2, 3}, 0, {1, 2, 3}, measurable_const, ?_, ?_, by decide, ?_⟩
  · intro x i
    exact MeasurableSet.const _
  · intro x
    refine Filter.Eventually.of_forall fun p i hi h0 => ?_
    subst h0
    simp at hi
  · simp

end HadwigerNelsonSeven
