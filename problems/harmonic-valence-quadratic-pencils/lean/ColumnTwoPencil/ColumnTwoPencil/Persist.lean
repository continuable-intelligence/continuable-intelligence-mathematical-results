import Mathlib

set_option autoImplicit false

/-!
# Persistence of a nondegenerate zero under a parameter

The implicit function theorem in the form used by the zero count: if `Φ : ℝ × ℝ² → ℝ²` is `C¹`,
`Φ (0, p₀) = 0`, and the derivative of `p ↦ Φ (0, p)` at `p₀` is injective, then for every
neighbourhood `U` of `p₀` and every `t` near `0` the map `Φ (t, ·)` has a zero in `U`.

Proof: the map `g (t, p) = (t, Φ (t, p))` has an injective, hence invertible, strict derivative at
`(0, p₀)` (`LinearEquiv.ofInjectiveEndo`), so it maps neighbourhoods of `(0, p₀)` onto
neighbourhoods of `(0, 0)` (inverse function theorem, `HasStrictFDerivAt.map_nhds_eq_of_equiv`).
The injectivity is checked on directional derivatives along lines (`persist_of_hasDerivAt`).
-/

namespace ColumnTwoPencil

open Filter Topology

/-- The derivative of `Φ` at `a` in direction `w` is the derivative of `s ↦ Φ (a + s • w)` at
`0`. -/
theorem fderiv_apply_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F} {a : E} (hΦ : DifferentiableAt ℝ Φ a)
    (w : E) {d : F} (h : HasDerivAt (fun s : ℝ => Φ (a + s • w)) d 0) : fderiv ℝ Φ a w = d := by
  have hline : HasDerivAt (fun s : ℝ => a + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have hcomp : HasDerivAt (fun s : ℝ => Φ (a + s • w)) (fderiv ℝ Φ a w) 0 :=
    hΦ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact hcomp.unique h

/-- Persistence of a nondegenerate zero (implicit function theorem). -/
theorem persist {Φ : ℝ × (ℝ × ℝ) → ℝ × ℝ} (hΦ : ContDiff ℝ 1 Φ) {p₀ : ℝ × ℝ}
    (h0 : Φ (0, p₀) = 0) (hinj : ∀ v : ℝ × ℝ, fderiv ℝ Φ (0, p₀) (0, v) = 0 → v = 0) :
    ∀ U ∈ 𝓝 p₀, ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p ∈ U, Φ (t, p) = 0 := by
  intro U hU
  set a : ℝ × (ℝ × ℝ) := (0, p₀) with ha
  set g : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q => (q.1, Φ q) with hg
  set L : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (fderiv ℝ Φ a) with hL
  have hgL : HasStrictFDerivAt g L a :=
    (hasStrictFDerivAt_fst).prodMk (hΦ.hasStrictFDerivAt one_ne_zero)
  have hLinj : Function.Injective (L : ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × (ℝ × ℝ)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨s, v⟩ hq
    have h1 : s = 0 := congrArg Prod.fst hq
    subst h1
    have h2 : fderiv ℝ Φ a (0, v) = 0 := congrArg Prod.snd hq
    rw [hinj v h2]
    rfl
  have hge : HasStrictFDerivAt g
      ((LinearEquiv.ofInjectiveEndo (L : ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × (ℝ × ℝ))
        hLinj).toContinuousLinearEquiv : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ)) a := by
    convert hgL using 1
    ext <;> rfl
  have hmap := hge.map_nhds_eq_of_equiv
  have hga : g a = (0, 0) := by
    rw [hg]
    exact Prod.ext rfl h0
  have hV : (Set.univ : Set ℝ) ×ˢ U ∈ 𝓝 a := prod_mem_nhds Filter.univ_mem hU
  have himg : g '' ((Set.univ : Set ℝ) ×ˢ U) ∈ 𝓝 ((0 : ℝ), (0 : ℝ × ℝ)) := by
    rw [← hga, ← hmap]
    exact image_mem_map hV
  have htend : Tendsto (fun t : ℝ => (t, (0 : ℝ × ℝ))) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ × ℝ))) :=
    (continuous_id.prodMk continuous_const).tendsto' 0 _ rfl
  filter_upwards [htend himg] with t ht
  obtain ⟨⟨t', p⟩, hq, hgq⟩ := ht
  have h1 : t' = t := congrArg Prod.fst hgq
  have h2 : Φ (t', p) = 0 := congrArg Prod.snd hgq
  subst h1
  exact ⟨p, hq.2, h2⟩

/-- Persistence with the injectivity checked on directional derivatives: `D v` is the
derivative of `s ↦ Φ (0, p₀ + s • v)` at `0`, and `D v = 0` only for `v = 0`. -/
theorem persist_of_hasDerivAt {Φ : ℝ × (ℝ × ℝ) → ℝ × ℝ} (hΦ : ContDiff ℝ 1 Φ) {p₀ : ℝ × ℝ}
    (h0 : Φ (0, p₀) = 0) (D : ℝ × ℝ → ℝ × ℝ)
    (hD : ∀ v : ℝ × ℝ, HasDerivAt (fun s : ℝ => Φ (0, p₀ + s • v)) (D v) 0)
    (hinj : ∀ v : ℝ × ℝ, D v = 0 → v = 0) :
    ∀ U ∈ 𝓝 p₀, ∀ᶠ t in 𝓝 (0 : ℝ), ∃ p ∈ U, Φ (t, p) = 0 := by
  refine persist hΦ h0 fun v hv => hinj v ?_
  have hdiff : DifferentiableAt ℝ Φ (0, p₀) := (hΦ.differentiable one_ne_zero) _
  have h := fderiv_apply_eq_of_hasDerivAt hdiff ((0 : ℝ), v) (d := D v) (by
    have : (fun s : ℝ => Φ (((0 : ℝ), p₀) + s • ((0 : ℝ), v))) =
        (fun s : ℝ => Φ (0, p₀ + s • v)) := by
      funext s
      simp
    rw [this]
    exact hD v)
  rw [← h]
  exact hv

end ColumnTwoPencil
