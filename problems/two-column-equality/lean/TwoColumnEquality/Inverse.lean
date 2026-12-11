import Mathlib

/-!
# A step of the inverse function theorem

For a `C¹` map `Φ : ℝ × (P → ℝ) → (P → ℝ)` whose restriction to `ε = 0` has an injective
derivative at `u0`, every neighbourhood of `(0, u0)` contains a point `(ε, u)` with `ε ≠ 0` and
`Φ (ε, u) = Φ (0, u0)`.
-/

set_option autoImplicit false

namespace TwoColumnEquality

open Filter Topology

/-- A neighbourhood of `0` in `ℝ` contains a nonzero number. -/
theorem exists_ne_zero_of_mem_nhds {S : Set ℝ} (hS : S ∈ 𝓝 (0 : ℝ)) : ∃ ε ∈ S, ε ≠ 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r / 2, hb ?_, by positivity⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

theorem exists_of_injective {P : Type} [Fintype P] (Φ : ℝ × (P → ℝ) → (P → ℝ)) (u0 : P → ℝ)
    (hΦ : ContDiffAt ℝ 1 Φ (0, u0))
    (hinj : ∀ δ : P → ℝ, HasDerivAt (fun t : ℝ => Φ (0, u0 + t • δ)) 0 0 → δ = 0)
    {U : Set (ℝ × (P → ℝ))} (hU : U ∈ 𝓝 (0, u0)) :
    ∃ ε u, ε ≠ 0 ∧ (ε, u) ∈ U ∧ Φ (ε, u) = Φ (0, u0) := by
  set Ψ : ℝ × (P → ℝ) → ℝ × (P → ℝ) := fun z => (z.1, Φ z) with hΨ
  have hc : ContDiffAt ℝ 1 Ψ (0, u0) := contDiffAt_fst.prodMk hΦ
  have hs := hc.hasStrictFDerivAt one_ne_zero
  set L := fderiv ℝ Ψ (0, u0)
  have hL : ∀ w, L w = 0 → w = 0 := by
    rintro ⟨s, δ⟩ hw
    have hγ : HasDerivAt (fun t : ℝ => ((0 : ℝ), u0) + t • (s, δ)) (s, δ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (s, δ)).const_add ((0 : ℝ), u0)
    have hcomp := hs.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    rw [hw] at hcomp
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ (P → ℝ)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcomp
    have h1' : HasDerivAt (fun t : ℝ => t * s) s 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
    have hs0 : s = 0 := by
      have := h1.unique (h1'.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [Ψ, Function.comp]))
      simpa using this.symm
    subst hs0
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ (P → ℝ)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcomp
    have hδ := hinj δ (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [Ψ, Function.comp]))
    rw [hδ]
    rfl
  have hinjL : Function.Injective L := by
    intro a b hab
    have := hL (a - b) (by rw [map_sub, hab, sub_self])
    exact sub_eq_zero.mp this
  have hsurjL : Function.Surjective L :=
    LinearMap.injective_iff_surjective (f := (L : (ℝ × (P → ℝ)) →ₗ[ℝ] (ℝ × (P → ℝ)))).mp hinjL
  let L' := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinjL)
    (LinearMap.range_eq_top.mpr hsurjL)
  have hs' : HasStrictFDerivAt Ψ (L' : (ℝ × (P → ℝ)) →L[ℝ] (ℝ × (P → ℝ))) (0, u0) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hs
  have hmap := hs'.map_nhds_eq_of_equiv
  have himg : Ψ '' U ∈ 𝓝 (Ψ (0, u0)) := hmap ▸ image_mem_map hU
  have hcurve : Tendsto (fun ε : ℝ => (ε, Φ (0, u0))) (𝓝 0) (𝓝 (Ψ (0, u0))) :=
    (continuous_id.prodMk continuous_const).tendsto' 0 _ rfl
  obtain ⟨ε, hε, hne⟩ := exists_ne_zero_of_mem_nhds (hcurve himg)
  obtain ⟨z, hz, hzε⟩ := hε
  have h1 : z.1 = ε := congrArg Prod.fst hzε
  have h2 : Φ z = Φ (0, u0) := congrArg Prod.snd hzε
  refine ⟨ε, z.2, hne, ?_, ?_⟩
  · rw [← h1]; exact hz
  · rw [← h1]; exact h2

end TwoColumnEquality
