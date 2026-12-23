import BorceaDegreeFour.Median

set_option autoImplicit false

/-!
# The residual of K4 after the nearest-zero, far-critical-point and median cases

`exists_critical_of_far` (any degree): if some critical point `w` is at distance at least
`‖a - ζ‖` from every zero, where `ζ` is any critical point, then `‖a - ζ‖ ≤ σ_1(F)`
(`le_pVariance_of_critical` with `ρ = ‖a - ζ‖`). With `ζ` the critical point nearest to `a` this
sharpens the nearest-zero case: it suffices that one critical point be at distance
`≥ δ = min_j ‖a - w_j‖` from all zeros.

`Residual` is what remains of `Statement`: four pairwise distinct zeros, every critical point `w`
strictly nearer to some zero than `a` is to any critical point (`∀ ζ w, ∃ v, ‖v - w‖ < ‖a - ζ‖`),
and `a` not a geometric median of the zeros. `statement_of_residual : Residual → Statement`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Far critical point: if a critical point `w` is at distance at least `‖a - ζ‖` from every
zero (`ζ` any critical point), then `‖a - ζ‖ ≤ σ_1(F)`. -/
theorem le_pVariance_of_far (F : ℂ[X]) (hF : 0 < F.natDegree) (a ζ w : ℂ)
    (hw : w ∈ (derivative F).roots) (hfar : ∀ v ∈ F.roots, ‖a - ζ‖ ≤ ‖v - w‖) :
    ‖a - ζ‖ ≤ pVariance 1 F := by
  have hd : derivative F ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hw' : (derivative F).eval w = 0 := (mem_roots hd).mp hw
  by_cases hFw : F.eval w = 0
  · have hF0 : F ≠ 0 := by rintro rfl; simp at hF
    have h := hfar w ((mem_roots hF0).mpr hFw)
    rw [sub_self, norm_zero] at h
    exact h.trans (pVariance_nonneg F)
  · exact le_pVariance_of_critical F hF w hw' hFw _ hfar

/-- K4 at `a` from a far critical point (a refinement of the hard case). -/
theorem exists_critical_of_far (F : ℂ[X]) (hF : 0 < F.natDegree) (a ζ w : ℂ)
    (hζ : ζ ∈ (derivative F).roots) (hw : w ∈ (derivative F).roots)
    (hfar : ∀ v ∈ F.roots, ‖a - ζ‖ ≤ ‖v - w‖) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F :=
  ⟨ζ, hζ, le_pVariance_of_far F hF a ζ w hw hfar⟩

/-- The residual of K4: four pairwise distinct zeros; every critical point `w` strictly nearer to
some zero than `a` is to any critical point; `a` is not a geometric median of the zeros. -/
def Residual : Prop :=
  ∀ F : ℂ[X], F.natDegree = 4 → ∀ a x y z : ℂ, F.roots = a ::ₘ x ::ₘ y ::ₘ {z} →
    a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y ≠ z →
    (∀ ζ ∈ (derivative F).roots, ∀ w ∈ (derivative F).roots, ∃ v ∈ F.roots,
      ‖v - w‖ < ‖a - ζ‖) →
    (∃ c : ℂ, meanDist F c < meanDist F a) →
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F

/-- Reduction: `Statement` follows from `Residual` (dispatch `exists_critical_or_distinct`, then
`exists_critical_of_far`, then `exists_critical_of_median`). -/
theorem statement_of_residual (h : Residual) : Statement := by
  intro F hF a ha
  rcases exists_critical_or_distinct F hF a ha with h1 | ⟨x, y, z, hr, hax, hay, haz, hxy, hxz, hyz⟩
  · exact h1
  by_cases hall : ∀ ζ ∈ (derivative F).roots, ∀ w ∈ (derivative F).roots, ∃ v ∈ F.roots,
      ‖v - w‖ < ‖a - ζ‖
  · by_cases hmed : ∃ c : ℂ, meanDist F c < meanDist F a
    · exact h F hF a x y z hr hax hay haz hxy hxz hyz hall hmed
    · push Not at hmed
      exact exists_critical_of_median F hF a x y z hr hmed
  · push Not at hall
    obtain ⟨ζ, hζ, w, hw, hfar⟩ := hall
    exact exists_critical_of_far F (by omega) a ζ w hζ hw hfar

end BorceaDegreeFour
