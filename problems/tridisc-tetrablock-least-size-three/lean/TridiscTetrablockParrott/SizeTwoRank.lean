import Mathlib

/-!
# Size at most two: annihilators of a joint eigenvector lie on one rank-one line

On a complex inner product space of dimension at most two, a commuting family of operators `Y`
with `Y⋆ e = 0` for a fixed `e ≠ 0` consists of multiples of one operator of rank at most one,
`x ↦ ⟪s, x⟫ r`. This is the only place where the size bound enters the proof that a spectral set is a complete spectral set in dimension at most two.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

namespace TridiscTetrablockParrott.SizeTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- In a subspace of dimension at most one, a nonzero element spans. -/
theorem exists_smul_of_finrank_le_one (K : Submodule ℂ E) (hK : Module.finrank ℂ K ≤ 1)
    {e : E} (he : e ∈ K) (he0 : e ≠ 0) {y : E} (hy : y ∈ K) : ∃ c : ℂ, y = c • e := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hK
  obtain ⟨a, ha⟩ := hv ⟨e, he⟩
  obtain ⟨b, hb⟩ := hv ⟨y, hy⟩
  have ha' : a • (v : E) = e := congrArg Subtype.val ha
  have hb' : b • (v : E) = y := congrArg Subtype.val hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha'
    exact he0 ha'.symm
  refine ⟨b / a, ?_⟩
  rw [← hb', ← ha', smul_smul, div_mul_cancel₀ b ha0]

/-- The orthogonal complement of a line in a space of dimension at most two has dimension at
most one. -/
theorem finrank_orthogonal_line_le (hE : Module.finrank ℂ E ≤ 2) {v : E} (hv : v ≠ 0) :
    Module.finrank ℂ (ℂ ∙ v)ᗮ ≤ 1 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ v)
  rw [finrank_span_singleton hv] at h
  omega

theorem inner_star_apply' (A : E →L[ℂ] E) (x y : E) : ⟪(star A) x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- **The rank-one line.** -/
theorem rank_line (hE : Module.finrank ℂ E ≤ 2) {e : E} (he : e ≠ 0)
    (S : Set (E →L[ℂ] E)) (hS : ∀ Y ∈ S, ∀ Y' ∈ S, Y * Y' = Y' * Y)
    (hker : ∀ Y ∈ S, star Y e = 0) :
    ∃ r s : E, ∀ Y ∈ S, ∃ c : ℂ, ∀ x, Y x = (c * ⟪s, x⟫_ℂ) • r := by
  classical
  set K := (ℂ ∙ e)ᗮ
  have hK := finrank_orthogonal_line_le hE he
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hK
  set r : E := (v : E)
  have hrK : r ∈ K := v.2
  -- every value `Y x` lies on the line of `r`
  have hval : ∀ Y ∈ S, ∀ x, ∃ c : ℂ, Y x = c • r := by
    intro Y hY x
    have hmem : Y x ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_star_apply', hker Y hY,
        inner_zero_left]
    obtain ⟨c, hc⟩ := hv ⟨Y x, hmem⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  by_cases hr : r = 0
  · refine ⟨0, 0, fun Y hY => ⟨0, fun x => ?_⟩⟩
    obtain ⟨c, hc⟩ := hval Y hY x
    rw [hc, hr, smul_zero, smul_zero]
  have hr2 : ⟪r, r⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hr
  -- the covector of `Y`: `Y x = ⟪sv Y, x⟫ r`
  let sv : (E →L[ℂ] E) → E := fun Y => (⟪r, r⟫_ℂ)⁻¹ • star Y r
  have hsv : ∀ Y ∈ S, ∀ x, Y x = ⟪sv Y, x⟫_ℂ • r := by
    intro Y hY x
    obtain ⟨c, hc⟩ := hval Y hY x
    have hin : ⟪r, Y x⟫_ℂ = c * ⟪r, r⟫_ℂ := by
      rw [hc, inner_smul_right]
    have : ⟪sv Y, x⟫_ℂ = c := by
      simp only [sv, inner_smul_left, inner_star_apply', hin, map_inv₀, inner_conj_symm]
      field_simp
    rw [this, hc]
  -- commutation: `⟪sv Y, x⟫ ⟪sv Y₀, r⟫ = ⟪sv Y₀, x⟫ ⟪sv Y, r⟫`
  have hcomm : ∀ Y ∈ S, ∀ Y₀ ∈ S, ∀ x,
      ⟪sv Y, x⟫_ℂ * ⟪sv Y₀, r⟫_ℂ = ⟪sv Y₀, x⟫_ℂ * ⟪sv Y, r⟫_ℂ := by
    intro Y hY Y₀ hY₀ x
    have h := congrArg (fun A : E →L[ℂ] E => A x) (hS Y₀ hY₀ Y hY)
    change Y₀ (Y x) = Y (Y₀ x) at h
    rw [hsv Y hY x, map_smul, hsv Y₀ hY₀ r, hsv Y₀ hY₀ x, map_smul, hsv Y hY r, smul_smul,
      smul_smul] at h
    have h' := smul_left_injective ℂ hr h
    simpa [mul_comm] using h'
  by_cases hex : ∃ Y₀ ∈ S, ⟪sv Y₀, r⟫_ℂ ≠ 0
  · obtain ⟨Y₀, hY₀, h0⟩ := hex
    refine ⟨r, sv Y₀, fun Y hY => ⟨⟪sv Y, r⟫_ℂ / ⟪sv Y₀, r⟫_ℂ, fun x => ?_⟩⟩
    rw [hsv Y hY x]
    congr 1
    have := hcomm Y hY Y₀ hY₀ x
    field_simp
    linear_combination this
  · simp only [not_exists, not_and, ne_eq, not_not] at hex
    -- every covector is orthogonal to `r`, hence a multiple of `e`
    have heK : e ∈ (ℂ ∙ r)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_conj_symm]
      have : ⟪e, r⟫_ℂ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hrK
      rw [this, map_zero]
    refine ⟨r, e, fun Y hY => ?_⟩
    have hsK : sv Y ∈ (ℂ ∙ r)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_conj_symm, hex Y hY,
        map_zero]
    obtain ⟨d, hd⟩ := exists_smul_of_finrank_le_one _ (finrank_orthogonal_line_le hE hr) heK he hsK
    refine ⟨conj d, fun x => ?_⟩
    rw [hsv Y hY x, hd, inner_smul_left]

end TridiscTetrablockParrott.SizeTwo
