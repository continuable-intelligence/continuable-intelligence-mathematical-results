import LiebThirringSum.GramKinetic

set_option autoImplicit false

/-!
# The frame bound of a cut-off orthonormal family

For an orthonormal family `F_j` of `L²(ℝ³)`, occupations `0 ≤ ν_j ≤ 1` and a measurable cut-off
`0 ≤ χ ≤ 1`, the family `g_j = ν_j^{1/2} χ F_j` satisfies the frame bound
`Σ_j |⟨g_j, h⟩|² ≤ ‖h‖²` for every `h ∈ L²(ℝ³)`: `⟨g_j, h⟩ = ν_j^{1/2} ⟨F_j, χ h⟩`, Bessel's
inequality for `χ h`, and `‖χ h‖ ≤ ‖h‖`. With `kinetic_of_frame`, the state
`Σ_j ν_j |χ F_j⟩⟨χ F_j|` with density `χ² Σ_j ν_j |F_j|²` enters the kinetic energy inequality
as soon as each `χ F_j` has a weak gradient in `L²`.
-/

open MeasureTheory Finset

namespace LiebThirringSum

/-- The cut-off family `ν_j^{1/2} χ F_j`. -/
noncomputable def cutFamily {N : ℕ} (F : Fin N → E3 → ℂ) (ν : Fin N → ℝ) (χ : E3 → ℝ)
    (j : Fin N) (x : E3) : ℂ :=
  ((Real.sqrt (ν j) * χ x : ℝ) : ℂ) * F j x

theorem l2Inner_cutFamily {N : ℕ} (F : Fin N → E3 → ℂ) (ν : Fin N → ℝ) (χ : E3 → ℝ)
    (j : Fin N) (h : E3 → ℂ) :
    l2Inner (cutFamily F ν χ j) h =
      (Real.sqrt (ν j) : ℂ) * l2Inner (F j) (fun x ↦ (χ x : ℂ) * h x) := by
  unfold l2Inner cutFamily
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem memLp_cut {χ : E3 → ℝ} (hχm : AEStronglyMeasurable χ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    {h : E3 → ℂ} (hh : MemLp h 2) : MemLp (fun x ↦ (χ x : ℂ) * h x) 2 := by
  refine hh.of_le ((Complex.continuous_ofReal.comp_aestronglyMeasurable hχm).mul hh.1)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ x).2

/-- The frame bound `Σ_j |⟨ν_j^{1/2} χ F_j, h⟩|² ≤ ‖h‖²`. -/
theorem frame_cutFamily {N : ℕ} {F : Fin N → E3 → ℂ} (hF : ∀ j, MemLp (F j) 2)
    (hO : IsOrthonormalFamily F) {ν : Fin N → ℝ} (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1)
    {χ : E3 → ℝ} (hχm : AEStronglyMeasurable χ) (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (h : E3 → ℂ) (hh : MemLp h 2) :
    ∑ j, ‖l2Inner (cutFamily F ν χ j) h‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2 := by
  have hc := memLp_cut hχm hχ hh
  have hB := bessel_l2 hF hO hc
  rw [← integral_norm_sq_eq] at hB
  calc ∑ j, ‖l2Inner (cutFamily F ν χ j) h‖ ^ 2
      ≤ ∑ j, ‖l2Inner (F j) (fun x ↦ (χ x : ℂ) * h x)‖ ^ 2 := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [l2Inner_cutFamily, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (hν j).1]
        exact mul_le_of_le_one_left (sq_nonneg _) (hν j).2
    _ ≤ ∫ x, ‖(χ x : ℂ) * h x‖ ^ 2 := hB
    _ ≤ ∫ x, ‖h x‖ ^ 2 := by
        refine integral_mono ((memLp_two_iff_integrable_sq_norm hc.1).1 hc)
          ((memLp_two_iff_integrable_sq_norm hh.1).1 hh) fun x ↦ ?_
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ x).1, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ x).1 (hχ x).2)

/-- The density of the cut-off family is `χ² Σ_j ν_j |F_j|²`. -/
theorem sum_norm_sq_cutFamily {N : ℕ} (F : Fin N → E3 → ℂ) {ν : Fin N → ℝ}
    (hν : ∀ j, 0 ≤ ν j) (χ : E3 → ℝ) (x : E3) :
    ∑ j, ‖cutFamily F ν χ j x‖ ^ 2 = χ x ^ 2 * ∑ j, ν j * ‖F j x‖ ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [cutFamily, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
    Real.sq_sqrt (hν j)]
  ring

/-- The kinetic energy inequality for every number of orthonormal functions bounds the kinetic
energy of a cut-off orthonormal family with occupations from below by its density
`χ² Σ_j ν_j |F_j|²`. -/
theorem kinetic_of_cutFamily (hK : ∀ N, KineticInequality N) {N : ℕ} {F : Fin N → E3 → ℂ}
    (hF : ∀ j, MemLp (F j) 2) (hO : IsOrthonormalFamily F) {ν : Fin N → ℝ}
    (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) {χ : E3 → ℝ} (hχm : AEStronglyMeasurable χ)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {G : Fin N → Fin 3 → E3 → ℂ}
    (hH : ∀ j, IsH1WithGradient (cutFamily F ν χ j) (G j)) :
    ENNReal.ofReal Kcl3 *
        ∫⁻ x, ENNReal.ofReal ((χ x ^ 2 * ∑ j, ν j * ‖F j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ j, kinetic (G j) := by
  have h := kinetic_of_frame hK hH fun h hh ↦ frame_cutFamily hF hO hν hχm hχ h hh
  simpa only [sum_norm_sq_cutFamily F (fun j ↦ (hν j).1) χ] using h

end LiebThirringSum
