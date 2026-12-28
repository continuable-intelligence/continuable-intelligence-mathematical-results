import LiebThirringSum.EigenExistence

set_option autoImplicit false

/-!
# Bound and Lipschitz law of a mollification in `H¹(ℝ³)`

For a normed bump `ρ` and `u ∈ H¹(ℝ³)` with weak gradient `G`, the mollification `w = ρ ⋆ u` is
bounded and Lipschitz with constants that depend on `u` only through `∫ |u|²` and `∫ |G|²`:

* `enorm_mollify_sq_le`: `|w(x)|² ≤ ∫ ρ² · ∫ |u|²` (Cauchy–Schwarz against `ρ` and translation
  invariance of Lebesgue measure);
* `enorm_mollify_sub_sq_le`: `|w(x) - w(y)|² ≤ |x - y|² · ∫ ρ² · ∫ |G|²` (the segment formula for
  `w ∈ C¹`, `∂ᵢ w = ρ ⋆ Gᵢ`, Cauchy–Schwarz in the three coordinates and the first bound for each
  `Gᵢ`);
* `norm_mollify_le`, `dist_mollify_le`: the same bounds in real form under `∫ |u|² ≤ A` and
  `∫ |G|² ≤ K`, with `∫ ρ² < ∞` (`lintegral_normed_sq_ne_top`).

On a bounded set of `H¹(ℝ³)` the mollifications with one fixed bump are therefore uniformly bounded
and equi-Lipschitz.
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringSum

/-- A normed bump is square integrable: `∫ ρ² < ∞`. -/
theorem lintegral_normed_sq_ne_top (φ : ContDiffBump (0 : E3)) :
    ∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2 ≠ ⊤ := by
  have hi : Integrable (fun t ↦ φ.normed volume t * φ.normed volume t) volume :=
    (φ.continuous_normed.mul φ.continuous_normed).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_right)
  have e : ∀ t, ENNReal.ofReal (φ.normed volume t) ^ 2 =
      ENNReal.ofReal (φ.normed volume t * φ.normed volume t) := by
    intro t
    rw [sq, ← ENNReal.ofReal_mul (φ.nonneg_normed t)]
  simp only [e]
  exact hi.lintegral_lt_top.ne

/-- Pointwise Cauchy–Schwarz for a mollification: `|(ρ ⋆ f)(x)|² ≤ ∫ ρ² · ∫ |f|²`. -/
theorem enorm_mollify_sq_le (φ : ContDiffBump (0 : E3)) {f : E3 → ℂ}
    (hf : AEStronglyMeasurable f volume) (x : E3) :
    ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ^ 2 ≤
      (∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  set a : E3 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (φ.normed volume t) with ha_def
  set b : E3 → ℝ≥0∞ := fun t ↦ ‖f (x - t)‖ₑ with hb_def
  have ha : AEMeasurable a volume := φ.continuous_normed.measurable.ennreal_ofReal.aemeasurable
  have hb : AEMeasurable b volume :=
    (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x)).enorm
  have h1 : ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ≤ ∫⁻ t, a t * b t := by
    rw [convolution_def]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1
    ext t
    rw [lsmul_apply, enorm_smul, Real.enorm_of_nonneg (φ.nonneg_normed t)]
  have h2 : ∫⁻ t, a t * b t ≤
      (∫⁻ t, a t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ t, b t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two ha hb
  have hbt : ∫⁻ t, b t ^ (2 : ℝ) = ∫⁻ y, ‖f y‖ₑ ^ 2 := by
    simp only [hb_def, ENNReal.rpow_two]
    exact lintegral_sub_left_eq_self (fun y ↦ ‖f y‖ₑ ^ 2) x
  have hat : ∫⁻ t, a t ^ (2 : ℝ) = ∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2 := by
    simp only [ha_def, ENNReal.rpow_two]
  have hsq : ∀ c : ℝ≥0∞, (c ^ (1 / 2 : ℝ)) ^ 2 = c := by
    intro c
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ₑ ^ 2 ≤ (∫⁻ t, a t * b t) ^ 2 := by gcongr
    _ ≤ ((∫⁻ t, a t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ t, b t ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
        rw [mul_pow, hsq, hsq, hat, hbt]

/-- **The Lipschitz law of a mollification in `H¹(ℝ³)`.** For `u ∈ H¹(ℝ³)` with weak gradient
`G` and a normed bump `ρ`, `|(ρ ⋆ u)(x) - (ρ ⋆ u)(y)|² ≤ |x - y|² · ∫ ρ² · ∫ |G|²`. -/
theorem enorm_mollify_sub_sq_le {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G)
    (φ : ContDiffBump (0 : E3)) (x y : E3) :
    ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x -
        (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖x - y‖ ^ 2) *
        ((∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2) * kinetic G) := by
  set S : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2 with hS_def
  set w : E3 → ℂ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] u with hw_def
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  have hw : ContDiff ℝ 1 w := (contDiff_mollify hloc φ).of_le (by exact_mod_cast le_top)
  have e : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    intro z
    rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]
  have hpt : ∀ z : E3, ‖fderiv ℝ w z (x - y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖x - y‖ ^ 2) * (S * kinetic G) := by
    intro z
    have h := norm_apply_sq_le (fderiv ℝ w z) (x - y)
    have h1 : ‖fderiv ℝ w z (x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (‖x - y‖ ^ 2) *
        ∑ i : Fin 3, ‖fderiv ℝ w z (EuclideanSpace.single i 1)‖ₑ ^ 2 := by
      simp only [e]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h
    have h2 : ∑ i : Fin 3, ‖fderiv ℝ w z (EuclideanSpace.single i 1)‖ₑ ^ 2 ≤ S * kinetic G := by
      rw [kinetic_eq_sum_lintegral_enorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hw_def, fderiv_mollify_apply hloc (hu.2 i).2 φ z]
      exact enorm_mollify_sq_le φ (hu.2 i).1.aestronglyMeasurable z
    exact h1.trans (by gcongr)
  have hseg := enorm_sub_sq_le_segment hw x (x - y)
  have hxy : x - (x - y) = y := sub_sub_cancel x y
  rw [hxy] at hseg
  calc ‖w x - w y‖ₑ ^ 2 = ‖w y - w x‖ₑ ^ 2 := by rw [enorm_sub_rev]
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ w (x - s • (x - y)) (x - y)‖ₑ ^ 2 := hseg
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖x - y‖ ^ 2) * (S * kinetic G) :=
        lintegral_mono fun s ↦ hpt _
    _ = ENNReal.ofReal (‖x - y‖ ^ 2) * (S * kinetic G) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        norm_num

/-- The uniform bound in real form: under `∫ |u|² ≤ A`,
`|(ρ ⋆ u)(x)| ≤ (∫ ρ² · A)^{1/2}`. -/
theorem norm_mollify_le (φ : ContDiffBump (0 : E3)) {u : E3 → ℂ}
    (hu : AEStronglyMeasurable u volume) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∫⁻ y, ‖u y‖ₑ ^ 2 ≤ ENNReal.ofReal A) (x : E3) :
    ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x‖ ≤
      Real.sqrt ((∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2).toReal * A) := by
  set S : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2 with hS_def
  have hS : S = ENNReal.ofReal S.toReal :=
    (ENNReal.ofReal_toReal (lintegral_normed_sq_ne_top φ)).symm
  have h : ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (S.toReal * A) := by
    calc _ ≤ S * ENNReal.ofReal A := (enorm_mollify_sq_le φ hu x).trans (by gcongr)
      _ = ENNReal.ofReal (S.toReal * A) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hS]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hA0)] at h
  exact Real.le_sqrt_of_sq_le h

/-- The Lipschitz law in real form: under `∫ |G|² ≤ K`,
`|(ρ ⋆ u)(x) - (ρ ⋆ u)(y)| ≤ (∫ ρ² · K)^{1/2} |x - y|`. -/
theorem dist_mollify_le {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G)
    (φ : ContDiffBump (0 : E3)) {K : ℝ} (hK0 : 0 ≤ K) (hK : kinetic G ≤ ENNReal.ofReal K)
    (x y : E3) :
    dist ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x)
        ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) y) ≤
      Real.sqrt ((∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2).toReal * K) * dist x y := by
  set S : ℝ≥0∞ := ∫⁻ t, ENNReal.ofReal (φ.normed volume t) ^ 2 with hS_def
  have hS : S = ENNReal.ofReal S.toReal :=
    (ENNReal.ofReal_toReal (lintegral_normed_sq_ne_top φ)).symm
  have hc : 0 ≤ S.toReal * K := mul_nonneg ENNReal.toReal_nonneg hK0
  have h : ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x -
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖x - y‖ ^ 2 * (S.toReal * K)) := by
    calc _ ≤ ENNReal.ofReal (‖x - y‖ ^ 2) * (S * ENNReal.ofReal K) :=
          (enorm_mollify_sub_sq_le hu φ x y).trans (by gcongr)
      _ = ENNReal.ofReal (‖x - y‖ ^ 2 * (S.toReal * K)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hS]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [dist_eq_norm, dist_eq_norm]
  have h' : ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x -
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) y‖ ^ 2 ≤
      (Real.sqrt (S.toReal * K) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'

end LiebThirringSum
