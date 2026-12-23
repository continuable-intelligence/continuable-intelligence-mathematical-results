import LiebThirringPair.StampacchiaSplit
import LiebThirringPair.RealReduction

/-!
# Kato's identity for `|Re u|` and the case `N = 1` on nonnegative functions

Kato's identity is the opening step of the case `N = 1`, which every proof of the kinetic energy
inequality for all `N` contains.

* `isWeakPartialDeriv_add`: weak partial derivatives add (`L²` functions, `C_c^∞` tests).
* `isH1_absRe`: for `u ∈ H¹(ℝ³)` with weak gradient `G`, `|Re u| = u⁺ + u⁻ ∈ H¹(ℝ³)` with
  weak gradient `(1_{Re u > 0} - 1_{Re u < 0}) · Re G`.
* `kinetic_absRe`: for a real gradient, `∫ |∇ |Re u||² = ∫ |∇u|²`.
* `kineticInequality_one_iff_nonneg`: the case `N = 1` is equivalent to its restriction to
  nonnegative real functions with real gradients.
-/

open MeasureTheory Filter

namespace LiebThirringPair

/-- Weak partial derivatives add: for `u, v, g, h ∈ L²(ℝ³)`, `∂_i u = g` and `∂_i v = h`
weakly give `∂_i (u + v) = g + h` weakly. -/
theorem isWeakPartialDeriv_add {u v g h : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (h1 : IsWeakPartialDeriv u g i) (h2 : IsWeakPartialDeriv v h i) :
    IsWeakPartialDeriv (fun x => u x + v x) (fun x => g x + h x) i := by
  intro ψ hψd hψc
  have hχc : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    (hψd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    (hψc.fderiv ℝ).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
      (by simp)
  have hχL : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) 2 volume :=
    hχc.memLp_of_hasCompactSupport hχs
  have hψL : MemLp ψ 2 volume := hψd.continuous.memLp_of_hasCompactSupport hψc
  have hint : ∀ {a b : E3 → ℂ}, MemLp a 2 volume → MemLp b 2 volume →
      Integrable (fun x => a x * b x) volume := fun ha hb =>
    (integrable_norm_mul_norm ha hb).mono' (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
      (Eventually.of_forall fun x => (norm_mul _ _).le)
  simp only [add_mul]
  rw [integral_add (hint hu hχL) (hint hv hχL), integral_add (hint hg hψL) (hint hh hψL),
    h1 ψ hψd hψc, h2 ψ hψd hψc, neg_add]

/-- **Kato.** For `u ∈ H¹(ℝ³)` with weak gradient `G`, `|Re u| ∈ H¹(ℝ³)` with weak gradient
`(1_{Re u > 0} - 1_{Re u < 0}) · Re G`. -/
theorem isH1_absRe {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradient (fun x => ((|(u x).re| : ℝ) : ℂ))
      (fun i x => ((((if 0 < (u x).re then 1 else 0) - (if (u x).re < 0 then 1 else 0)) *
        (G i x).re : ℝ) : ℂ)) := by
  have hp := isH1_posPart hu
  have hn := isH1_negPart hu
  have key : IsH1WithGradient
      (fun x => ((max (u x).re 0 : ℝ) : ℂ) + ((max (-(u x).re) 0 : ℝ) : ℂ))
      (fun i x => ((((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) +
        (((-((if (u x).re < 0 then 1 else 0) * (G i x).re)) : ℝ) : ℂ)) :=
    ⟨hp.1.add hn.1, fun i => ⟨(hp.2 i).1.add (hn.2 i).1,
      isWeakPartialDeriv_add hp.1 hn.1 (hp.2 i).1 (hn.2 i).1 (hp.2 i).2 (hn.2 i).2⟩⟩
  have hfun : (fun x => ((|(u x).re| : ℝ) : ℂ)) =
      fun x => ((max (u x).re 0 : ℝ) : ℂ) + ((max (-(u x).re) 0 : ℝ) : ℂ) := by
    funext x
    rw [← Complex.ofReal_add]
    congr 1
    rcases le_total 0 (u x).re with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_add]
  have hgrad : (fun i x => ((((if 0 < (u x).re then 1 else 0) -
        (if (u x).re < 0 then 1 else 0)) * (G i x).re : ℝ) : ℂ)) =
      fun i x => ((((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)) +
        (((-((if (u x).re < 0 then 1 else 0) * (G i x).re)) : ℝ) : ℂ) := by
    funext i x
    rw [← Complex.ofReal_add]
    congr 1
    ring
  rw [hfun, hgrad]
  exact key

/-- **Kato, kinetic energy.** For `u ∈ H¹(ℝ³)` with a real weak gradient `G`, the gradient
of `|Re u|` from `isH1_absRe` has the kinetic energy of `G`. -/
theorem kinetic_absRe {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G)
    (hG : ∀ i x, (G i x).im = 0) :
    kinetic (fun i x => ((((if 0 < (u x).re then 1 else 0) - (if (u x).re < 0 then 1 else 0)) *
        (G i x).re : ℝ) : ℂ)) = kinetic G := by
  rw [kinetic_eq_posPart_add_negPart hu hG]
  unfold kinetic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal
      (‖(((if 0 < (u x).re then 1 else 0) * (G i x).re : ℝ) : ℂ)‖ ^ 2)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((isH1_posPart hu).2 i).1.aestronglyMeasurable.norm.aemeasurable.pow_const 2))
  rw [← lintegral_add_left' hmeas]
  refine lintegral_congr fun x => ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  rcases lt_trichotomy (u x).re 0 with ha | ha | ha
  · rw [if_neg (not_lt.2 ha.le), if_pos ha]
    ring
  · rw [ha, if_neg (lt_irrefl 0)]
    ring
  · rw [if_pos ha, if_neg (not_lt.2 ha.le)]
    ring

/-- The case `N = 1` on nonnegative real functions with real gradients:
`K₃^cl ∫ u^{10/3} ≤ ∫ |∇u|²` for `u ≥ 0` real, `∫ u² = 1`. -/
def KineticInequalityOneNonneg : Prop :=
  ∀ (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ), (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re) →
    (∀ i x, (G i x).im = 0) → IsH1WithGradient u G → l2Inner u u = 1 →
      ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((‖u x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤ kinetic G

/-- `conj z * z = Re z * Re z` for a real complex number `z`. -/
theorem conj_mul_self_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    starRingEnd ℂ z * z = ((z.re * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [hz]

/-- **The case `N = 1` on nonnegative functions.** The kinetic energy inequality for one normalised
function is equivalent to its restriction to nonnegative real functions with real gradients
(real reduction, then `|Re u|` by Kato's identity). -/
theorem kineticInequality_one_iff_nonneg : KineticInequality 1 ↔ KineticInequalityOneNonneg := by
  constructor
  · intro hK u G _ _ hH hn
    have hO : IsOrthonormalFamily (fun _ : Fin 1 => u) := fun j k => by
      rw [Subsingleton.elim j k, if_pos rfl]
      exact hn
    have h := hK (fun _ => u) (fun _ => G) (fun _ => hH) hO
    have hd : ∀ x, density (fun _ : Fin 1 => u) x = ‖u x‖ ^ 2 := fun x => by
      simp only [density, Fin.sum_univ_one]
    calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((‖u x‖ ^ 2) ^ ((5 : ℝ) / 3))
        = ENNReal.ofReal Kcl3 *
            ∫⁻ x, ENNReal.ofReal (density (fun _ : Fin 1 => u) x ^ ((5 : ℝ) / 3)) := by
          congr 1
          refine lintegral_congr fun x => ?_
          rw [hd x]
      _ ≤ ∑ _j : Fin 1, kinetic G := h
      _ = kinetic G := Fin.sum_univ_one _
  · intro h
    rw [kineticInequality_iff_real]
    intro u G hre hGre hH hO
    have hn : l2Inner (fun x => ((|(u 0 x).re| : ℝ) : ℂ))
        (fun x => ((|(u 0 x).re| : ℝ) : ℂ)) = 1 := by
      have h1 := hO 0 0
      rw [if_pos rfl] at h1
      rw [← h1]
      unfold l2Inner
      congr 1
      funext x
      rw [conj_mul_self_of_im_eq_zero (by simp), conj_mul_self_of_im_eq_zero (hre 0 x),
        Complex.ofReal_re, abs_mul_abs_self]
    have key := h (fun x => ((|(u 0 x).re| : ℝ) : ℂ)) _
      (fun x => ⟨by simp, by simp⟩) (fun i x => by simp) (isH1_absRe (hH 0)) hn
    have hd : ∀ x, density u x = ‖(((|(u 0 x).re| : ℝ)) : ℂ)‖ ^ 2 := fun x => by
      simp only [density, Fin.sum_univ_one]
      rw [Complex.sq_norm, Complex.normSq_apply, hre 0 x, Complex.norm_real, Real.norm_eq_abs,
        abs_abs, sq_abs]
      ring
    calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
        = ENNReal.ofReal Kcl3 *
            ∫⁻ x, ENNReal.ofReal ((‖(((|(u 0 x).re| : ℝ)) : ℂ)‖ ^ 2) ^ ((5 : ℝ) / 3)) := by
          congr 1
          refine lintegral_congr fun x => ?_
          rw [hd x]
      _ ≤ _ := key
      _ = kinetic (G 0) := kinetic_absRe (hH 0) (hGre 0)
      _ = ∑ j : Fin 1, kinetic (G j) := (Fin.sum_univ_one fun j => kinetic (G j)).symm

end LiebThirringPair
