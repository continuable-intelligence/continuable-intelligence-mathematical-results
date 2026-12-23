import LiebThirringPair.Mixing

set_option autoImplicit false

/-!
# Real and imaginary parts of a function in `H¹(ℝ³)`

For `u ∈ H¹(ℝ³)` with weak gradient `G`, the conjugate `ū` has weak gradient `Ḡ`, and the
real and imaginary parts `Re u`, `Im u` (as complex-valued functions) have weak gradients `Re G`,
`Im G`. Pointwise `|u|² = (Re u)² + (Im u)²`, and the kinetic energy splits:
`∫ |∇u|² = ∫ |∇ Re u|² + ∫ |∇ Im u|²`. This is the first step of the reduction of the kinetic
inequality for orthonormal families to real-valued families.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace LiebThirringPair

/-- The weak partial derivative of the conjugate is the conjugate of the weak partial derivative. -/
theorem isWeakPartialDeriv_conj {u g : E3 → ℂ} {i : Fin 3} (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x ↦ conj (u x)) (fun x ↦ conj (g x)) i := by
  intro φ hφ hφc
  set ψ : E3 → ℂ := fun x ↦ conj (φ x) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := Complex.conjCLE.contDiff.comp hφ
  have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
  have hd : ∀ x, fderiv ℝ ψ x (EuclideanSpace.single i 1)
      = conj (fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
    intro x
    have : ψ = Complex.conjCLE ∘ φ := rfl
    rw [this, Complex.conjCLE.comp_fderiv]
    rfl
  have key := h ψ hψ hψc
  simp_rw [hd] at key
  have e1 : ∫ x, conj (u x) * fderiv ℝ φ x (EuclideanSpace.single i 1)
      = conj (∫ x, u x * conj (fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
    rw [← integral_conj]
    congr 1
    funext x
    simp
  have e2 : ∫ x, conj (g x) * φ x = conj (∫ x, g x * ψ x) := by
    rw [← integral_conj]
    congr 1
    funext x
    simp [hψdef]
  rw [e1, e2, key, map_neg]

theorem memLp_conj {u : E3 → ℂ} (hu : MemLp u 2) : MemLp (fun x ↦ conj (u x)) 2 :=
  hu.star

/-- The real part `Re u` (as a complex-valued function) has weak gradient `Re G`. -/
theorem isWeakPartialDeriv_re {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2) (hg : MemLp g 2)
    (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x ↦ ((u x).re : ℂ)) (fun x ↦ ((g x).re : ℂ)) i := by
  have hs := isWeakPartialDeriv_sum (N := 2) ![1 / 2, 1 / 2]
    (u := ![u, fun x ↦ conj (u x)]) (g := ![g, fun x ↦ conj (g x)]) (i := i)
    (fun k ↦ by fin_cases k <;> simp [hu, memLp_conj hu])
    (fun k ↦ by fin_cases k <;> simp [hg, memLp_conj hg])
    (fun k ↦ by fin_cases k <;> simp [h, isWeakPartialDeriv_conj h])
  have e1 : (fun x ↦ ((u x).re : ℂ)) = fun x ↦ ∑ k, ![(1 / 2 : ℂ), 1 / 2] k *
      (![u, fun x ↦ conj (u x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.re_eq_add_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : (fun x ↦ ((g x).re : ℂ)) = fun x ↦ ∑ k, ![(1 / 2 : ℂ), 1 / 2] k *
      (![g, fun x ↦ conj (g x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.re_eq_add_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e1, e2]
  exact hs

/-- The imaginary part `Im u` (as a complex-valued function) has weak gradient `Im G`. -/
theorem isWeakPartialDeriv_im {u g : E3 → ℂ} {i : Fin 3} (hu : MemLp u 2) (hg : MemLp g 2)
    (h : IsWeakPartialDeriv u g i) :
    IsWeakPartialDeriv (fun x ↦ ((u x).im : ℂ)) (fun x ↦ ((g x).im : ℂ)) i := by
  have hs := isWeakPartialDeriv_sum (N := 2) ![1 / (2 * Complex.I), -(1 / (2 * Complex.I))]
    (u := ![u, fun x ↦ conj (u x)]) (g := ![g, fun x ↦ conj (g x)]) (i := i)
    (fun k ↦ by fin_cases k <;> simp [hu, memLp_conj hu])
    (fun k ↦ by fin_cases k <;> simp [hg, memLp_conj hg])
    (fun k ↦ by fin_cases k <;> simp [h, isWeakPartialDeriv_conj h])
  have e1 : (fun x ↦ ((u x).im : ℂ)) = fun x ↦ ∑ k, ![1 / (2 * Complex.I),
      -(1 / (2 * Complex.I))] k * (![u, fun x ↦ conj (u x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.im_eq_sub_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : (fun x ↦ ((g x).im : ℂ)) = fun x ↦ ∑ k, ![1 / (2 * Complex.I),
      -(1 / (2 * Complex.I))] k * (![g, fun x ↦ conj (g x)] : Fin 2 → E3 → ℂ) k x := by
    funext x
    rw [Complex.im_eq_sub_conj, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e1, e2]
  exact hs

theorem memLp_re {u : E3 → ℂ} (hu : MemLp u 2) : MemLp (fun x ↦ ((u x).re : ℂ)) 2 :=
  (hu.re).ofReal

theorem memLp_im {u : E3 → ℂ} (hu : MemLp u 2) : MemLp (fun x ↦ ((u x).im : ℂ)) 2 :=
  (hu.im).ofReal

/-- The real part of a function in `H¹(ℝ³)` is in `H¹(ℝ³)` with the real part of the
gradient. -/
theorem isH1_re {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH1WithGradient u G) :
    IsH1WithGradient (fun x ↦ ((u x).re : ℂ)) (fun i x ↦ ((G i x).re : ℂ)) :=
  ⟨memLp_re h.1, fun i ↦ ⟨memLp_re (h.2 i).1, isWeakPartialDeriv_re h.1 (h.2 i).1 (h.2 i).2⟩⟩

/-- The imaginary part of a function in `H¹(ℝ³)` is in `H¹(ℝ³)` with the imaginary part of the
gradient. -/
theorem isH1_im {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH1WithGradient u G) :
    IsH1WithGradient (fun x ↦ ((u x).im : ℂ)) (fun i x ↦ ((G i x).im : ℂ)) :=
  ⟨memLp_im h.1, fun i ↦ ⟨memLp_im (h.2 i).1, isWeakPartialDeriv_im h.1 (h.2 i).1 (h.2 i).2⟩⟩

/-- Pointwise `|z|² = (Re z)² + (Im z)²`, written with the complex-valued parts. -/
theorem norm_sq_re_add_im (z : ℂ) : ‖z‖ ^ 2 = ‖(z.re : ℂ)‖ ^ 2 + ‖(z.im : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Complex.normSq_apply]
  ring

/-- The kinetic energy splits into the kinetic energies of the real and imaginary parts. -/
theorem kinetic_re_add_im {G : Fin 3 → E3 → ℂ} (hG : ∀ i, MemLp (G i) 2) :
    kinetic G = kinetic (fun i x ↦ ((G i x).re : ℂ)) + kinetic (fun i x ↦ ((G i x).im : ℂ)) := by
  unfold kinetic
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have meas : AEMeasurable (fun x ↦ ENNReal.ofReal (‖((G i x).re : ℂ)‖ ^ 2)) :=
    ((memLp_re (hG i)).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' meas]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), norm_sq_re_add_im]

/-- The density of a family is the sum of the densities of its real and imaginary parts. -/
theorem density_re_add_im {N : ℕ} (u : Fin N → E3 → ℂ) (x : E3) :
    density u x = density (fun j y ↦ ((u j y).re : ℂ)) x
      + density (fun j y ↦ ((u j y).im : ℂ)) x := by
  unfold density
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ norm_sq_re_add_im (u j x)

end LiebThirringPair
