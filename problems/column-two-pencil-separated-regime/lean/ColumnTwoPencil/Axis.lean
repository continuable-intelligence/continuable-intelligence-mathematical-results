import ColumnTwoPencil.Crossings
import ColumnTwoPencil.Persist

set_option autoImplicit false

/-!
# Zeros near the imaginary-axis crossings

At a crossing `y₀ ≠ 0` (`sin φ(y₀) = 0`, so `Im T_n(iy₀) = 0`) the map
`(x, y) ↦ (Im T_n(x + iy), ε Re T_n(x + iy) − 2xy)` has at `ε = 0` the zero `(0, y₀)` with
derivative matrix `[[Im T', Re T'], [−2y₀, 0]]` at `iy₀`, whose determinant `2y₀ Re T_n'(iy₀)` is
nonzero by `re_derivative_ne_zero`. Persistence (`persist_of_hasDerivAt`) gives a zero of the
member near `(0, y₀)` for every small `ε`.
-/

open Polynomial ComplexConjugate Filter Topology

namespace ColumnTwoPencil

/-- The point `x + iy` of a pair `(x, y)`. -/
noncomputable def toC (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

@[simp] theorem toC_re (p : ℝ × ℝ) : (toC p).re = p.1 := by simp [toC]

@[simp] theorem toC_im (p : ℝ × ℝ) : (toC p).im = p.2 := by simp [toC]

theorem toC_injective : Function.Injective toC := by
  intro p q h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [toC_re, toC_im] at h1 h2
  exact Prod.ext h1 h2

theorem toC_add_smul (p v : ℝ × ℝ) (s : ℝ) : toC (p + s • v) = toC p + (s : ℂ) * toC v := by
  simp only [toC, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

theorem contDiff_toC : ContDiff ℝ 1 toC :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

theorem contDiff_eval_toC (P : ℂ[X]) : ContDiff ℝ 1 (fun p : ℝ × ℝ => P.eval (toC p)) := by
  have h : ContDiff ℂ 1 (fun z : ℂ => P.eval z) := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      (Polynomial.contDiff_aeval (𝕜 := ℂ) P 1)
  exact (h.restrict_scalars ℝ).comp contDiff_toC

theorem hasDerivAt_eval_line (P : ℂ[X]) (p v : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => P.eval (toC (p + s • v))) (P.derivative.eval (toC p) * toC v) 0 := by
  have h : HasDerivAt (fun w : ℂ => P.eval (toC p + w * toC v))
      (P.derivative.eval (toC p) * toC v) ((0 : ℝ) : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => toC p + w * toC v) (toC v) ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (toC v)).const_add (toC p)
    exact (P.hasDerivAt (toC p)).comp_of_eq ((0 : ℝ) : ℂ) h1 (by simp)
  have := h.comp_ofReal
  simpa only [toC_add_smul] using this

/-- The map of the crossing family: `(Im T_n(z), ε Re T_n(z) − 2xy)` at `z = x + iy`. -/
noncomputable def axisMap (n : ℕ) (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (((Tn n).eval (toC q.2)).im, q.1 * ((Tn n).eval (toC q.2)).re - 2 * q.2.1 * q.2.2)

theorem contDiff_axisMap (n : ℕ) : ContDiff ℝ 1 (axisMap n) := by
  have h := (contDiff_eval_toC (Tn n)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  unfold axisMap
  apply ContDiff.prodMk
  · exact Complex.imCLM.contDiff.comp h
  · apply ContDiff.sub
    · exact contDiff_fst.mul (Complex.reCLM.contDiff.comp h)
    · fun_prop

theorem toC_mem_zeroSet_of_axisMap {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) {p : ℝ × ℝ}
    (h : axisMap n (ε, p) = 0) :
    toC p ∈ HarmonicValenceTwo.zeroSet (C (ε : ℂ) * Tn n + qY) qY := by
  rw [mem_zeroSet_iff n hε]
  have h1 : ((Tn n).eval (toC p)).im = 0 := congrArg Prod.fst h
  have h2 : ε * ((Tn n).eval (toC p)).re - 2 * p.1 * p.2 = 0 := congrArg Prod.snd h
  refine ⟨h1, ?_⟩
  rw [toC_re, toC_im]
  linarith

theorem toC_zero_y (y : ℝ) : toC (0, y) = Complex.I * y := by
  simp [toC, mul_comm]

/-- Persistence of the zero `(0, y₀)` at a crossing `y₀ ≠ 0`. -/
theorem axis_persist {n : ℕ} (hn : 1 ≤ n) {y₀ : ℝ} (hy : y₀ ≠ 0)
    (hs : Real.sin (phi n y₀) = 0) :
    ∀ U ∈ 𝓝 ((0 : ℝ), y₀), ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ p ∈ U, axisMap n (ε, p) = 0 := by
  have hz : ((Tn n).eval (toC (0, y₀))).im = 0 := by
    rw [toC_zero_y, im_eval_Tn_I_mul_eq_zero_iff]
    exact hs
  have hre := re_derivative_ne_zero hn hs
  rw [← toC_zero_y] at hre
  refine persist_of_hasDerivAt (contDiff_axisMap n) ?_
    (fun v => (((Tn n).derivative.eval (toC (0, y₀)) * toC v).im, -2 * (v.1 * y₀))) ?_ ?_
  · simp only [axisMap, hz, zero_mul, mul_zero, sub_zero]
    rfl
  · intro v
    have hT := hasDerivAt_eval_line (Tn n) (0, y₀) v
    apply HasDerivAt.prodMk
    · exact hasDerivAt_im_comp hT
    · have h1 : HasDerivAt (fun s : ℝ => ((0, y₀) + s • v : ℝ × ℝ).1) v.1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.1
      have h2 : HasDerivAt (fun s : ℝ => ((0, y₀) + s • v : ℝ × ℝ).2) v.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add y₀
      have h3 := ((h1.const_mul 2).mul h2)
      have h4 := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).mul (hasDerivAt_re_comp hT)).sub h3
      convert h4 using 1
      · funext s
        simp only [Pi.mul_apply, Pi.sub_apply]
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
  · rintro ⟨v1, v2⟩ hv
    have h1 : ((Tn n).derivative.eval (toC (0, y₀)) * toC (v1, v2)).im = 0 :=
      congrArg Prod.fst hv
    have h2 : -2 * (v1 * y₀) = 0 := congrArg Prod.snd hv
    have hv1 : v1 = 0 := by
      have : v1 * y₀ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hy
    subst hv1
    rw [Complex.mul_im, toC_re, toC_im] at h1
    simp only [mul_zero, add_zero] at h1
    have hv2 : v2 = 0 := (mul_eq_zero.mp h1).resolve_left hre
    rw [hv2]
    rfl

end ColumnTwoPencil
