import ColumnTwoPencil.Axis

set_option autoImplicit false

/-!
# The far zeros: persistence

Put `ε = τ^(n−2)` and `z = w/τ`, `w = u + iv`. Then
`τ² (εT_n(z) − 2 Re z Im z) = ∏_k (w − (k+1)τ) − 2uv =: farC n τ w`, a polynomial in
`(τ, u, v)` whose value at `τ = 0` is `w^n − 2uv`. Every zero `w₀ ≠ 0` of `w^n = 2uv` is
nondegenerate for `n ≥ 3`: if `n w₀^(n−1) ω = t` with `t = 2 Im(w₀ ω)` real, then
`ω = t w₀ / (n w₀^n)` and `t = 2t/n`, so `t = 0` and `ω = 0`. Persistence in `τ` gives a zero of
`farC n τ` near `w₀` for small `τ`, hence a zero `w/τ` of the member at `ε = τ^(n−2)`.
-/

open Polynomial ComplexConjugate Filter Topology

namespace ColumnTwoPencil

/-- `∏_k (w − (k+1)τ) − 2 Re w Im w`. -/
noncomputable def farC (n : ℕ) (τ : ℝ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, (w - ((k : ℂ) + 1) * (τ : ℂ)) - ((2 * w.re * w.im : ℝ) : ℂ)

/-- The far map as a pair of reals. -/
noncomputable def farMap (n : ℕ) (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  ((farC n q.1 (toC q.2)).re, (farC n q.1 (toC q.2)).im)

theorem contDiff_farMap (n : ℕ) : ContDiff ℝ 1 (farMap n) := by
  have hw : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) => toC q.2) := contDiff_toC.comp contDiff_snd
  have hτ : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) => (q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hprod : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) =>
      ∏ k ∈ Finset.range n, (toC q.2 - ((k : ℂ) + 1) * (q.1 : ℂ))) :=
    contDiff_prod fun k _ => hw.sub (contDiff_const.mul hτ)
  have hreal : ContDiff ℝ 1
      (fun q : ℝ × (ℝ × ℝ) => (((2 * (toC q.2).re * (toC q.2).im : ℝ)) : ℂ)) := by
    simp only [toC_re, toC_im]
    exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).mul (contDiff_snd.comp contDiff_snd))
  have hC : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) => farC n q.1 (toC q.2)) := hprod.sub hreal
  exact (Complex.reCLM.contDiff.comp hC).prodMk (Complex.imCLM.contDiff.comp hC)

theorem farC_zero (n : ℕ) (w : ℂ) : farC n 0 w = w ^ n - ((2 * w.re * w.im : ℝ) : ℂ) := by
  simp [farC]

/-- A zero of the far map at `τ > 0` gives the zero `w/τ` of the member at `ε = τ^(n−2)`. -/
theorem div_mem_zeroSet_of_farMap {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) {p : ℝ × ℝ}
    (h : farMap n (τ, p) = 0) :
    toC p / (τ : ℂ) ∈
      HarmonicValenceTwo.zeroSet (C ((τ ^ (n - 2) : ℝ) : ℂ) * Tn n + qY) qY := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hC : farC n τ (toC p) = 0 := by
    apply Complex.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  set w := toC p with hw
  set z := w / (τ : ℂ) with hz
  have hwz : w = (τ : ℂ) * z := by rw [hz]; field_simp
  simp only [HarmonicValenceTwo.zeroSet, Set.mem_ofPred_eq, eval_add, eval_mul, eval_C]
  rw [add_assoc, eval_qY_add_conj]
  have hprod : ∏ k ∈ Finset.range n, (w - ((k : ℂ) + 1) * (τ : ℂ)) =
      (τ : ℂ) ^ n * (Tn n).eval z := by
    rw [Tn, eval_prod, show (τ : ℂ) ^ n = ∏ _k ∈ Finset.range n, (τ : ℂ) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [eval_sub, eval_X, eval_C]
    rw [hwz]
    ring
  have hre : z.re = w.re / τ := by rw [hz, Complex.div_ofReal_re]
  have him : z.im = w.im / τ := by rw [hz, Complex.div_ofReal_im]
  rw [farC, hprod] at hC
  have hpow : (τ : ℂ) ^ n = (τ : ℂ) ^ (n - 2) * (τ : ℂ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hre, him]
  have hτ2 : (τ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hτc
  apply mul_left_cancel₀ hτ2
  rw [mul_zero, ← hC, hpow]
  push_cast
  field_simp
  ring

/-- Nondegeneracy and persistence: every zero `w₀ ≠ 0` of `w^n = 2 Re w Im w` (`n ≥ 3`)
persists for small `τ`. -/
theorem far_persist {n : ℕ} (hn : 3 ≤ n) {p₀ : ℝ × ℝ} (hw0 : toC p₀ ≠ 0)
    (hzero : toC p₀ ^ n = ((2 * p₀.1 * p₀.2 : ℝ) : ℂ)) :
    ∀ U ∈ 𝓝 p₀, ∀ᶠ τ in 𝓝 (0 : ℝ), ∃ p ∈ U, farMap n (τ, p) = 0 := by
  set w₀ := toC p₀ with hw₀
  set A : ℂ := (n : ℂ) * w₀ ^ (n - 1) with hA
  refine persist_of_hasDerivAt (contDiff_farMap n) ?_
    (fun v => ((A * toC v - ((2 * (v.1 * p₀.2 + p₀.1 * v.2) : ℝ) : ℂ)).re,
      (A * toC v - ((2 * (v.1 * p₀.2 + p₀.1 * v.2) : ℝ) : ℂ)).im)) ?_ ?_
  · simp only [farMap, farC_zero, toC_re, toC_im]
    rw [← hw₀, hzero, sub_self]
    rfl
  · intro v
    have hline : (fun s : ℝ => farMap n (0, p₀ + s • v)) = fun s : ℝ =>
        (((X ^ n : ℂ[X]).eval (toC (p₀ + s • v)) -
            ((2 * (p₀.1 + s * v.1) * (p₀.2 + s * v.2) : ℝ) : ℂ)).re,
          ((X ^ n : ℂ[X]).eval (toC (p₀ + s • v)) -
            ((2 * (p₀.1 + s * v.1) * (p₀.2 + s * v.2) : ℝ) : ℂ)).im) := by
      funext s
      simp [farMap, farC_zero]
    rw [hline]
    have hP := hasDerivAt_eval_line (X ^ n : ℂ[X]) p₀ v
    have h1 : HasDerivAt (fun s : ℝ => p₀.1 + s * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p₀.1
    have h2 : HasDerivAt (fun s : ℝ => p₀.2 + s * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p₀.2
    have hR : HasDerivAt (fun s : ℝ => ((2 * (p₀.1 + s * v.1) * (p₀.2 + s * v.2) : ℝ) : ℂ))
        (((2 * (v.1 * p₀.2 + p₀.1 * v.2) : ℝ) : ℂ)) 0 := by
      have h3 := ((h1.const_mul 2).fun_mul h2).ofReal_comp
      refine h3.congr_deriv ?_
      push_cast
      ring
    have hD := hP.sub hR
    have hA' : (X ^ n : ℂ[X]).derivative.eval (toC p₀) = A := by
      rw [hA, hw₀, derivative_X_pow]
      simp
    rw [hA'] at hD
    exact (hasDerivAt_re_comp hD).prodMk (hasDerivAt_im_comp hD)
  · rintro v hv
    set t : ℝ := 2 * (v.1 * p₀.2 + p₀.1 * v.2) with ht
    set ω := toC v with hω
    have hAω : A * ω = (t : ℂ) := by
      apply Complex.ext
      · have := congrArg Prod.fst hv
        simp only at this
        rw [Complex.sub_re, Complex.ofReal_re] at this
        rw [Complex.ofReal_re]
        simpa [sub_eq_zero] using this
      · have := congrArg Prod.snd hv
        simp only at this
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
        rw [Complex.ofReal_im]
        simpa using this
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    set m : ℝ := 2 * p₀.1 * p₀.2 with hm
    have hm0 : (m : ℂ) ≠ 0 := by
      rw [← hzero]
      exact pow_ne_zero n hw0
    -- multiply `A ω = t` by `w₀`: `n m ω = t w₀`
    have hω' : ω = (t : ℂ) * w₀ / ((n : ℂ) * m) := by
      have hpow : w₀ * w₀ ^ (n - 1) = w₀ ^ n := by
        rw [← pow_succ']
        congr 1
        omega
      have : (n : ℂ) * m * ω = t * w₀ := by
        rw [← hzero, ← hpow, ← hAω, hA]
        ring
      field_simp
      linear_combination this
    have ht_im : t = 2 * (w₀ * ω).im := by
      rw [ht, Complex.mul_im, hw₀, hω, toC_re, toC_im, toC_re, toC_im]
      ring
    have hw2 : (w₀ ^ 2).im = m := by
      rw [hw₀, pow_two, Complex.mul_im, toC_re, toC_im, hm]
      ring
    have hmr : m ≠ 0 := by exact_mod_cast hm0
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have e1 : w₀ * ω = (((t / (n * m)) : ℝ) : ℂ) * w₀ ^ 2 := by
      rw [hω']
      push_cast
      field_simp
    have key : t * (n : ℝ) = 2 * t := by
      have h := ht_im
      rw [e1, Complex.im_ofReal_mul, hw2] at h
      have e : t / (n * m) * m = t / n := by field_simp
      rw [e] at h
      field_simp at h
      linarith
    have ht0 : t = 0 := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : t * ((n : ℝ) - 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    have hω0 : ω = 0 := by
      rw [hω', ht0]
      simp
    have := toC_injective (hω0.trans (by simp [toC] : (0 : ℂ) = toC 0))
    exact this

end ColumnTwoPencil
