import ColumnTwoPencil.Sanity

set_option autoImplicit false

/-!
# Carrier of the member and the imaginary-axis crossings

Transferred from an earlier file of this project, with the namespace changed to this one and the
duplicated definitions (`Tn`, `qY`, `eval_qY_add_conj`, `natCast_succ_mem_zeroSet`) taken from
`Statement` and `Sanity`.

* `mem_zeroSet_iff`: for real `ε ≠ 0`, `z` is a zero of `εT_n + q + conj q` iff
  `Im T_n(z) = 0` and `ε Re T_n(z) = 2 Re z Im z`.
* `ncard_crossings`: `#{y > 0 : Im T_n(iy) = 0} = (n − 1)/2` for every `n ≥ 1`, by the polar
  form `T_n(iy) = c(y) e^{−iφ(y)}` with `φ(y) = Σ_k arctan(y/(k+1))` strictly increasing.
* `re_derivative_ne_zero`: at every `y` with `sin φ(y) = 0` (the crossings, of both signs)
  `Re T_n'(iy) ≠ 0`; this is `d/dy Im T_n(iy) ≠ 0`, the simplicity of the crossings.
-/

open Polynomial ComplexConjugate Filter Topology

namespace ColumnTwoPencil

/-- The zero set of the member is cut out by `Im T_n = 0` and `ε Re T_n = 2xy`
(real `ε ≠ 0`). -/
theorem mem_zeroSet_iff (n : ℕ) {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    z ∈ HarmonicValenceTwo.zeroSet (C (ε : ℂ) * Tn n + qY) qY ↔
      ((Tn n).eval z).im = 0 ∧ ε * ((Tn n).eval z).re = 2 * z.re * z.im := by
  simp only [HarmonicValenceTwo.zeroSet, Set.mem_ofPred_eq, eval_add, eval_mul, eval_C]
  rw [add_assoc, eval_qY_add_conj, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, add_zero,
    mul_eq_zero, hε, false_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩

/-- The angle `φ(y) = Σ_{k<n} arctan(y/(k+1))`. -/
noncomputable def phi (n : ℕ) (y : ℝ) : ℝ := ∑ k ∈ Finset.range n, Real.arctan (y / ((k : ℝ) + 1))

/-- The modulus with sign `c(y) = ∏_{k<n} (−(k+1)) √(1 + (y/(k+1))²)`. -/
noncomputable def cT (n : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, (-((k : ℝ) + 1) * Real.sqrt (1 + (y / ((k : ℝ) + 1)) ^ 2))

theorem one_sub_mul_I (x : ℝ) :
    (1 : ℂ) - x * Complex.I =
      (Real.sqrt (1 + x ^ 2) : ℂ) * Complex.exp (((-Real.arctan x : ℝ) : ℂ) * Complex.I) := by
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arctan]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    field_simp
    ring
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arctan]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    field_simp
    ring

theorem factor_eq (k : ℕ) (y : ℝ) :
    Complex.I * y - ((k : ℂ) + 1) =
      ((-((k : ℝ) + 1) * Real.sqrt (1 + (y / ((k : ℝ) + 1)) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((-Real.arctan (y / ((k : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkc : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk
  rw [Complex.ofReal_mul, mul_assoc, ← one_sub_mul_I]
  push_cast
  field_simp
  ring

/-- Polar form of `T_n` on the imaginary axis: `T_n(iy) = c(y) e^{−iφ(y)}`. -/
theorem eval_Tn_I_mul (n : ℕ) (y : ℝ) :
    (Tn n).eval (Complex.I * y) =
      ((cT n y : ℝ) : ℂ) * Complex.exp (((-phi n y : ℝ) : ℂ) * Complex.I) := by
  rw [Tn, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [Finset.prod_congr rfl (fun k _ => factor_eq k y), Finset.prod_mul_distrib, ← Complex.exp_sum,
    cT, phi]
  push_cast
  congr 1
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]

theorem cT_ne_zero (n : ℕ) (y : ℝ) : cT n y ≠ 0 := by
  rw [cT, Finset.prod_ne_zero_iff]
  intro k _
  have h1 : -((k : ℝ) + 1) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    linarith
  have h2 : Real.sqrt (1 + (y / ((k : ℝ) + 1)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_ne_zero h1 h2

theorem im_eval_Tn_I_mul (n : ℕ) (y : ℝ) :
    ((Tn n).eval (Complex.I * y)).im = - (cT n y * Real.sin (phi n y)) := by
  rw [eval_Tn_I_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

theorem im_eval_Tn_I_mul_eq_zero_iff (n : ℕ) (y : ℝ) :
    ((Tn n).eval (Complex.I * y)).im = 0 ↔ Real.sin (phi n y) = 0 := by
  rw [im_eval_Tn_I_mul, neg_eq_zero, mul_eq_zero]
  simp [cT_ne_zero]

theorem phi_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (phi n) := by
  intro a b hab
  apply Finset.sum_lt_sum_of_nonempty
  · exact ⟨0, Finset.mem_range.mpr hn⟩
  · intro k _
    apply Real.arctan_strictMono
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact div_lt_div_of_pos_right hab hk

theorem phi_continuous (n : ℕ) : Continuous (phi n) := by
  unfold phi
  fun_prop

theorem phi_zero (n : ℕ) : phi n 0 = 0 := by
  simp [phi]

theorem phi_lt {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : phi n y < n * (Real.pi / 2) := by
  have h : phi n y < ∑ _k ∈ Finset.range n, Real.pi / 2 := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, Finset.mem_range.mpr hn⟩
    · intro k _
      exact Real.arctan_lt_pi_div_two _
  simpa using h

theorem phi_tendsto (n : ℕ) : Tendsto (phi n) atTop (𝓝 (n * (Real.pi / 2))) := by
  have h : Tendsto (fun y => ∑ k ∈ Finset.range n, Real.arctan (y / ((k : ℝ) + 1))) atTop
      (𝓝 (∑ _k ∈ Finset.range n, Real.pi / 2)) := by
    apply tendsto_finsetSum
    intro k _
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hk)
  unfold phi
  simpa using h

/-- The number of crossings of `Im T_n(iy) = 0` with `y > 0` is `(n − 1)/2`, for every
`n ≥ 1`. -/
theorem ncard_crossings {n : ℕ} (hn : 1 ≤ n) :
    {y : ℝ | 0 < y ∧ ((Tn n).eval (Complex.I * y)).im = 0}.ncard = (n - 1) / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : ∀ y : ℝ, 0 < y → ((Tn n).eval (Complex.I * y)).im = 0 →
      ∃ m : ℤ, phi n y = m * Real.pi ∧ 1 ≤ m ∧ 2 * m < n := by
    intro y hy h
    rw [im_eval_Tn_I_mul_eq_zero_iff, Real.sin_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    have h0 : 0 < phi n y := by
      have := phi_strictMono hn hy
      rwa [phi_zero] at this
    have h1 := phi_lt hn y
    refine ⟨m, hm.symm, ?_, ?_⟩
    · have : (0 : ℝ) < m := by
        rw [← hm] at h0
        exact pos_of_mul_pos_left h0 hpi.le
      exact_mod_cast this
    · have h2 : (m : ℝ) * Real.pi < n * (Real.pi / 2) := by rw [hm]; exact h1
      have h3 : (2 * m : ℝ) < n := by nlinarith
      exact_mod_cast h3
  have floor_eq : ∀ m : ℤ, ⌊(m : ℝ) * Real.pi / Real.pi⌋ = m := by
    intro m
    rw [mul_div_assoc, div_self hpi.ne', mul_one, Int.floor_intCast]
  have hcard : (Finset.Icc 1 ((n - 1) / 2)).card = (n - 1) / 2 := by simp
  rw [← hcard, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun y _ => (⌊phi n y / Real.pi⌋).toNat)
  · intro y hy
    obtain ⟨m, hm, h1, h2⟩ := key y hy.1 hy.2
    rw [hm, floor_eq]
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  · intro a b ha hb hab
    obtain ⟨m, hm, h1, h2⟩ := key a ha.1 ha.2
    obtain ⟨m', hm', h1', h2'⟩ := key b hb.1 hb.2
    simp only [hm, hm', floor_eq] at hab
    have hmm : m = m' := by omega
    apply (phi_strictMono hn).injective
    rw [hm, hm', hmm]
  · intro m hm
    simp only [Finset.coe_Icc, Set.mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have h2m : (2 * m : ℝ) < n := by exact_mod_cast (by omega : 2 * m < n)
    have hv0 : 0 < (m : ℝ) * Real.pi := by positivity
    have hv1 : (m : ℝ) * Real.pi < n * (Real.pi / 2) := by nlinarith
    obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp ((phi_tendsto n).eventually (lt_mem_nhds hv1))
    have hY' : (m : ℝ) * Real.pi < phi n (max Y 0) := hY _ (le_max_left _ _)
    obtain ⟨y, hyI, hyv⟩ := intermediate_value_Icc (le_max_right Y 0)
      (phi_continuous n).continuousOn
      (show (m : ℝ) * Real.pi ∈ Set.Icc (phi n 0) (phi n (max Y 0)) from
        ⟨by rw [phi_zero]; exact hv0.le, hY'.le⟩)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [phi_zero] at hyv
      exact hv0.ne hyv
    have hypos : 0 < y := lt_of_le_of_ne hyI.1 (Ne.symm hy0)
    refine ⟨y, ⟨hypos, ?_⟩, ?_⟩
    · rw [im_eval_Tn_I_mul_eq_zero_iff, hyv]
      exact Real.sin_nat_mul_pi m
    · have : ⌊phi n y / Real.pi⌋ = (m : ℤ) := by
        rw [hyv]
        exact_mod_cast floor_eq m
      rw [this]
      simp

theorem phi_neg (n : ℕ) (y : ℝ) : phi n (-y) = -phi n y := by
  simp only [phi, neg_div, Real.arctan_neg, Finset.sum_neg_distrib]

/-- The derivative of `φ`. -/
noncomputable def phiDeriv (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, 1 / (1 + (y / ((k : ℝ) + 1)) ^ 2) * (1 / ((k : ℝ) + 1))

theorem hasDerivAt_phi (n : ℕ) (y : ℝ) : HasDerivAt (phi n) (phiDeriv n y) y := by
  have h : ∀ k ∈ Finset.range n, HasDerivAt (fun y : ℝ => Real.arctan (y / ((k : ℝ) + 1)))
      (1 / (1 + (y / ((k : ℝ) + 1)) ^ 2) * (1 / ((k : ℝ) + 1))) y := by
    intro k _
    have h1 : HasDerivAt (fun y : ℝ => y / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1)) y :=
      (hasDerivAt_id y).div_const _
    exact h1.arctan
  have := HasDerivAt.fun_sum h
  unfold phi phiDeriv
  exact this

theorem phiDeriv_pos {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : 0 < phiDeriv n y := by
  apply Finset.sum_pos
  · intro k _
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    positivity
  · exact ⟨0, Finset.mem_range.mpr hn⟩

/-- `Re T_n(iy)` and `Im T_n(iy)` in polar form: `Im T cos φ + Re T sin φ = 0`. -/
theorem polar_identity (n : ℕ) (y : ℝ) :
    ((Tn n).eval (Complex.I * y)).im * Real.cos (phi n y) +
      ((Tn n).eval (Complex.I * y)).re * Real.sin (phi n y) = 0 := by
  rw [eval_Tn_I_mul, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re, Real.sin_neg, Real.cos_neg]
  ring

theorem re_eval_Tn_I_mul (n : ℕ) (y : ℝ) :
    ((Tn n).eval (Complex.I * y)).re = cT n y * Real.cos (phi n y) := by
  rw [eval_Tn_I_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem hasDerivAt_eval_Tn_I_mul (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (Tn n).eval (Complex.I * y))
      ((Tn n).derivative.eval (Complex.I * y) * Complex.I) y := by
  have h : HasDerivAt (fun w : ℂ => (Tn n).eval (Complex.I * w))
      ((Tn n).derivative.eval (Complex.I * y) * Complex.I) (y : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I (y : ℂ) := by
      simpa using (hasDerivAt_id (y : ℂ)).const_mul Complex.I
    exact ((Tn n).hasDerivAt (Complex.I * y)).comp (y : ℂ) h1
  exact h.comp_ofReal

theorem hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {y : ℝ} (h : HasDerivAt f f' y) :
    HasDerivAt (fun y => (f y).re) f'.re y :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h

theorem hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {y : ℝ} (h : HasDerivAt f f' y) :
    HasDerivAt (fun y => (f y).im) f'.im y :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h

/-- At a crossing (`sin φ(y) = 0`) the derivative `Re T_n'(iy) = d/dy Im T_n(iy)` does not
vanish; it equals `−Re T_n(iy) φ'(y)` with `Re T_n(iy) = ±c(y) ≠ 0`. -/
theorem re_derivative_eq {n : ℕ} {y : ℝ} (hs : Real.sin (phi n y) = 0) :
    ((Tn n).derivative.eval (Complex.I * y)).re =
      -((Tn n).eval (Complex.I * y)).re * phiDeriv n y := by
  set a : ℝ → ℝ := fun y => ((Tn n).eval (Complex.I * y)).re with ha
  set b : ℝ → ℝ := fun y => ((Tn n).eval (Complex.I * y)).im with hb
  have hT := hasDerivAt_eval_Tn_I_mul n y
  have hA := hasDerivAt_re_comp hT
  have hB := hasDerivAt_im_comp hT
  have hφ := hasDerivAt_phi n y
  have hsum : HasDerivAt (fun y => b y * Real.cos (phi n y) + a y * Real.sin (phi n y))
      (((Tn n).derivative.eval (Complex.I * y) * Complex.I).im * Real.cos (phi n y) +
        b y * (-Real.sin (phi n y) * phiDeriv n y) +
        (((Tn n).derivative.eval (Complex.I * y) * Complex.I).re * Real.sin (phi n y) +
          a y * (Real.cos (phi n y) * phiDeriv n y))) y :=
    (hB.mul hφ.cos).add (hA.mul hφ.sin)
  have hzero : HasDerivAt (fun y => b y * Real.cos (phi n y) + a y * Real.sin (phi n y)) 0 y := by
    have : (fun y => b y * Real.cos (phi n y) + a y * Real.sin (phi n y)) = fun _ => 0 := by
      funext y
      exact polar_identity n y
    rw [this]
    exact hasDerivAt_const y 0
  have huniq := hsum.unique hzero
  have hc2 : Real.cos (phi n y) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (phi n y)
    rw [hs] at this
    linarith
  rw [hs, Complex.mul_I_im] at huniq
  have key : (((Tn n).derivative.eval (Complex.I * y)).re + a y * phiDeriv n y) *
      Real.cos (phi n y) = 0 := by linarith
  have hcos : Real.cos (phi n y) ≠ 0 := by
    intro h
    rw [h] at hc2
    norm_num at hc2
  have := (mul_eq_zero.mp key).resolve_right hcos
  simp only [ha] at this
  linarith

theorem re_eval_Tn_ne_zero_of_sin {n : ℕ} {y : ℝ} (hs : Real.sin (phi n y) = 0) :
    ((Tn n).eval (Complex.I * y)).re ≠ 0 := by
  rw [re_eval_Tn_I_mul]
  have hc2 : Real.cos (phi n y) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (phi n y)
    rw [hs] at this
    linarith
  have hcos : Real.cos (phi n y) ≠ 0 := by
    intro h
    rw [h] at hc2
    norm_num at hc2
  exact mul_ne_zero (cT_ne_zero n y) hcos

/-- Simplicity of the crossings: `Re T_n'(iy) ≠ 0` wherever `sin φ(y) = 0`. -/
theorem re_derivative_ne_zero {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hs : Real.sin (phi n y) = 0) :
    ((Tn n).derivative.eval (Complex.I * y)).re ≠ 0 := by
  rw [re_derivative_eq hs]
  exact mul_ne_zero (neg_ne_zero.mpr (re_eval_Tn_ne_zero_of_sin hs)) (phiDeriv_pos hn y).ne'

end ColumnTwoPencil
