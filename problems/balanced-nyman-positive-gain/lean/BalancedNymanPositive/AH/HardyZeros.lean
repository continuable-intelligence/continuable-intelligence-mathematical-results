import Mathlib

/-!
# Hardy's theorem (1914) in the kernel: infinitely many zeros of `ζ` on the critical line

Assembled from parts of an earlier formalization by the authors (`import Mathlib` dropped):
* the functional equation on the critical line, Hardy's `Z` and the first step of Hardy's proof
  `exists_zero_critS_of_sign_change` (a sign change of `Z` is a zero of `ζ` on the line);
* theta at the cusp `-1`;
* Hardy's kernel on the strip;
* Riemann's formula on the line;
* Gaussian regularization, contour shift and limit;
* the moment engine with finite differences, and the theorem.
Main theorems: `ABT.FE.Hardy.hardyZ_sign_change`, `ABT.FE.Hardy.hardy_zeros_unbounded`,
`ABT.FE.Hardy.hardy_infinitely_many_zeros`, `ABT.FE.Hardy.hardy_infinitely_many_zeros_on_line`.

-/

open Complex Filter Topology MeasureTheory Set Asymptotics

/-!
## The functional equation on the critical line (Hardy's picture)

On the critical line `s = 1/2 + iτ` the functional
equation `Λ(1 - s) = Λ(s)` (mathlib `completedRiemannZeta_one_sub`) and the conjugation symmetry
(mathlib `riemannZeta_conj`, `Complex.Gamma_conj`) make `Λ(1/2 + iτ)` real. Hence

    ζ(1/2 + iτ) = Z(τ) · e^{-iϑ(τ)},   Z(τ) = Λ(1/2 + iτ) / |Γ_ℝ(1/2 + iτ)| ∈ ℝ,
    e^{-iϑ(τ)} = conj Γ_ℝ(1/2 + iτ) / |Γ_ℝ(1/2 + iτ)|,   ϑ(τ) = arg Γ_ℝ(1/2 + iτ),

with `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`, so `ϑ(τ) ≡ arg Γ(1/4 + iτ/2) - (τ/2) log π (mod 2π)` (the
Riemann-Siegel theta function) and `Z` is Hardy's function.

Main theorems (no premise): `Lambda_critS_im` (Λ real on the line), `riemannZeta_critS`
(`ζ = Z · e^{-iϑ}`), `phaseU_eq` (`e^{-iϑ}` in polar form), `norm_riemannZeta_critS`,
`continuous_hardyZ`, `exists_zero_critS_of_sign_change` (first step of Hardy's proof: a sign
change of `Z` is a zero of `ζ` on the line), `re_Gammaℝ_mul_deriv_zeta` and `residue_phase` (at
every zero `ρ` on the line, `Γ_ℝ(ρ) ζ'(ρ) ∈ iℝ`, so `Res_ρ (1/ζ) = 1/ζ'(ρ) ∈ i Γ_ℝ(ρ) ℝ`), and the
pointwise phase carrier `phase_carrier_le` (`(Im(e^{-iϑ}P))²/|P|² ≤ |1 - ζ P|²` for every `P`) with
its sharpness `phase_carrier_sharp`; `Lambda_critS_eq` (`Λ = |Γ_ℝ| Z` on the line) and
`deriv_zeta_one_sub_of_zero` (`ζ'(1 - ρ) = -χ̃(ρ) ζ'(ρ)` at every zero with `Re ρ > 0`).
-/

namespace ABT.FE

open Complex
open scoped ComplexConjugate

/-- `Γ_ℝ(conj s) = conj Γ_ℝ(s)` for every `s`. -/
theorem Gammaℝ_conj (s : ℂ) : Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  have h2c : conj (2 : ℂ) = 2 := by simpa using Complex.conj_ofReal 2
  have h1 : -conj s / 2 = conj (-s / 2) := by simp [map_div₀, h2c]
  have h2 : conj s / 2 = conj (s / 2) := by simp [map_div₀, h2c]
  have hπ : ((Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne
  rw [h1, h2, Complex.cpow_conj _ _ hπ, Complex.conj_ofReal, Complex.Gamma_conj]

/-- `Λ(s) = Γ_ℝ(s) ζ(s)` on `Re s > 0`. -/
theorem Lambda_eq_Gammaℝ_mul {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hs)]

/-- `Λ(conj s) = conj Λ(s)` on `Re s > 0`. -/
theorem Lambda_conj {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hs' : 0 < (conj s).re := by simpa using hs
  rw [Lambda_eq_Gammaℝ_mul hs', Lambda_eq_Gammaℝ_mul hs, Gammaℝ_conj, riemannZeta_conj, map_mul]

/-- The critical line `τ ↦ 1/2 + iτ`. -/
noncomputable def critS (τ : ℝ) : ℂ := 1 / 2 + (τ : ℂ) * Complex.I

theorem critS_re (τ : ℝ) : (critS τ).re = 1 / 2 := by simp [critS]

theorem critS_im (τ : ℝ) : (critS τ).im = τ := by simp [critS]

theorem critS_re_pos (τ : ℝ) : 0 < (critS τ).re := by rw [critS_re]; norm_num

theorem one_sub_critS (τ : ℝ) : 1 - critS τ = conj (critS τ) := by
  apply Complex.ext <;> simp [critS]
  norm_num

theorem critS_ne_zero (τ : ℝ) : critS τ ≠ 0 := by
  intro h; have := congrArg Complex.re h; rw [critS_re] at this; norm_num at this

theorem critS_ne_one (τ : ℝ) : critS τ ≠ 1 := by
  intro h; have := congrArg Complex.re h; rw [critS_re] at this; norm_num at this

theorem continuous_critS : Continuous critS := by unfold critS; fun_prop

/-- **The functional equation makes `Λ` real on the critical line**:
`∀ τ : ℝ, Im Λ(1/2 + iτ) = 0`. -/
theorem Lambda_critS_im (τ : ℝ) : (completedRiemannZeta (critS τ)).im = 0 := by
  have h := completedRiemannZeta_one_sub (critS τ)
  rw [one_sub_critS, Lambda_conj (critS_re_pos τ)] at h
  exact Complex.conj_eq_iff_im.mp h

theorem Lambda_critS_real (τ : ℝ) :
    completedRiemannZeta (critS τ) = ((completedRiemannZeta (critS τ)).re : ℂ) :=
  Complex.ext (by simp) (by simp [Lambda_critS_im])

theorem Gammaℝ_critS_ne_zero (τ : ℝ) : Complex.Gammaℝ (critS τ) ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (critS_re_pos τ)

/-- The Riemann-Siegel theta function `ϑ(τ) = arg Γ_ℝ(1/2 + iτ)`. -/
noncomputable def hardyTheta (τ : ℝ) : ℝ := Complex.arg (Complex.Gammaℝ (critS τ))

/-- Hardy's function `Z(τ) = Λ(1/2 + iτ)/|Γ_ℝ(1/2 + iτ)|` (real by `Lambda_critS_im`). -/
noncomputable def hardyZ (τ : ℝ) : ℝ :=
  (completedRiemannZeta (critS τ)).re / ‖Complex.Gammaℝ (critS τ)‖

/-- The phase unit `e^{-iϑ(τ)}`, written without `arg`: `conj Γ_ℝ / |Γ_ℝ|` (continuous in `τ`). -/
noncomputable def phaseU (τ : ℝ) : ℂ :=
  conj (Complex.Gammaℝ (critS τ)) / ((‖Complex.Gammaℝ (critS τ)‖ : ℝ) : ℂ)

/-- `phaseU τ = e^{-iϑ(τ)}`. -/
theorem phaseU_eq (τ : ℝ) : phaseU τ = Complex.exp (-(hardyTheta τ : ℂ) * Complex.I) := by
  have hG := Gammaℝ_critS_ne_zero τ
  unfold phaseU hardyTheta
  generalize Complex.Gammaℝ (critS τ) = G at hG ⊢
  have hn : ((‖G‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hG
  have hpolar : G = (‖G‖ : ℂ) * Complex.exp ((G.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I G).symm
  have hc : conj G = (‖G‖ : ℂ) * Complex.exp (-(G.arg : ℂ) * Complex.I) := by
    conv_lhs => rw [hpolar]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, show (G.arg : ℂ) * -Complex.I = -(G.arg : ℂ) * Complex.I by ring]
  rw [hc, mul_div_cancel_left₀ _ hn]

theorem norm_phaseU (τ : ℝ) : ‖phaseU τ‖ = 1 := by
  have hG := Gammaℝ_critS_ne_zero τ
  unfold phaseU
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr hG)]

/-- **ζ on the critical line through the functional equation**:
`∀ τ : ℝ, ζ(1/2 + iτ) = Z(τ) e^{-iϑ(τ)}` with `Z(τ)` real. -/
theorem riemannZeta_critS (τ : ℝ) : riemannZeta (critS τ) = (hardyZ τ : ℂ) * phaseU τ := by
  have hG := Gammaℝ_critS_ne_zero τ
  rw [riemannZeta_def_of_ne_zero (critS_ne_zero τ), Lambda_critS_real]
  unfold hardyZ phaseU
  generalize (completedRiemannZeta (critS τ)).re = r
  generalize Complex.Gammaℝ (critS τ) = G at hG ⊢
  have hn : ((‖G‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hG
  have hGG : conj G * G = ((‖G‖ : ℝ) : ℂ) ^ 2 := by rw [mul_comm]; exact Complex.mul_conj' G
  rw [div_eq_iff hG]
  push_cast
  symm
  calc (r : ℂ) / (‖G‖ : ℂ) * (conj G / (‖G‖ : ℂ)) * G
      = (r : ℂ) * (conj G * G) / ((‖G‖ : ℂ) ^ 2) := by ring
    _ = r := by rw [hGG, mul_div_assoc, div_self (pow_ne_zero 2 hn), mul_one]

theorem norm_riemannZeta_critS (τ : ℝ) : ‖riemannZeta (critS τ)‖ = |hardyZ τ| := by
  rw [riemannZeta_critS, norm_mul, norm_phaseU, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem riemannZeta_critS_eq_zero_iff (τ : ℝ) : riemannZeta (critS τ) = 0 ↔ hardyZ τ = 0 := by
  rw [← norm_eq_zero, norm_riemannZeta_critS, abs_eq_zero]

theorem differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 := (Complex.differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun z : ℂ => (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ := by
    funext z; simp [Pi.inv_apply]
  rw [e] at h1
  exact h1

theorem continuous_Gammaℝ_critS : Continuous fun τ => Complex.Gammaℝ (critS τ) := by
  rw [continuous_iff_continuousAt]; intro τ
  exact (differentiableAt_Gammaℝ (critS_re_pos τ)).continuousAt.comp continuous_critS.continuousAt

theorem continuous_Lambda_critS : Continuous fun τ => completedRiemannZeta (critS τ) := by
  rw [continuous_iff_continuousAt]; intro τ
  exact (differentiableAt_completedZeta (critS_ne_zero τ) (critS_ne_one τ)).continuousAt.comp
    continuous_critS.continuousAt

theorem continuous_hardyZ : Continuous hardyZ := by
  unfold hardyZ
  exact (Complex.continuous_re.comp continuous_Lambda_critS).div
    (continuous_norm.comp continuous_Gammaℝ_critS)
    (fun τ => norm_ne_zero_iff.mpr (Gammaℝ_critS_ne_zero τ))

theorem continuous_phaseU : Continuous phaseU := by
  unfold phaseU
  exact (Complex.continuous_conj.comp continuous_Gammaℝ_critS).div
    (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_Gammaℝ_critS))
    (fun τ => by exact_mod_cast norm_ne_zero_iff.mpr (Gammaℝ_critS_ne_zero τ))

/-- **First step of Hardy's proof**: a sign change of the real function `Z` on `[a, b]` is a zero
of `ζ` on the critical line: `a ≤ b → Z(a) Z(b) ≤ 0 → ∃ τ ∈ [a, b], ζ(1/2 + iτ) = 0`. -/
theorem exists_zero_critS_of_sign_change {a b : ℝ} (hab : a ≤ b)
    (hs : hardyZ a * hardyZ b ≤ 0) : ∃ τ ∈ Set.Icc a b, riemannZeta (critS τ) = 0 := by
  have hc := continuous_hardyZ.continuousOn (s := Set.Icc a b)
  rcases le_total (hardyZ a) 0 with ha | ha
  · rcases le_total 0 (hardyZ b) with hb | hb
    · obtain ⟨τ, hτ, h0⟩ := intermediate_value_Icc hab hc ⟨ha, hb⟩
      exact ⟨τ, hτ, (riemannZeta_critS_eq_zero_iff τ).mpr h0⟩
    · have hb0 : hardyZ a = 0 ∨ hardyZ b = 0 := by
        by_contra h; rw [not_or] at h
        have : 0 < hardyZ a * hardyZ b :=
          mul_pos_of_neg_of_neg (lt_of_le_of_ne ha h.1) (lt_of_le_of_ne hb h.2)
        linarith
      rcases hb0 with h | h
      · exact ⟨a, ⟨le_rfl, hab⟩, (riemannZeta_critS_eq_zero_iff a).mpr h⟩
      · exact ⟨b, ⟨hab, le_rfl⟩, (riemannZeta_critS_eq_zero_iff b).mpr h⟩
  · rcases le_total (hardyZ b) 0 with hb | hb
    · obtain ⟨τ, hτ, h0⟩ := intermediate_value_Icc' hab hc ⟨hb, ha⟩
      exact ⟨τ, hτ, (riemannZeta_critS_eq_zero_iff τ).mpr h0⟩
    · have hb0 : hardyZ a = 0 ∨ hardyZ b = 0 := by
        by_contra h; rw [not_or] at h
        have : 0 < hardyZ a * hardyZ b :=
          mul_pos (lt_of_le_of_ne ha (Ne.symm h.1)) (lt_of_le_of_ne hb (Ne.symm h.2))
        linarith
      rcases hb0 with h | h
      · exact ⟨a, ⟨le_rfl, hab⟩, (riemannZeta_critS_eq_zero_iff a).mpr h⟩
      · exact ⟨b, ⟨hab, le_rfl⟩, (riemannZeta_critS_eq_zero_iff b).mpr h⟩

theorem hasDerivAt_critS (γ : ℝ) : HasDerivAt critS Complex.I γ := by
  have h := ((hasDerivAt_id γ).ofReal_comp.mul_const Complex.I).const_add (1 / 2 : ℂ)
  unfold critS
  simpa using h

/-- **The functional equation fixes the residue phase on the line**: at every zero
`ρ = 1/2 + iγ` of `ζ`, `Re(Γ_ℝ(ρ) ζ'(ρ)) = 0`. Route: `τ ↦ Λ(1/2 + iτ)` is real, so its derivative
`i Λ'(ρ)` is real; `Λ'(ρ) = Γ_ℝ'(ρ) ζ(ρ) + Γ_ℝ(ρ) ζ'(ρ) = Γ_ℝ(ρ) ζ'(ρ)`. -/
theorem re_Gammaℝ_mul_deriv_zeta {γ : ℝ} (hz : riemannZeta (critS γ) = 0) :
    (Complex.Gammaℝ (critS γ) * deriv riemannZeta (critS γ)).re = 0 := by
  have hρ0 := critS_re_pos γ
  have hGd := differentiableAt_Gammaℝ hρ0
  have hζd : DifferentiableAt ℂ riemannZeta (critS γ) := differentiableAt_riemannZeta
      (critS_ne_one γ)
  have hev : (fun s => Complex.Gammaℝ s * riemannZeta s) =ᶠ[nhds (critS γ)] completedRiemannZeta
      := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρ0] with s hs
    exact (Lambda_eq_Gammaℝ_mul hs).symm
  have hΛ : HasDerivAt completedRiemannZeta (deriv Complex.Gammaℝ (critS γ) * riemannZeta (critS
      γ) +
      Complex.Gammaℝ (critS γ) * deriv riemannZeta (critS γ)) (critS γ) :=
    (hGd.hasDerivAt.mul hζd.hasDerivAt).congr_of_eventuallyEq hev.symm
  rw [hz, mul_zero, zero_add] at hΛ
  have hF : HasDerivAt (fun τ : ℝ => completedRiemannZeta (critS τ))
      (Complex.Gammaℝ (critS γ) * deriv riemannZeta (critS γ) * Complex.I) γ :=
    hΛ.comp γ (hasDerivAt_critS γ)
  have h1 := (Complex.imCLM.hasFDerivAt (x := completedRiemannZeta (critS γ))).comp_hasDerivAt γ hF
  have hzero : (Complex.imCLM ∘ fun τ : ℝ => completedRiemannZeta (critS τ)) = fun _ => (0 : ℝ)
      := by
    funext τ; simp [Lambda_critS_im]
  rw [hzero] at h1
  have h2 := h1.unique (hasDerivAt_const γ (0 : ℝ))
  simpa using h2

theorem eq_im_mul_I_of_re_eq_zero {w : ℂ} (h : w.re = 0) : w = (w.im : ℂ) * Complex.I :=
  Complex.ext (by simp [h]) (by simp)

/-- **Residue phase law**: at every zero `ρ = 1/2 + iγ` of `ζ` there is `r : ℝ` with
`1/ζ'(ρ) = r · i · Γ_ℝ(ρ)`; the phase of `Res_ρ(1/ζ)` is `arg Γ_ℝ(ρ) + π/2 (mod π) = ϑ(γ) + π/2
(mod π)`. (`r = 0` exactly when `ζ'(ρ) = 0`, by Lean's `0⁻¹ = 0`.) -/
theorem residue_phase {γ : ℝ} (hz : riemannZeta (critS γ) = 0) :
    ∃ r : ℝ, (deriv riemannZeta (critS γ))⁻¹ = (r : ℂ) * Complex.I * Complex.Gammaℝ (critS γ) := by
  have hre := re_Gammaℝ_mul_deriv_zeta hz
  have hG := Gammaℝ_critS_ne_zero γ
  generalize deriv riemannZeta (critS γ) = d at hre ⊢
  generalize Complex.Gammaℝ (critS γ) = G at hre hG ⊢
  by_cases hd : d = 0
  · exact ⟨0, by simp [hd]⟩
  have hw := eq_im_mul_I_of_re_eq_zero hre
  set m := (G * d).im with hmdef
  have hm : (m : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hw
    exact (mul_ne_zero hG hd) hw
  refine ⟨-1 / m, ?_⟩
  have key : ((-1 / m : ℝ) : ℂ) * Complex.I * G * d = 1 := by
    calc
      ((-1 / m : ℝ) : ℂ) * Complex.I * G * d =
          ((-1 / m : ℝ) : ℂ) * Complex.I * (G * d) := by ring
      _ = ((-1 / m : ℝ) : ℂ) * Complex.I * ((m : ℂ) * Complex.I) := by rw [← hw]
      _ = -((m : ℂ)⁻¹ * (m : ℂ)) * (Complex.I * Complex.I) := by push_cast; ring
      _ = 1 := by rw [inv_mul_cancel₀ hm, Complex.I_mul_I]; ring
  exact (eq_inv_of_mul_eq_one_left key).symm

theorem norm_one_sub_real_mul_sq (x : ℝ) (v : ℂ) :
    ‖1 - (x : ℂ) * v‖ ^ 2 = (1 - x * v.re) ^ 2 + (x * v.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

/-- `(Im v)² / |v|² ≤ |1 - x v|²` for real `x` and complex `v`
(`|1 - x v|² |v|² = (Re v - x|v|²)² + (Im v)²`). -/
theorem im_sq_div_le (x : ℝ) (v : ℂ) : v.im ^ 2 / ‖v‖ ^ 2 ≤ ‖1 - (x : ℂ) * v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  rw [div_le_iff₀ hn]
  have e1 := norm_one_sub_real_mul_sq x v
  have e2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e1, e2]
  nlinarith [sq_nonneg (v.re - x * (v.re ^ 2 + v.im ^ 2))]

theorem im_sq_div_le_one (v : ℂ) : v.im ^ 2 / ‖v‖ ^ 2 ≤ 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  rw [div_le_one hn]
  have e2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e2]; nlinarith [sq_nonneg v.re]

/-- The phase carrier of the functional equation at height `τ` for a multiplier value `P`:
`(Im(e^{-iϑ(τ)} P))² / |P|²` (`= sin²(arg P - ϑ(τ))` for `P ≠ 0`). -/
noncomputable def phaseCarrier (τ : ℝ) (P : ℂ) : ℝ := (phaseU τ * P).im ^ 2 / ‖P‖ ^ 2

theorem phaseCarrier_le_one (τ : ℝ) (P : ℂ) : phaseCarrier τ P ≤ 1 := by
  have h := im_sq_div_le_one (phaseU τ * P)
  rwa [norm_mul, norm_phaseU, one_mul] at h

theorem phaseCarrier_nonneg (τ : ℝ) (P : ℂ) : 0 ≤ phaseCarrier τ P := by
  unfold phaseCarrier; positivity

/-- **The pointwise phase bound of the functional equation**: for every height `τ` and every
multiplier value `P`, `(Im(e^{-iϑ(τ)} P))²/|P|² ≤ |1 - ζ(1/2 + iτ) P|²`. -/
theorem phase_carrier_le (τ : ℝ) (P : ℂ) :
    phaseCarrier τ P ≤ ‖1 - riemannZeta (critS τ) * P‖ ^ 2 := by
  have h := im_sq_div_le (hardyZ τ) (phaseU τ * P)
  unfold phaseCarrier
  rw [norm_mul, norm_phaseU, one_mul] at h
  rw [riemannZeta_critS, mul_assoc]
  exact h

/-- **Sharpness**: the bound is the infimum over all values of `ζ` allowed by the functional
equation, i.e. over `Z ∈ ℝ`: for `P ≠ 0` some real `x` attains `|1 - x e^{-iϑ} P|² =` carrier. -/
theorem phase_carrier_sharp (τ : ℝ) {P : ℂ} (hP : P ≠ 0) :
    ∃ x : ℝ, ‖1 - (x : ℂ) * (phaseU τ * P)‖ ^ 2 = phaseCarrier τ P := by
  set v := phaseU τ * P with hv
  have hvn : ‖v‖ = ‖P‖ := by rw [hv, norm_mul, norm_phaseU, one_mul]
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hvn; exact hP (norm_eq_zero.mp hvn.symm)
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  have e2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨v.re / ‖v‖ ^ 2, ?_⟩
  unfold phaseCarrier
  rw [← hv, ← hvn]
  have e1 := norm_one_sub_real_mul_sq (v.re / ‖v‖ ^ 2) v
  have hs : v.re ^ 2 + v.im ^ 2 ≠ 0 := by rw [← e2]; exact hn.ne'
  rw [e1, e2]
  field_simp
  ring

/-- `Λ(1/2 + iτ) = |Γ_ℝ(1/2 + iτ)| Z(τ)`;
 so `ξ(1/2 + iτ) = -(τ² + 1/4)/2 · |Γ_ℝ| · Z(τ)` is real. -/
theorem Lambda_critS_eq (τ : ℝ) :
    completedRiemannZeta (critS τ) = ((‖Complex.Gammaℝ (critS τ)‖ * hardyZ τ : ℝ) : ℂ) := by
  have hn : ‖Complex.Gammaℝ (critS τ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Gammaℝ_critS_ne_zero τ)
  rw [Lambda_critS_real]
  unfold hardyZ
  congr 1
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hn).symm

/-- The reflection factor of mathlib's `riemannZeta_one_sub`:
`χ̃(s) = 2 (2π)^{-s} Γ(s) cos(πs/2)`, `ζ(1 - s) = χ̃(s) ζ(s)`. -/
noncomputable def chiFE (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

theorem zeta_one_sub_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta (1 - s) = chiFE s * riemannZeta s := by
  have hn : ∀ n : ℕ, s ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [riemannZeta_one_sub hn hs1]
  rfl

/-- **The functional equation relates the residues of `1/ζ` at a reflected pair of zeros**: for
every zero `ρ` with `Re ρ > 0`, `ζ'(1 - ρ) = -χ̃(ρ) ζ'(ρ)`; hence
`Res_{1-ρ}(1/ζ) = -Res_ρ(1/ζ)/χ̃(ρ)` and `|ζ'(1 - ρ)| = |χ̃(ρ)| |ζ'(ρ)|`. -/
theorem deriv_zeta_one_sub_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (hρ : 0 < ρ.re) :
    deriv riemannZeta (1 - ρ) = -(chiFE ρ * deriv riemannZeta ρ) := by
  have hρ1 : ρ ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
  have hρ0 : 1 - ρ ≠ 1 := by
    intro h
    have h0 : ρ = 0 := by linear_combination -h
    rw [h0] at hρ; simp at hρ
  have hU : IsOpen ({s : ℂ | 0 < s.re} ∩ {1}ᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hev : (fun s => riemannZeta (1 - s)) =ᶠ[nhds ρ] fun s => chiFE s * riemannZeta s := by
    filter_upwards [hU.mem_nhds ⟨hρ, hρ1⟩] with s hs
    exact zeta_one_sub_eq hs.1 hs.2
  have hL : HasDerivAt (fun s => riemannZeta (1 - s)) (deriv riemannZeta (1 - ρ) * (-1)) ρ := by
    have h1 : HasDerivAt (fun s : ℂ => 1 - s) (-1) ρ := by
      simpa using (hasDerivAt_id ρ).const_sub 1
    exact (differentiableAt_riemannZeta hρ0).hasDerivAt.comp ρ h1
  have hχ : DifferentiableAt ℂ chiFE ρ := by
    unfold chiFE
    have hΓ : DifferentiableAt ℂ Complex.Gamma ρ := by
      refine Complex.differentiableAt_Gamma ρ fun m hm => ?_
      have := congrArg Complex.re hm
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hc : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')
    have h1 : DifferentiableAt ℂ (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s)) ρ :=
      (differentiableAt_id.neg).const_cpow (Or.inl hc)
    have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * s / 2)) ρ :=
      Complex.differentiableAt_cos.comp ρ ((differentiableAt_id.const_mul _).div_const _)
    exact ((h1.const_mul 2).mul hΓ).mul h2
  have hR : HasDerivAt (fun s => chiFE s * riemannZeta s)
      (deriv chiFE ρ * riemannZeta ρ + chiFE ρ * deriv riemannZeta ρ) ρ :=
    hχ.hasDerivAt.mul (differentiableAt_riemannZeta hρ1).hasDerivAt
  rw [hz, mul_zero, zero_add] at hR
  have h := hL.unique (hR.congr_of_eventuallyEq hev)
  linear_combination -h

theorem norm_deriv_zeta_one_sub_of_zero {ρ : ℂ} (hz : riemannZeta ρ = 0) (hρ : 0 < ρ.re) :
    ‖deriv riemannZeta (1 - ρ)‖ = ‖chiFE ρ‖ * ‖deriv riemannZeta ρ‖ := by
  rw [deriv_zeta_one_sub_of_zero hz hρ, norm_neg, norm_mul]

end ABT.FE

open Real
open scoped Interval

/-!
# Hardy, part 1: the theta function near the cusp `τ = -1`

`θ(τ) = Σ_n e^{πin²τ}` (mathlib `jacobiTheta`). Near `τ = -1` the period shift `τ ↦ τ + 1`
turns `θ` into `θ₂(1/2, σ)`, `σ = τ + 1`, and the Jacobi functional equation (mathlib
`jacobiTheta₂_functional_equation`) gives

    |θ(τ)| · |σ|^{1/2} ≤ C₀ e^{-π y'/4},   y' = Im(-1/σ) ≥ 1,   C₀ = Σ_n e^{-π(n² - n)}.

On the arc `τ = i e^{2iβ}`, `β = π/4 - γ`, this is `|φ(β)| ≤ C₀ π/(4γ) e^{-1/(4γ)}` for
`φ(β) = e^{iβ/2} θ(i e^{2iβ})`: the boundary value of Hardy's kernel at `u = iπ/4` vanishes
faster than every power of `γ`.
-/


namespace ABT.FE.Hardy

/-- `θ₂(z, w + 1) = θ₂(z + 1/2, w)` (termwise: `e^{πin²} = e^{πin}`). -/
theorem jacobiTheta₂_add_one_right (z w : ℂ) :
    jacobiTheta₂ z (w + 1) = jacobiTheta₂ (z + 1 / 2) w := by
  unfold jacobiTheta₂
  congr 1 with n
  unfold jacobiTheta₂_term
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
  have hk' : ((n : ℂ) * ((n : ℂ) - 1)) = (k : ℂ) + k := by exact_mod_cast hk
  have h : (2 * π * I * n * z + π * I * n ^ 2 * (w + 1) : ℂ) =
      (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * w) + (k : ℂ) * (2 * π * I) := by
    linear_combination (↑π * I) * hk'
  rw [h, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- `C₀ = Σ_n |e^{2πin(-i/2) + πin² i}| = Σ_n e^{-π(n² - n)}`. -/
noncomputable def thetaC : ℝ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖

theorem summable_thetaC : Summable (fun n : ℤ => ‖jacobiTheta₂_term n (-I / 2) I‖) :=
  summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp))

theorem thetaC_nonneg : 0 ≤ thetaC := tsum_nonneg (fun _ => norm_nonneg _)

/-- A uniform bound for `θ₂(z, τ)` when `Im z = -Im τ / 2` and `Im τ ≥ 1`. -/
theorem norm_jacobiTheta₂_le_thetaC {z τ : ℂ} (hτ : 1 ≤ τ.im) (hz : z.im = -τ.im / 2) :
    ‖jacobiTheta₂ z τ‖ ≤ thetaC := by
  have hb : ∀ n : ℤ, ‖jacobiTheta₂_term n z τ‖ ≤ ‖jacobiTheta₂_term n (-I / 2) I‖ := by
    intro n
    rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term, Real.exp_le_exp]
    have h1 : ((-I / 2 : ℂ)).im = -1 / 2 := by simp
    rw [hz, h1, I_im]
    have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
      rcases le_or_gt n 0 with h | h
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hn) (sub_nonneg.mpr hτ)]
  have hs : Summable (fun n : ℤ => ‖jacobiTheta₂_term n z τ‖) :=
    summable_thetaC.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc ‖jacobiTheta₂ z τ‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n z τ‖ := norm_tsum_le_tsum_norm hs
    _ ≤ thetaC := Summable.tsum_le_tsum hb hs summable_thetaC

/-- **Theta at the cusp `-1`**: with `σ = τ + 1` and `y' = Im(-1/σ) ≥ 1`,
`|θ(τ)| |σ|^{1/2} ≤ C₀ e^{-π y'/4}`. -/
theorem norm_jacobiTheta_mul_le (τ : ℂ) (hy : 1 ≤ (-1 / (τ + 1)).im) :
    ‖jacobiTheta τ‖ * ‖τ + 1‖ ^ (1 / 2 : ℝ) ≤
      thetaC * Real.exp (-π * (-1 / (τ + 1)).im / 4) := by
  set σ := τ + 1 with hσ
  have hσ0 : σ ≠ 0 := by
    intro h; rw [h] at hy; simp at hy; linarith
  have hnσ : 0 < ‖σ‖ := norm_pos_iff.mpr hσ0
  have e1 : jacobiTheta τ = jacobiTheta₂ (1 / 2) σ := by
    rw [jacobiTheta_eq_jacobiTheta₂, ← jacobiTheta₂_add_right,
      show τ + 2 = σ + 1 by rw [hσ]; ring, jacobiTheta₂_add_one_right, zero_add]
  have hIσ : (-I * σ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hσ0
  have hn1 : ‖(-I * σ) ^ (1 / 2 : ℂ)‖ = ‖σ‖ ^ (1 / 2 : ℝ) := by
    rw [norm_cpow_of_ne_zero hIσ, norm_mul, norm_neg, norm_I, one_mul]
    norm_num
  have hre : (-(π : ℂ) * I * (1 / 2 : ℂ) ^ 2 / σ).re = -π * (-1 / σ).im / 4 := by
    have : (-(π : ℂ) * I * (1 / 2 : ℂ) ^ 2 / σ) = ((π / 4 : ℝ) : ℂ) * (I * (-1 / σ)) := by
      push_cast; field_simp; ring
    rw [this, re_ofReal_mul, I_mul_re]
    ring
  have hz : ((1 / 2 : ℂ) / σ).im = -(-1 / σ).im / 2 := by
    have : (1 / 2 : ℂ) / σ = ((-(1 / 2) : ℝ) : ℂ) * (-1 / σ) := by push_cast; field_simp
    rw [this, im_ofReal_mul]; ring
  have hθ₂ := norm_jacobiTheta₂_le_thetaC hy hz
  have hpow : 0 < ‖σ‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hnσ _
  rw [e1, jacobiTheta₂_functional_equation, norm_mul, norm_mul, norm_div, norm_one, hn1,
    Complex.norm_exp, hre]
  calc 1 / ‖σ‖ ^ (1 / 2 : ℝ) * Real.exp (-π * (-1 / σ).im / 4) *
        ‖jacobiTheta₂ (1 / 2 / σ) (-1 / σ)‖ * ‖σ‖ ^ (1 / 2 : ℝ)
      = Real.exp (-π * (-1 / σ).im / 4) * ‖jacobiTheta₂ (1 / 2 / σ) (-1 / σ)‖ := by
        field_simp
    _ ≤ Real.exp (-π * (-1 / σ).im / 4) * thetaC := by gcongr
    _ = thetaC * Real.exp (-π * (-1 / σ).im / 4) := mul_comm _ _

theorem aux_re (a b : ℝ) : (I * ((a : ℂ) + (b : ℂ) * I) + 1).re = 1 - b := by simp; ring

theorem aux_im (a b : ℝ) : (I * ((a : ℂ) + (b : ℂ) * I) + 1).im = a := by simp

/-- `φ(β) = e^{iβ/2} θ(i e^{2iβ})`; on the line `u = iβ` Hardy's kernel is `φ(β) - 2 cos(β/2)`. -/
noncomputable def thetaPhi (β : ℝ) : ℂ :=
  cexp (β * I / 2) * jacobiTheta (I * cexp (2 * β * I))

/-- **The boundary value at `u = iπ/4` vanishes to infinite order**:
`∀ γ ∈ (0, 1/4], |φ(π/4 - γ)| ≤ C₀ π/(4γ) e^{-1/(4γ)}`. -/
theorem norm_thetaPhi_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4) :
    ‖thetaPhi (π / 4 - γ)‖ ≤ thetaC * π / (4 * γ) * Real.exp (-1 / (4 * γ)) := by
  set τ : ℂ := I * cexp (2 * ((π / 4 - γ : ℝ) : ℂ) * I) with hτ
  set p : ℝ := 1 - Real.cos (2 * γ) with hp
  set q : ℝ := Real.sin (2 * γ) with hq
  have hE : cexp (2 * ((π / 4 - γ : ℝ) : ℂ) * I) =
      ((Real.sin (2 * γ) : ℝ) : ℂ) + ((Real.cos (2 * γ) : ℝ) : ℂ) * I := by
    have : (2 * ((π / 4 - γ : ℝ) : ℂ) * I) = ((π / 2 - 2 * γ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub]
  have hσre : (τ + 1).re = p := by
    rw [hτ, hE, aux_re]
  have hσim : (τ + 1).im = q := by
    rw [hτ, hE, aux_im]
  have hq_lb : 4 * γ / π ≤ q := by
    have h := Real.mul_le_sin (x := 2 * γ) (by linarith) (by linarith [Real.pi_gt_three])
    rw [hq]; calc 4 * γ / π = 2 / π * (2 * γ) := by ring
      _ ≤ _ := h
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lb
  have hp_ub : p ≤ 2 * γ ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * γ)
    rw [hp]; nlinarith
  have hsq : p ^ 2 + q ^ 2 = 2 * p := by
    rw [hp, hq]; nlinarith [Real.sin_sq_add_cos_sq (2 * γ)]
  have hp_pos : 0 < p := by nlinarith
  have hns : Complex.normSq (τ + 1) = 2 * p := by
    rw [Complex.normSq_apply, hσre, hσim]; nlinarith
  have hy' : (-1 / (τ + 1)).im = q / (2 * p) := by
    rw [Complex.div_im, hns, hσre, hσim]; simp; ring
  have hy_lb : 1 / (π * γ) ≤ (-1 / (τ + 1)).im := by
    rw [hy', div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : π * γ * (4 * γ / π) = 4 * γ ^ 2 := by field_simp
    have := mul_le_mul_of_nonneg_left hq_lb (le_of_lt (mul_pos Real.pi_pos hγ0))
    nlinarith
  have hy1 : 1 ≤ (-1 / (τ + 1)).im := by
    refine le_trans ?_ hy_lb
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hnorm_sq : ‖τ + 1‖ ^ 2 = 2 * p := by rw [← Complex.normSq_eq_norm_sq, hns]
  have hn_ub : ‖τ + 1‖ ≤ 1 := by nlinarith [norm_nonneg (τ + 1)]
  have hn_lb : 4 * γ / π ≤ ‖τ + 1‖ := by
    refine le_trans hq_lb ?_
    rw [← hσim]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hn_pos : 0 < ‖τ + 1‖ := lt_of_lt_of_le (by positivity) hn_lb
  have hpow : ‖τ + 1‖ ≤ ‖τ + 1‖ ^ (1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hn_pos hn_ub (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hmain := norm_jacobiTheta_mul_le τ hy1
  have hexp : Real.exp (-π * (-1 / (τ + 1)).im / 4) ≤ Real.exp (-1 / (4 * γ)) := by
    rw [Real.exp_le_exp]
    have h1 : π * (1 / (π * γ)) = 1 / γ := by field_simp
    have h2 : -1 / (4 * γ) = -(π * (1 / (π * γ))) / 4 := by rw [h1]; field_simp
    rw [h2]
    have := mul_le_mul_of_nonneg_left hy_lb Real.pi_pos.le
    linarith
  have hphi : ‖thetaPhi (π / 4 - γ)‖ = ‖jacobiTheta τ‖ := by
    unfold thetaPhi
    rw [norm_mul, show ((π / 4 - γ : ℝ) : ℂ) * I / 2 = (((π / 4 - γ) / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, hτ]
  rw [hphi]
  have hθ : ‖jacobiTheta τ‖ * ‖τ + 1‖ ≤ thetaC * Real.exp (-1 / (4 * γ)) :=
    calc ‖jacobiTheta τ‖ * ‖τ + 1‖ ≤ ‖jacobiTheta τ‖ * ‖τ + 1‖ ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ thetaC * Real.exp (-π * (-1 / (τ + 1)).im / 4) := hmain
      _ ≤ thetaC * Real.exp (-1 / (4 * γ)) := by gcongr; exact thetaC_nonneg
  have hC := thetaC_nonneg
  rw [show thetaC * π / (4 * γ) * Real.exp (-1 / (4 * γ)) =
    thetaC * Real.exp (-1 / (4 * γ)) / (4 * γ / π) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  calc ‖jacobiTheta τ‖ * (4 * γ / π) ≤ ‖jacobiTheta τ‖ * ‖τ + 1‖ := by gcongr
    _ ≤ _ := hθ

end ABT.FE.Hardy

/-!
# Hardy, part 2: Hardy's kernel `K(z) = e^{z/2} θ(i e^{2z}) - 2 cosh(z/2)` on the strip

`K` is holomorphic on `|Im z| < π/4` (there `Im(i e^{2z}) = e^{2 Re z} cos(2 Im z) > 0`), even
there by the Jacobi functional equation (`θ(i e^{-2z}) = e^{z} θ(i e^{2z})`), and on every closed
substrip `|Im z| ≤ β < π/4` it decays: `|K(z)| ≤ C_β e^{-|Re z|/2}`.
-/


namespace ABT.FE.Hardy

/-- Hardy's kernel `K(z) = e^{z/2} θ(i e^{2z}) - 2 cosh(z/2)`. -/
noncomputable def thetaK (z : ℂ) : ℂ :=
  cexp (z / 2) * jacobiTheta (I * cexp (2 * z)) - 2 * Complex.cosh (z / 2)

theorem im_I_mul_cexp (z : ℂ) :
    (I * cexp (2 * z)).im = Real.exp (2 * z.re) * Real.cos (2 * z.im) := by
  simp [Complex.exp_re]

theorem cos_two_im_ge {β : ℝ} (hβ : β < π / 4) {z : ℂ} (hz : |z.im| ≤ β) :
    Real.cos (2 * β) ≤ Real.cos (2 * z.im) := by
  rw [← Real.cos_abs (2 * z.im), abs_mul, abs_two]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    (by linarith)

theorem cos_two_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < π / 4) : 0 < Real.cos (2 * β) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

theorem im_pos_of_strip {z : ℂ} (hz : |z.im| < π / 4) : 0 < (I * cexp (2 * z)).im := by
  rw [im_I_mul_cexp]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
    linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2]

theorem differentiableAt_thetaK {z : ℂ} (hz : |z.im| < π / 4) :
    DifferentiableAt ℂ thetaK z := by
  have h1 : DifferentiableAt ℂ (jacobiTheta ∘ fun w : ℂ => I * cexp (2 * w)) z :=
    DifferentiableAt.comp z (differentiableAt_jacobiTheta (im_pos_of_strip hz)) (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => cexp (w / 2)) z := by fun_prop
  have h3 : DifferentiableAt ℂ (fun w : ℂ => 2 * Complex.cosh (w / 2)) z := by fun_prop
  exact (h2.mul h1).sub h3

theorem continuous_thetaK_ofReal : Continuous (fun v : ℝ => thetaK v) := by
  rw [continuous_iff_continuousAt]; intro v
  have h : |((v : ℂ)).im| < π / 4 := by simp [Real.pi_pos]
  exact (differentiableAt_thetaK h).continuousAt.comp continuous_ofReal.continuousAt

/-- The Jacobi functional equation on the strip: `θ(i e^{-2z}) = e^{z} θ(i e^{2z})`. -/
theorem jacobiTheta_I_cexp_neg {z : ℂ} (hz : |z.im| < π / 4) :
    jacobiTheta (I * cexp (-(2 * z))) = cexp z * jacobiTheta (I * cexp (2 * z)) := by
  have h := jacobiTheta₂_functional_equation 0 (I * cexp (2 * z))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one] at h
  rw [← jacobiTheta_eq_jacobiTheta₂, ← jacobiTheta_eq_jacobiTheta₂] at h
  have e1 : -I * (I * cexp (2 * z)) = cexp (2 * z) := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have e2 : -1 / (I * cexp (2 * z)) = I * cexp (-(2 * z)) := by
    rw [Complex.exp_neg]
    field_simp
    rw [I_sq]
  have e3 : cexp (2 * z) ^ (1 / 2 : ℂ) = cexp z := by
    rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
    · congr 1; ring
    · simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
      linarith [(abs_lt.mp hz).1, Real.pi_pos]
    · simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
      linarith [(abs_lt.mp hz).2, Real.pi_pos]
  rw [e1, e2, e3] at h
  rw [h]
  field_simp

/-- `K` is even on the strip. -/
theorem thetaK_neg {z : ℂ} (hz : |z.im| < π / 4) : thetaK (-z) = thetaK z := by
  unfold thetaK
  rw [show 2 * -z = -(2 * z) by ring, jacobiTheta_I_cexp_neg hz, show -z / 2 = -(z / 2) by ring,
    Complex.cosh_neg, ← mul_assoc, ← Complex.exp_add]
  congr 3
  ring

/-- `K(z) = e^{z/2}(θ(i e^{2z}) - 1) - e^{-z/2}`. -/
theorem thetaK_eq (z : ℂ) :
    thetaK z = cexp (z / 2) * (jacobiTheta (I * cexp (2 * z)) - 1) - cexp (-(z / 2)) := by
  unfold thetaK
  rw [Complex.two_cosh]; ring

/-- `w e^{-a w} ≤ 1/a` for `a > 0`. -/
theorem mul_exp_neg_le {a w : ℝ} (ha : 0 < a) (_hw : 0 ≤ w) : w * Real.exp (-(a * w)) ≤ 1 / a := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha]
  have := Real.add_one_le_exp (a * w)
  nlinarith

/-- The constant of the strip `|Im z| ≤ β`. -/
noncomputable def stripC (β : ℝ) : ℝ :=
  2 / (1 - Real.exp (-π * Real.cos (2 * β))) / (π * Real.cos (2 * β)) + 1

theorem stripC_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < π / 4) : 0 < stripC β := by
  have hc := cos_two_pos hβ0 hβ
  have : Real.exp (-π * Real.cos (2 * β)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  unfold stripC
  have : 0 < 2 / (1 - Real.exp (-π * Real.cos (2 * β))) / (π * Real.cos (2 * β)) := by
    apply div_pos (div_pos two_pos (by linarith)) (mul_pos Real.pi_pos hc)
  linarith

theorem norm_thetaK_le_of_re_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < π / 4) {z : ℂ}
    (hz : |z.im| ≤ β) (hre : 0 ≤ z.re) :
    ‖thetaK z‖ ≤ stripC β * Real.exp (-(z.re / 2)) := by
  set c := Real.cos (2 * β) with hc_def
  have hc := cos_two_pos hβ0 hβ
  set x := z.re with hx
  set τ := I * cexp (2 * z) with hτ
  have hy : Real.exp (2 * x) * c ≤ τ.im := by
    rw [hτ, im_I_mul_cexp]
    exact mul_le_mul_of_nonneg_left (cos_two_im_ge hβ hz) (Real.exp_pos _).le
  have hw1 : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
  have hyc : c ≤ τ.im := le_trans (by nlinarith) hy
  have hτpos : 0 < τ.im := lt_of_lt_of_le hc hyc
  have hθ := norm_jacobiTheta_sub_one_le hτpos
  set A := 2 / (1 - Real.exp (-π * c)) with hA
  have hec : Real.exp (-π * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hey : Real.exp (-π * τ.im) ≤ Real.exp (-π * c) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  have hA1 : 2 / (1 - Real.exp (-π * τ.im)) ≤ A := by
    rw [hA]; apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hey2 : Real.exp (-π * τ.im) ≤ Real.exp (-(π * c * Real.exp (2 * x))) := by
    rw [Real.exp_le_exp]; nlinarith [Real.pi_pos]
  have hθ2 : ‖jacobiTheta τ - 1‖ ≤ A * Real.exp (-(π * c * Real.exp (2 * x))) := by
    refine hθ.trans ?_
    exact mul_le_mul hA1 hey2 (Real.exp_pos _).le
        (by rw [hA]; exact div_nonneg (by norm_num) (by linarith))
  have hA0 : 0 ≤ A := by rw [hA]; exact div_nonneg (by norm_num) (by linarith)
  have hkey : Real.exp (x / 2) * Real.exp (-(π * c * Real.exp (2 * x))) ≤
      Real.exp (-(x / 2)) * (1 / (π * c)) := by
    have h1 := mul_exp_neg_le (mul_pos Real.pi_pos hc) (Real.exp_pos (2 * x)).le
    have h2 : Real.exp x ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (x / 2) = Real.exp (-(x / 2)) * Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc Real.exp x * Real.exp (-(π * c * Real.exp (2 * x)))
        ≤ Real.exp (2 * x) * Real.exp (-(π * c * Real.exp (2 * x))) := by gcongr
      _ ≤ 1 / (π * c) := h1
  rw [thetaK_eq]
  have hn1 : ‖cexp (z / 2)‖ = Real.exp (x / 2) := by rw [Complex.norm_exp]; simp [hx]
  have hn2 : ‖cexp (-(z / 2))‖ = Real.exp (-(x / 2)) := by rw [Complex.norm_exp]; simp [hx]
  calc ‖cexp (z / 2) * (jacobiTheta τ - 1) - cexp (-(z / 2))‖
      ≤ ‖cexp (z / 2)‖ * ‖jacobiTheta τ - 1‖ + ‖cexp (-(z / 2))‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ Real.exp (x / 2) * (A * Real.exp (-(π * c * Real.exp (2 * x)))) +
          Real.exp (-(x / 2)) := by rw [hn1, hn2]; gcongr
    _ = A * (Real.exp (x / 2) * Real.exp (-(π * c * Real.exp (2 * x)))) +
          Real.exp (-(x / 2)) := by ring
    _ ≤ A * (Real.exp (-(x / 2)) * (1 / (π * c))) + Real.exp (-(x / 2)) := by gcongr
    _ = stripC β * Real.exp (-(x / 2)) := by
        unfold stripC; rw [← hc_def, ← hA]; ring

/-- **Decay on closed substrips**:
`∀ β ∈ [0, π/4), ∀ z, |Im z| ≤ β → |K(z)| ≤ C_β e^{-|Re z|/2}`. -/
theorem norm_thetaK_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < π / 4) {z : ℂ} (hz : |z.im| ≤ β) :
    ‖thetaK z‖ ≤ stripC β * Real.exp (-(|z.re| / 2)) := by
  rcases le_total 0 z.re with h | h
  · rw [abs_of_nonneg h]; exact norm_thetaK_le_of_re_nonneg hβ0 hβ hz h
  · have hz' : |(-z).im| ≤ β := by simpa using hz
    have hlt : |z.im| < π / 4 := lt_of_le_of_lt hz hβ
    rw [← thetaK_neg hlt, abs_of_nonpos h]
    have := norm_thetaK_le_of_re_nonneg hβ0 hβ hz' (by simp; linarith)
    simpa using this

theorem integrable_exp_neg_abs_half : Integrable (fun x : ℝ => Real.exp (-(|x| / 2))) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(|x| / 2))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only; rw [abs_of_pos hx]; ring_nf
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(|x| / 2))) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0).congr_fun ?_ measurableSet_Iic
    intro x hx; simp only; rw [abs_of_nonpos hx]; ring_nf
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- `K` restricted to the real line is integrable. -/
theorem integrable_thetaK : Integrable (fun v : ℝ => thetaK v) := by
  refine Integrable.mono' (integrable_exp_neg_abs_half.const_mul (stripC 0))
    continuous_thetaK_ofReal.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  have := norm_thetaK_le (le_refl 0) (by positivity) (z := (v : ℂ)) (by simp)
  simpa using this

end ABT.FE.Hardy

/-!
# Hardy, part 3: Riemann's formula on the critical line

From mathlib's definition `Λ₀(s) = (1/2) M[f_modif](s/2)` (the Mellin transform of the modified
theta kernel, `HurwitzZeta.hurwitzEvenFEPair 0`) and `Λ = Λ₀ - 1/s - 1/(1-s)`:

    ∀ t : ℝ, Λ(1/2 + it) = ∫_ℝ e^{itv} K(v) dv,   K(v) = e^{v/2} θ(i e^{2v}) - 2 cosh(v/2).

The integrability of `K` on `ℝ` is a named premise here (it is part 2, `integrable_thetaK`).
-/



namespace ABT.FE.Hardy

open HurwitzZeta

/-- `θ(x) = Σ_n e^{-πn²x}` as mathlib's even kernel at `a = 0`. -/
theorem evenKernel_zero_eq (x : ℝ) : (evenKernel 0 x : ℂ) = jacobiTheta (I * x) := by
  have h := evenKernel_def 0 x
  simp only [QuotientAddGroup.mk_zero] at h
  rw [h, jacobiTheta_eq_jacobiTheta₂]
  simp

theorem fmodif_of_one_lt {x : ℝ} (hx : 1 < x) :
    (hurwitzEvenFEPair 0).f_modif x = jacobiTheta (I * x) - 1 := by
  have h1 : x ∈ Ioi (1 : ℝ) := hx
  have h2 : x ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.2]
  rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  simp [hurwitzEvenFEPair, evenKernel_zero_eq]

theorem fmodif_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx : x < 1) :
    (hurwitzEvenFEPair 0).f_modif x = jacobiTheta (I * x) - ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have h1 : x ∉ Ioi (1 : ℝ) := fun h => by linarith [mem_Ioi.mp h]
  have h2 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx⟩
  rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem h1, indicator_of_mem h2, zero_add]
  simp [hurwitzEvenFEPair, evenKernel_zero_eq]

/-- Copy of the first step of mathlib `mellin_eq_fourier` (its auxiliary lemmas are private):
`M[f](w) = ∫_ℝ e^{-wu} f(e^{-u}) du`. -/
theorem mellin_eq_integral_exp (f : ℝ → ℂ) (w : ℂ) :
    mellin f w = ∫ u : ℝ, cexp (-w * u) * f (Real.exp (-u)) := by
  have hderiv : ∀ x ∈ univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
    fun x _ ↦ mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have himage : Real.exp ∘ Neg.neg '' univ = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
      Real.range_exp]
  have hinj : univ.InjOn (Real.exp ∘ Neg.neg) :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  rw [mellin, ← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj]
  simp only [Measure.restrict_univ, Function.comp_apply, abs_neg, abs_of_pos (Real.exp_pos _),
    smul_eq_mul, real_smul]
  congr 1 with u
  rw [← mul_assoc]
  congr 1
  have e : ((Real.exp (-u) : ℝ) : ℂ) = cexp (-(u : ℂ)) := by rw [ofReal_exp]; push_cast; ring
  rw [e, cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos])
    (by simp [Real.pi_nonneg]), ← Complex.exp_add]
  congr 1; ring

/-- `Λ₀(s) = ∫_ℝ e^{sv} f_modif(e^{2v}) dv`. -/
theorem completedRiemannZeta₀_eq_integral (s : ℂ) :
    completedRiemannZeta₀ s =
      ∫ v : ℝ, cexp (s * v) * (hurwitzEvenFEPair 0).f_modif (Real.exp (2 * v)) := by
  have h0 : completedRiemannZeta₀ s = mellin (hurwitzEvenFEPair 0).f_modif (s / 2) / 2 := rfl
  rw [h0, mellin_eq_integral_exp]
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => cexp (-(s / 2) * u) * (hurwitzEvenFEPair 0).f_modif (Real.exp (-u))) (-2)
  have e : ∀ v : ℝ, cexp (-(s / 2) * ((-2 * v : ℝ) : ℂ)) *
      (hurwitzEvenFEPair 0).f_modif (Real.exp (-(-2 * v))) =
      cexp (s * v) * (hurwitzEvenFEPair 0).f_modif (Real.exp (2 * v)) := by
    intro v
    congr 2
    · push_cast; ring
    · ring_nf
  simp_rw [e] at h
  rw [h, Complex.real_smul, show |(-2 : ℝ)⁻¹| = 1 / 2 by norm_num]
  push_cast
  ring

/-- **Riemann's formula on the critical line**:
`∀ t : ℝ, Λ(1/2 + it) = ∫_ℝ e^{itv} K(v) dv`. -/
theorem completedRiemannZeta_critS_eq (hK : Integrable (fun v : ℝ => thetaK v)) (t : ℝ) :
    completedRiemannZeta (ABT.FE.critS t) = ∫ v : ℝ, cexp (t * v * I) * thetaK v := by
  set s := ABT.FE.critS t with hs
  have hsre : s.re = 1 / 2 := by simp [hs, ABT.FE.critS]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hsre; simp at hsre
  have hs1 : 1 - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hsre] at this; norm_num at this
  -- the three integrable pieces
  have hA : Integrable (fun v : ℝ => cexp (t * v * I) * thetaK v) := by
    refine hK.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [show (t : ℂ) * v * I = ((t * v : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hB : Integrable ((Iic (0 : ℝ)).indicator fun v : ℝ => cexp (s * v)) :=
    (integrableOn_exp_mul_complex_Iic (by rw [hsre]; norm_num) 0).integrable_indicator
      measurableSet_Iic
  have hC : Integrable ((Ioi (0 : ℝ)).indicator fun v : ℝ => cexp ((s - 1) * v)) :=
    (integrableOn_exp_mul_complex_Ioi (by simp [hsre]; norm_num) 0).integrable_indicator
      measurableSet_Ioi
  have hpt : ∀ v : ℝ, v ≠ 0 → cexp (s * v) * (hurwitzEvenFEPair 0).f_modif (Real.exp (2 * v)) =
      cexp (t * v * I) * thetaK v + (Iic (0 : ℝ)).indicator (fun v : ℝ => cexp (s * v)) v +
        (Ioi (0 : ℝ)).indicator (fun v : ℝ => cexp ((s - 1) * v)) v := by
    intro v hv
    have hsv : cexp (s * v) = cexp (t * v * I) * cexp (v / 2) := by
      rw [← Complex.exp_add, hs, ABT.FE.critS]; congr 1; ring
    have hcast : ((Real.exp (2 * v) : ℝ) : ℂ) = cexp (2 * v) := by rw [ofReal_exp]; push_cast; ring
    rw [thetaK_eq]
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · have hx0 : 0 < Real.exp (2 * v) := Real.exp_pos _
      have hx1 : Real.exp (2 * v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [fmodif_of_lt_one hx0 hx1, indicator_of_mem (show v ∈ Iic (0 : ℝ) from hneg.le),
        indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from fun h => by linarith [mem_Ioi.mp h]),
        add_zero, ← Real.exp_mul, hcast]
      have e1 : (((Real.exp (2 * v * -(1 / 2))) : ℝ) : ℂ) = cexp (-(v : ℂ)) := by
        rw [ofReal_exp]; push_cast; ring_nf
      rw [e1, hsv]
      have e2 : cexp (v / 2) * cexp (-(v : ℂ)) = cexp (-(v / 2)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (-cexp (t * v * I)) * e2
    · have hx1 : 1 < Real.exp (2 * v) := Real.one_lt_exp_iff.mpr (by linarith)
      rw [fmodif_of_one_lt hx1, indicator_of_notMem (show v ∉ Iic (0 : ℝ) from fun h => by
          linarith [mem_Iic.mp h]), indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hpos),
        add_zero, hcast, hsv]
      have e2 : cexp ((s - 1) * v) = cexp (t * v * I) * cexp (-(v / 2)) := by
        rw [← Complex.exp_add, hs, ABT.FE.critS]; congr 1; ring
      rw [e2]; ring
  have hae : (fun v : ℝ => cexp (s * v) * (hurwitzEvenFEPair 0).f_modif (Real.exp (2 * v)))
      =ᵐ[volume]
      fun v => cexp (t * v * I) * thetaK v + (Iic (0 : ℝ)).indicator (fun v : ℝ => cexp (s * v)) v +
        (Ioi (0 : ℝ)).indicator (fun v : ℝ => cexp ((s - 1) * v)) v := by
    have h0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with v hv using hpt v hv
  have hAB : Integrable (fun v : ℝ => cexp (t * v * I) * thetaK v +
      (Iic (0 : ℝ)).indicator (fun v : ℝ => cexp (s * v)) v) := hA.add hB
  have hs1' : s - 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  have hI0 := completedRiemannZeta₀_eq_integral s
  rw [integral_congr_ae hae, integral_add hAB hC, integral_add hA hB,
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    integral_exp_mul_complex_Iic (by rw [hsre]; norm_num),
    integral_exp_mul_complex_Ioi (by simp [hsre]; norm_num)] at hI0
  rw [completedRiemannZeta_eq, hI0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  generalize (∫ (v : ℝ), cexp (↑t * ↑v * I) * thetaK ↑v) = X
  field_simp
  ring

/-- `|Λ(1/2 + it)| ≤ ∫ |K|`. -/
theorem norm_completedRiemannZeta_critS_le (hK : Integrable (fun v : ℝ => thetaK v)) (t : ℝ) :
    ‖completedRiemannZeta (ABT.FE.critS t)‖ ≤ ∫ v : ℝ, ‖thetaK v‖ := by
  rw [completedRiemannZeta_critS_eq hK t]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1 with v
  rw [norm_mul, show (t : ℂ) * v * I = ((t * v : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end ABT.FE.Hardy

/-!
# Hardy, part 4: Gaussian regularization, contour shift and the limit `η → 0⁺`

For a function `K` holomorphic on the strip `|Im z| < π/4`, bounded on its closed substrips and
integrable on `ℝ`, and for `f(t) = ∫ e^{itv} K(v) dv`:

    ∀ β ∈ [0, π/4),  ∫_ℝ f(t) e^{-η²t² + βt} dt → 2π K(iβ)   (η → 0⁺).

Route: Fubini and the Gaussian integral give `(π/η²)^{1/2} ∫ K(v) e^{-(v - iβ)²/(4η²)} dv`; the
contour shift `v ↦ v + iβ` (Cauchy on rectangles, vertical sides → 0) gives
`(π/η²)^{1/2} ∫ K(v + iβ) e^{-v²/(4η²)} dv = 2√π ∫ K(2ηw + iβ) e^{-w²} dw`; dominated convergence.
-/


namespace ABT.FE.Hardy

/-- **Contour shift across a horizontal strip** `0 ≤ Im z ≤ c`, for `F` holomorphic on the closed
strip and dominated on its horizontal lines by one integrable `g` that vanishes at `±∞`. -/
theorem integral_shift_strip (F : ℂ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ c → DifferentiableAt ℂ F z)
    (g : ℝ → ℝ) (hg : Integrable g) (hgt : Tendsto g atTop (𝓝 0)) (hgb : Tendsto g atBot (𝓝 0))
    (hb : ∀ x y : ℝ, 0 ≤ y → y ≤ c → ‖F (x + y * I)‖ ≤ g x) :
    ∫ x : ℝ, F x = ∫ x : ℝ, F (x + c * I) := by
  have hcont : ∀ y : ℝ, 0 ≤ y → y ≤ c → Continuous (fun x : ℝ => F (x + y * I)) := by
    intro y hy0 hyc
    rw [continuous_iff_continuousAt]; intro x
    have hd : DifferentiableAt ℂ F (x + y * I) := hF _ (by simp [hy0]) (by simp [hyc])
    exact ContinuousAt.comp (g := F) (f := fun x : ℝ => (x : ℂ) + y * I) hd.continuousAt
      (by fun_prop)
  have hint : ∀ y : ℝ, 0 ≤ y → y ≤ c → Integrable (fun x : ℝ => F (x + y * I)) :=
    fun y hy0 hyc => hg.mono' (hcont y hy0 hyc).aestronglyMeasurable
      (Eventually.of_forall fun x => hb x y hy0 hyc)
  have hint0 : Integrable (fun x : ℝ => F x) := by simpa using hint 0 le_rfl hc
  set V : ℝ → ℂ := fun T => ∫ y in (0 : ℝ)..c, F (T + y * I) with hV
  have hVb : ∀ T, ‖V T‖ ≤ g T * |c - 0| := by
    intro T
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hc] at hy
    exact hb T y hy.1.le hy.2
  have hVt : Tendsto V atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hVb ?_
    simpa using hgt.mul_const |c - 0|
  have hVb' : Tendsto (fun T => V (-T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun T => hVb (-T)) ?_
    simpa using (hgb.comp tendsto_neg_atTop_atBot).mul_const |c - 0|
  have key : ∀ T : ℝ, (∫ x in (-T)..T, F x) =
      (∫ x in (-T)..T, F (x + c * I)) - I * V T + I * V (-T) := by
    intro T
    have H : DifferentiableOn ℂ F ([[((-T : ℝ) : ℂ).re, ((T : ℂ) + c * I).re]] ×ℂ
        [[((-T : ℝ) : ℂ).im, ((T : ℂ) + c * I).im]]) := by
      intro z hz
      have him : z.im ∈ [[((-T : ℝ) : ℂ).im, ((T : ℂ) + c * I).im]] := hz.2
      simp only [ofReal_im, add_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one,
        zero_add, add_zero] at him
      rw [uIcc_of_le hc] at him
      exact (hF z him.1 him.2).differentiableWithinAt
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F ((-T : ℝ) : ℂ)
      ((T : ℂ) + c * I) H
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, zero_add, add_zero, ofReal_zero, zero_mul, smul_eq_mul] at h
    simp only [hV]
    linear_combination h
  have h1 := intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have h2 := intervalIntegral_tendsto_integral (hint c hc le_rfl) tendsto_neg_atTop_atBot
    tendsto_id
  have h3 := (h2.sub (hVt.const_mul I)).add (hVb'.const_mul I)
  simp only [mul_zero, sub_zero, add_zero, id] at h3 h1
  refine tendsto_nhds_unique h1 ?_
  rw [show (fun T : ℝ => ∫ x in (-T)..T, F x) =
    fun T => (∫ x in (-T)..T, F (x + c * I)) - I * V T + I * V (-T) from funext key]
  exact h3

/-- Fubini and the Gaussian integral:
`∫ f(t) e^{-η²t² + βt} dt = (π/η²)^{1/2} ∫ K(v) e^{-(v - iβ)²/(4η²)} dv`. -/
theorem integral_f_gauss (K : ℂ → ℂ) (hKc : Continuous (fun v : ℝ => K v))
    (hKi : Integrable (fun v : ℝ => K v)) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t = ∫ v : ℝ, cexp (t * v * I) * K v) {η : ℝ} (hη : 0 < η) (β : ℝ) :
    ∫ t : ℝ, f t * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t) =
      ((π : ℂ) / (η : ℂ) ^ 2) ^ (1 / 2 : ℂ) *
        ∫ v : ℝ, K v * cexp (-(v - β * I) ^ 2 / (4 * (η : ℂ) ^ 2)) := by
  have hb : (-(η : ℂ) ^ 2).re < 0 := by
    have : (-(η : ℂ) ^ 2) = ((-η ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]; nlinarith
  have hw : Integrable (fun t : ℝ => cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t)) := by
    simpa using integrable_cexp_quadratic' hb (β : ℂ) 0
  have hprod : Integrable (Function.uncurry fun (t v : ℝ) =>
      cexp (t * v * I) * K v * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t)) (volume.prod volume) := by
    refine (hw.norm.mul_prod hKi.norm).mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      have hc2 : Continuous (fun z : ℝ × ℝ => K z.2) := hKc.comp continuous_snd
      have h1 : Continuous (fun z : ℝ × ℝ => ((z.1 : ℂ))) := continuous_ofReal.comp continuous_fst
      have h2 : Continuous (fun z : ℝ × ℝ => ((z.2 : ℂ))) := continuous_ofReal.comp continuous_snd
      exact ((Complex.continuous_exp.comp ((h1.mul h2).mul continuous_const)).mul hc2).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (h1.pow 2)).add
          (continuous_const.mul h1)))
    · obtain ⟨t, v⟩ := z
      simp only [Function.uncurry_apply_pair, norm_mul]
      rw [show (t : ℂ) * v * I = ((t * v : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
  simp_rw [hf, ← integral_mul_const]
  rw [integral_integral_swap hprod, ← integral_const_mul]
  congr 1 with v
  have e : ∀ t : ℝ, cexp (t * v * I) * K v * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t) =
      K v * cexp (-(η : ℂ) ^ 2 * t ^ 2 + (β + v * I) * t + 0) := by
    intro t; rw [mul_comm (cexp _) (K v), mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [e]
  rw [integral_const_mul, integral_cexp_quadratic hb]
  have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hsq : (β + v * I) ^ 2 = -((v : ℂ) - β * I) ^ 2 := by
    linear_combination ((β : ℂ) ^ 2 + (v : ℂ) ^ 2) * I_sq
  have hexp : cexp (0 - ((β : ℂ) + v * I) ^ 2 / (4 * -(η : ℂ) ^ 2)) =
      cexp (-((v : ℂ) - β * I) ^ 2 / (4 * (η : ℂ) ^ 2)) := by
    rw [hsq]; congr 1; field_simp; ring
  rw [neg_neg, hexp]; ring

theorem cpow_half_ofReal {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hx]; push_cast; ring_nf

/-- **The regularized moment generating function at `η → 0⁺`**: for `0 ≤ β < π/4`,
`∫ f(t) e^{-η²t² + βt} dt → 2π K(iβ)`. -/
theorem tendsto_integral_f_gauss (K : ℂ → ℂ)
    (hKd : ∀ z : ℂ, |z.im| < π / 4 → DifferentiableAt ℂ K z)
    (hKb : ∀ β : ℝ, 0 ≤ β → β < π / 4 → ∃ C, ∀ z : ℂ, |z.im| ≤ β → ‖K z‖ ≤ C)
    (hKi : Integrable (fun v : ℝ => K v)) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, f t = ∫ v : ℝ, cexp (t * v * I) * K v) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β < π / 4) :
    Tendsto (fun η : ℝ => ∫ t : ℝ, f t * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t)) (𝓝[>] 0)
      (𝓝 (2 * π * K (β * I))) := by
  obtain ⟨C, hC⟩ := hKb β hβ0 hβ
  have hKc : Continuous (fun v : ℝ => K v) := by
    rw [continuous_iff_continuousAt]; intro v
    exact (hKd v (by simp [Real.pi_pos])).continuousAt.comp continuous_ofReal.continuousAt
  have hKline : ∀ y : ℝ, 0 ≤ y → y ≤ β → ∀ x : ℝ, ‖K (x + y * I)‖ ≤ C := by
    intro y hy0 hyβ x; apply hC; simp [abs_of_nonneg hy0, hyβ]
  -- the shifted Gaussian integral, for each η > 0
  have hshift : ∀ η : ℝ, 0 < η → ∫ v : ℝ, K v * cexp (-(v - β * I) ^ 2 / (4 * (η : ℂ) ^ 2)) =
      ∫ v : ℝ, K (v + β * I) * cexp (-(v : ℂ) ^ 2 / (4 * (η : ℂ) ^ 2)) := by
    intro η hη
    set a : ℝ := 1 / (4 * η ^ 2) with ha
    have ha0 : 0 < a := by positivity
    have hη2 : (4 * (η : ℂ) ^ 2) = ((1 / a : ℝ) : ℂ) := by rw [ha]; push_cast; field_simp
    have hdiff : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ β →
        DifferentiableAt ℂ (fun z => K z * cexp (-(z - β * I) ^ 2 / (4 * (η : ℂ) ^ 2))) z := by
      intro z hz0 hzβ
      refine (hKd z ?_).mul (by fun_prop)
      rw [abs_of_nonneg hz0]; linarith
    have hgt : Tendsto (fun x : ℝ => C * Real.exp (a * β ^ 2) * Real.exp (-a * x ^ 2)) atTop
        (𝓝 0) := by
      have : Tendsto (fun x : ℝ => -a * x ^ 2) atTop atBot :=
        (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (C * Real.exp (a * β ^ 2))
    have hgb : Tendsto (fun x : ℝ => C * Real.exp (a * β ^ 2) * Real.exp (-a * x ^ 2)) atBot
        (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
        have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero (α := ℕ))).comp tendsto_neg_atBot_atTop
        simpa [Function.comp_def] using this
      have : Tendsto (fun x : ℝ => -a * x ^ 2) atBot atBot :=
        h2.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (C * Real.exp (a * β ^ 2))
    have hbd : ∀ x y : ℝ, 0 ≤ y → y ≤ β →
        ‖K (x + y * I) * cexp (-((x : ℂ) + y * I - β * I) ^ 2 / (4 * (η : ℂ) ^ 2))‖ ≤
          C * Real.exp (a * β ^ 2) * Real.exp (-a * x ^ 2) := by
      intro x y hy0 hyβ
      rw [norm_mul, Complex.norm_exp, hη2]
      have hre : (-((x : ℂ) + y * I - β * I) ^ 2 / ((1 / a : ℝ) : ℂ)).re =
          a * ((y - β) ^ 2 - x ^ 2) := by
        rw [div_ofReal_re]
        simp only [neg_re, sq, mul_re, add_re, sub_re, ofReal_re, mul_im, I_re, I_im, add_im,
          sub_im, ofReal_im]
        field_simp
        ring
      rw [hre]
      have hyb : (y - β) ^ 2 ≤ β ^ 2 := by nlinarith
      have he : Real.exp (a * ((y - β) ^ 2 - x ^ 2)) ≤
          Real.exp (a * β ^ 2) * Real.exp (-a * x ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      calc ‖K (x + y * I)‖ * Real.exp (a * ((y - β) ^ 2 - x ^ 2))
          ≤ C * (Real.exp (a * β ^ 2) * Real.exp (-a * x ^ 2)) :=
            mul_le_mul (hKline y hy0 hyβ x) he (Real.exp_pos _).le
              (le_trans (norm_nonneg _) (hKline y hy0 hyβ x))
        _ = C * Real.exp (a * β ^ 2) * Real.exp (-a * x ^ 2) := by ring
    have key := integral_shift_strip
      (fun z => K z * cexp (-(z - β * I) ^ 2 / (4 * (η : ℂ) ^ 2))) hβ0 hdiff
      (fun x => C * Real.exp (a * β ^ 2) * Real.exp (-a * x ^ 2))
      ((integrable_exp_neg_mul_sq ha0).const_mul _) hgt hgb hbd
    rw [key]
    congr 1 with v
    rw [add_sub_cancel_right]
  -- rescaling `v = 2ηw`
  have hscale : ∀ η : ℝ, 0 < η →
      ((π : ℂ) / (η : ℂ) ^ 2) ^ (1 / 2 : ℂ) *
        ∫ v : ℝ, K (v + β * I) * cexp (-(v : ℂ) ^ 2 / (4 * (η : ℂ) ^ 2)) =
      2 * (√π : ℝ) * ∫ w : ℝ, K ((2 * η * w : ℝ) + β * I) * cexp (-(w : ℂ) ^ 2) := by
    intro η hη
    have hc := Measure.integral_comp_mul_left
      (fun v : ℝ => K (v + β * I) * cexp (-(v : ℂ) ^ 2 / (4 * (η : ℂ) ^ 2))) (2 * η)
    have e : ∀ w : ℝ, K (((2 * η * w : ℝ) : ℂ) + β * I) *
        cexp (-((2 * η * w : ℝ) : ℂ) ^ 2 / (4 * (η : ℂ) ^ 2)) =
        K (((2 * η * w : ℝ) : ℂ) + β * I) * cexp (-(w : ℂ) ^ 2) := by
      intro w
      congr 2
      have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
      push_cast; field_simp; ring
    simp_rw [e] at hc
    rw [hc]
    have hpi : ((π : ℂ) / (η : ℂ) ^ 2) = ((π / η ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hpi, cpow_half_ofReal (by positivity), Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hη.le, abs_of_pos (inv_pos.mpr (by positivity : (0:ℝ) < 2 * η))]
    rw [Complex.real_smul, ← mul_assoc]
    congr 1
    push_cast
    field_simp
  -- dominated convergence for `w ↦ K(2ηw + iβ) e^{-w²}`
  have hdom : Tendsto (fun η : ℝ => ∫ w : ℝ, K ((2 * η * w : ℝ) + β * I) * cexp (-(w : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (∫ w : ℝ, K (β * I) * cexp (-(w : ℂ) ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => C * Real.exp (-1 * w ^ 2))
      (Eventually.of_forall fun η => ?_) (Eventually.of_forall fun η => ?_)
      ((integrable_exp_neg_mul_sq one_pos).const_mul C) (Eventually.of_forall fun w => ?_)
    · apply Continuous.aestronglyMeasurable
      have hc : Continuous (fun w : ℝ => K ((2 * η * w : ℝ) + β * I)) := by
        rw [continuous_iff_continuousAt]; intro w
        refine (hKd _ ?_).continuousAt.comp (by fun_prop : Continuous fun w : ℝ =>
          ((2 * η * w : ℝ) : ℂ) + β * I).continuousAt
        simp [abs_of_nonneg hβ0, hβ]
      exact hc.mul (by fun_prop)
    · refine Eventually.of_forall fun w => ?_
      rw [norm_mul, show -(w : ℂ) ^ 2 = ((-1 * w ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, ofReal_re]
      exact mul_le_mul_of_nonneg_right (hKline β hβ0 le_rfl _) (Real.exp_pos _).le
    · apply Tendsto.mul_const
      have hcz : ContinuousAt K (β * I) := (hKd _ (by simp [abs_of_nonneg hβ0, hβ])).continuousAt
      have hlim : Tendsto (fun η : ℝ => ((2 * η * w : ℝ) : ℂ) + β * I) (𝓝[>] 0) (𝓝 (β * I)) := by
        have : Tendsto (fun η : ℝ => ((2 * η * w : ℝ) : ℂ) + β * I) (𝓝 0)
            (𝓝 (((2 * 0 * w : ℝ) : ℂ) + β * I)) := by
          apply Continuous.tendsto; fun_prop
        simpa using this.mono_left nhdsWithin_le_nhds
      exact hcz.tendsto.comp hlim
  have hgauss : ∫ w : ℝ, K (β * I) * cexp (-(w : ℂ) ^ 2) = K (β * I) * (√π : ℝ) := by
    rw [integral_const_mul]
    congr 1
    have := integral_gaussian_complex (b := 1) (by simp)
    simp only [div_one] at this
    rw [show (fun w : ℝ => cexp (-(w : ℂ) ^ 2)) = fun w : ℝ => cexp (-1 * (w : ℂ) ^ 2) by
      funext w; ring_nf, this]
    simpa using cpow_half_ofReal Real.pi_pos.le
  rw [hgauss] at hdom
  have hfin : (2 * (√π : ℝ) : ℂ) * (K (β * I) * (√π : ℝ)) = 2 * π * K (β * I) := by
    have : ((√π : ℝ) : ℂ) * (√π : ℝ) = π := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    linear_combination (2 * K (β * I)) * this
  rw [← hfin]
  refine (hdom.const_mul (2 * (√π : ℝ) : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [integral_f_gauss K hKc hKi f hf hη β, hshift η hη, hscale η hη]

end ABT.FE.Hardy

/-!
# Hardy, part 5: the moment engine (finite differences in place of derivatives)

Hardy's argument with the `2n`-th derivative in `α` replaced by the `2n`-th forward difference of
step `h`: the weight `W(t) = e^{αt}(e^{ht} - 1)^{2n} = Σ_m (-1)^{2n-m} C(2n,m) e^{(α+mh)t} ≥ 0`
grows like `(ht)^{2n}` on `[a, a + δ]` and is `≤ e^T (2hT)^{2n}` on `[-T, T]`, while on the kernel
side the difference of `2 cos(β/2)` is `≤ 2 (h/2)^{2n}` and the difference of `φ` is
`≤ 4^n max |φ|`, which vanishes faster than every power of `h` near `β = π/4`.

Abstract statement: a continuous bounded real `f` whose regularized exponential moments converge
to `2π(φ(β) + κ cos(β/2))` with `|κ| ≤ 2` and `|φ(π/4 - γ)| ≤ C₁/γ · e^{-1/(4γ)}`, and which does
not vanish identically on any ray `[T, ∞)`, cannot be `≥ 0` on `|t| ≥ T₀`.
-/


namespace ABT.FE.Hardy

/-- `E (u - 1)^{2n} = Σ_{m ≤ 2n} (-1)^{2n-m} C(2n, m) E u^m`. -/
theorem binom_diff {R : Type*} [CommRing R] (E u : R) (n : ℕ) :
    E * (u - 1) ^ (2 * n) =
      ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : R)) *
        (E * u ^ m) := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- The weight identity on the real line. -/
theorem weight_eq (α h t : ℝ) (n : ℕ) :
    Real.exp (α * t) * (Real.exp (h * t) - 1) ^ (2 * n) =
      ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
        Real.exp ((α + m * h) * t) := by
  rw [binom_diff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring

/-- The difference of `cos(β/2)` cancels to order `2n`. -/
theorem abs_sum_cos_le (α h : ℝ) (n : ℕ) :
    |∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
        Real.cos ((α + m * h) / 2)| ≤ (|h| / 2) ^ (2 * n) := by
  have e : ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
      Real.cos ((α + m * h) / 2) =
      (cexp (((α / 2 : ℝ) : ℂ) * I) * (cexp (((h / 2 : ℝ) : ℂ) * I) - 1) ^ (2 * n)).re := by
    rw [binom_diff, re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have : ((-1 : ℂ) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℂ)) =
        (((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, re_ofReal_mul, show ((α / 2 : ℝ) : ℂ) * I + m * (((h / 2 : ℝ) : ℂ) * I) =
      (((α + m * h) / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have := norm_exp_I_mul_ofReal_sub_one_le (x := h / 2)
  rw [mul_comm] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_div, abs_two]

/-- Hardy's weight `W(t) = e^{αt}(e^{ht} - 1)^{2n}`. -/
noncomputable def hweight (α h : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (α * t) * (Real.exp (h * t) - 1) ^ (2 * n)

theorem hweight_nonneg (α h : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ hweight α h n t := by
  unfold hweight
  exact mul_nonneg (Real.exp_pos _).le (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)

theorem hweight_low {α h a t : ℝ} (n : ℕ) (hα : 0 ≤ α) (hh : 0 < h) (ha : 0 ≤ a)
    (hat : a ≤ t) : (h * a) ^ (2 * n) ≤ hweight α h n t := by
  unfold hweight
  have ht0 : 0 ≤ t := le_trans ha hat
  have e1 : 1 ≤ Real.exp (α * t) := Real.one_le_exp (mul_nonneg hα ht0)
  have e2 : h * a ≤ Real.exp (h * t) - 1 := by
    have := Real.add_one_le_exp (h * t)
    linarith [mul_le_mul_of_nonneg_left hat hh.le]
  have e3 : (h * a) ^ (2 * n) ≤ (Real.exp (h * t) - 1) ^ (2 * n) :=
    pow_le_pow_left₀ (mul_nonneg hh.le ha) e2 _
  calc (h * a) ^ (2 * n) = 1 * (h * a) ^ (2 * n) := (one_mul _).symm
    _ ≤ _ := mul_le_mul e1 e3 (pow_nonneg (mul_nonneg hh.le ha) _) (Real.exp_pos _).le

theorem hweight_up {α h T t : ℝ} (n : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hh : 0 < h)
    (hhT : h * T ≤ 1) (ht : |t| ≤ T) :
    hweight α h n t ≤ Real.exp T * (2 * h * T) ^ (2 * n) := by
  unfold hweight
  have e1 : Real.exp (α * t) ≤ Real.exp T := by
    rw [Real.exp_le_exp]
    calc α * t ≤ |α * t| := le_abs_self _
      _ = α * |t| := by rw [abs_mul, abs_of_nonneg hα0]
      _ ≤ 1 * T := mul_le_mul hα1 ht (abs_nonneg _) zero_le_one
      _ = T := one_mul _
  have hht : |h * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hh]
    calc h * |t| ≤ h * T := mul_le_mul_of_nonneg_left ht hh.le
      _ ≤ 1 := hhT
  have e2 : |Real.exp (h * t) - 1| ≤ 2 * h * T := by
    refine (Real.abs_exp_sub_one_le hht).trans ?_
    rw [abs_mul, abs_of_pos hh]
    have := mul_le_mul_of_nonneg_left ht hh.le
    linarith
  have e3 : (Real.exp (h * t) - 1) ^ (2 * n) ≤ (2 * h * T) ^ (2 * n) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq' (abs_le.mp e2).1 (abs_le.mp e2).2) n
  exact mul_le_mul e1 e3 (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le

/-- The lower bound of the regularized weighted moment. -/
theorem moment_lower (f : ℝ → ℝ) {N T a δ c h α η : ℝ} (n : ℕ)
    (hfN : ∀ t, |f t| ≤ N) (hpos : ∀ t, T ≤ |t| → 0 ≤ f t) (hT : 0 ≤ T) (haT : T < a)
    (hδ : 0 < δ) (hfδ : ∀ t ∈ Icc a (a + δ), c ≤ f t) (hc : 0 < c)
    (hh : 0 < h) (hhT : h * T ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hint : Integrable (fun t => f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t))) :
    c * (Real.exp (-η ^ 2 * (a + δ) ^ 2) * (h * a) ^ (2 * n)) * δ -
        N * (Real.exp T * (2 * h * T) ^ (2 * n)) * (2 * T) ≤
      ∫ t, f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t) := by
  have ha0 : 0 < a := lt_of_le_of_lt hT haT
  have hN : 0 ≤ N := le_trans (abs_nonneg _) (hfN 0)
  have hpt : ∀ t, (Icc a (a + δ)).indicator (fun _ => c * (Real.exp (-η ^ 2 * (a + δ) ^ 2) *
      (h * a) ^ (2 * n))) t - (Icc (-T) T).indicator
        (fun _ => N * (Real.exp T * (2 * h * T) ^ (2 * n))) t ≤
      f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t) := by
    intro t
    have hW := hweight_nonneg α h n t
    have hG0 : 0 ≤ Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t :=
      mul_nonneg (Real.exp_pos _).le hW
    by_cases h1 : t ∈ Icc a (a + δ)
    · have hnot : t ∉ Icc (-T) T := fun h2 => by linarith [h2.2, h1.1]
      rw [indicator_of_mem h1, indicator_of_notMem hnot, sub_zero]
      have ht0 : 0 ≤ t := by linarith [h1.1]
      have hW1 := hweight_low (α := α) n hα0 hh ha0.le h1.1
      have hE : Real.exp (-η ^ 2 * (a + δ) ^ 2) ≤ Real.exp (-η ^ 2 * t ^ 2) := by
        rw [Real.exp_le_exp]
        have h2 : t ^ 2 ≤ (a + δ) ^ 2 := pow_le_pow_left₀ ht0 h1.2 2
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg η)
        linarith
      have hft := hfδ t h1
      exact mul_le_mul hft (mul_le_mul hE hW1 (pow_nonneg (mul_nonneg hh.le ha0.le) _)
        (Real.exp_pos _).le) (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (mul_nonneg hh.le ha0.le) _)) (by linarith)
    · rw [indicator_of_notMem h1, zero_sub]
      by_cases h2 : t ∈ Icc (-T) T
      · rw [indicator_of_mem h2]
        have habs : |t| ≤ T := abs_le.mpr ⟨h2.1, h2.2⟩
        have hWup := hweight_up (n := n) hα0 hα1 hh hhT habs
        have hE1 : Real.exp (-η ^ 2 * t ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := mul_nonneg (sq_nonneg η) (sq_nonneg t); linarith)
        have hG : Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t ≤
            Real.exp T * (2 * h * T) ^ (2 * n) := by
          calc Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t
              ≤ 1 * (Real.exp T * (2 * h * T) ^ (2 * n)) := mul_le_mul hE1 hWup hW zero_le_one
            _ = _ := one_mul _
        have hft : -N ≤ f t := (abs_le.mp (hfN t)).1
        have e1 := mul_le_mul_of_nonneg_right hft hG0
        have e2 := mul_le_mul_of_nonneg_left hG hN
        linarith
      · rw [indicator_of_notMem h2, neg_zero]
        have ht : T ≤ |t| := by
          simp only [mem_Icc, not_and_or, not_le] at h2
          rcases h2 with h2 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact mul_nonneg (hpos t ht) hG0
  have hi1 : Integrable ((Icc a (a + δ)).indicator fun _ : ℝ =>
      c * (Real.exp (-η ^ 2 * (a + δ) ^ 2) * (h * a) ^ (2 * n))) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hi2 : Integrable ((Icc (-T) T).indicator fun _ : ℝ =>
      N * (Real.exp T * (2 * h * T) ^ (2 * n))) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hmono := integral_mono (hi1.sub hi2) hint hpt
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hi1 hi2, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)] at hmono
  simp only [smul_eq_mul] at hmono
  linarith

/-- The theta bound transported to the grid `β_m = α + m h`, `α = π/4 - (2n+1)h`. -/
theorem phi_bound_on_grid (φ : ℝ → ℂ) {C₁ h α : ℝ} (n : ℕ) (hC₁ : 0 ≤ C₁) (hh : 0 < h)
    (hα : α = π / 4 - (2 * n + 1) * h) (hhn : (2 * n + 1) * h ≤ 1 / 4)
    (hφ : ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ‖φ (π / 4 - γ)‖ ≤ C₁ / γ * Real.exp (-1 / (4 * γ))) :
    ∀ m ∈ Finset.range (2 * n + 1),
      ‖φ (α + m * h)‖ ≤ C₁ / h * Real.exp (-1 / (4 * ((2 * n + 1) * h))) := by
  intro m hm
  have hm' : (m : ℝ) ≤ 2 * n := by
    have := Finset.mem_range.mp hm; exact_mod_cast Nat.lt_succ_iff.mp this
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hγ1 : h ≤ (2 * n + 1 - m) * h := by nlinarith
  have hγ2 : (2 * n + 1 - m) * h ≤ (2 * n + 1) * h := by nlinarith
  have hγ0 : 0 < (2 * n + 1 - m) * h := lt_of_lt_of_le hh hγ1
  have hβγ : α + m * h = π / 4 - (2 * n + 1 - m) * h := by rw [hα]; ring
  rw [hβγ]
  refine (hφ _ hγ0 (le_trans hγ2 hhn)).trans ?_
  apply mul_le_mul (div_le_div_of_nonneg_left hC₁ hh hγ1) _ (Real.exp_pos _).le
    (div_nonneg hC₁ hh.le)
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The theta contribution is `o(h^{2n})`: an explicit step makes it `≤ h^{2n}`. -/
theorem step_bound {C₁ h : ℝ} (n : ℕ) (hC₁ : 0 ≤ C₁) (hh : 0 < h)
    (hD : 2 * π * 4 ^ n * C₁ * (Nat.factorial (2 * n + 2) : ℝ) *
      (4 * (2 * n + 1)) ^ (2 * n + 2) * h ≤ 1) :
    2 * π * (4 ^ n * (C₁ / h * Real.exp (-1 / (4 * ((2 * n + 1) * h))))) ≤ h ^ (2 * n) := by
  have hhne : h ≠ 0 := hh.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (4 * ((2 * n + 1) * h)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 4 * (2 * n + 1) * h := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hy0 : 0 < y := by rw [hy]; positivity
  have hxy : x * y = 1 := by rw [hx, hy]; field_simp
  have hfac := Real.pow_div_factorial_le_exp x hx0.le (2 * n + 2)
  have hk0 : (0 : ℝ) < Nat.factorial (2 * n + 2) := by exact_mod_cast Nat.factorial_pos _
  have hexp : Real.exp (-1 / (4 * ((2 * n + 1) * h))) ≤
      (Nat.factorial (2 * n + 2) : ℝ) * y ^ (2 * n + 2) := by
    rw [show -1 / (4 * ((2 * n + 1) * h)) = -x by rw [hx]; ring, Real.exp_neg,
      inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have e : x ^ (2 * n + 2) / Nat.factorial (2 * n + 2) *
        (Nat.factorial (2 * n + 2) * y ^ (2 * n + 2)) = 1 := by
      rw [div_mul_eq_mul_div, mul_comm (Nat.factorial (2 * n + 2) : ℝ), ← mul_assoc,
        mul_div_assoc, div_self hk0.ne', mul_one, ← mul_pow, hxy, one_pow]
    have := mul_le_mul_of_nonneg_right hfac
      (by positivity : (0 : ℝ) ≤ Nat.factorial (2 * n + 2) * y ^ (2 * n + 2))
    linarith
  have hBle : C₁ / h * Real.exp (-1 / (4 * ((2 * n + 1) * h))) ≤
      C₁ / h * ((Nat.factorial (2 * n + 2) : ℝ) * y ^ (2 * n + 2)) :=
    mul_le_mul_of_nonneg_left hexp (div_nonneg hC₁ hh.le)
  have heq : 2 * π * (4 ^ n * (C₁ / h * ((Nat.factorial (2 * n + 2) : ℝ) * y ^ (2 * n + 2)))) =
      (2 * π * 4 ^ n * C₁ * (Nat.factorial (2 * n + 2) : ℝ) *
        (4 * (2 * n + 1)) ^ (2 * n + 2) * h) * h ^ (2 * n) := by
    rw [hy, mul_pow]; field_simp; ring
  have h4 : 0 ≤ 2 * π * (4 : ℝ) ^ n := by positivity
  calc 2 * π * (4 ^ n * (C₁ / h * Real.exp (-1 / (4 * ((2 * n + 1) * h)))))
      ≤ 2 * π * (4 ^ n * (C₁ / h * ((Nat.factorial (2 * n + 2) : ℝ) * y ^ (2 * n + 2)))) := by
        have := mul_le_mul_of_nonneg_left hBle (by positivity : (0 : ℝ) ≤ 4 ^ n)
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * π)
        exact this
    _ = _ := heq
    _ ≤ 1 * h ^ (2 * n) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = h ^ (2 * n) := one_mul _

/-- The kernel side of the difference: `L ≤ 2π 4^n B + 4π (h/2)^{2n}`. -/
theorem moment_upper (φ : ℝ → ℂ) {κ α h B : ℝ} (n : ℕ) (hκ : |κ| ≤ 2) (hh : 0 < h)
    (hφ : ∀ m ∈ Finset.range (2 * n + 1), ‖φ (α + m * h)‖ ≤ B) :
    ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
        (2 * π * ((φ (α + m * h)).re + κ * Real.cos ((α + m * h) / 2))) ≤
      2 * π * (4 ^ n * B) + 4 * π * (h / 2) ^ (2 * n) := by
  have hsplit : ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) *
      (Nat.choose (2 * n) m : ℝ)) * (2 * π * ((φ (α + m * h)).re +
        κ * Real.cos ((α + m * h) / 2))) =
      2 * π * (∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) *
        (Nat.choose (2 * n) m : ℝ)) * (φ (α + m * h)).re) +
      2 * π * (κ * (∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) *
        (Nat.choose (2 * n) m : ℝ)) * Real.cos ((α + m * h) / 2))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  have h1 : |∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) *
      (Nat.choose (2 * n) m : ℝ)) * (φ (α + m * h)).re| ≤ 4 ^ n * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range (2 * n + 1), |((-1) ^ (2 * n - m) *
          (Nat.choose (2 * n) m : ℝ)) * (φ (α + m * h)).re|
        ≤ ∑ m ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) m : ℝ) * B := by
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hφ m hm))
            (Nat.cast_nonneg _)
      _ = 4 ^ n * B := by
          rw [← Finset.sum_mul]
          congr 1
          have := Nat.sum_range_choose (2 * n)
          rw [show (4 : ℝ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num]
          exact_mod_cast this
  have h2 := abs_sum_cos_le α h n
  rw [abs_of_pos hh] at h2
  rw [hsplit]
  have e1 := (abs_le.mp h1).2
  have e2 : κ * (∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) *
      (Nat.choose (2 * n) m : ℝ)) * Real.cos ((α + m * h) / 2)) ≤ 2 * (h / 2) ^ (2 * n) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hκ h2 (abs_nonneg _) zero_le_two
  have e3 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * π)
  have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * π)
  linarith

/-- The final arithmetic: the weighted moment grows like `(ha)^{2n}` and cannot stay below
`h^{2n}(1 + 4π)` once `c δ 4^n` exceeds `2TNe^T + 4π + 2`. -/
theorem final_arith {c δ a N T h L : ℝ} (n : ℕ) (hc : 0 < c) (hδ : 0 < δ) (hT1 : 1 ≤ T)
    (ha : 4 * T ≤ a) (_hN : 0 ≤ N) (hh : 0 < h)
    (hn : 2 * T * N * Real.exp T + 4 * π + 2 ≤ c * δ * 4 ^ n)
    (hlow : c * (h * a) ^ (2 * n) * δ - N * (Real.exp T * (2 * h * T) ^ (2 * n)) * (2 * T) ≤ L)
    (hup : L ≤ h ^ (2 * n) + 4 * π * (h / 2) ^ (2 * n)) : False := by
  have hh2n : 0 < h ^ (2 * n) := by positivity
  have hhalf : (h / 2) ^ (2 * n) ≤ h ^ (2 * n) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have e5 := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 4 * π)
  have hGlow : (h * a) ^ (2 * n) = h ^ (2 * n) * a ^ (2 * n) := mul_pow _ _ _
  have hGup : (2 * h * T) ^ (2 * n) = h ^ (2 * n) * (4 ^ n * T ^ (2 * n)) := by
    rw [show (4 : ℝ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num]; ring
  rw [hGlow, hGup] at hlow
  have hchain : h ^ (2 * n) * (c * a ^ (2 * n) * δ - N * (Real.exp T * (4 ^ n * T ^ (2 * n))) *
      (2 * T)) ≤ h ^ (2 * n) * (1 + 4 * π) := by linear_combination hlow + hup + e5
  have hdiv := le_of_mul_le_mul_left hchain hh2n
  have ha4 : (4 : ℝ) ^ n * (4 ^ n * T ^ (2 * n)) ≤ a ^ (2 * n) := by
    have : (4 * T) ^ (2 * n) ≤ a ^ (2 * n) := pow_le_pow_left₀ (by positivity) ha _
    calc (4 : ℝ) ^ n * (4 ^ n * T ^ (2 * n)) = (4 * T) ^ (2 * n) := by ring
      _ ≤ _ := this
  have hP : 1 ≤ (4 : ℝ) ^ n * T ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hT1)
  have hca : c * ((4 : ℝ) ^ n * (4 ^ n * T ^ (2 * n))) * δ ≤ c * a ^ (2 * n) * δ := by
    have := mul_le_mul_of_nonneg_left ha4 hc.le
    exact mul_le_mul_of_nonneg_right this hδ.le
  have hkey : (4 ^ n * T ^ (2 * n)) * (c * δ * 4 ^ n - 2 * T * N * Real.exp T) ≤
      1 + 4 * π := by linear_combination hdiv + hca
  have hpos : 4 * π + 2 ≤ c * δ * 4 ^ n - 2 * T * N * Real.exp T := by linarith
  have hX : 0 ≤ c * δ * 4 ^ n - 2 * T * N * Real.exp T :=
    le_trans (by positivity) hpos
  have := mul_nonneg (sub_nonneg.mpr hP) hX
  nlinarith [Real.pi_pos]

/-- **Hardy's moment engine.** -/
theorem hardy_engine (f : ℝ → ℝ) (hfc : Continuous f) {N : ℝ} (hfN : ∀ t, |f t| ≤ N)
    (φ : ℝ → ℂ) (κ : ℝ) (hκ : |κ| ≤ 2)
    (hlim : ∀ β : ℝ, 0 ≤ β → β < π / 4 →
      Tendsto (fun η : ℝ => ∫ t : ℝ, (f t : ℂ) * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t)) (𝓝[>] 0)
        (𝓝 (2 * π * (φ β + κ * Real.cos (β / 2)))))
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hφ : ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ‖φ (π / 4 - γ)‖ ≤ C₁ / γ * Real.exp (-1 / (4 * γ)))
    (hnz : ∀ T : ℝ, ∃ t, T ≤ t ∧ f t ≠ 0) :
    ¬ ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → 0 ≤ f t := by
  rintro ⟨T₀, hT₀⟩
  have hN : 0 ≤ N := le_trans (abs_nonneg _) (hfN 0)
  obtain ⟨T, hT1, hTT₀⟩ : ∃ T : ℝ, 1 ≤ T ∧ T₀ ≤ T := ⟨max T₀ 1, le_max_right _ _, le_max_left _ _⟩
  have hposT : ∀ t, T ≤ |t| → 0 ≤ f t := fun t ht => hT₀ t (le_trans hTT₀ ht)
  -- integrability of the regularized moments
  have hgint : ∀ β η : ℝ, 0 < η →
      Integrable (fun t : ℝ => Real.exp (-η ^ 2 * t ^ 2 + β * t)) := by
    intro β η hη
    have hb : (-(η : ℂ) ^ 2).re < 0 := by
      have : (-(η : ℂ) ^ 2) = ((-η ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]; nlinarith
    have := (integrable_cexp_quadratic' hb (β : ℂ) 0).norm
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [add_zero]
    rw [show -(η : ℂ) ^ 2 * (t : ℂ) ^ 2 + β * t = ((-η ^ 2 * t ^ 2 + β * t : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp, ofReal_re]
  have hfint : ∀ β η : ℝ, 0 < η →
      Integrable (fun t : ℝ => f t * Real.exp (-η ^ 2 * t ^ 2 + β * t)) := by
    intro β η hη
    refine ((hgint β η hη).const_mul N).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hfN t) (Real.exp_pos _).le
  -- the real moments converge
  have hRlim : ∀ β : ℝ, 0 ≤ β → β < π / 4 →
      Tendsto (fun η => ∫ t : ℝ, f t * Real.exp (-η ^ 2 * t ^ 2 + β * t)) (𝓝[>] 0)
        (𝓝 (2 * π * ((φ β).re + κ * Real.cos (β / 2)))) := by
    intro β hβ0 hβ
    have hc : ∀ η : ℝ, (∫ t : ℝ, (f t : ℂ) * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t)) =
        ((∫ t : ℝ, f t * Real.exp (-η ^ 2 * t ^ 2 + β * t) : ℝ) : ℂ) := by
      intro η
      rw [← integral_complex_ofReal]
      congr 1 with t
      push_cast
      ring_nf
    have h := (Complex.continuous_re.tendsto _).comp (hlim β hβ0 hβ)
    have e : (2 * π * (φ β + κ * Real.cos (β / 2)) : ℂ).re =
        2 * π * ((φ β).re + κ * Real.cos (β / 2)) := by
      rw [show (2 * π * (φ β + κ * Real.cos (β / 2)) : ℂ) =
        ((2 * π : ℝ) : ℂ) * (φ β + ((κ * Real.cos (β / 2) : ℝ) : ℂ)) by push_cast; ring,
        re_ofReal_mul, add_re, ofReal_re]
    rw [e] at h
    refine h.congr (fun η => ?_)
    simp only [Function.comp_apply, hc η, ofReal_re]
  -- a point where `f > 0`, far to the right, and an interval around it
  obtain ⟨a, ha, hfa⟩ := hnz (4 * T)
  have ha0 : 0 < a := by linarith
  have hfa0 : 0 < f a := lt_of_le_of_ne (hposT a (by rw [abs_of_pos ha0]; linarith)) (Ne.symm hfa)
  obtain ⟨c, hc0, hcdef⟩ : ∃ c : ℝ, 0 < c ∧ c = f a / 2 := ⟨f a / 2, by positivity, rfl⟩
  obtain ⟨δ₀, hδ₀, hδf⟩ := Metric.continuousAt_iff.mp hfc.continuousAt c hc0
  obtain ⟨δ, hδ0, hδδ₀⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ := ⟨δ₀ / 2, by linarith, by linarith⟩
  have hfδ : ∀ t ∈ Icc a (a + δ), c ≤ f t := by
    intro t ht
    have h1 : dist t a < δ₀ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have h2 := hδf h1
    rw [Real.dist_eq] at h2
    have := (abs_lt.mp h2).1
    linarith
  -- the order `n`
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((2 * T * N * Real.exp T + 4 * π + 2) / (c * δ)) (by norm_num : (1 : ℝ) < 4)
  have hn' : 2 * T * N * Real.exp T + 4 * π + 2 ≤ c * δ * 4 ^ n := by
    rw [div_lt_iff₀ (by positivity)] at hn; linarith
  -- the step `h`
  have hD0 : 0 ≤ 2 * π * 4 ^ n * C₁ * (Nat.factorial (2 * n + 2) : ℝ) *
      (4 * (2 * n + 1)) ^ (2 * n + 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC₁) (by positivity)) (by positivity)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * π * 4 ^ n * C₁ * (Nat.factorial (2 * n + 2) : ℝ) *
      (4 * (2 * n + 1)) ^ (2 * n + 2) := ⟨_, rfl⟩
  rw [← hD] at hD0
  have hn1 : (0 : ℝ) < 4 * (2 * n + 1) := by positivity
  obtain ⟨h, hh0, hh1, hh2, hh3⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 / T ∧ h ≤ 1 / (4 * (2 * n + 1)) ∧
      h ≤ 1 / (D + 1) :=
    ⟨min (min (1 / T) (1 / (4 * (2 * n + 1)))) (1 / (D + 1)),
      lt_min (lt_min (by positivity) (by positivity)) (by positivity),
      le_trans (min_le_left _ _) (min_le_left _ _), le_trans (min_le_left _ _) (min_le_right _ _),
      min_le_right _ _⟩
  have hhT : h * T ≤ 1 := by
    calc h * T ≤ 1 / T * T := mul_le_mul_of_nonneg_right hh1 (by linarith)
      _ = 1 := one_div_mul_cancel (by linarith)
  have hhn : (2 * n + 1) * h ≤ 1 / 4 := by
    calc (2 * n + 1) * h ≤ (2 * n + 1) * (1 / (4 * (2 * n + 1))) :=
          mul_le_mul_of_nonneg_left hh2 (by positivity)
      _ = 1 / 4 := by rw [mul_one_div, div_eq_iff hn1.ne']; ring
  have hhD : 2 * π * 4 ^ n * C₁ * (Nat.factorial (2 * n + 2) : ℝ) *
      (4 * (2 * n + 1)) ^ (2 * n + 2) * h ≤ 1 := by
    rw [← hD]
    calc D * h ≤ (D + 1) * (1 / (D + 1)) := mul_le_mul (by linarith) hh3 hh0.le (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = π / 4 - (2 * n + 1) * h := ⟨_, rfl⟩
  have hnh : 0 ≤ (2 * n + 1) * h := by positivity
  have hα0 : 0 ≤ α := by rw [hα]; linarith [Real.pi_gt_three]
  have hα1 : α ≤ 1 := by rw [hα]; linarith [Real.pi_lt_four]
  have hβm : ∀ m ∈ Finset.range (2 * n + 1), 0 ≤ α + m * h ∧ α + m * h < π / 4 := by
    intro m hm
    have hm' : (m : ℝ) ≤ 2 * n := by
      have := Finset.mem_range.mp hm; exact_mod_cast Nat.lt_succ_iff.mp this
    refine ⟨add_nonneg hα0 (by positivity), ?_⟩
    rw [hα]; nlinarith
  -- the combined moments: the sum is the weighted moment, and it converges
  have hWsum : ∀ η t : ℝ, f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t) =
      ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
        (f t * Real.exp (-η ^ 2 * t ^ 2 + (α + m * h) * t)) := by
    intro η t
    rw [hweight, weight_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.exp_add]; ring
  have hint : ∀ η : ℝ, 0 < η →
      Integrable (fun t => f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t)) := by
    intro η hη
    rw [show (fun t => f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t)) = fun t =>
      ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
        (f t * Real.exp (-η ^ 2 * t ^ 2 + (α + m * h) * t)) from funext (hWsum η)]
    exact integrable_finsetSum _ fun m _ => (hfint (α + m * h) η hη).const_mul _
  have hSeq : ∀ η : ℝ, 0 < η →
      ∑ m ∈ Finset.range (2 * n + 1), ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
        (∫ t : ℝ, f t * Real.exp (-η ^ 2 * t ^ 2 + (α + m * h) * t)) =
      ∫ t : ℝ, f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t) := by
    intro η hη
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun (m : ℕ) _ => (hfint (α + (m : ℝ) * h) η hη).const_mul
      ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ))]
    congr 1 with t
    rw [hWsum]
  have hlim2 : Tendsto (fun η => ∫ t : ℝ, f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t))
      (𝓝[>] 0) (𝓝 (∑ m ∈ Finset.range (2 * n + 1),
        ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ)) *
          (2 * π * ((φ (α + m * h)).re + κ * Real.cos ((α + m * h) / 2))))) := by
    have hS := tendsto_finsetSum (Finset.range (2 * n + 1)) fun m hm =>
      (hRlim (α + m * h) (hβm m hm).1 (hβm m hm).2).const_mul
        ((-1) ^ (2 * n - m) * (Nat.choose (2 * n) m : ℝ))
    refine hS.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη using hSeq η hη
  -- the lower bound passes to the limit
  have hlowlim : Tendsto (fun η : ℝ => c * (Real.exp (-η ^ 2 * (a + δ) ^ 2) * (h * a) ^ (2 * n)) *
      δ - N * (Real.exp T * (2 * h * T) ^ (2 * n)) * (2 * T)) (𝓝[>] 0)
      (𝓝 (c * (Real.exp (-(0 : ℝ) ^ 2 * (a + δ) ^ 2) * (h * a) ^ (2 * n)) * δ -
        N * (Real.exp T * (2 * h * T) ^ (2 * n)) * (2 * T))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Continuous.tendsto
    fun_prop
  have hle : ∀ᶠ η in 𝓝[>] (0 : ℝ), c * (Real.exp (-η ^ 2 * (a + δ) ^ 2) * (h * a) ^ (2 * n)) *
      δ - N * (Real.exp T * (2 * h * T) ^ (2 * n)) * (2 * T) ≤
        ∫ t : ℝ, f t * (Real.exp (-η ^ 2 * t ^ 2) * hweight α h n t) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact moment_lower f n hfN hposT (by linarith) (by linarith) hδ0 hfδ hc0 hh0 hhT hα0 hα1
      (hint η hη)
  have hLlow := le_of_tendsto_of_tendsto hlowlim hlim2 hle
  have e0 : c * (Real.exp (-(0 : ℝ) ^ 2 * (a + δ) ^ 2) * (h * a) ^ (2 * n)) * δ =
      c * (h * a) ^ (2 * n) * δ := by simp
  rw [e0] at hLlow
  -- the upper bound
  have hφm := phi_bound_on_grid φ n hC₁ hh0 hα hhn hφ
  have hup := moment_upper φ n hκ hh0 hφm
  have hstep := step_bound n hC₁ hh0 hhD
  exact final_arith n hc0 hδ0 hT1 ha hN hh0 hn' hLlow (by linarith [hup, hstep])

end ABT.FE.Hardy

/-!
## Hardy, part 6: the theorem

`F(t) = Λ(1/2 + it)` is real, even, continuous and bounded (part 3); its regularized exponential
moments converge to `2π(φ(β) - 2 cos(β/2))` (parts 2-4); `φ` vanishes to infinite order at
`β = π/4` (part 1); `F` does not vanish on any ray (identity theorem for `ζ` on `ℂ ∖ {1}`). The
engine (part 5) forbids a constant sign of `F`, hence of `Z = F/|Γ_ℝ|`, on any `[T₀, ∞)`.
-/

namespace ABT.FE.Hardy

/-- `F(t) = Λ(1/2 + it)`, real by the functional equation (`Lambda_critS_im`). -/
noncomputable def hardyF (t : ℝ) : ℝ := (completedRiemannZeta (critS t)).re

theorem continuous_hardyF : Continuous hardyF :=
  Complex.continuous_re.comp continuous_Lambda_critS

theorem hardyF_ofReal (t : ℝ) : (hardyF t : ℂ) = completedRiemannZeta (critS t) :=
  (Lambda_critS_real t).symm

theorem hardyF_neg (t : ℝ) : hardyF (-t) = hardyF t := by
  unfold hardyF
  have : critS (-t) = 1 - critS t := by unfold critS; push_cast; ring
  rw [this, completedRiemannZeta_one_sub]

theorem abs_hardyF_le (t : ℝ) : |hardyF t| ≤ ∫ v : ℝ, ‖thetaK v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_completedRiemannZeta_critS_le integrable_thetaK t)

theorem hardyZ_eq (t : ℝ) : hardyZ t = hardyF t / ‖Complex.Gammaℝ (critS t)‖ := rfl

theorem hardyF_eq_zero_iff (t : ℝ) : hardyF t = 0 ↔ riemannZeta (critS t) = 0 := by
  rw [riemannZeta_critS_eq_zero_iff, hardyZ_eq, div_eq_zero_iff]
  have := norm_ne_zero_iff.mpr (Gammaℝ_critS_ne_zero t)
  tauto

/-- `ζ` does not vanish identically on any ray of the critical line (identity theorem). -/
theorem exists_riemannZeta_critS_ne_zero (T : ℝ) :
    ∃ t, T ≤ t ∧ riemannZeta (critS t) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hfreq : ∃ᶠ z in 𝓝[≠] (critS T), riemannZeta z = 0 := by
    have htend : Tendsto critS (𝓝[>] T) (𝓝[≠] (critS T)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_critS.tendsto T).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.im h
      rw [critS_im, critS_im] at this
      exact (ne_of_gt ht) this
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using hcon t (le_of_lt ht)
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have h0 := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_frequently_eq_zero hU
    (by simpa using critS_ne_one T) hfreq
  have h2 : riemannZeta 2 = 0 := by
    simpa using h0 (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h2

theorem exists_hardyF_ne_zero (T : ℝ) : ∃ t, T ≤ t ∧ hardyF t ≠ 0 := by
  obtain ⟨t, ht, hz⟩ := exists_riemannZeta_critS_ne_zero T
  exact ⟨t, ht, fun h => hz ((hardyF_eq_zero_iff t).mp h)⟩

/-- On the imaginary axis `K(iβ) = φ(β) - 2 cos(β/2)`. -/
theorem thetaK_I_mul (β : ℝ) :
    thetaK (β * I) = thetaPhi β + ((-2 : ℝ) : ℂ) * (Real.cos (β / 2) : ℂ) := by
  unfold thetaK thetaPhi
  rw [show (β : ℂ) * I / 2 = ((β / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I,
    ← ofReal_cos, show 2 * ((β : ℂ) * I) = 2 * β * I by ring]
  push_cast; ring

/-- The regularized moments of `F` (parts 2-4 instantiated). -/
theorem tendsto_hardyF_gauss {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < π / 4) :
    Tendsto (fun η : ℝ => ∫ t : ℝ, (hardyF t : ℂ) * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t))
      (𝓝[>] 0) (𝓝 (2 * π * (thetaPhi β + ((-2 : ℝ) : ℂ) * (Real.cos (β / 2) : ℂ)))) := by
  have hKb : ∀ β' : ℝ, 0 ≤ β' → β' < π / 4 → ∃ C, ∀ z : ℂ, |z.im| ≤ β' → ‖thetaK z‖ ≤ C :=
    fun β' h0 h1 => ⟨stripC β', fun z hz => (norm_thetaK_le h0 h1 hz).trans
      (mul_le_of_le_one_right (stripC_pos h0 h1).le
        (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg z.re])))⟩
  have h := tendsto_integral_f_gauss thetaK (fun z hz => differentiableAt_thetaK hz) hKb
    integrable_thetaK (fun t => completedRiemannZeta (critS t))
    (completedRiemannZeta_critS_eq integrable_thetaK) hβ0 hβ
  rw [thetaK_I_mul] at h
  simpa only [hardyF_ofReal] using h

/-- **Hardy's theorem (1914), sign-change form**: `∀ T₀, ∃ a b, T₀ ≤ a ∧ a < b ∧ Z(a) Z(b) < 0`. -/
theorem hardyZ_sign_change (T₀ : ℝ) :
    ∃ a b : ℝ, T₀ ≤ a ∧ a < b ∧ hardyZ a * hardyZ b < 0 := by
  by_contra hcon
  push Not at hcon
  have hF : ∀ a b : ℝ, T₀ ≤ a → a < b → 0 ≤ hardyF a * hardyF b := by
    intro a b ha hab
    have pa := norm_pos_iff.mpr (Gammaℝ_critS_ne_zero a)
    have pb := norm_pos_iff.mpr (Gammaℝ_critS_ne_zero b)
    have pa' := pa.ne'
    have pb' := pb.ne'
    have e : hardyF a * hardyF b = (hardyZ a * hardyZ b) *
        (‖Complex.Gammaℝ (critS a)‖ * ‖Complex.Gammaℝ (critS b)‖) := by
      rw [hardyZ_eq, hardyZ_eq]; field_simp
    rw [e]; exact mul_nonneg (hcon a b ha hab) (by positivity)
  obtain ⟨t₁, ht₁, hne⟩ := exists_hardyF_ne_zero T₀
  have hC₁ : 0 ≤ thetaC * π / 4 :=
    div_nonneg (mul_nonneg thetaC_nonneg Real.pi_pos.le) (by norm_num)
  have hφ : ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ‖thetaPhi (π / 4 - γ)‖ ≤ thetaC * π / 4 / γ * Real.exp (-1 / (4 * γ)) := by
    intro γ hγ0 hγ1; rw [div_div]; exact norm_thetaPhi_le hγ0 hγ1
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hsign : ∀ t, T₀ ≤ t → hardyF t ≤ 0 := by
      intro t ht
      rcases lt_trichotomy t t₁ with h | h | h
      · have := hF t t₁ ht h; nlinarith
      · rw [h]; exact hneg.le
      · have := hF t₁ t ht₁ h; nlinarith
    refine hardy_engine (fun t => -hardyF t) continuous_hardyF.neg (N := ∫ v : ℝ, ‖thetaK v‖)
      (fun t => by simpa only [abs_neg] using abs_hardyF_le t) (fun β => -thetaPhi β) 2
          (by norm_num)
      ?_ hC₁ ?_ ?_ ⟨T₀, ?_⟩
    · intro β hβ0 hβ
      have h := (tendsto_hardyF_gauss hβ0 hβ).neg
      have e1 : ∀ η : ℝ, (∫ t : ℝ, ((-hardyF t : ℝ) : ℂ) * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t)) =
          -(∫ t : ℝ, (hardyF t : ℂ) * cexp (-(η : ℂ) ^ 2 * t ^ 2 + β * t)) := by
        intro η; rw [← integral_neg]; congr 1 with t; push_cast; ring
      have e2 : (2 * π * (-thetaPhi β + ((2 : ℝ) : ℂ) * (Real.cos (β / 2) : ℂ)) : ℂ) =
          -(2 * π * (thetaPhi β + ((-2 : ℝ) : ℂ) * (Real.cos (β / 2) : ℂ))) := by push_cast; ring
      rw [e2]; exact h.congr (fun η => (e1 η).symm)
    · intro γ hγ0 hγ1; rw [norm_neg]; exact hφ γ hγ0 hγ1
    · intro T; obtain ⟨t, ht, h⟩ := exists_hardyF_ne_zero T; exact ⟨t, ht, neg_ne_zero.mpr h⟩
    · intro t ht
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht; linarith [hsign t ht]
      · rw [abs_of_nonpos h0] at ht; rw [← hardyF_neg]; linarith [hsign (-t) ht]
  · have hsign : ∀ t, T₀ ≤ t → 0 ≤ hardyF t := by
      intro t ht
      rcases lt_trichotomy t t₁ with h | h | h
      · have := hF t t₁ ht h; nlinarith
      · rw [h]; exact hpos.le
      · have := hF t₁ t ht₁ h; nlinarith
    refine hardy_engine hardyF continuous_hardyF (N := ∫ v : ℝ, ‖thetaK v‖) abs_hardyF_le
      thetaPhi (-2) (by norm_num) (fun β hβ0 hβ => tendsto_hardyF_gauss hβ0 hβ) hC₁ hφ
      exists_hardyF_ne_zero ⟨T₀, ?_⟩
    intro t ht
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht; exact hsign t ht
    · rw [abs_of_nonpos h0] at ht; rw [← hardyF_neg]; exact hsign (-t) ht

/-- **Hardy's theorem (1914)**: `∀ T₀ : ℝ, ∃ τ : ℝ, T₀ ≤ τ ∧ ζ(1/2 + iτ) = 0`. -/
theorem hardy_zeros_unbounded (T₀ : ℝ) : ∃ τ : ℝ, T₀ ≤ τ ∧ riemannZeta (critS τ) = 0 := by
  obtain ⟨a, b, ha, hab, hZ⟩ := hardyZ_sign_change T₀
  obtain ⟨τ, hτ, hz⟩ := exists_zero_critS_of_sign_change hab.le hZ.le
  exact ⟨τ, le_trans ha hτ.1, hz⟩

/-- **Hardy's theorem**: `{τ : ℝ | ζ(1/2 + iτ) = 0}` is infinite. -/
theorem hardy_infinitely_many_zeros : Set.Infinite {τ : ℝ | riemannZeta (critS τ) = 0} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨τ, hτ, hz⟩ := hardy_zeros_unbounded (M + 1)
  have := hM hz
  linarith

/-- **Hardy's theorem**: `{s : ℂ | Re s = 1/2 ∧ ζ(s) = 0}` is infinite. -/
theorem hardy_infinitely_many_zeros_on_line :
    Set.Infinite {s : ℂ | s.re = 1 / 2 ∧ riemannZeta s = 0} := by
  have hinj : Set.InjOn critS {τ : ℝ | riemannZeta (critS τ) = 0} := by
    intro x _ y _ h
    have := congrArg Complex.im h
    rwa [critS_im, critS_im] at this
  refine (Set.Infinite.image hinj hardy_infinitely_many_zeros).mono ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨critS_re τ, hτ⟩

end ABT.FE.Hardy
