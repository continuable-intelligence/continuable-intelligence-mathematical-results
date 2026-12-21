import Mathlib

/-!
# Taylor coefficients of a Schur function up to order three

Let `h(ζ) = ζ (h₁ + ζ (h₂ + ζ φ₃(ζ)))` be analytic and bounded by one on the open unit disc, so that
`h(0) = 0` and `h₁, h₂, h₃ = φ₃(0)` are its first three Taylor coefficients. Then (`schur_three`)
`|h₂| ≤ 1 - |h₁|²` and `|h₃ (1 - |h₁|²) + h̄₁ h₂²| ≤ (1 - |h₁|²)² - |h₂|²`.
These are the first two steps of Schur's algorithm: the Schwarz lemma makes `φ = h / ζ` a Schur
function (`schwarz_quot`), the Schwarz-Pick lemma at the centre bounds `φ'(0) = h₂`, and the
same two lemmas applied to the first Schur transform `ψ = (φ - h₁) / (ζ (1 - h̄₁ φ))` bound
`ψ'(0) = (h₃ (1 - |h₁|²) + h̄₁ h₂²) / (1 - |h₁|²)²` by `1 - |ψ(0)|²`, `ψ(0) = h₂ / (1 - |h₁|²)`.

`schwarz_pick` is copied verbatim from the package `tetrablock-parrott-four-by-four` (which copied
it from `pentablock-rational-dilation`); `schwarz_pick_le` is its form for a bound that may be
attained.
-/

set_option autoImplicit false

open Set Metric
open scoped ComplexConjugate

namespace TridiscParrott

/-- The Schwarz-Pick inequality at the centre of the disc. -/
theorem schwarz_pick {g : ℂ → ℂ} {C : ℝ} {g' : ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ < C) (hd : HasDerivAt g g' 0) :
    C * ‖g'‖ ≤ C ^ 2 - ‖g 0‖ ^ 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hC0 : 0 < C := (norm_nonneg _).trans_lt (hC 0 h0)
  have hpos : 0 < C ^ 2 - ‖g 0‖ ^ 2 := by nlinarith [hC 0 h0, norm_nonneg (g 0)]
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (C : ℂ) ^ 2 - conj (g 0) * g z ≠ 0 := by
    intro z hz h
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_pow, Complex.norm_real, norm_mul, Complex.norm_conj, Real.norm_eq_abs, sq_abs] at h1
    nlinarith [hC 0 h0, hC z hz, norm_nonneg (g 0), norm_nonneg (g z)]
  let h : ℂ → ℂ := fun z => (C : ℂ) * (g z - g 0) / ((C : ℂ) ^ 2 - conj (g 0) * g z)
  have hh0 : h 0 = 0 := by simp [h]
  have hdiff : DifferentiableOn ℂ h (ball 0 1) :=
    ((hg.sub_const _).const_mul _).div ((hg.const_mul _).const_sub _) hden
  have hmaps : MapsTo h (ball 0 1) (closedBall (h 0) 1) := by
    intro z hz
    rw [hh0, mem_closedBall_zero_iff]
    change ‖(C : ℂ) * (g z - g 0) / ((C : ℂ) ^ 2 - conj (g 0) * g z)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden z hz))]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have e : ‖(C : ℂ) ^ 2 - conj (g 0) * g z‖ ^ 2 - ‖(C : ℂ) * (g z - g 0)‖ ^ 2 =
        (C ^ 2 - ‖g 0‖ ^ 2) * (C ^ 2 - ‖g z‖ ^ 2) := by
      simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have : 0 ≤ (C ^ 2 - ‖g 0‖ ^ 2) * (C ^ 2 - ‖g z‖ ^ 2) :=
      mul_nonneg hpos.le (by nlinarith [hC z hz, norm_nonneg (g z)])
    linarith
  have hder := ((hd.sub_const (g 0)).const_mul (C : ℂ)).div
    ((hd.const_mul (conj (g 0))).const_sub ((C : ℂ) ^ 2)) (hden 0 h0)
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball hdiff hmaps one_pos
  have hval : deriv h 0 = (C : ℂ) * g' / ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) := by
    have hc : (C : ℂ) ^ 2 - conj (g 0) * g 0 = ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    have hne : ((C ^ 2 - ‖g 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    have h2 : deriv h 0 = _ := hder.deriv
    rw [h2, hc, sub_self, mul_zero, zero_mul, sub_zero]
    field_simp
  rw [hval, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hC0.le,
    Real.norm_of_nonneg hpos.le, div_le_one hpos] at hle
  exact hle

/-- The Schwarz-Pick inequality at the centre for a function bounded by one, the bound allowed to
be attained: `|g'(0)| ≤ 1 - |g(0)|²`. -/
theorem schwarz_pick_le {g : ℂ → ℂ} {g' : ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) (hd : HasDerivAt g g' 0) :
    ‖g'‖ ≤ 1 - ‖g 0‖ ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min (ε / 3) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ ε / 3 := min_le_left _ _
  have hδ2 : δ ≤ 1 := min_le_right _ _
  have h := schwarz_pick hg (C := 1 + δ) (fun z hz => (hb z hz).trans_lt (by linarith)) hd
  nlinarith [norm_nonneg g', norm_nonneg (g 0), mul_nonneg hδ0.le (norm_nonneg g')]

/-- The derivative at the origin of `z ↦ c + z k(z)` is `k(0)`. -/
theorem hasDerivAt_add_mul {c : ℂ} {k : ℂ → ℂ} (hk : DifferentiableAt ℂ k 0) :
    HasDerivAt (fun z => c + z * k z) (k 0) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).mul hk.hasDerivAt).const_add c
  simpa using h

/-- **Schwarz lemma, quotient form.** If `z ↦ z k(z)` is bounded by one on the open unit disc,
then so is `k`. -/
theorem schwarz_quot {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖z * k z‖ ≤ 1) : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ ≤ 1 := by
  have hd : DifferentiableOn ℂ (fun z => z * k z) (ball 0 1) := differentiableOn_id.mul hk
  have hmaps : MapsTo (fun z => z * k z) (ball 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (hb z hz)
  intro z hz
  rcases eq_or_ne z 0 with rfl | hne
  · have hk0 : DifferentiableAt ℂ k 0 := hk.differentiableAt (ball_mem_nhds _ one_pos)
    have hder := hasDerivAt_add_mul (c := 0) hk0
    simp only [zero_add] at hder
    have hmaps' : MapsTo (fun z => z * k z) (ball 0 1) (closedBall ((fun z => z * k z) 0) 1) := by
      simpa using hmaps
    have := Complex.norm_deriv_le_one_of_mapsTo_ball hd hmaps' one_pos
    rwa [hder.deriv] at this
  · have h := Complex.norm_le_norm_of_mapsTo_ball hd hmaps (by simp) (mem_ball_zero_iff.1 hz)
    rw [norm_mul] at h
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hne
    nlinarith [norm_nonneg (k z)]

/-- The identity behind the Möbius map: `|1 - c̄ w|² - |w - c|² = (1 - |c|²)(1 - |w|²)`. -/
theorem norm_sq_moebius (c w : ℂ) :
    ‖1 - conj c * w‖ ^ 2 - ‖w - c‖ ^ 2 = (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **The order-three Schur conditions.** If `h(ζ) = ζ (h₁ + ζ (h₂ + ζ φ₃(ζ)))`, with
`φ₃` analytic on the open unit disc, is bounded by one there, then `|h₂| ≤ 1 - |h₁|²` and
`|h₃ (1 - |h₁|²) + h̄₁ h₂²| ≤ (1 - |h₁|²)² - |h₂|²` with `h₃ = φ₃(0)`. -/
theorem schur_three {h₁ h₂ : ℂ} {φ₃ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ₃ (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖z * (h₁ + z * (h₂ + z * φ₃ z))‖ ≤ 1) :
    ‖h₂‖ ≤ 1 - ‖h₁‖ ^ 2 ∧
      ‖φ₃ 0 * ((1 - ‖h₁‖ ^ 2 : ℝ) : ℂ) + conj h₁ * h₂ ^ 2‖ ≤ (1 - ‖h₁‖ ^ 2) ^ 2 - ‖h₂‖ ^ 2 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn0 : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := ball_mem_nhds _ one_pos
  set φ₂ : ℂ → ℂ := fun z => h₂ + z * φ₃ z with hφ₂
  set φ : ℂ → ℂ := fun z => h₁ + z * φ₂ z with hφdef
  have d2 : DifferentiableOn ℂ φ₂ (ball 0 1) := (differentiableOn_id.mul hφ).const_add _
  have d1 : DifferentiableOn ℂ φ (ball 0 1) := (differentiableOn_id.mul d2).const_add _
  have hφb : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := schwarz_quot d1 hb
  have der1 : HasDerivAt φ h₂ 0 := by
    have := hasDerivAt_add_mul (c := h₁) (d2.differentiableAt hn0)
    convert this using 1
    simp [hφ₂]
  have der2 : HasDerivAt φ₂ (φ₃ 0) 0 := hasDerivAt_add_mul (hφ.differentiableAt hn0)
  have hφ0 : φ 0 = h₁ := by simp [hφdef]
  have first : ‖h₂‖ ≤ 1 - ‖h₁‖ ^ 2 := by
    have := schwarz_pick_le d1 hφb der1
    rwa [hφ0] at this
  refine ⟨first, ?_⟩
  have hh1 : ‖h₁‖ ≤ 1 := by simpa [hφ0] using hφb 0 h0
  rcases hh1.lt_or_eq with hlt | heq
  · have hδ : 0 < 1 - ‖h₁‖ ^ 2 := by nlinarith [norm_nonneg h₁]
    set D : ℂ → ℂ := fun z => 1 - conj h₁ * φ z with hD
    have hDne : ∀ z ∈ ball (0 : ℂ) 1, D z ≠ 0 := by
      intro z hz hDz
      have h1 : conj h₁ * φ z = 1 := by
        have := sub_eq_zero.1 hDz; exact this.symm
      have h2 := congrArg norm h1
      rw [norm_mul, Complex.norm_conj, norm_one] at h2
      nlinarith [hφb z hz, norm_nonneg h₁, norm_nonneg (φ z)]
    have dD : DifferentiableOn ℂ D (ball 0 1) := (d1.const_mul _).const_sub _
    set ψ : ℂ → ℂ := fun z => φ₂ z / D z with hψ
    have dψ : DifferentiableOn ℂ ψ (ball 0 1) := d2.div dD hDne
    have hψb : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1 := by
      refine schwarz_quot dψ fun z hz => ?_
      have hDz := hDne z hz
      have e : z * ψ z = (φ z - h₁) / D z := by
        simp only [hψ, hφdef]; field_simp; ring
      rw [e, norm_div, div_le_one (norm_pos_iff.2 hDz)]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have id := norm_sq_moebius h₁ (φ z)
      have : 0 ≤ (1 - ‖h₁‖ ^ 2) * (1 - ‖φ z‖ ^ 2) :=
        mul_nonneg hδ.le (by nlinarith [hφb z hz, norm_nonneg (φ z)])
      simp only [hD] at id ⊢
      linarith
    have hD0 : D 0 = ((1 - ‖h₁‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hD, hφ0]
      rw [Complex.conj_mul']; push_cast; ring
    have hD0ne : D 0 ≠ 0 := hDne 0 h0
    have derD : HasDerivAt D (-(conj h₁ * h₂)) 0 := by
      have := (der1.const_mul (conj h₁)).const_sub 1
      simpa [hD] using this
    have derψ := der2.div derD hD0ne
    have hφ₂0 : φ₂ 0 = h₂ := by simp [hφ₂]
    have key := schwarz_pick_le dψ hψb derψ
    have hψ0 : ψ 0 = h₂ / ((1 - ‖h₁‖ ^ 2 : ℝ) : ℂ) := by simp only [hψ, hφ₂0, hD0]
    rw [hψ0, hφ₂0, hD0] at key
    set δ : ℝ := 1 - ‖h₁‖ ^ 2 with hδdef
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    have enum : φ₃ 0 * (δ : ℂ) - h₂ * -(conj h₁ * h₂) = φ₃ 0 * (δ : ℂ) + conj h₁ * h₂ ^ 2 := by
      ring
    rw [enum, norm_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le] at key
    rw [div_le_iff₀ (by positivity)] at key
    have hsq : (‖h₂‖ / δ) ^ 2 * δ ^ 2 = ‖h₂‖ ^ 2 := by field_simp
    nlinarith [hsq]
  · have hz : ‖h₂‖ ≤ 0 := by rw [heq] at first; linarith
    have h2 : h₂ = 0 := norm_le_zero_iff.1 hz
    simp [h2, heq]

end TridiscParrott
