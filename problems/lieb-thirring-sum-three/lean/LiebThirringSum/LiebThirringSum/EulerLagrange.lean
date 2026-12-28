import LiebThirringSum.FormMinimum

set_option autoImplicit false

/-!
# The Euler–Lagrange equation of the constrained minimum

For `0 ≤ V ≤ M` measurable and a finite family `e_j ∈ L²(ℝ³)`, let `(u, G)` lie in the constraint
set `D = {(u, G) : u ∈ H¹ with weak gradient G, ∫ |u|² = 1, ⟨e_j, u⟩ = 0}` with `q(u, G) = μ`,
the infimum of `q` over `D`. Then for every `H¹` pair `(φ, H)` orthogonal to the family,
`Σ_i ∫ conj(H_i) G_i - ∫ V conj(φ) u = μ ∫ conj(φ) u` (`formPairing_eq_of_formValue_eq_sInf`).

The law: `b = q - μ ∫ |·|²` is nonnegative on the `H¹` pairs orthogonal to the family
(`sInf_mul_le_formValue`) and vanishes at `u`. For complex `c` the expansion
`b(u + c φ) = 2 Re(conj(c) B) + |c|² b(φ)` (`formValue_add_mul`, `integral_add_mul_sq`), with `B`
the difference of the two sides, gives `0 ≤ 2 t Re B + t² b(φ)` at `c = t` and
`0 ≤ 2 t Im B + t² b(φ)` at `c = t i` for every real `t`, so `B = 0` (`discrim_le_zero`).
For the empty family the equation holds on the whole form domain: the minimiser is a weak
eigenfunction with eigenvalue `μ` (`isWeakEigenfunction_of_formValue_eq_sInf`), and a negative
infimum is an eigenvalue with a unit weak eigenfunction (`exists_isWeakEigenfunction_of_sInf_neg`).
-/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff

namespace LiebThirringSum

/-- `|a + c d|² = |a|² + 2 Re(conj(c) conj(d) a) + |c|² |d|²`. -/
theorem norm_add_mul_sq_eq (a c d : ℂ) :
    ‖a + c * d‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * (starRingEnd ℂ c * (starRingEnd ℂ d * a)).re + ‖c‖ ^ 2 * ‖d‖ ^ 2 := by
  have e : a * starRingEnd ℂ (c * d) = starRingEnd ℂ c * (starRingEnd ℂ d * a) := by
    rw [map_mul]
    ring
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_mul, e]
  ring

/-- `w |f|²` is integrable for a measurable weight `0 ≤ w ≤ M` and `f ∈ L²(ℝ³)`. -/
theorem integrable_potential_mul_sq {w : E3 → ℝ} {M : ℝ} (hwm : AEStronglyMeasurable w volume)
    (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M) {f : E3 → ℂ} (hf : MemLp f 2) :
    Integrable (fun x ↦ w x * ‖f x‖ ^ 2) :=
  ((memLp_two_iff_integrable_sq_norm hf.1).1 hf).bdd_mul hwm (c := M)
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hw0 x)]; exact hwM x)

/-- The expansion of `∫ w |f + c g|²` along a complex line, for a measurable weight
`0 ≤ w ≤ M` and `f, g ∈ L²(ℝ³)`:
`∫ w |f + c g|² = ∫ w |f|² + 2 Re(conj(c) ∫ w conj(g) f) + |c|² ∫ w |g|²`. -/
theorem integral_weight_add_mul_sq {w : E3 → ℝ} {M : ℝ} (hwm : AEStronglyMeasurable w volume)
    (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M) {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    (c : ℂ) :
    ∫ x, w x * ‖f x + c * g x‖ ^ 2 =
      (∫ x, w x * ‖f x‖ ^ 2) +
        2 * (starRingEnd ℂ c * ∫ x, (w x : ℂ) * (starRingEnd ℂ (g x) * f x)).re +
          ‖c‖ ^ 2 * ∫ x, w x * ‖g x‖ ^ 2 := by
  have hcm : AEStronglyMeasurable (fun x ↦ (w x : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hwm
  have hF : Integrable (fun x ↦ (w x : ℂ) * (starRingEnd ℂ (g x) * f x)) :=
    (integrable_conj_mul hg hf).bdd_mul hcm (c := M)
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hw0 x)]
        exact hwM x)
  have hFc : Integrable (fun x ↦ starRingEnd ℂ c * ((w x : ℂ) * (starRingEnd ℂ (g x) * f x))) :=
    hF.const_mul _
  have hRi : Integrable
      (fun x ↦ (starRingEnd ℂ c * ((w x : ℂ) * (starRingEnd ℂ (g x) * f x))).re) := by
    have h := Complex.reCLM.integrable_comp hFc
    simpa only [Complex.reCLM_apply] using h
  have hR : ∫ x, (starRingEnd ℂ c * ((w x : ℂ) * (starRingEnd ℂ (g x) * f x))).re =
      (starRingEnd ℂ c * ∫ x, (w x : ℂ) * (starRingEnd ℂ (g x) * f x)).re := by
    have h := Complex.reCLM.integral_comp_comm hFc
    simp only [Complex.reCLM_apply] at h
    rw [h, integral_const_mul]
  have hpt : ∀ x, w x * ‖f x + c * g x‖ ^ 2 =
      w x * ‖f x‖ ^ 2 + 2 * (starRingEnd ℂ c * ((w x : ℂ) * (starRingEnd ℂ (g x) * f x))).re +
        ‖c‖ ^ 2 * (w x * ‖g x‖ ^ 2) := by
    intro x
    have e : starRingEnd ℂ c * ((w x : ℂ) * (starRingEnd ℂ (g x) * f x)) =
        (w x : ℂ) * (starRingEnd ℂ c * (starRingEnd ℂ (g x) * f x)) := by ring
    rw [e, Complex.re_ofReal_mul, norm_add_mul_sq_eq]
    ring
  have h1 : Integrable (fun x ↦ w x * ‖f x‖ ^ 2) := integrable_potential_mul_sq hwm hw0 hwM hf
  have h2 : Integrable
      (fun x ↦ 2 * (starRingEnd ℂ c * ((w x : ℂ) * (starRingEnd ℂ (g x) * f x))).re) :=
    hRi.const_mul 2
  have h12 : Integrable (fun x ↦ w x * ‖f x‖ ^ 2 +
      2 * (starRingEnd ℂ c * ((w x : ℂ) * (starRingEnd ℂ (g x) * f x))).re) := h1.add h2
  have h3 : Integrable (fun x ↦ ‖c‖ ^ 2 * (w x * ‖g x‖ ^ 2)) :=
    (integrable_potential_mul_sq hwm hw0 hwM hg).const_mul _
  simp only [hpt]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul, hR]

/-- The expansion of `∫ |f + c g|²` along a complex line, for `f, g ∈ L²(ℝ³)`:
`∫ |f + c g|² = ∫ |f|² + 2 Re(conj(c) ∫ conj(g) f) + |c|² ∫ |g|²`. -/
theorem integral_add_mul_sq {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) (c : ℂ) :
    ∫ x, ‖f x + c * g x‖ ^ 2 =
      (∫ x, ‖f x‖ ^ 2) + 2 * (starRingEnd ℂ c * ∫ x, starRingEnd ℂ (g x) * f x).re +
        ‖c‖ ^ 2 * ∫ x, ‖g x‖ ^ 2 := by
  have h := integral_weight_add_mul_sq (w := fun _ ↦ (1 : ℝ)) (M := 1)
    aestronglyMeasurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hf hg c
  simpa only [one_mul, Complex.ofReal_one] using h

/-- The expansion of the form `q` along a complex line: for `H¹` pairs `(u, G)`, `(φ, H)`,
`q(u + c φ, G + c H) = q(u, G) + 2 Re(conj(c) B) + |c|² q(φ, H)` with
`B = Σ_i ∫ conj(H_i) G_i - ∫ V conj(φ) u`. -/
theorem formValue_add_mul {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {u φ : E3 → ℂ} {G H : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) (hφ : IsH1WithGradient φ H) (c : ℂ) :
    formValue V (fun x ↦ u x + c * φ x, fun i x ↦ G i x + c * H i x) =
      formValue V (u, G) +
        2 * (starRingEnd ℂ c * ((∑ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * G i x) -
          ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x))).re +
        ‖c‖ ^ 2 * formValue V (φ, H) := by
  have hK : ∑ i : Fin 3, ∫ x, ‖G i x + c * H i x‖ ^ 2 =
      (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) +
        2 * ∑ i : Fin 3, (starRingEnd ℂ c * ∫ x, starRingEnd ℂ (H i x) * G i x).re +
          ‖c‖ ^ 2 * ∑ i : Fin 3, ∫ x, ‖H i x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ integral_add_mul_sq (hu.2 i).1 (hφ.2 i).1 c
  have hP := integral_weight_add_mul_sq hVm hV0 hVM hu.1 hφ.1 c
  have hre : (starRingEnd ℂ c * ((∑ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * G i x) -
      ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x))).re =
      ∑ i : Fin 3, (starRingEnd ℂ c * ∫ x, starRingEnd ℂ (H i x) * G i x).re -
        (starRingEnd ℂ c * ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x)).re := by
    rw [mul_sub, Complex.sub_re, Finset.mul_sum, Complex.re_sum]
  have e1 : formValue V (fun x ↦ u x + c * φ x, fun i x ↦ G i x + c * H i x) =
      (∑ i : Fin 3, ∫ x, ‖G i x + c * H i x‖ ^ 2) - ∫ x, V x * ‖u x + c * φ x‖ ^ 2 := rfl
  have e2 : formValue V (u, G) = (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) - ∫ x, V x * ‖u x‖ ^ 2 := rfl
  have e3 : formValue V (φ, H) = (∑ i : Fin 3, ∫ x, ‖H i x‖ ^ 2) - ∫ x, V x * ‖φ x‖ ^ 2 := rfl
  rw [e1, e2, e3, hK, hP, hre]
  ring

/-- A real `a` with `0 ≤ 2 t a + t² β` for every real `t` is zero. -/
theorem eq_zero_of_forall_two_mul_add_sq_nonneg {a β : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * β) : a = 0 := by
  have hd := discrim_le_zero (a := β) (b := 2 * a) (c := 0) fun t ↦
    calc (0 : ℝ) ≤ 2 * t * a + t ^ 2 * β := h t
      _ = β * (t * t) + 2 * a * t + 0 := by ring
  unfold discrim at hd
  have h2 : a ^ 2 = 0 := le_antisymm (by nlinarith [hd]) (sq_nonneg a)
  exact (pow_eq_zero_iff two_ne_zero).mp h2

/-- **The Euler–Lagrange equation.** For `V` measurable with `0 ≤ V ≤ M`, `e_j ∈ L²(ℝ³)` and
`(u, G)` in the constraint set with `q(u, G) = μ = inf q`: for every `H¹` pair `(φ, H)`
orthogonal to the family, `Σ_i ∫ conj(H_i) G_i - ∫ V conj(φ) u = μ ∫ conj(φ) u`. -/
theorem formPairing_eq_of_formValue_eq_sInf {V : E3 → ℝ} {M : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    {k : ℕ} (e : Fin k → E3 → ℂ) (he : ∀ j, MemLp (e j) 2) {u : E3 → ℂ}
    {G : Fin 3 → E3 → ℂ} (hp : (u, G) ∈ unitConstraintSet e)
    (hmin : formValue V (u, G) = sInf (formValue V '' unitConstraintSet e))
    {φ : E3 → ℂ} {H : Fin 3 → E3 → ℂ} (hφ : IsH1WithGradient φ H)
    (hφe : ∀ j, l2Inner (e j) φ = 0) :
    (∑ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * G i x) -
        ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x) =
      ((sInf (formValue V '' unitConstraintSet e) : ℝ) : ℂ) * ∫ x, starRingEnd ℂ (φ x) * u x := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = sInf (formValue V '' unitConstraintSet e) := ⟨_, rfl⟩
  rw [← hμ] at hmin ⊢
  have hpH : IsH1WithGradient u G := hp.1
  have hpN : ∫ x, ‖u x‖ ^ 2 = 1 := hp.2.1
  have hpe : ∀ j, l2Inner (e j) u = 0 := hp.2.2
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = (∑ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * G i x) -
      ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = ∫ x, starRingEnd ℂ (φ x) * u x := ⟨_, rfl⟩
  rw [← hS, ← hP]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = formValue V (φ, H) - μ * ∫ x, ‖φ x‖ ^ 2 := ⟨_, rfl⟩
  have hb : ∀ c : ℂ, 0 ≤ 2 * (starRingEnd ℂ c * (S - (μ : ℂ) * P)).re + ‖c‖ ^ 2 * β := by
    intro c
    have hw : IsH1WithGradient (fun x ↦ u x + c * φ x) (fun i x ↦ G i x + c * H i x) :=
      isH1_add hpH (isH1_const_mul c hφ)
    have hwe : ∀ j, l2Inner (e j) (fun x ↦ u x + c * φ x) = 0 := fun j ↦ by
      rw [l2Inner_add_right (he j) hpH.1 (hφ.1.const_mul c), l2Inner_const_mul_right, hpe j,
        hφe j, mul_zero, add_zero]
    have h1 : μ * ∫ x, ‖u x + c * φ x‖ ^ 2 ≤
        formValue V (fun x ↦ u x + c * φ x, fun i x ↦ G i x + c * H i x) := by
      rw [hμ]
      exact sInf_mul_le_formValue hV0 hVM e hw hwe
    rw [formValue_add_mul hVm hV0 hVM hpH hφ c, integral_add_mul_sq hpH.1 hφ.1 c, hpN, hmin,
      ← hS, ← hP] at h1
    have hre : (starRingEnd ℂ c * (S - (μ : ℂ) * P)).re =
        (starRingEnd ℂ c * S).re - μ * (starRingEnd ℂ c * P).re := by
      have e : starRingEnd ℂ c * ((μ : ℂ) * P) = (μ : ℂ) * (starRingEnd ℂ c * P) := by ring
      rw [mul_sub, Complex.sub_re, e, Complex.re_ofReal_mul]
    rw [hre, hβ]
    nlinarith [h1]
  have hre0 : (S - (μ : ℂ) * P).re = 0 := by
    refine eq_zero_of_forall_two_mul_add_sq_nonneg (β := β) fun t ↦ ?_
    have h := hb (t : ℂ)
    rw [Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at h
    linarith [h]
  have him0 : (S - (μ : ℂ) * P).im = 0 := by
    refine eq_zero_of_forall_two_mul_add_sq_nonneg (β := β) fun t ↦ ?_
    have h := hb ((t : ℂ) * Complex.I)
    have e1 : (starRingEnd ℂ ((t : ℂ) * Complex.I) * (S - (μ : ℂ) * P)).re =
        t * (S - (μ : ℂ) * P).im := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have e2 : ‖(t : ℂ) * Complex.I‖ ^ 2 = t ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e1, e2] at h
    linarith [h]
  have hB : S - (μ : ℂ) * P = 0 :=
    Complex.ext (by rw [hre0, Complex.zero_re]) (by rw [him0, Complex.zero_im])
  exact sub_eq_zero.mp hB

/-- **Eigenfunctions on the orthogonal complement.** For `V` measurable with `0 ≤ V ≤ M`, `V = 0`
outside the ball `‖x‖ ≤ R`, and `e_j ∈ L²(ℝ³)`: if the infimum `μ` of `q` over the constraint
set is negative, it is attained at some `(u, G)`, and `(u, G)` satisfies the Euler–Lagrange
equation `Σ_i ∫ conj(H_i) G_i - ∫ V conj(φ) u = μ ∫ conj(φ) u` for every `H¹` pair `(φ, H)`
orthogonal to the family. -/
theorem exists_formValue_eq_sInf_and_euler_lagrange {V : E3 → ℝ} {M R : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    (hVR : ∀ x, R < ‖x‖ → V x = 0) {k : ℕ} (e : Fin k → E3 → ℂ) (he : ∀ j, MemLp (e j) 2)
    (hμ : sInf (formValue V '' unitConstraintSet e) < 0) :
    ∃ (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ), (u, G) ∈ unitConstraintSet e ∧
      formValue V (u, G) = sInf (formValue V '' unitConstraintSet e) ∧
      ∀ (φ : E3 → ℂ) (H : Fin 3 → E3 → ℂ), IsH1WithGradient φ H →
        (∀ j, l2Inner (e j) φ = 0) →
          (∑ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * G i x) -
              ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x) =
            ((sInf (formValue V '' unitConstraintSet e) : ℝ) : ℂ) *
              ∫ x, starRingEnd ℂ (φ x) * u x := by
  obtain ⟨⟨u, G⟩, hp, hq⟩ := exists_formValue_eq_sInf hVm hV0 hVM hVR e he hμ
  exact ⟨u, G, hp, hq, fun φ H hφ hφe ↦
    formPairing_eq_of_formValue_eq_sInf hVm hV0 hVM e he hp hq hφ hφe⟩

/-- For the empty family the minimiser is a weak eigenfunction of `-Δ - V` with eigenvalue
`μ = inf q`: the Euler–Lagrange equation holds for every `φ` of the form domain. -/
theorem isWeakEigenfunction_of_formValue_eq_sInf {V : E3 → ℝ} {M : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    (e : Fin 0 → E3 → ℂ) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hp : (u, G) ∈ unitConstraintSet e)
    (hmin : formValue V (u, G) = sInf (formValue V '' unitConstraintSet e)) :
    IsWeakEigenfunction V (sInf (formValue V '' unitConstraintSet e)) u := by
  have hpH : IsH1WithGradient u G := hp.1
  refine ⟨G, ⟨hpH, integrable_potential_mul_sq hVm hV0 hVM hpH.1⟩, fun φ H hφ ↦ ?_⟩
  exact formPairing_eq_of_formValue_eq_sInf hVm hV0 hVM e (fun j ↦ j.elim0) hp hmin hφ.1
    (fun j ↦ j.elim0)

/-- **The first eigenvalue.** For `V` measurable with `0 ≤ V ≤ M` and `V = 0`
outside the ball `‖x‖ ≤ R`: if the infimum `μ` of `q` over the unit functions of `H¹(ℝ³)` is
negative, `μ` is an eigenvalue of `-Δ - V` with a unit weak eigenfunction. -/
theorem exists_isWeakEigenfunction_of_sInf_neg {V : E3 → ℝ} {M R : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    (hVR : ∀ x, R < ‖x‖ → V x = 0) (e : Fin 0 → E3 → ℂ)
    (hμ : sInf (formValue V '' unitConstraintSet e) < 0) :
    ∃ u : E3 → ℂ, ∫ x, ‖u x‖ ^ 2 = 1 ∧
      IsWeakEigenfunction V (sInf (formValue V '' unitConstraintSet e)) u := by
  obtain ⟨⟨u, G⟩, hp, hq⟩ := exists_formValue_eq_sInf hVm hV0 hVM hVR e (fun j ↦ j.elim0) hμ
  exact ⟨u, hp.2.1, isWeakEigenfunction_of_formValue_eq_sInf hVm hV0 hVM e hp hq⟩

/-- The hypotheses of the Euler–Lagrange equation are met at one potential of the class:
`V = (T + 1) V₀` (`exists_potential_formValue_neg`) is measurable, `0 ≤ V ≤ M`, `V = 0`
outside the unit ball, `V ∈ L^{5/2}(ℝ³)`, and `-Δ - V` has a negative eigenvalue with a unit weak
eigenfunction. -/
theorem exists_potential_isWeakEigenfunction :
    ∃ (V : E3 → ℝ) (M : ℝ), AEStronglyMeasurable V volume ∧ (∀ x, 0 ≤ V x) ∧
      (∀ x, V x ≤ M) ∧ (∀ x, 1 < ‖x‖ → V x = 0) ∧ MemLp V (5 / 2) ∧
      ∃ μ : ℝ, μ < 0 ∧ ∃ u : E3 → ℂ, ∫ x, ‖u x‖ ^ 2 = 1 ∧ IsWeakEigenfunction V μ u := by
  obtain ⟨V, M, hVm, hV0, hVM, hVR, hV5, -, hμ⟩ := exists_potential_formValue_neg
  obtain ⟨u, hu1, hu⟩ := exists_isWeakEigenfunction_of_sInf_neg hVm hV0 hVM hVR _ hμ
  exact ⟨V, M, hVm, hV0, hVM, hVR, hV5, _, hμ, u, hu1, hu⟩

end LiebThirringSum
