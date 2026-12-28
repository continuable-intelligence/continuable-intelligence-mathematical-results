import LiebThirringSum.BlochJoint

/-!
# The one-sided weighted bathtub

On the torus `ℝ/Lℤ` let `u_1, …, u_N` be continuous `L`-periodic functions with derivatives
`u_j'` off a countable set `S`, orthonormal in `L²(0, L)`, with occupations `0 ≤ ν_j ≤ 1`; the
density is `ρ = ∑_j ν_j |u_j|²` and the kinetic energy `T = ∑_j ν_j ∫₀^L |u_j'|²`. For a continuous
weight `g` with `g L = g 0` and `|g| ≤ 1`, differentiable off `S`, with `|g'| ≤ C`, one has
`|(g u)'|² = g² |u'|² + g'² |u|² + g g' (|u|²)'` and `g² |u'|² ≤ |u'|²`; the momentum occupations
of the functions `g u_j` are at most `∫₀^L g²/L` (Bessel), so the lattice bathtub gives

`T ≥ (π²/3) (m³/A² - m/L²) - ∫₀^L (g'² ρ + g g' ρ')`, `m = ∫₀^L g² ρ`, `A = ∫₀^L g²`.

The bound is one-sided: no complementary weight enters, so the weight `g² = min(1, ρ/t)` is
allowed although its complement `(1 - ρ/t)^{1/2}` has an infinite localization cost.

* `weight_sq_pointwise`: the identity for `|(g u)'|²` at one point;
* `density_hasDerivAt`, `edge_sum_eq`: `ρ' = ∑_j ν_j 2 Re(ū_j u_j')` off `S`;
* `deriv_periodic_of_periodic`, `integral_nat_periods`;
* `intervalIntegrable_ofReal_mul`, `intervalIntegrable_real_mul`, `intervalIntegrable_re`,
  `edge_intervalIntegrable`;
* `torus_weighted_bathtub`: the inequality above on the torus;
* `weighted_bathtub_line`: for the twisted averages of the class of `JointLattice` with density
  `φ²` and a `1`-periodic weight, the kinetic energy per period is at least
  `(π²/3) m³/A² - ∫₀¹ (g'² φ² + g g' (φ²)')` with `m = ∫₀¹ g² φ²`, `A = ∫₀¹ g²`;
* `weighted_bathtub_free_mode`: the two sides are equal at the constant orbital with `g = 1`;
* `edge_density_of_level`: where `t g² = ρ`, `g'² ρ + g g' ρ' = 3 ρ'²/(4t)`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The weighted square at one point: for real `a, a'` and complex `z, z'`,
`|a' z + a z'|² = a² |z'|² + (a'² |z|² + 2 a a' Re(z̄ z'))`. -/
theorem weight_sq_pointwise (a a' : ℝ) (z z' : ℂ) :
    ‖(a' : ℂ) * z + a * z'‖ ^ 2
      = a ^ 2 * ‖z'‖ ^ 2 + (a' ^ 2 * ‖z‖ ^ 2 + 2 * a * a' * (starRingEnd ℂ z * z').re) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The derivative of the density `∑_j ν_j ‖u_j‖²` at a point where every `u_j` is
differentiable. -/
theorem density_hasDerivAt {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν : Fin N → ℝ) {x : ℝ}
    (hd : ∀ j, HasDerivAt (u j) (u' j x) x) :
    HasDerivAt (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2)
      (∑ j, ν j * (2 * (starRingEnd ℂ (u j x) * u' j x).re)) x := by
  have h : ∀ j ∈ Finset.univ, HasDerivAt (fun y ↦ ν j * ‖u j y‖ ^ 2)
      (ν j * (2 * (starRingEnd ℂ (u j x) * u' j x).re)) x := by
    intro j _
    have h1 := (hd j).norm_sq
    rw [Complex.inner, mul_comm (u' j x)] at h1
    exact h1.const_mul (ν j)
  exact HasDerivAt.fun_sum h

/-- The edge density summed over the orbitals: off the exceptional set,
`∑_j ν_j (g'² |u_j|² + 2 g g' Re(ū_j u_j')) = g'² ρ + g g' ρ'`. -/
theorem edge_sum_eq {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν : Fin N → ℝ) (g : ℝ → ℝ) {x : ℝ}
    (hd : ∀ j, HasDerivAt (u j) (u' j x) x) :
    ∑ j, ν j * (deriv g x ^ 2 * ‖u j x‖ ^ 2
        + 2 * g x * deriv g x * (starRingEnd ℂ (u j x) * u' j x).re)
      = deriv g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2
        + g x * deriv g x * deriv (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2) x := by
  rw [(density_hasDerivAt u u' ν hd).deriv, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The derivative of a periodic function is periodic. -/
theorem deriv_periodic_of_periodic {h : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic h c) :
    Function.Periodic (deriv h) c := by
  intro x
  have e : (fun y ↦ h (y + c)) = h := funext hp
  rw [← deriv_comp_add_const, e]

/-- Over `n` periods of a `1`-periodic function integrable on every interval,
`∫₀ⁿ F = n ∫₀¹ F`. -/
theorem integral_nat_periods {F : ℝ → ℝ} (hp : Function.Periodic F 1)
    (hF : ∀ a b, IntervalIntegrable F volume a b) (n : ℕ) :
    ∫ x in (0 : ℝ)..n, F x = n * ∫ x in (0 : ℝ)..1, F x := by
  have h2 := hp.intervalIntegral_add_zsmul_eq (n : ℤ) 0 hF
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at h2
  exact h2

/-- A bounded measurable real weight times an interval integrable complex function is interval
integrable. -/
theorem intervalIntegrable_ofReal_mul {f : ℝ → ℂ} {w : ℝ → ℝ} {C a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hw : Measurable w) (hC : ∀ x, |w x| ≤ C) :
    IntervalIntegrable (fun x ↦ (w x : ℂ) * f x) volume a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  refine Integrable.bdd_mul (f := fun x ↦ (w x : ℂ)) (c := C) hf
    (Complex.measurable_ofReal.comp hw).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hC x

/-- A bounded measurable real weight times an interval integrable real function is interval
integrable. -/
theorem intervalIntegrable_real_mul {F w : ℝ → ℝ} {C a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (hw : Measurable w) (hC : ∀ x, |w x| ≤ C) :
    IntervalIntegrable (fun x ↦ w x * F x) volume a b := by
  rw [intervalIntegrable_iff] at hF ⊢
  exact Integrable.bdd_mul (f := w) (c := C) hF hw.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- The real part of an interval integrable complex function is interval integrable. -/
theorem intervalIntegrable_re {F : ℝ → ℂ} {a b : ℝ} (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun x ↦ (F x).re) volume a b := by
  rw [intervalIntegrable_iff] at hF ⊢
  exact hF.re

/-- The edge density of one orbital, `g'² |u|² + 2 g g' Re(ū u')`, is integrable on every
interval. -/
theorem edge_intervalIntegrable {u u' : ℝ → ℂ} {g : ℝ → ℝ} {C a b : ℝ} (hu : Continuous u)
    (hi : IntervalIntegrable u' volume a b) (hg : Continuous g) (hg1 : ∀ x, |g x| ≤ 1)
    (hgC : ∀ x, |deriv g x| ≤ C) :
    IntervalIntegrable (fun x ↦ deriv g x ^ 2 * ‖u x‖ ^ 2
      + 2 * g x * deriv g x * (starRingEnd ℂ (u x) * u' x).re) volume a b := by
  have hgm : Measurable g := hg.measurable
  have hDm : Measurable (deriv g) := measurable_deriv g
  have h1 : IntervalIntegrable (fun x ↦ deriv g x ^ 2 * ‖u x‖ ^ 2) volume a b :=
    intervalIntegrable_real_mul (w := fun x ↦ deriv g x ^ 2) (C := C ^ 2)
      ((hu.norm.pow 2).intervalIntegrable a b) (hDm.pow_const 2) fun x ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgC x) 2
  have hc : IntervalIntegrable (fun x ↦ starRingEnd ℂ (u x) * u' x) volume a b :=
    hi.continuousOn_mul (Complex.continuous_conj.comp hu).continuousOn
  have hwm : Measurable fun x ↦ 2 * g x * deriv g x := by fun_prop
  have h2 : IntervalIntegrable (fun x ↦ 2 * g x * deriv g x * (starRingEnd ℂ (u x) * u' x).re)
      volume a b :=
    intervalIntegrable_real_mul (w := fun x ↦ 2 * g x * deriv g x) (C := 2 * C)
      (intervalIntegrable_re hc) hwm fun x ↦ by
        rw [abs_mul, abs_mul, abs_two]
        have h3 := hg1 x
        have h4 := hgC x
        have h6 := abs_nonneg (deriv g x)
        nlinarith [mul_nonneg (sub_nonneg.2 h3) h6]
  exact h1.add h2

/-- The one-sided weighted bathtub on the torus `ℝ/Lℤ`: for a torus state differentiable off a
countable set `S` and a continuous weight `g` with `g L = g 0`, `|g| ≤ 1`, differentiable off
`S` with `|g'| ≤ C`,
`(π²/3) (m³/A² - m/L²) - ∫₀^L (g'² ρ + g g' ρ') ≤ T` with `ρ = ∑_j ν_j |u_j|²`,
`m = ∫₀^L g² ρ`, `A = ∫₀^L g²` and `T = ∑_j ν_j ∫₀^L |u_j'|²`. -/
theorem torus_weighted_bathtub {L : ℝ} (hL : 0 < L) {N : ℕ} (u u' : Fin N → ℝ → ℂ) {S : Set ℝ}
    (hS : S.Countable) (hu : ∀ j, Continuous (u j)) (hup : ∀ j, u j L = u j 0)
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 L)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 L)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin N → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1)
    {g : ℝ → ℝ} {C : ℝ} (hg : Continuous g) (hgp : g L = g 0)
    (hgd : ∀ x ∉ S, DifferentiableAt ℝ g x) (hg1 : ∀ x, |g x| ≤ 1)
    (hgC : ∀ x, |deriv g x| ≤ C) :
    π ^ 2 / 3 * ((∫ x in (0 : ℝ)..L, g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2) ^ 3
          / (∫ x in (0 : ℝ)..L, g x ^ 2) ^ 2
        - (∫ x in (0 : ℝ)..L, g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2) / L ^ 2)
      - ∫ x in (0 : ℝ)..L, (deriv g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2
          + g x * deriv g x * deriv (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2) x)
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2 := by
  have hDm : Measurable (deriv g) := measurable_deriv g
  have hg2 : ∀ x, g x ^ 2 ≤ 1 := fun x ↦ by
    have h := abs_le.mp (hg1 x)
    nlinarith [h.1, h.2]
  have hG : Continuous fun x ↦ (g x : ℂ) := Complex.continuous_ofReal.comp hg
  set f : Fin N → ℝ → ℂ := fun j x ↦ (g x : ℂ) * u j x with hfdef
  set f' : Fin N → ℝ → ℂ := fun j x ↦ ((deriv g x : ℝ) : ℂ) * u j x + (g x : ℂ) * u' j x
    with hf'def
  set e : Fin N → ℝ → ℝ := fun j x ↦ deriv g x ^ 2 * ‖u j x‖ ^ 2
      + 2 * g x * deriv g x * (starRingEnd ℂ (u j x) * u' j x).re with hedef
  have hfd : ∀ j, ∀ x ∉ S, HasDerivAt (f j) (f' j x) x := fun j x hx ↦
    (hgd x hx).hasDerivAt.ofReal_comp.mul (hd j x hx)
  have hfc : ∀ j, Continuous (f j) := fun j ↦ hG.mul (hu j)
  have hfp : ∀ j, f j L = f j 0 := fun j ↦ by simp only [hfdef, hgp, hup j]
  have hpt : ∀ j x, ‖f' j x‖ ^ 2 = g x ^ 2 * ‖u' j x‖ ^ 2 + e j x := fun j x ↦
    weight_sq_pointwise (g x) (deriv g x) (u j x) (u' j x)
  have hei : ∀ j, IntervalIntegrable (e j) volume 0 L := fun j ↦
    edge_intervalIntegrable (hu j) (hi j) hg hg1 hgC
  have hgui : ∀ j, IntervalIntegrable (fun x ↦ g x ^ 2 * ‖u' j x‖ ^ 2) volume 0 L := fun j ↦
    (hi2 j).continuousOn_mul (hg.pow 2).continuousOn
  have hf'i : ∀ j, IntervalIntegrable (f' j) volume 0 L := fun j ↦
    (intervalIntegrable_ofReal_mul ((hu j).intervalIntegrable 0 L) hDm hgC).add
      ((hi j).continuousOn_mul hG.continuousOn)
  have hf'2 : ∀ j, IntervalIntegrable (fun x ↦ ‖f' j x‖ ^ 2) volume 0 L := fun j ↦ by
    have e1 : (fun x ↦ ‖f' j x‖ ^ 2) = fun x ↦ g x ^ 2 * ‖u' j x‖ ^ 2 + e j x :=
      funext (hpt j)
    rw [e1]
    exact (hgui j).add (hei j)
  have hmem : ∀ j, MemLp (f' j) 2 (volume.restrict (Ioc 0 L)) := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hf'i j).1.aestronglyMeasurable).2 (hf'2 j).1
  have hPf : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (f j) k‖ ^ 2)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2) := by
    intro j
    have h := hasSum_sq_fourierCoeffOn hL (memLp_two_Ioc (hfc j) 0 L)
    rw [sub_zero, smul_eq_mul] at h
    exact h
  have hPf' : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (f' j) k‖ ^ 2)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2) := by
    intro j
    have h := hasSum_sq_fourierCoeffOn hL (hmem j)
    rw [sub_zero, smul_eq_mul] at h
    exact h
  have hcoef : ∀ j (k : ℤ), (2 * π / L * k) ^ 2 * ‖fourierCoeffOn hL (f j) k‖ ^ 2
      ≤ ‖fourierCoeffOn hL (f' j) k‖ ^ 2 := by
    intro j k
    rw [coefficient_derivative_countable hL hS (hfc j) (hfd j) (hf'i j) (hfp j) k, norm_mul]
    exact le_of_eq (by rw [← norm_sq_momentum L k, ← mul_pow])
  set A := ∫ x in (0 : ℝ)..L, g x ^ 2 with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hL.le fun x _ ↦ sq_nonneg _
  set n : ℤ → ℝ := fun k ↦ L * ∑ j, ν j * ‖fourierCoeffOn hL (f j) k‖ ^ 2 with hn
  set D : ℤ → ℝ := fun k ↦ L * ∑ j, ν j * ‖fourierCoeffOn hL (f' j) k‖ ^ 2 with hD
  have hnsum : HasSum n (∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2) := by
    have h : HasSum n (L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2)) :=
      (hasSum_sum (s := Finset.univ) fun j _ ↦ (hPf j).mul_left (ν j)).mul_left L
    have hv : L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2)
        = ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm L, mul_inv_cancel_left₀ hL.ne']
    rw [hv] at h
    exact h
  have hDsum : HasSum D (∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2) := by
    have h : HasSum D (L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2)) :=
      (hasSum_sum (s := Finset.univ) fun j _ ↦ (hPf' j).mul_left (ν j)).mul_left L
    have hv : L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2)
        = ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm L, mul_inv_cancel_left₀ hL.ne']
    rw [hv] at h
    exact h
  have hn0 : ∀ k, 0 ≤ n k := fun k ↦
    mul_nonneg hL.le (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν0 j) (sq_nonneg _))
  have hDk : ∀ k : ℤ, (2 * π / L * k) ^ 2 * n k ≤ D k := by
    intro k
    calc (2 * π / L * k) ^ 2 * n k
        = L * ∑ j, ν j * ((2 * π / L * k) ^ 2 * ‖fourierCoeffOn hL (f j) k‖ ^ 2) := by
          simp only [hn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ D k := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoef j k) (hν0 j)) hL.le
  have hF : ∀ (k : ℤ) (y : AddCircle (L - 0)), ‖fourier k y‖ = 1 := fun k y ↦ Circle.norm_coe _
  set gk : ℤ → ℝ → ℂ := fun k x ↦ (g x : ℂ) * fourier k (x : AddCircle (L - 0)) with hgkdef
  have hgkc : ∀ k, Continuous (gk k) := fun k ↦
    hG.mul ((fourier k).continuous.comp (AddCircle.continuous_mk' (L - 0)))
  have hcoefg : ∀ j (k : ℤ), fourierCoeffOn hL (f j) k
      = ((1 / (L - 0) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, starRingEnd ℂ (gk k x) * u j x := by
    intro j k
    rw [fourierCoeffOn_eq_integral, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hfdef, hgkdef, smul_eq_mul]
    rw [fourier_neg, map_mul, Complex.conj_ofReal]
    ring
  have hcap : ∀ k, n k ≤ A / L := by
    intro k
    have hb := bessel_interval hL u hu horth (hgkc k)
    have hgn : ∫ x in (0 : ℝ)..L, ‖gk k x‖ ^ 2 = A := by
      rw [hA]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [hgkdef]
      rw [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hterm : ∀ j, ‖fourierCoeffOn hL (f j) k‖ ^ 2
        = (1 / L) ^ 2 * ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (gk k x) * u j x‖ ^ 2 := by
      intro j
      rw [hcoefg j k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]
    calc n k = L * ∑ j, ν j * ‖fourierCoeffOn hL (f j) k‖ ^ 2 := rfl
      _ ≤ L * ∑ j, ‖fourierCoeffOn hL (f j) k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hν1 j)) hL.le
      _ = 1 / L * ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (gk k x) * u j x‖ ^ 2 := by
          simp only [hterm]
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          field_simp
      _ ≤ 1 / L * A := mul_le_mul_of_nonneg_left (hb.trans_eq hgn) (one_div_nonneg.mpr hL.le)
      _ = A / L := by ring
  have hm : ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2
      = ∫ x in (0 : ℝ)..L, g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2 := by
    rw [← integral_weighted_sum ν (fun j x ↦ ‖f j x‖ ^ 2) fun j ↦ (hfc j).norm.pow 2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hfdef]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hj : ∀ j, ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2
      ≤ (∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2) + ∫ x in (0 : ℝ)..L, e j x := by
    intro j
    rw [intervalIntegral.integral_congr fun x _ ↦ hpt j x,
      intervalIntegral.integral_add (hgui j) (hei j)]
    have h := intervalIntegral.integral_mono_on hL.le (hgui j) (hi2 j)
      fun x _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hg2 x)
    linarith
  have hT1 : ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2
      ≤ (∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2)
        + ∑ j, ν j * ∫ x in (0 : ℝ)..L, e j x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hj j) (hν0 j)
  have hsum_e : ∑ j, ν j * ∫ x in (0 : ℝ)..L, e j x
      = ∫ x in (0 : ℝ)..L, (deriv g x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2
          + g x * deriv g x * deriv (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2) x) := by
    have h1 : ∑ j, ν j * ∫ x in (0 : ℝ)..L, e j x
        = ∫ x in (0 : ℝ)..L, ∑ j, ν j * e j x := by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hei j).const_mul (ν j)]
      exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    rw [h1]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
    filter_upwards [hae] with x hx _
    exact edge_sum_eq u u' ν g fun j ↦ hd j x hx
  have hbath := lattice_bathtub (h := 2 * π / L) (div_nonneg hA0 hL.le) hn0 hcap hnsum hDsum hDk
  rw [hm] at hbath
  have halg : ∀ m : ℝ, (2 * π / L) ^ 2 / 12 * (m ^ 3 / (A / L) ^ 2 - m)
      = π ^ 2 / 3 * (m ^ 3 / A ^ 2 - m / L ^ 2) := by
    intro m
    have hL0 : L ≠ 0 := hL.ne'
    rw [div_pow A L, div_div_eq_mul_div]
    field_simp
    ring
  rw [halg] at hbath
  linarith [hsum_e, hT1, hbath]

/-- The one-sided weighted bathtub on the line: for a torus state of `n` periods in the class
of `JointLattice` with the `1`-periodic density `φ²` and a continuous `1`-periodic weight `g`
with `|g| ≤ 1`, differentiable off a countable set with `|g'| ≤ C`, the kinetic energy per period
of the twisted average is at least `(π²/3) m³/A² - ∫₀¹ (g'² φ² + g g' (φ²)')`, `m = ∫₀¹ g² φ²`,
`A = ∫₀¹ g²`. -/
theorem weighted_bathtub_line {φ g : ℝ → ℝ} {C : ℝ} {Sg : Set ℝ} (hper : Function.Periodic φ 1)
    (hSg : Sg.Countable) (hg : Continuous g) (hgp : Function.Periodic g 1)
    (hgd : ∀ x ∉ Sg, DifferentiableAt ℝ g x) (hg1 : ∀ x, |g x| ≤ 1)
    (hgC : ∀ x, |deriv g x| ≤ C) {n : ℕ} (hn : 0 < n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    {S : Set ℝ} (ν : Fin m → ℝ) (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hup : ∀ j, Function.Periodic (u j) n) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2) ^ 3 / (∫ x in (0 : ℝ)..1, g x ^ 2) ^ 2)
      - ∫ x in (0 : ℝ)..1, (deriv g x ^ 2 * φ x ^ 2
          + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x)
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hg2 : ∀ x, g x ^ 2 ≤ 1 := fun x ↦ by
    have h := abs_le.mp (hg1 x)
    nlinarith [h.1, h.2]
  have hgn : g n = g 0 := by simpa using (hgp.nat_mul n) 0
  have hT := torus_weighted_bathtub hnR u u' (hS.union hSg) hu (fun j ↦ by simpa using hup j 0)
    (fun j x hx ↦ hd j x fun h ↦ hx (Or.inl h)) (fun j ↦ hi j 0 n) (fun j ↦ hi2 j 0 n) horth ν
    hν0 hν1 hg hgn (fun x hx ↦ hgd x fun h ↦ hx (Or.inr h)) hg1 hgC
  simp only [hρ] at hT
  have hρc : Continuous fun x ↦ φ x ^ 2 := by
    have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
    rw [e]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)
  have hφ2p : Function.Periodic (fun x ↦ φ x ^ 2) 1 := fun x ↦ by simp only [hper x]
  have I1 := integral_nat_periods (F := fun x ↦ g x ^ 2 * φ x ^ 2)
    (fun x ↦ by simp only [hgp x, hper x])
    (fun a b ↦ ((hg.pow 2).mul hρc).intervalIntegrable a b) n
  have I2 := integral_nat_periods (F := fun x ↦ g x ^ 2) (fun x ↦ by simp only [hgp x])
    (fun a b ↦ (hg.pow 2).intervalIntegrable a b) n
  have hGi : ∀ a b, IntervalIntegrable (fun x ↦ deriv g x ^ 2 * φ x ^ 2
      + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x) volume a b := by
    intro a b
    have hsum : IntervalIntegrable (fun x ↦ ∑ j, ν j * (deriv g x ^ 2 * ‖u j x‖ ^ 2
        + 2 * g x * deriv g x * (starRingEnd ℂ (u j x) * u' j x).re)) volume a b := by
      rw [intervalIntegrable_iff]
      exact integrable_finsetSum _ fun j _ ↦ intervalIntegrable_iff.1
        ((edge_intervalIntegrable (hu j) (hi j a b) hg hg1 hgC).const_mul (ν j))
    refine hsum.congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 (hS.measure_zero volume)
    refine (ae_restrict_of_ae hae).mono fun x hx ↦ ?_
    dsimp only
    rw [edge_sum_eq u u' ν g fun j ↦ hd j x hx]
    simp only [hρ]
  have I3 := integral_nat_periods (F := fun x ↦ deriv g x ^ 2 * φ x ^ 2
      + g x * deriv g x * deriv (fun y ↦ φ y ^ 2) x)
    (fun x ↦ by
      simp only [hgp x, hper x, deriv_periodic_of_periodic hgp x,
        deriv_periodic_of_periodic hφ2p x])
    hGi n
  rw [I1, I2, I3] at hT
  rw [occupation_sum u hu horth ν hper hρ]
  set M := ∫ x in (0 : ℝ)..1, g x ^ 2 * φ x ^ 2 with hMdef
  set A := ∫ x in (0 : ℝ)..1, g x ^ 2 with hAdef
  set N1 := ∫ x in (0 : ℝ)..1, φ x ^ 2 with hN1def
  have hMN : M ≤ N1 := intervalIntegral.integral_mono_on zero_le_one
    (((hg.pow 2).mul hρc).intervalIntegrable 0 1) (hρc.intervalIntegrable 0 1)
    fun x _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hg2 x)
  have hcube : ((n : ℝ) * M) ^ 3 / ((n : ℝ) * A) ^ 2 = n * (M ^ 3 / A ^ 2) := by
    rcases eq_or_ne A 0 with h | h
    · simp [h]
    · field_simp
  have hlin : (n : ℝ) * M / (n : ℝ) ^ 2 = M / n := by
    field_simp
  rw [hcube, hlin] at hT
  have hgap : π ^ 2 / 3 * (M / n) ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * (n * N1) := by
    have e : π ^ 2 / (3 * (n : ℝ) ^ 2) * (n * N1) = π ^ 2 / 3 * (N1 / n) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMN hnR.le) (by positivity)
  rw [le_div_iff₀ hnR]
  nlinarith [hT, hgap]

/-- The bound of `weighted_bathtub_line` is attained: at the constant orbital `u = 1` on one period
(`ν = 1`, density `φ = 1`) with the weight `g = 1` both sides equal `π²/3`. -/
theorem weighted_bathtub_free_mode :
    π ^ 2 / 3 * ((∫ x in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 : ℝ)) x ^ 2 * (fun _ : ℝ ↦ (1 : ℝ)) x ^ 2) ^ 3
        / (∫ x in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 : ℝ)) x ^ 2) ^ 2)
      - ∫ x in (0 : ℝ)..1, (deriv (fun _ : ℝ ↦ (1 : ℝ)) x ^ 2 * (fun _ : ℝ ↦ (1 : ℝ)) x ^ 2
          + (fun _ : ℝ ↦ (1 : ℝ)) x * deriv (fun _ : ℝ ↦ (1 : ℝ)) x
            * deriv (fun y ↦ (fun _ : ℝ ↦ (1 : ℝ)) y ^ 2) x)
      = ((∑ _j : Fin 1, (1 : ℝ) * ∫ _x in (0 : ℝ)..((1 : ℕ) : ℝ), ‖(0 : ℂ)‖ ^ 2)
          + π ^ 2 / (3 * ((1 : ℕ) : ℝ) ^ 2) * ∑ _j : Fin 1, (1 : ℝ)) / ((1 : ℕ) : ℝ) := by
  simp

/-- The edge density of the level weight: where `t g² = ρ` and `2 t g g' = ρ'`,
`g'² ρ + g g' ρ' = 3 ρ'²/(4t)`. -/
theorem edge_density_of_level {t a a' r r' : ℝ} (ht : t ≠ 0) (h1 : t * a ^ 2 = r)
    (h2 : 2 * t * a * a' = r') :
    a' ^ 2 * r + a * a' * r' = 3 * r' ^ 2 / (4 * t) := by
  subst h1 h2
  field_simp
  ring

end LiebThirringSum
