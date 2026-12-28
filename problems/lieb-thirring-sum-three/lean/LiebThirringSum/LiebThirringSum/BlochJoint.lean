import LiebThirringSum.TorusFreeMode

/-!
# The joint inequality in Bloch form

A torus state of `n` periods (the class of `JointAt`) is a finite family `u_j` of continuous
`n`-periodic functions with derivatives off a countable set, orthonormal in `L²(0, n)`, with
occupations `0 ≤ ν_j ≤ 1`. Spreading it over the Bloch fibres `e^{iθx} u_j`, `θ ∈ [-π/n, π/n]`, with
weight `n/(2π)` gives a periodic state of the line with the same density. Since
`(e^{iθx} u)' = e^{iθx} (u' + iθ u)`, the cross term is odd in `θ` and `θ²` averages to `π²/(3n²)`,
so the kinetic energy per period of this state is `(T_n + (π²/(3n²)) ∑_j ν_j)/n` with
`T_n = ∑_j ν_j ∫₀ⁿ ‖u_j'‖²`. `JointLattice φ` is the joint inequality for these states at the
density `φ²`; `JointLimit φ` says that the defect of `JointAt φ` vanishes as `n → ∞`.

The lattice term is exact on filled Fermi seas, where it restores the Weyl value `(π²/3) c³` that
the torus misses. On the class of `JointAt` the Fourier coefficients of `u_j'` are
`(2π i k/L) c_k(u_j)`, Parseval holds for `u_j` and for `u_j' ∈ L²`, and the lattice bathtub gives
`T_n ≥ (π²/(3n²)) (m³ - m)`, `m = ∑_j ν_j`; so `JointLattice φ` holds whenever
`K₃^cl X³ ≤ π² N⁵`, in particular at every constant density, where `JointAt` fails.

* `coefficient_derivative_countable`, `integral_norm_sq_eq_one`, `torus_bathtub`;
* `twist_hasDerivAt`, `twist_norm`, `twist_norm_sq`, `twist_kinetic`, `twist_average`,
  `twist_lattice`;
* `JointLattice`, `JointLimit`, `occupation_sum`;
* `jointLattice_of_jointAt`, `jointLimit_of_jointLattice`, `jointLattice_of_bathtub`;
* `jointLattice_const`, `jointLattice_trapWave`, `jointLattice_one_not_jointAt`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The Fourier coefficients on `[0, L]` of the derivative of a continuous function with
`f L = f 0`, differentiable off a countable set: `c_k(f') = (2π i k/L) c_k(f)` for every `k`. -/
theorem coefficient_derivative_countable {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ} {S : Set ℝ}
    (hS : S.Countable) (hf : Continuous f) (hd : ∀ x ∉ S, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume 0 L) (hp : f L = f 0) (k : ℤ) :
    fourierCoeffOn hL f' k = (2 * π * Complex.I * k / L) * fourierCoeffOn hL f k := by
  have : Fact (0 < L - 0) := ⟨by linarith⟩
  have hed : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ fourier (-k) (y : AddCircle (L - 0)))
      (2 * π * Complex.I * ((-k : ℤ) : ℂ) / ((L - 0 : ℝ) : ℂ)
        * fourier (-k) (x : AddCircle (L - 0))) x :=
    fun x ↦ hasDerivAt_fourier (T := L - 0) (-k) x
  have hec : Continuous fun y : ℝ ↦ fourier (-k) (y : AddCircle (L - 0)) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' (L - 0))
  have hL0 : ((L : ℝ) : AddCircle (L - 0)) = ((0 : ℝ) : AddCircle (L - 0)) := by
    rw [AddCircle.coe_zero, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by simp⟩
  set c : ℂ := 2 * π * Complex.I * ((-k : ℤ) : ℂ) / ((L - 0 : ℝ) : ℂ) with hc
  have hi1 : IntervalIntegrable
      (fun x ↦ c * fourier (-k) (x : AddCircle (L - 0)) * f x) volume 0 L :=
    ((continuous_const.mul hec).mul hf).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x ↦ fourier (-k) (x : AddCircle (L - 0)) * f' x) volume 0 L :=
    hi.continuousOn_mul hec.continuousOn
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun y ↦ fourier (-k) (y : AddCircle (L - 0)) * f y)
    (fun y ↦ c * fourier (-k) (y : AddCircle (L - 0)) * f y
      + fourier (-k) (y : AddCircle (L - 0)) * f' y) hL.le hS
    (hec.mul hf).continuousOn (fun x hx ↦ (hed x).mul (hd x hx.2)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  simp only [hL0, hp, sub_self] at hftc
  have hmul : ∫ x in (0 : ℝ)..L, c * fourier (-k) (x : AddCircle (L - 0)) * f x
      = c * ∫ x in (0 : ℝ)..L, fourier (-k) (x : AddCircle (L - 0)) * f x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hmul] at hftc
  simp only [fourierCoeffOn_eq_integral, smul_eq_mul, Complex.real_smul]
  rw [show ∫ x in (0 : ℝ)..L, fourier (-k) (x : AddCircle (L - 0)) * f' x
      = -(c * ∫ x in (0 : ℝ)..L, fourier (-k) (x : AddCircle (L - 0)) * f x) by
    linear_combination hftc]
  rw [hc]
  push_cast
  ring

/-- Orthonormality gives `∫₀^L ‖u_j‖² = 1`. -/
theorem integral_norm_sq_eq_one {L : ℝ} {N : ℕ} (u : Fin N → ℝ → ℂ)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (j : Fin N) : ∫ x in (0 : ℝ)..L, ‖u j x‖ ^ 2 = 1 := by
  have h := horth j j
  rw [if_pos rfl] at h
  have h2 : ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u j x) * u j x
      = ((∫ x in (0 : ℝ)..L, ‖u j x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [RCLike.conj_mul]
    push_cast
    rfl
  rw [h2] at h
  exact_mod_cast h

/-- The bathtub on the torus `ℝ/Lℤ` for families differentiable off a countable set: with
`m = ∑_j ν_j`, `(π²/(3L²)) (m³ - m) ≤ ∑_j ν_j ∫₀^L ‖u_j'‖²`, with equality on the filled Fermi
seas of odd size. -/
theorem torus_bathtub {L : ℝ} (hL : 0 < L) {N : ℕ} (u u' : Fin N → ℝ → ℂ) {S : Set ℝ}
    (hS : S.Countable) (hu : ∀ j, Continuous (u j)) (hup : ∀ j, u j L = u j 0)
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 L)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 L)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin N → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) :
    π ^ 2 / (3 * L ^ 2) * ((∑ j, ν j) ^ 3 - ∑ j, ν j)
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2 := by
  have hPf : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (u j) k‖ ^ 2) (L⁻¹ * 1) := by
    intro j
    have h := hasSum_sq_fourierCoeffOn hL (memLp_two_Ioc (hu j) 0 L)
    rw [sub_zero, smul_eq_mul, integral_norm_sq_eq_one u horth j] at h
    exact h
  have hPf' : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (u' j) k‖ ^ 2)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2) := by
    intro j
    have hm : MemLp (u' j) 2 (volume.restrict (Ioc 0 L)) :=
      (memLp_two_iff_integrable_sq_norm (hi j).1.aestronglyMeasurable).2 (hi2 j).1
    have h := hasSum_sq_fourierCoeffOn hL hm
    rw [sub_zero, smul_eq_mul] at h
    exact h
  have hcoef : ∀ j (k : ℤ), (2 * π / L * k) ^ 2 * ‖fourierCoeffOn hL (u j) k‖ ^ 2
      ≤ ‖fourierCoeffOn hL (u' j) k‖ ^ 2 := by
    intro j k
    rw [coefficient_derivative_countable hL hS (hu j) (hd j) (hi j) (hup j) k, norm_mul]
    exact le_of_eq (by rw [← norm_sq_momentum L k, ← mul_pow])
  set n : ℤ → ℝ := fun k ↦ L * ∑ j, ν j * ‖fourierCoeffOn hL (u j) k‖ ^ 2 with hn
  set D : ℤ → ℝ := fun k ↦ L * ∑ j, ν j * ‖fourierCoeffOn hL (u' j) k‖ ^ 2 with hD
  have hnsum : HasSum n (∑ j, ν j) := by
    have h : HasSum n (L * ∑ j, ν j * (L⁻¹ * 1)) :=
      (hasSum_sum (s := Finset.univ) fun j _ ↦ (hPf j).mul_left (ν j)).mul_left L
    have hv : L * ∑ j, ν j * (L⁻¹ * 1) = ∑ j, ν j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
    rw [hv] at h
    exact h
  have hDsum : HasSum D (∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2) := by
    have h : HasSum D (L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2)) :=
      (hasSum_sum (s := Finset.univ) fun j _ ↦ (hPf' j).mul_left (ν j)).mul_left L
    have hv : L * ∑ j, ν j * (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2)
        = ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖u' j x‖ ^ 2 := by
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
        = L * ∑ j, ν j * ((2 * π / L * k) ^ 2 * ‖fourierCoeffOn hL (u j) k‖ ^ 2) := by
          simp only [hn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ D k := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoef j k) (hν0 j)) hL.le
  have hF : ∀ (k : ℤ) (y : AddCircle (L - 0)), ‖fourier k y‖ = 1 := fun k y ↦ Circle.norm_coe _
  set g : ℤ → ℝ → ℂ := fun k x ↦ fourier k (x : AddCircle (L - 0)) with hgdef
  have hgc : ∀ k, Continuous (g k) := fun k ↦
    (fourier k).continuous.comp (AddCircle.continuous_mk' (L - 0))
  have hcoefg : ∀ j (k : ℤ), fourierCoeffOn hL (u j) k
      = ((1 / (L - 0) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, starRingEnd ℂ (g k x) * u j x := by
    intro j k
    rw [fourierCoeffOn_eq_integral, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hgdef, smul_eq_mul]
    rw [fourier_neg]
  have hcap : ∀ k, n k ≤ 1 := by
    intro k
    have hb := bessel_interval hL u hu horth (hgc k)
    have hgn : ∫ x in (0 : ℝ)..L, ‖g k x‖ ^ 2 = L := by
      simp only [hgdef, hF, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        sub_zero]
    have hterm : ∀ j, ‖fourierCoeffOn hL (u j) k‖ ^ 2
        = (1 / L) ^ 2 * ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g k x) * u j x‖ ^ 2 := by
      intro j
      rw [hcoefg j k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]
    calc n k = L * ∑ j, ν j * ‖fourierCoeffOn hL (u j) k‖ ^ 2 := rfl
      _ ≤ L * ∑ j, ‖fourierCoeffOn hL (u j) k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hν1 j)) hL.le
      _ = 1 / L * ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g k x) * u j x‖ ^ 2 := by
          simp only [hterm]
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          field_simp
      _ ≤ 1 / L * L := mul_le_mul_of_nonneg_left (hb.trans_eq hgn) (one_div_nonneg.mpr hL.le)
      _ = 1 := by field_simp
  have hbath := lattice_bathtub (h := 2 * π / L) zero_le_one hn0 hcap hnsum hDsum hDk
  have halg : (2 * π / L) ^ 2 / 12 * ((∑ j, ν j) ^ 3 / 1 ^ 2 - ∑ j, ν j)
      = π ^ 2 / (3 * L ^ 2) * ((∑ j, ν j) ^ 3 - ∑ j, ν j) := by
    field_simp
    ring
  rw [halg] at hbath
  exact hbath

/-- The derivative of a twisted function: `(e^{iθx} u)' = e^{iθx} (u' + iθ u)`. -/
theorem twist_hasDerivAt {u : ℝ → ℂ} {w : ℂ} {x : ℝ} (θ : ℝ) (h : HasDerivAt u w x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp ((θ : ℂ) * y * Complex.I) * u y)
      (Complex.exp ((θ : ℂ) * x * Complex.I) * (w + (θ : ℂ) * Complex.I * u x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (θ : ℂ) * y * Complex.I) ((θ : ℂ) * Complex.I) x := by
    have h0 := ((hasDerivAt_id x).ofReal_comp.const_mul (θ : ℂ)).mul_const Complex.I
    simpa using h0
  refine ((h1.cexp).mul h).congr_deriv ?_
  ring

/-- The twist has modulus one. -/
theorem twist_norm (θ x : ℝ) (z : ℂ) :
    ‖Complex.exp ((θ : ℂ) * x * Complex.I) * z‖ = ‖z‖ := by
  rw [show (θ : ℂ) * x * Complex.I = ((θ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `‖a + iθ b‖² = ‖a‖² + 2θ Re(a · conj(i b)) + θ² ‖b‖²`. -/
theorem twist_norm_sq (a b : ℂ) (θ : ℝ) :
    ‖a + (θ : ℂ) * Complex.I * b‖ ^ 2
      = ‖a‖ ^ 2 + 2 * θ * (a * starRingEnd ℂ (Complex.I * b)).re + θ ^ 2 * ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The kinetic energy of one twisted fibre is a quadratic polynomial in `θ`. -/
theorem twist_kinetic {a b : ℝ} {u u' : ℝ → ℂ} (hu : Continuous u)
    (hi : IntervalIntegrable u' volume a b)
    (hi2 : IntervalIntegrable (fun x ↦ ‖u' x‖ ^ 2) volume a b) (θ : ℝ) :
    ∫ x in a..b, ‖u' x + (θ : ℂ) * Complex.I * u x‖ ^ 2
      = (∫ x in a..b, ‖u' x‖ ^ 2)
        + 2 * θ * (∫ x in a..b, (u' x * starRingEnd ℂ (Complex.I * u x)).re)
        + θ ^ 2 * ∫ x in a..b, ‖u x‖ ^ 2 := by
  have hc : IntervalIntegrable (fun x ↦ (u' x * starRingEnd ℂ (Complex.I * u x)).re)
      volume a b := by
    have h := hi.mul_continuousOn (g := fun x ↦ starRingEnd ℂ (Complex.I * u x))
      (by fun_prop : Continuous fun x ↦ starRingEnd ℂ (Complex.I * u x)).continuousOn
    exact ⟨h.1.re, h.2.re⟩
  have hu2 : IntervalIntegrable (fun x ↦ ‖u x‖ ^ 2) volume a b :=
    (hu.norm.pow 2).intervalIntegrable _ _
  simp_rw [twist_norm_sq]
  rw [intervalIntegral.integral_add (hi2.add (hc.const_mul (2 * θ))) (hu2.const_mul _),
    intervalIntegral.integral_add hi2 (hc.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- The average over the Brillouin zone `[-π/n, π/n]` of a quadratic polynomial in `θ`. -/
theorem twist_average {n : ℝ} (hn : 0 < n) (A C B : ℝ) :
    n / (2 * π) * ∫ θ in -(π / n)..π / n, (A + 2 * θ * C + θ ^ 2 * B)
      = A + π ^ 2 / (3 * n ^ 2) * B := by
  have e : (fun θ : ℝ ↦ A + 2 * θ * C + θ ^ 2 * B)
      = fun θ ↦ (A + (2 * C) * θ) + B * θ ^ 2 := by
    funext θ
    ring
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ A + (2 * C) * θ) volume (-(π / n)) (π / n) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ A + (2 * C) * θ).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ B * θ ^ 2) volume (-(π / n)) (π / n) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ B * θ ^ 2).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ : ℝ ↦ (2 * C) * θ) volume (-(π / n)) (π / n) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (2 * C) * θ).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_add intervalIntegrable_const h3, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, smul_eq_mul]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hn0 : n ≠ 0 := hn.ne'
  field_simp
  have h3n : n ^ 3 * n⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hn0, one_pow]
  linear_combination (π ^ 3 * B * 6) * h3n

/-- The kinetic energy of the twisted average of a torus state of `n` periods:
`(n/(2π)) ∫_{-π/n}^{π/n} ∑_j ν_j ∫₀ⁿ ‖u_j' + iθ u_j‖² dθ = T_n + (π²/(3n²)) ∑_j ν_j`. -/
theorem twist_lattice {n : ℝ} (hn : 0 < n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 n)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) :
    n / (2 * π) * ∫ θ in -(π / n)..π / n,
        ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x + (θ : ℂ) * Complex.I * u j x‖ ^ 2
      = (∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j := by
  set A := ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 with hA
  set C := ∑ j, ν j * ∫ x in (0 : ℝ)..n, (u' j x * starRingEnd ℂ (Complex.I * u j x)).re
    with hC
  have hpt : ∀ θ : ℝ,
      ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x + (θ : ℂ) * Complex.I * u j x‖ ^ 2
        = A + 2 * θ * C + θ ^ 2 * (∑ j, ν j) := by
    intro θ
    have hj : ∀ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x + (θ : ℂ) * Complex.I * u j x‖ ^ 2
        = ν j * (∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
          + 2 * θ * (ν j * ∫ x in (0 : ℝ)..n, (u' j x * starRingEnd ℂ (Complex.I * u j x)).re)
          + θ ^ 2 * ν j := by
      intro j
      rw [twist_kinetic (hu j) (hi j) (hi2 j) θ, integral_norm_sq_eq_one u horth j]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, twist_average hn]

/-- The joint inequality in Bloch form on the twisted averages of torus states: for every torus
state of `n` periods in the class of `JointAt` with density `φ²`, the kinetic energy per period of
its twisted average, `(T_n + (π²/(3n²)) ∑_j ν_j)/n` (`twist_lattice`), satisfies
`K₃^cl X³ ≤ 3 N² T`. -/
def JointLattice (φ : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (m : ℕ) (u u' : Fin m → ℝ → ℂ) (S : Set ℝ) (ν : Fin m → ℝ),
    S.Countable → (∀ j, Continuous (u j)) → (∀ j, Function.Periodic (u j) n) →
    (∀ j, Function.Periodic (u' j) n) → (∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) →
    (∀ j a b, IntervalIntegrable (u' j) volume a b) →
    (∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) →
    (∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0) →
    (∀ j, 0 ≤ ν j) → (∀ j, ν j ≤ 1) → (∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) →
    Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n)

/-- The joint inequality in the limit of many periods: the defect of `JointAt φ` on the torus of `n`
periods tends to `0` as `n → ∞`. -/
def JointLimit (φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    ∀ (m : ℕ) (u u' : Fin m → ℝ → ℂ) (S : Set ℝ) (ν : Fin m → ℝ),
    S.Countable → (∀ j, Continuous (u j)) → (∀ j, Function.Periodic (u j) n) →
    (∀ j, Function.Periodic (u' j) n) → (∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) →
    (∀ j a b, IntervalIntegrable (u' j) volume a b) →
    (∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) →
    (∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0) →
    (∀ j, 0 ≤ ν j) → (∀ j, ν j ≤ 1) → (∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) →
    Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) / n) + ε

/-- The number of particles of a torus state of `n` periods with a `1`-periodic density
`φ²`: `∑_j ν_j = n ∫₀¹ φ²`. -/
theorem occupation_sum {n m : ℕ} (u : Fin m → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    ∑ j, ν j = n * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
  have hc : Continuous fun x ↦ φ x ^ 2 := by
    have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
    rw [e]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)
  have hp : Function.Periodic (fun x ↦ φ x ^ 2) 1 := fun x ↦ by simp only [hper x]
  have h1 : ∑ j, ν j = ∫ x in (0 : ℝ)..n, φ x ^ 2 := by
    rw [← intervalIntegral.integral_congr (fun x _ ↦ hρ x),
      integral_weighted_sum ν (fun j x ↦ ‖u j x‖ ^ 2) fun j ↦ (hu j).norm.pow 2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_norm_sq_eq_one u horth j, mul_one]
  have h2 := hp.intervalIntegral_add_zsmul_eq (n : ℤ) 0 fun a b ↦ hc.intervalIntegrable a b
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at h2
  rw [h1, h2]

/-- `JointAt` implies the Bloch form: the lattice term is nonnegative. -/
theorem jointLattice_of_jointAt {φ : ℝ → ℝ} (h : JointAt φ) : JointLattice φ := by
  intro n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have h1 := h n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ j, ν j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hν0 j)
  exact div_le_div_of_nonneg_right (by linarith) hnR.le

/-- The Bloch form implies the limit form: for a `1`-periodic `φ` the lattice term is
`π² N³/n²` after the factor `3 N²`. -/
theorem jointLimit_of_jointLattice {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (h : JointLattice φ) : JointLimit φ := by
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∫ x in (0 : ℝ)..1, φ x ^ 2 = N := ⟨_, rfl⟩
  refine ⟨⌈π ^ 2 * N ^ 3 / ε⌉₊ + 1, ?_⟩
  intro n hn0 hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have h1 := h n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have hm := occupation_sum u hu horth ν hper hρ
  rw [hN] at h1 hm ⊢
  rw [hm] at h1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : 0 ≤ N := by
    rw [← hN]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hbig : π ^ 2 * N ^ 3 / ε < n := by
    have h2 := Nat.le_ceil (π ^ 2 * N ^ 3 / ε)
    have h3 : ((⌈π ^ 2 * N ^ 3 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn0
    push_cast at h3
    linarith
  have hsmall : π ^ 2 * N ^ 3 / n ^ 2 ≤ ε := by
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : π ^ 2 * N ^ 3 < n * ε := (div_lt_iff₀ hε).1 hbig
    have h5 : n * ε * 1 ≤ n * ε * n := mul_le_mul_of_nonneg_left h1n (by positivity)
    have h6 : ε * (n : ℝ) ^ 2 = n * ε * n := by ring
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 = T := ⟨_, rfl⟩
  rw [hT] at h1 ⊢
  have heq : 3 * N ^ 2 * ((T + π ^ 2 / (3 * n ^ 2) * (n * N)) / n)
      = 3 * N ^ 2 * (T / n) + π ^ 2 * N ^ 3 / n ^ 2 := by
    field_simp
  linarith

/-- The bathtub law of the Bloch form: a `1`-periodic `φ` with `K₃^cl X³ ≤ π² N⁵` satisfies
`JointLattice φ`, since the twisted average carries at least the Weyl energy `(π²/3) N³`. -/
theorem jointLattice_of_bathtub {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (h : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ π ^ 2 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 5) : JointLattice φ := by
  intro n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := torus_bathtub hnR u u' hS hu (fun j ↦ by simpa using hup j 0) hd
    (fun j ↦ hi j 0 n) (fun j ↦ hi2 j 0 n) horth ν hν0 hν1
  have hm := occupation_sum u hu horth ν hper hρ
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∫ x in (0 : ℝ)..1, φ x ^ 2 = N := ⟨_, rfl⟩
  rw [hN] at h hm ⊢
  rw [hm] at hb ⊢
  have hN0 : 0 ≤ N := by
    rw [← hN]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 = T := ⟨_, rfl⟩
  rw [hT] at hb ⊢
  have key : π ^ 2 / 3 * N ^ 3 ≤ (T + π ^ 2 / (3 * n ^ 2) * (n * N)) / n := by
    rw [le_div_iff₀ hnR]
    have e : π ^ 2 / 3 * N ^ 3 * n
        = π ^ 2 / (3 * n ^ 2) * ((n * N) ^ 3 - n * N) + π ^ 2 / (3 * n ^ 2) * (n * N) := by
      field_simp
      ring
    rw [e]
    linarith
  calc _ ≤ π ^ 2 * N ^ 5 := h
    _ = 3 * N ^ 2 * (π ^ 2 / 3 * N ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

/-- The Bloch form holds at every constant density: `X³ = N⁵` and `K₃^cl < π²`. -/
theorem jointLattice_const (c : ℝ) : JointLattice fun _ ↦ c := by
  refine jointLattice_of_bathtub (fun _ ↦ rfl) ?_
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  have h5 : ((c ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 = (c ^ 2) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg c),
      show (5 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h5]
  exact mul_le_mul_of_nonneg_right Kcl3_lt_pi_sq.le (by positivity)

/-- The Bloch form holds at the density of the trapezoid wave. -/
theorem jointLattice_trapWave : JointLattice trapWave :=
  jointLattice_of_jointAt jointAt_trapWave

/-- At the constant density `1` the Bloch form holds while the torus form fails: the lattice term
is the whole difference. -/
theorem jointLattice_one_not_jointAt :
    JointLattice (fun _ ↦ (1 : ℝ)) ∧ ¬ JointAt (fun _ ↦ (1 : ℝ)) :=
  ⟨jointLattice_const 1, not_jointAt_one⟩

end LiebThirringSum
