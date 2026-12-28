import LiebThirringSum.CircleVariance
import LiebThirringSum.LatticeBathtub

/-!
# The localized bathtub on a torus

On the torus `ℝ/Lℤ` let `u_1, …, u_N` be continuously differentiable `L`-periodic functions,
orthonormal in `L²(0, L)`, with occupations `0 ≤ ν_j ≤ 1`: the density matrix
`γ = ∑_j ν_j |u_j⟩⟨u_j|` satisfies `0 ≤ γ ≤ 1`, its density is `ρ = ∑_j ν_j |u_j|²` and its kinetic
energy `T = ∑_j ν_j ∫₀^L |u_j'|²`. For a continuously differentiable partition `w₁² + w₂² = 1`
with `w₁` periodic, `m = ∫₀^L w₁² ρ` and `A = ∫₀^L w₁²`,

`T ≥ (π²/3) (m³/A² - m/L²) - ∫₀^L ρ (w₁'² + w₂'²)`.

* `ims_pointwise`: the localization identity
  `|(w₁ u)'|² + |(w₂ u)'|² = |u'|² + (w₁'² + w₂'²) |u|²` at one point;
* `partition_deriv`: `w₁ w₁' + w₂ w₂' = 0`;
* `bessel_interval`: Bessel's inequality `∑_j |∫₀^L ḡ u_j|² ≤ ∫₀^L |g|²`;
* `coefficient_derivative_period`: `c_n(f') = (2π i n/L) c_n(f)` for an `L`-periodic `f`;
* `norm_sq_momentum`: `|2π i k/L|² = (2π k/L)²`;
* `localized_bathtub`: the inequality above. The occupation of the momentum `2πk/L` is
  `n_k = L ∑_j ν_j |c_k(w₁ u_j)|² ≤ A/L` (Bessel), `∑_k n_k = m` (Parseval), and
  `lattice_bathtub` with `h = 2π/L`, `c = A/L` gives the bound; the term `-(π²/3) m/L²` is the
  price of the lattice of momenta, exact at odd fillings.
-/

open MeasureTheory Set Real Finset

namespace LiebThirringSum

/-- The localization identity at one point: for `a² + b² = 1` and `a a' + b b' = 0`,
`|a' z + a z'|² + |b' z + b z'|² = |z'|² + (a'² + b'²) |z|²`. -/
theorem ims_pointwise {a b a' b' : ℝ} {z z' : ℂ} (h1 : a ^ 2 + b ^ 2 = 1)
    (h2 : a * a' + b * b' = 0) :
    ‖(a' : ℂ) * z + a * z'‖ ^ 2 + ‖(b' : ℂ) * z + b * z'‖ ^ 2
      = ‖z'‖ ^ 2 + (a' ^ 2 + b' ^ 2) * ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (z'.re ^ 2 + z'.im ^ 2) * h1 + 2 * (z.re * z'.re + z.im * z'.im) * h2

/-- A differentiable partition `w₁² + w₂² = 1` satisfies `w₁ w₁' + w₂ w₂' = 0`. -/
theorem partition_deriv {w₁ w₂ : ℝ → ℝ} (h₁ : Differentiable ℝ w₁) (h₂ : Differentiable ℝ w₂)
    (hpart : ∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) (x : ℝ) :
    w₁ x * deriv w₁ x + w₂ x * deriv w₂ x = 0 := by
  have hd := ((h₁ x).hasDerivAt.mul (h₁ x).hasDerivAt).add
    ((h₂ x).hasDerivAt.mul (h₂ x).hasDerivAt)
  have hc : w₁ * w₁ + w₂ * w₂ = fun _ ↦ (1 : ℝ) := by
    funext y
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination hpart y
  rw [hc] at hd
  have h0 := hd.unique (hasDerivAt_const x (1 : ℝ))
  linarith

/-- Bessel's inequality on an interval: for continuous `u_j` orthonormal in `L²(0, L)` and a
continuous `g`, `∑_j |∫₀^L ḡ u_j|² ≤ ∫₀^L |g|²`. -/
theorem bessel_interval {L : ℝ} (hL : 0 < L) {N : ℕ} (u : Fin N → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    {g : ℝ → ℂ} (hg : Continuous g) :
    ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g x) * u j x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 := by
  have hinner : ∀ (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ),
      inner ℂ ((memLp_two_Ioc hφ 0 L).toLp φ) ((memLp_two_Ioc hψ 0 L).toLp ψ)
        = ∫ x in (0 : ℝ)..L, starRingEnd ℂ (φ x) * ψ x := by
    intro φ ψ hφ hψ
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hL.le]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_Ioc hφ 0 L).coeFn_toLp, (memLp_two_Ioc hψ 0 L).coeFn_toLp]
      with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have horthU : Orthonormal ℂ (fun j ↦ (memLp_two_Ioc (hu j) 0 L).toLp (u j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner _ _ (hu i) (hu j), horth i j]
  have hb := horthU.sum_inner_products_le (s := Finset.univ) ((memLp_two_Ioc hg 0 L).toLp g)
  have hnorm : ‖(memLp_two_Ioc hg 0 L).toLp g‖ ^ 2 = ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((memLp_two_Ioc hg 0 L).toLp g)
    rw [hinner g g hg hg] at h1
    have h2 : ∫ x in (0 : ℝ)..L, starRingEnd ℂ (g x) * g x
        = ((∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [RCLike.conj_mul]
      push_cast
      rfl
    rw [h2] at h1
    apply Complex.ofReal_injective
    push_cast
    exact h1.symm
  calc ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g x) * u j x‖ ^ 2
      = ∑ j, ‖inner ℂ ((fun j ↦ (memLp_two_Ioc (hu j) 0 L).toLp (u j)) j)
          ((memLp_two_Ioc hg 0 L).toLp g)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_inner_symm]
        exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hinner g (u j) hg (hu j)).symm
    _ ≤ ‖(memLp_two_Ioc hg 0 L).toLp g‖ ^ 2 := hb
    _ = ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 := hnorm

/-- Differentiation multiplies the Fourier coefficients on `[0, L]` of an `L`-periodic function
by `2π i n/L`. -/
theorem coefficient_derivative_period {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hi : IntervalIntegrable f' volume 0 L) (hp : f L = f 0)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hL f' n = (2 * π * Complex.I * n / L) * fourierCoeffOn hL f n := by
  have he := fourierCoeffOn_of_hasDerivAt hL hn (fun x _ ↦ hf x) hi
  rw [hp, sub_self, mul_zero, zero_sub] at he
  rw [he]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp
  ring

/-- The squared modulus of the momentum factor: `|2π i k/L|² = (2π k/L)²`. -/
theorem norm_sq_momentum (L : ℝ) (k : ℤ) :
    ‖2 * (π : ℂ) * Complex.I * (k : ℂ) / (L : ℂ)‖ ^ 2 = (2 * π / L * k) ^ 2 := by
  rw [show 2 * (π : ℂ) * Complex.I * (k : ℂ) / (L : ℂ) = ((2 * π / L * k : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A weighted finite sum of continuous functions integrates term by term. -/
theorem integral_weighted_sum {L : ℝ} {N : ℕ} (ν : Fin N → ℝ) (F : Fin N → ℝ → ℝ)
    (hF : ∀ j, Continuous (F j)) :
    ∫ x in (0 : ℝ)..L, ∑ j, ν j * F j x = ∑ j, ν j * ∫ x in (0 : ℝ)..L, F j x := by
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  · exact fun j _ ↦ (continuous_const.mul (hF j)).intervalIntegrable _ _

/-- The localized bathtub on the torus `ℝ/Lℤ`: for `C¹` `L`-periodic `u_j` orthonormal in
`L²(0, L)` with occupations `0 ≤ ν_j ≤ 1` and a `C¹` partition `w₁² + w₂² = 1` with `w₁`
periodic, `T ≥ (π²/3) (m³/A² - m/L²) - ∫₀^L ρ (w₁'² + w₂'²)` with `ρ = ∑_j ν_j |u_j|²`,
`m = ∫₀^L w₁² ρ`, `A = ∫₀^L w₁²` and `T = ∑_j ν_j ∫₀^L |u_j'|²`. -/
theorem localized_bathtub {L : ℝ} (hL : 0 < L) {N : ℕ} (u : Fin N → ℝ → ℂ)
    (hu : ∀ j, ContDiff ℝ 1 (u j)) (hup : ∀ j, Function.Periodic (u j) L)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin N → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w₁) (hw₂ : ContDiff ℝ 1 w₂)
    (hp₁ : Function.Periodic w₁ L) (hpart : ∀ x, w₁ x ^ 2 + w₂ x ^ 2 = 1) :
    π ^ 2 / 3 * ((∫ x in (0 : ℝ)..L, w₁ x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2) ^ 3
          / (∫ x in (0 : ℝ)..L, w₁ x ^ 2) ^ 2
        - (∫ x in (0 : ℝ)..L, w₁ x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2) / L ^ 2)
      - ∫ x in (0 : ℝ)..L, (∑ j, ν j * ‖u j x‖ ^ 2) * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖deriv (u j) x‖ ^ 2 := by
  have hud : ∀ j, Differentiable ℝ (u j) := fun j ↦ (contDiff_one_iff_deriv.mp (hu j)).1
  have huc : ∀ j, Continuous (deriv (u j)) := fun j ↦ (contDiff_one_iff_deriv.mp (hu j)).2
  obtain ⟨hw₁d, hw₁c⟩ := contDiff_one_iff_deriv.mp hw₁
  obtain ⟨hw₂d, hw₂c⟩ := contDiff_one_iff_deriv.mp hw₂
  have hu0 : ∀ j, Continuous (u j) := fun j ↦ (hud j).continuous
  have hW₁ : Continuous fun x ↦ (w₁ x : ℂ) := Complex.continuous_ofReal.comp hw₁d.continuous
  have hW₁' : Continuous fun x ↦ ((deriv w₁ x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hw₁c
  set f : Fin N → ℝ → ℂ := fun j x ↦ (w₁ x : ℂ) * u j x with hfdef
  set f' : Fin N → ℝ → ℂ := fun j x ↦ ((deriv w₁ x : ℝ) : ℂ) * u j x + (w₁ x : ℂ) * deriv (u j) x
    with hf'def
  have hfd : ∀ j x, HasDerivAt (f j) (f' j x) x := fun j x ↦
    (hw₁d x).hasDerivAt.ofReal_comp.mul (hud j x).hasDerivAt
  have hfc : ∀ j, Continuous (f j) := fun j ↦ hW₁.mul (hu0 j)
  have hf'c : ∀ j, Continuous (f' j) := fun j ↦ (hW₁'.mul (hu0 j)).add (hW₁.mul (huc j))
  have hfp : ∀ j, f j L = f j 0 := by
    intro j
    have a := hp₁ 0
    have b := hup j 0
    rw [zero_add] at a b
    simp only [hfdef, a, b]
  have hPf : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (f j) k‖ ^ 2)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2) := by
    intro j
    have h := hasSum_sq_fourierCoeffOn hL (memLp_two_Ioc (hfc j) 0 L)
    rw [sub_zero, smul_eq_mul] at h
    exact h
  have hPf' : ∀ j, HasSum (fun k : ℤ ↦ ‖fourierCoeffOn hL (f' j) k‖ ^ 2)
      (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2) := by
    intro j
    have h := hasSum_sq_fourierCoeffOn hL (memLp_two_Ioc (hf'c j) 0 L)
    rw [sub_zero, smul_eq_mul] at h
    exact h
  have hcoef : ∀ j (k : ℤ), (2 * π / L * k) ^ 2 * ‖fourierCoeffOn hL (f j) k‖ ^ 2
      ≤ ‖fourierCoeffOn hL (f' j) k‖ ^ 2 := by
    intro j k
    by_cases hk : k = 0
    · subst hk
      rw [Int.cast_zero, mul_zero, zero_pow two_ne_zero, zero_mul]
      positivity
    · rw [coefficient_derivative_period hL (hfd j) ((hf'c j).intervalIntegrable _ _) (hfp j) hk,
        norm_mul]
      exact le_of_eq (by rw [← norm_sq_momentum L k, ← mul_pow])
  set A := ∫ x in (0 : ℝ)..L, w₁ x ^ 2 with hA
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
  set g : ℤ → ℝ → ℂ := fun k x ↦ (w₁ x : ℂ) * fourier k (x : AddCircle (L - 0)) with hgdef
  have hgc : ∀ k, Continuous (g k) := fun k ↦
    hW₁.mul ((fourier k).continuous.comp (AddCircle.continuous_mk' (L - 0)))
  have hcoefg : ∀ j (k : ℤ), fourierCoeffOn hL (f j) k
      = ((1 / (L - 0) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, starRingEnd ℂ (g k x) * u j x := by
    intro j k
    rw [fourierCoeffOn_eq_integral, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hfdef, hgdef, smul_eq_mul]
    rw [fourier_neg, map_mul, Complex.conj_ofReal]
    ring
  have hcap : ∀ k, n k ≤ A / L := by
    intro k
    have hb := bessel_interval hL u hu0 horth (hgc k)
    have hgn : ∫ x in (0 : ℝ)..L, ‖g k x‖ ^ 2 = A := by
      rw [hA]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [hgdef]
      rw [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hterm : ∀ j, ‖fourierCoeffOn hL (f j) k‖ ^ 2
        = (1 / L) ^ 2 * ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g k x) * u j x‖ ^ 2 := by
      intro j
      rw [hcoefg j k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]
    calc n k = L * ∑ j, ν j * ‖fourierCoeffOn hL (f j) k‖ ^ 2 := rfl
      _ ≤ L * ∑ j, ‖fourierCoeffOn hL (f j) k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (sq_nonneg _) (hν1 j)) hL.le
      _ = 1 / L * ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g k x) * u j x‖ ^ 2 := by
          simp only [hterm]
          rw [← Finset.mul_sum, ← mul_assoc]
          congr 1
          field_simp
      _ ≤ 1 / L * A := mul_le_mul_of_nonneg_left (hb.trans_eq hgn) (one_div_nonneg.mpr hL.le)
      _ = A / L := by ring
  have hm : ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f j x‖ ^ 2
      = ∫ x in (0 : ℝ)..L, w₁ x ^ 2 * ∑ j, ν j * ‖u j x‖ ^ 2 := by
    rw [← integral_weighted_sum ν (fun j x ↦ ‖f j x‖ ^ 2) fun j ↦ (hfc j).norm.pow 2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hfdef]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hims : ∀ j x, ‖f' j x‖ ^ 2
      ≤ ‖deriv (u j) x‖ ^ 2 + (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) * ‖u j x‖ ^ 2 := by
    intro j x
    have h := ims_pointwise (z := u j x) (z' := deriv (u j) x) (hpart x)
      (partition_deriv hw₁d hw₂d hpart x)
    have h0 : 0 ≤ ‖((deriv w₂ x : ℝ) : ℂ) * u j x + (w₂ x : ℂ) * deriv (u j) x‖ ^ 2 := sq_nonneg _
    simp only [hf'def]
    linarith
  have hT1 : ∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖f' j x‖ ^ 2
      ≤ (∑ j, ν j * ∫ x in (0 : ℝ)..L, ‖deriv (u j) x‖ ^ 2)
        + ∫ x in (0 : ℝ)..L, (∑ j, ν j * ‖u j x‖ ^ 2) * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) := by
    have hc1 : ∀ j, Continuous fun x ↦ ‖deriv (u j) x‖ ^ 2 := fun j ↦ (huc j).norm.pow 2
    have hc2 : ∀ j, Continuous fun x ↦ (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) * ‖u j x‖ ^ 2 :=
      fun j ↦ ((hw₁c.pow 2).add (hw₂c.pow 2)).mul ((hu0 j).norm.pow 2)
    have e2 : ∫ x in (0 : ℝ)..L, (∑ j, ν j * ‖u j x‖ ^ 2) * (deriv w₁ x ^ 2 + deriv w₂ x ^ 2)
        = ∑ j, ν j * ∫ x in (0 : ℝ)..L, (deriv w₁ x ^ 2 + deriv w₂ x ^ 2) * ‖u j x‖ ^ 2 := by
      rw [← integral_weighted_sum ν _ hc2]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hν0 j)
    rw [← intervalIntegral.integral_add ((hc1 j).intervalIntegrable _ _)
      ((hc2 j).intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on hL.le (((hf'c j).norm.pow 2).intervalIntegrable _ _)
      (((hc1 j).add (hc2 j)).intervalIntegrable _ _) fun x _ ↦ hims j x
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
  linarith

end LiebThirringSum
