import LiebThirringSum.CubeFamily
import LiebThirringSum.TwistCopies

set_option autoImplicit false

/-!
# The limit of many periods from the kinetic energy inequality

For a `1`-periodic profile `φ` and a torus state of `n ≥ 2` periods with density `φ²`, the cut
product of three copies (`kinetic_cubeState` with the ramp `ℓ = 1`, the period) gives
`K₃^cl ((n - 2) X)³ ≤ 3 ((1 + η) T + (1 + 1/η) 2 N) (n N)²` (`cube_bound`), where
`X = ∫₀¹ (φ²)^{5/3}`, `N = ∫₀¹ φ²` and `T = ∑_j ν_j ∫₀ⁿ |u_j'|²`: the plateau `[1, n - 1]` carries
`(n - 2) X`, the two ramps carry the kinetic energy `2 N`, the mass is `n N`. Dividing by `n³`
with `η = ε / (2 K₃^cl X³ + 1)` gives the defect `ε` for `n ≥ 2 (6 K₃^cl X³ + 6 N³ (1 + 1/η)) / ε`:
the kinetic energy inequality for every number of functions gives `JointLimit φ`
(`jointLimit_of_kineticInequality`), and a defect of `JointLimit φ` or of `JointLattice φ` is a
defect of the kinetic energy inequality for some number of functions.
-/

open MeasureTheory Set Finset

namespace LiebThirringSum

/-- The arithmetic of the limit: `K (n - 2)³ ≤ n² ((1 + η) W + c)` with `η K ≤ ε/2` and
`2 (6 K + c) ≤ ε n` gives `K ≤ W / n + ε`. -/
theorem le_of_cube_bound {K W c ε η n : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hηK : η * K ≤ ε / 2)
    (hε : 0 < ε) (hn : 2 ≤ n) (hbig : 2 * (6 * K + c) ≤ ε * n)
    (h : K * (n - 2) ^ 3 ≤ n ^ 2 * ((1 + η) * W + c)) : K ≤ W / n + ε := by
  have hn0 : 0 < n := by linarith
  have e : (n - 2) ^ 3 - (n ^ 3 - 6 * n ^ 2) = 12 * n - 8 := by ring
  have h1 : K * (n ^ 3 - 6 * n ^ 2) ≤ K * (n - 2) ^ 3 :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have h2 : n ^ 2 * (K * (n - 6)) ≤ n ^ 2 * ((1 + η) * W + c) := by
    have e2 : n ^ 2 * (K * (n - 6)) = K * (n ^ 3 - 6 * n ^ 2) := by ring
    linarith
  have h3 : K * (n - 6) ≤ (1 + η) * W + c := le_of_mul_le_mul_left h2 (by positivity)
  by_contra hlt
  have h4 : W < n * (K - ε) := by
    have h5 : W / n < K - ε := by linarith [not_le.mp hlt]
    rw [div_lt_iff₀ hn0] at h5
    linarith
  have h5 : (1 + η) * W < (1 + η) * (n * (K - ε)) := mul_lt_mul_of_pos_left h4 (by linarith)
  have h6 : n * (η * K) ≤ n * (ε / 2) := mul_le_mul_of_nonneg_left hηK hn0.le
  have h7 : 0 ≤ η * ε * n := by positivity
  nlinarith

/-- The integral over `ℝ³` of `(∏_k g(x_k))^p` for a continuous `g ≥ 0` vanishing off `[0, n]`. -/
theorem lintegral_coordProd_rpow {n : ℝ} (hn : 0 ≤ n) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) (hz : ∀ t ∉ Icc 0 n, g t = 0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : E3, ENNReal.ofReal ((∏ k, g (x k)) ^ p) = ENNReal.ofReal ((∫ t, g t ^ p) ^ 3) := by
  have hgp : Continuous fun t ↦ g t ^ p := hg.rpow_const fun _ ↦ Or.inr hp.le
  have hint : Integrable fun t ↦ g t ^ p :=
    integrable_of_intervalIntegrable_of_zero hn (hgp.intervalIntegrable 0 n) fun t ht ↦ by
      rw [hz t ht, Real.zero_rpow hp.ne']
  have e : ∀ x : E3, (∏ k, g (x k)) ^ p = ∏ k, g (x k) ^ p := fun x ↦
    (Real.finsetProd_rpow _ _ (fun k _ ↦ hg0 _) p).symm
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coordProd fun _ ↦ hint)
    (Filter.Eventually.of_forall fun x ↦ prod_nonneg fun k _ ↦ Real.rpow_nonneg (hg0 _) _),
    integral_coordProd (fun _ t ↦ g t ^ p), Fin.prod_const]

/-- The plateau `[1, n - 1]` of a profile equal to the `1`-periodic `φ²` there carries `n - 2`
periods: `(n - 2) ∫₀¹ (φ²)^p ≤ ∫ g^p`. -/
theorem integral_rpow_ge_periods {n : ℕ} (hn : 2 ≤ (n : ℝ)) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (hφ : Continuous fun x ↦ φ x ^ 2) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (hz : ∀ t ∉ Icc 0 (n : ℝ), g t = 0)
    (hg1 : ∀ t ∈ Icc (1 : ℝ) (n - 1), g t = φ t ^ 2) {p : ℝ} (hp : 0 < p) :
    ((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ p ≤ ∫ t, g t ^ p := by
  have hgp : Continuous fun t ↦ g t ^ p := hg.rpow_const fun _ ↦ Or.inr hp.le
  have hint : Integrable fun t ↦ g t ^ p :=
    integrable_of_intervalIntegrable_of_zero (by linarith) (hgp.intervalIntegrable 0 n)
      fun t ht ↦ by rw [hz t ht, Real.zero_rpow hp.ne']
  have h1 : ∫ t in Ioc (1 : ℝ) (n - 1), g t ^ p ≤ ∫ t, g t ^ p :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (hg0 t) p)
  rw [← intervalIntegral.integral_of_le (show (1 : ℝ) ≤ n - 1 by linarith)] at h1
  have h2 : ∫ t in (1 : ℝ)..(n - 1), g t ^ p = ∫ t in (1 : ℝ)..(n - 1), (φ t ^ 2) ^ p := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [hg1 t ht]
  have hF : Continuous fun x ↦ (φ x ^ 2) ^ p := hφ.rpow_const fun _ ↦ Or.inr hp.le
  have hFp : Function.Periodic (fun x ↦ (φ x ^ 2) ^ p) 1 := fun x ↦ by simp only [hper x]
  have hz' := hFp.intervalIntegral_add_zsmul_eq ((n : ℤ) - 2) 1
    fun a b ↦ hF.intervalIntegrable a b
  have e1 : (1 : ℝ) + ((n : ℤ) - 2 : ℤ) • (1 : ℝ) = n - 1 := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, zsmul_eq_mul, hFp.intervalIntegral_add_eq 1 0, zero_add] at hz'
  push_cast at hz'
  rw [h2, hz'] at h1
  exact h1

/-- The two ramps of the cut-off of `[0, n]` with `ℓ = 1` carry two periods of a `1`-periodic
weight: `∫₀ⁿ θ'² f = 2 ∫₀¹ f`. -/
theorem integral_cubeCutDeriv_sq_mul {n : ℕ} (hn : 2 ≤ (n : ℝ)) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f 1) :
    ∫ t in (0 : ℝ)..n, cubeCutDeriv n 1 t ^ 2 * f t = 2 * ∫ t in (0 : ℝ)..1, f t := by
  have h2 : 2 * (1 : ℝ) ≤ n := by linarith
  have hsq : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ cubeCutDeriv n 1 t ^ 2) volume a b :=
    fun a b ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      ((measurable_cubeCutDeriv n 1).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        have h := abs_cubeCutDeriv_le one_pos h2 t
        rw [div_one] at h
        change ‖cubeCutDeriv n 1 t ^ 2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_one_iff_abs_le_one _).2 h)
  have hθ : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ cubeCutDeriv n 1 t ^ 2 * f t) volume a b :=
    fun a b ↦ (hsq a b).mul_continuousOn hf.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hθ 0 1) (hθ 1 n),
    ← intervalIntegral.integral_add_adjacent_intervals (hθ 1 (n - 1)) (hθ (n - 1) n)]
  have e1 : ∫ t in (0 : ℝ)..1, cubeCutDeriv n 1 t ^ 2 * f t = ∫ t in (0 : ℝ)..1, f t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    show cubeCutDeriv n 1 t ^ 2 * f t = f t
    rw [cubeCutDeriv, indicator_of_mem ht,
      indicator_of_notMem (show t ∉ Ioc ((n : ℝ) - 1) n from fun h ↦ by linarith [h.1, ht.2])]
    norm_num
  have e2 : ∫ t in (1 : ℝ)..(n - 1), cubeCutDeriv n 1 t ^ 2 * f t = 0 := by
    have h0 : ∫ t in (1 : ℝ)..(n - 1), cubeCutDeriv n 1 t ^ 2 * f t =
        ∫ _ in (1 : ℝ)..(n - 1), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by linarith)] at ht
      rw [cubeCutDeriv,
        indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h ↦ by linarith [h.2, ht.1]),
        indicator_of_notMem (show t ∉ Ioc ((n : ℝ) - 1) n from fun h ↦ by linarith [h.1, ht.2])]
      norm_num
    rw [h0, intervalIntegral.integral_zero]
  have e3 : ∫ t in ((n : ℝ) - 1)..n, cubeCutDeriv n 1 t ^ 2 * f t =
      ∫ t in ((n : ℝ) - 1)..n, f t := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le (by linarith)] at ht
    rw [cubeCutDeriv,
      indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h ↦ by linarith [h.2, ht.1]),
      indicator_of_mem ht]
    norm_num
  have e4 : ∫ t in ((n : ℝ) - 1)..n, f t = ∫ t in (0 : ℝ)..1, f t := by
    have h := hper.intervalIntegral_add_eq ((n : ℝ) - 1) 0
    rwa [sub_add_cancel, zero_add] at h
  rw [e1, e2, e3, e4]
  ring

section State

variable {m : ℕ} {u u' : Fin m → ℝ → ℂ} {ν : Fin m → ℝ} {φ : ℝ → ℝ}

theorem continuous_sq_of_density (hu : ∀ j, Continuous (u j))
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) : Continuous fun x ↦ φ x ^ 2 := by
  have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
  rw [e]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)

/-- The mass of the cut factors: `∑_a ν_a ∫ |θ u_a|² ≤ n ∫₀¹ φ²`. -/
theorem sum_integral_cutFactor_le {n : ℕ} (hn : 2 ≤ (n : ℝ)) (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hper : Function.Periodic φ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    ∑ a, ν a * ∫ t, ‖cutFactor n 1 (u a) t‖ ^ 2 ≤ n * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hb : ∀ a, ∫ t, ‖cutFactor n 1 (u a) t‖ ^ 2 ≤ 1 := by
    intro a
    rw [integral_eq_intervalIntegral_of_zero hn0 fun t ht ↦ by
      rw [cutFactor_eq_zero one_pos _ fun h ↦ ht (Ioo_subset_Icc_self h)]; simp]
    calc ∫ t in (0 : ℝ)..n, ‖cutFactor n 1 (u a) t‖ ^ 2
        ≤ ∫ t in (0 : ℝ)..n, ‖u a t‖ ^ 2 :=
          intervalIntegral.integral_mono_on hn0
            (((continuous_cutFactor _ 1 (hu a)).norm.pow 2).intervalIntegrable 0 n)
            (((hu a).norm.pow 2).intervalIntegrable 0 n) fun t _ ↦ by
              rw [cutFactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
              exact mul_le_of_le_one_left (sq_nonneg _)
                (pow_le_one₀ (cubeCut_nonneg _ 1 t) (cubeCut_le_one _ 1 t))
      _ = 1 := integral_norm_sq_eq_one u horth a
  calc ∑ a, ν a * ∫ t, ‖cutFactor n 1 (u a) t‖ ^ 2 ≤ ∑ a, ν a * 1 :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hb a) (hν0 a)
    _ = n * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
        simp only [mul_one]
        exact occupation_sum u hu horth ν hper hρ

/-- The kinetic energy of the cut factors:
`∑_a ν_a ∫ |(θ u_a)'|² ≤ (1 + η) T + (1 + 1/η) 2 ∫₀¹ φ²`. -/
theorem sum_integral_cutFactorDeriv_le {n : ℕ} (hn : 2 ≤ (n : ℝ)) (hu : ∀ j, Continuous (u j))
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun t ↦ ‖u' j t‖ ^ 2) volume 0 n) (hν0 : ∀ j, 0 ≤ ν j)
    (hper : Function.Periodic φ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) {η : ℝ}
    (hη : 0 < η) :
    ∑ a, ν a * ∫ t, ‖cutFactorDeriv n 1 (u a) (u' a) t‖ ^ 2 ≤
      (1 + η) * (∑ a, ν a * ∫ t in (0 : ℝ)..n, ‖u' a t‖ ^ 2) +
        (1 + 1 / η) * (2 * ∫ x in (0 : ℝ)..1, φ x ^ 2) := by
  have h2 : 2 * (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hsq : IntervalIntegrable (fun t ↦ cubeCutDeriv n 1 t ^ 2) volume 0 n :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      ((measurable_cubeCutDeriv n 1).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        have h := abs_cubeCutDeriv_le one_pos h2 t
        rw [div_one] at h
        change ‖cubeCutDeriv n 1 t ^ 2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_one_iff_abs_le_one _).2 h)
  have hI2 : ∀ a, IntervalIntegrable (fun t ↦ cubeCutDeriv n 1 t ^ 2 * ‖u a t‖ ^ 2) volume 0 n :=
    fun a ↦ hsq.mul_continuousOn ((hu a).norm.pow 2).continuousOn
  have hb : ∀ a, ∫ t, ‖cutFactorDeriv n 1 (u a) (u' a) t‖ ^ 2 ≤
      (1 + η) * (∫ t in (0 : ℝ)..n, ‖u' a t‖ ^ 2) +
        (1 + 1 / η) * ∫ t in (0 : ℝ)..n, cubeCutDeriv n 1 t ^ 2 * ‖u a t‖ ^ 2 := by
    intro a
    rw [integral_eq_intervalIntegral_of_zero hn0 (fun t ht ↦ by
      rw [cutFactorDeriv_eq_zero one_pos h2 _ _ ht]; simp),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi2 a).const_mul _) ((hI2 a).const_mul _)]
    exact intervalIntegral.integral_mono_on hn0
      (intervalIntegrable_norm_sq_cutFactorDeriv one_pos h2 (hu a) (hi a) (hi2 a))
      (((hi2 a).const_mul _).add ((hI2 a).const_mul _)) fun t _ ↦
        norm_sq_cutFactorDeriv_le hη _ _ t
  have hρc := continuous_sq_of_density hu hρ
  have hsum : ∑ a, ν a * ∫ t in (0 : ℝ)..n, cubeCutDeriv n 1 t ^ 2 * ‖u a t‖ ^ 2 =
      2 * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
    rw [← integral_cubeCutDeriv_sq_mul hn hρc fun x ↦ by simp only [hper x]]
    have e : ∀ t, cubeCutDeriv n 1 t ^ 2 * φ t ^ 2 =
        ∑ a, ν a * (cubeCutDeriv n 1 t ^ 2 * ‖u a t‖ ^ 2) := fun t ↦ by
      rw [← hρ t, mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun a _ ↦ (hI2 a).const_mul _]
    simp only [intervalIntegral.integral_const_mul]
  calc ∑ a, ν a * ∫ t, ‖cutFactorDeriv n 1 (u a) (u' a) t‖ ^ 2
      ≤ ∑ a, ν a * ((1 + η) * (∫ t in (0 : ℝ)..n, ‖u' a t‖ ^ 2) +
          (1 + 1 / η) * ∫ t in (0 : ℝ)..n, cubeCutDeriv n 1 t ^ 2 * ‖u a t‖ ^ 2) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hb a) (hν0 a)
    _ = (1 + η) * (∑ a, ν a * ∫ t in (0 : ℝ)..n, ‖u' a t‖ ^ 2) +
          (1 + 1 / η) * ∑ a, ν a * ∫ t in (0 : ℝ)..n, cubeCutDeriv n 1 t ^ 2 * ‖u a t‖ ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by ring
    _ = _ := by rw [hsum]

/-- The cube bound of a torus state of `n ≥ 2` periods with a `1`-periodic density `φ²`:
`K₃^cl ((n - 2) X)³ ≤ 3 ((1 + η) T + (1 + 1/η) 2 N) (n N)²`. -/
theorem cube_bound (hK : ∀ N, KineticInequality N) (hper : Function.Periodic φ 1) {n : ℕ}
    (hn : 2 ≤ (n : ℝ)) {S : Set ℝ} (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 n)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2)
    {η : ℝ} (hη : 0 < η) :
    Kcl3 * (((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 ≤
      3 * ((1 + η) * (∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) +
        (1 + 1 / η) * (2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)) *
        ((n : ℝ) * ∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 := by
  have h2 : 2 * (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hρc : Continuous fun t ↦ ∑ a, ν a * ‖u a t‖ ^ 2 :=
    continuous_finsetSum _ fun a _ ↦ continuous_const.mul ((hu a).norm.pow 2)
  have hgc : Continuous fun t ↦ cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 :=
    ((continuous_cubeCut _ 1).pow 2).mul hρc
  have hg0 : ∀ t, 0 ≤ cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 := fun t ↦
    mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ ↦ mul_nonneg (hν0 a) (sq_nonneg _))
  have hgz : ∀ t ∉ Icc 0 (n : ℝ), cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 = 0 := fun t ht ↦ by
    rw [cubeCut_eq_zero one_pos fun h ↦ ht (Ioo_subset_Icc_self h)]
    ring
  have hg1 : ∀ t ∈ Icc (1 : ℝ) (n - 1), cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 = φ t ^ 2 :=
    fun t ht ↦ by rw [cubeCut_eq_one one_pos ht.1 ht.2, hρ]; ring
  have hp : (0 : ℝ) < 5 / 3 := by norm_num
  have hk := kinetic_cubeState hK one_pos h2 hS hu hd hi hi2 horth fun j ↦ ⟨hν0 j, hν1 j⟩
  rw [lintegral_coordProd_rpow hn0 hgc hg0 hgz hp] at hk
  have hA0 : 0 ≤ ∑ a, ν a * ∫ t, ‖cutFactorDeriv n 1 (u a) (u' a) t‖ ^ 2 :=
    sum_nonneg fun a _ ↦ mul_nonneg (hν0 a) (integral_nonneg fun t ↦ sq_nonneg _)
  have hB0 : 0 ≤ ∑ a, ν a * ∫ t, ‖cutFactor n 1 (u a) t‖ ^ 2 :=
    sum_nonneg fun a _ ↦ mul_nonneg (hν0 a) (integral_nonneg fun t ↦ sq_nonneg _)
  rw [← ENNReal.ofReal_mul Kcl3_pos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) hA0) (sq_nonneg _))] at hk
  have hX0 : 0 ≤ ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hI := integral_rpow_ge_periods hn hper (continuous_sq_of_density hu hρ) hgc hg0 hgz hg1 hp
  have hA := sum_integral_cutFactorDeriv_le hn hu hi hi2 hν0 hper hρ hη
  have hB := sum_integral_cutFactor_le hn hu horth hν0 hper hρ
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  calc Kcl3 * (((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ Kcl3 * (∫ t, (cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by linarith) hX0) hI 3) Kcl3_pos.le
    _ ≤ _ := hk
    _ ≤ _ := mul_le_mul_of_nonneg_left hB2 (mul_nonneg (by norm_num) hA0)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num))
        (sq_nonneg _)

end State

/-- The kinetic energy inequality for every number of functions gives the joint inequality in the
limit of many periods for every `1`-periodic profile. -/
theorem jointLimit_of_kineticInequality (hK : ∀ N, KineticInequality N) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) : JointLimit φ := by
  intro ε hε
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3) := ⟨_, rfl⟩
  obtain ⟨N₁, hN⟩ : ∃ N₁, N₁ = ∫ x in (0 : ℝ)..1, φ x ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hK0 : 0 ≤ Kcl3 * X ^ 3 := mul_nonneg Kcl3_pos.le (pow_nonneg hX0 3)
  obtain ⟨η, hηdef⟩ : ∃ η, η = ε / (2 * (Kcl3 * X ^ 3) + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hε (by linarith)
  have hηK : η * (Kcl3 * X ^ 3) ≤ ε / 2 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = 6 * N₁ ^ 3 * (1 + 1 / η) := ⟨_, rfl⟩
  refine ⟨⌈2 * (6 * (Kcl3 * X ^ 3) + c) / ε⌉₊ + 2,
    fun n hn _ m u u' S ν hS hu _ _ hd hi hi2 horth hν0 hν1 hρ ↦ ?_⟩
  rw [← hX, ← hN]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left 2 _).trans hn
  have hbig : 2 * (6 * (Kcl3 * X ^ 3) + c) ≤ ε * n := by
    have h1 : 2 * (6 * (Kcl3 * X ^ 3) + c) / ε ≤ (⌈2 * (6 * (Kcl3 * X ^ 3) + c) / ε⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈2 * (6 * (Kcl3 * X ^ 3) + c) / ε⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_add_right _ 2).trans hn
    rw [div_le_iff₀ hε] at h1
    nlinarith [mul_le_mul_of_nonneg_right h2 hε.le]
  have hcube := cube_bound hK hper hn2 hS hu hd (fun j ↦ hi j 0 n) (fun j ↦ hi2 j 0 n) horth hν0
    hν1 hρ hη
  rw [← hX, ← hN] at hcube
  have h := le_of_cube_bound (W := 3 * N₁ ^ 2 * ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
    hK0 hη hηK hε hn2 hbig (by
      rw [hc]
      calc Kcl3 * X ^ 3 * ((n : ℝ) - 2) ^ 3 = Kcl3 * (((n : ℝ) - 2) * X) ^ 3 := by ring
        _ ≤ _ := hcube
        _ = _ := by ring)
  calc Kcl3 * X ^ 3 ≤ 3 * N₁ ^ 2 * (∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) / n + ε := h
    _ = _ := by ring

/-- A defect of the joint inequality in the limit of many periods at a `1`-periodic profile is a
defect of the kinetic energy inequality for some number of functions. -/
theorem exists_not_kineticInequality_of_not_jointLimit {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (h : ¬ JointLimit φ) : ∃ N, ¬ KineticInequality N := by
  by_contra hc
  exact h (jointLimit_of_kineticInequality (fun N ↦ by by_contra hN; exact hc ⟨N, hN⟩) hper)

/-- A defect of the joint inequality in Bloch form at a `1`-periodic profile is a defect of the
kinetic energy inequality for some number of functions. -/
theorem exists_not_kineticInequality_of_not_jointLattice {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (h : ¬ JointLattice φ) : ∃ N, ¬ KineticInequality N :=
  exists_not_kineticInequality_of_not_jointLimit hper (not_jointLimit_of_not_jointLattice h)

end LiebThirringSum
