import Mathlib
import LiebThirringSum.WindowSmooth

set_option autoImplicit false

/-!
# The Bessel domination and the density limit of the smoothed window parts

With `η_k = (mollBump k).normed volume` and `mollify k f = η_k ⋆ f`:

* `integral_mul_mollify`: for continuous `ψ` and continuous `f` vanishing off `[a, b]`,
  `∫ ψ (mollify k f) = ∫ (mollify k ψ) f` (Fubini on a compact support, `η_k (-y) = η_k y`);
* `integrable_mollify_sq`: `(mollify k g)²` is integrable when `g` and `g²` are;
* `mollify_windowPart_bessel`: the smoothed window parts of an orthonormal torus state with
  occupations `ν_j ≤ 1` satisfy `∑_p ν_p (∫ ψ f_{k,p})² ≤ ∫ ψ²` for every decaying `ψ`, the
  hypothesis `hB` of `three_sq_integral_density_sq_le_of_bessel`;
* `abs_mollify_le`, `tendsto_mollify`: `|mollify k f| ≤ B` when `|f| ≤ B`, and
  `mollify k f x → f x` for continuous `f`;
* `tendsto_integral_mollify_windowDensity_sq`: `∫ ρ_k² → ∫ ρ_w²` for
  `ρ_k = ∑_p ν_p (mollify k f_p)²`, `ρ_w = ∑_p ν_p f_p²` (dominated convergence);
* `three_sq_integral_sq_le_of_window`: `3 (n - 2)² Y² ≤ (√T_n + √(2N))² n N` for a torus state
  of `n ≥ 2` periods with density `φ²`, `N = ∫₀¹ φ²`, `Y = ∫₀¹ φ⁴`, `T_n = ∑_j ν_j ∫₀ⁿ ‖u_j'‖²`.
-/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

namespace LiebThirringSum

/-- Moving the bump across the pairing: `∫ ψ (η_k ⋆ f) = ∫ (η_k ⋆ ψ) f`. -/
theorem integral_mul_mollify {ψ f : ℝ → ℝ} {a b : ℝ} (hψ : Continuous ψ) (hf : Continuous f)
    (hf0 : ∀ x, x ∉ Icc a b → f x = 0) (k : ℕ) :
    ∫ x, ψ x * mollify k f x = ∫ t, mollify k ψ t * f t := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ → ℝ, η = (mollBump (E := ℝ) k).normed volume := ⟨_, rfl⟩
  have hηc : Continuous η := hη ▸ (mollBump (E := ℝ) k).continuous_normed
  have hsym : ∀ y, η (-y) = η y := fun y ↦ by
    rw [hη]
    exact (mollBump (E := ℝ) k).normed_neg (μ := volume) y
  have hF : Integrable (Function.uncurry fun x t ↦ ψ x * (η (x - t) * f t))
      ((volume : Measure ℝ).prod volume) := by
    have hc : Continuous (Function.uncurry fun x t ↦ ψ x * (η (x - t) * f t)) :=
      (hψ.comp continuous_fst).mul ((hηc.comp (continuous_fst.sub continuous_snd)).mul
        (hf.comp continuous_snd))
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro ((isCompact_Icc (a := a - 1) (b := b + 1)).prod
        (isCompact_Icc (a := a) (b := b))) fun p hp ↦ ?_)
    rcases p with ⟨x, t⟩
    simp only [Function.uncurry_apply_pair]
    by_cases ht : t ∈ Icc a b
    · have hx : x ∉ Icc (a - 1) (b + 1) := fun hx ↦ hp (Set.mk_mem_prod hx ht)
      have h1 : 1 ≤ |x - t| := by
        by_contra h
        rw [not_le, abs_lt] at h
        exact hx ⟨by linarith [ht.1, h.1], by linarith [ht.2, h.2]⟩
      rw [hη, mollBump_normed_eq_zero k h1, zero_mul, mul_zero]
    · rw [hf0 t ht, mul_zero, mul_zero]
  have e1 : (fun x ↦ ψ x * mollify k f x) = fun x ↦ ∫ t, ψ x * (η (x - t) * f t) := by
    funext x
    rw [mollify_apply, ← hη, integral_const_mul]
  rw [e1, integral_integral_swap hF]
  congr 1
  funext t
  rw [mollify_apply, ← hη, ← integral_mul_const]
  congr 1
  funext x
  rw [show x - t = -(t - x) by ring, hsym]
  ring

/-- The square of a mollification is integrable when `g` and `g²` are. -/
theorem integrable_mollify_sq {g : ℝ → ℝ} (hg : Integrable g)
    (hg2 : Integrable fun x ↦ g x ^ 2) (k : ℕ) : Integrable fun x ↦ mollify k g x ^ 2 := by
  have hY := lintegral_enorm_convolution_sq_le (volume : Measure ℝ) (mollBump (E := ℝ) k)
    hg.aestronglyMeasurable
  have hc : Continuous (mollify k g) := continuous_mollify hg.locallyIntegrable k
  refine ⟨(hc.pow 2).aestronglyMeasurable, ?_⟩
  have h := hg2.lintegral_lt_top
  simp only [ofReal_sq_eq_enorm_sq] at h
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ sq_nonneg _)]
  simp only [ofReal_sq_eq_enorm_sq]
  exact lt_of_le_of_lt hY h

/-- The smoothed window parts are dominated by the identity: for every decaying `ψ`,
`∑_p ν_p (∫ ψ (mollify k f_p))² ≤ ∫ ψ²`, through the test `mollify k ψ`. -/
theorem mollify_windowPart_bessel {n : ℝ} (hn : 0 < n) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) (hν1 : ∀ j, ν j ≤ 1) (k : ℕ) :
    ∀ ψ dψ, IsDecaying ψ dψ →
      ∑ p ∈ (Finset.univ : Finset (Fin m × Bool)),
        ν p.1 * (∫ x, ψ x * mollify k (windowPart (periodWindow n) u p) x) ^ 2
          ≤ ∫ x, ψ x ^ 2 := by
  intro ψ dψ hψ
  have hψi : Integrable ψ := hψ.2.2.1.integrable hψ.continuous
  have hψ2 : Integrable fun x ↦ ψ x ^ 2 := hψ.2.2.1.sq.integrable (hψ.continuous.pow 2)
  have e : ∀ p : Fin m × Bool, ∫ x, ψ x * mollify k (windowPart (periodWindow n) u p) x
      = ∫ x, mollify k ψ x * windowPart (periodWindow n) u p x := fun p ↦
    integral_mul_mollify hψ.continuous (continuous_windowPart n u hu p)
      (fun x hx ↦ windowPart_eq_zero u p hx) k
  simp only [e]
  exact (sum_windowPart_sq_integral_le hn u hu horth ν hν1 (continuous_periodWindow n)
    (periodWindow_nonneg n) (periodWindow_le_one n) (fun x hx ↦ periodWindow_eq_zero hx)
    (continuous_mollify hψi.locallyIntegrable k) (integrable_mollify_sq hψi hψ2 k)).trans
    (integral_mollify_sq_le hψi hψ2 k)

/-- A mollification keeps a uniform bound: `|f| ≤ B` gives `|mollify k f| ≤ B`. -/
theorem abs_mollify_le {f : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (k : ℕ) (x : ℝ) :
    |mollify k f x| ≤ B := by
  have hηi : Integrable fun t ↦ (mollBump (E := ℝ) k).normed volume (x - t) :=
    (mollBump (E := ℝ) k).integrable_normed.comp_sub_left x
  have h := norm_integral_le_of_norm_le
    (f := fun t ↦ (mollBump (E := ℝ) k).normed volume (x - t) * f t) (hηi.mul_const B)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((mollBump (E := ℝ) k).nonneg_normed _)]
      exact mul_le_mul_of_nonneg_left (hB t) ((mollBump (E := ℝ) k).nonneg_normed _))
  rw [integral_mul_const,
    integral_sub_left_eq_self ((mollBump (E := ℝ) k).normed volume) volume x,
    (mollBump (E := ℝ) k).integral_normed, one_mul] at h
  rw [mollify_apply, ← Real.norm_eq_abs]
  exact h

/-- The mollifications of a continuous function converge pointwise. -/
theorem tendsto_mollify {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ mollify k f x) atTop (𝓝 (f x)) := by
  unfold mollify
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (φ := fun k : ℕ ↦ mollBump (E := ℝ) k) (tendsto_mollBump_rOut (E := ℝ)) hf x

/-- The square of the smoothed window density converges: `∫ ρ_k² → ∫ ρ_w²`. -/
theorem tendsto_integral_mollify_windowDensity_sq {n : ℝ} {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (ν : Fin m → ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ x, (∑ p : Fin m × Bool,
        ν p.1 * mollify k (windowPart (periodWindow n) u p) x ^ 2) ^ 2) atTop
      (𝓝 (∫ x, (∑ p : Fin m × Bool, ν p.1 * windowPart (periodWindow n) u p x ^ 2) ^ 2)) := by
  have hc : ∀ p, Continuous (windowPart (periodWindow n) u p) := continuous_windowPart n u hu
  have hb : ∀ p, ∃ C, ∀ x, |windowPart (periodWindow n) u p x| ≤ C := fun p ↦ by
    obtain ⟨C, hC⟩ := (hc p).bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_Icc (a := 0) (b := n))
        fun x hx ↦ windowPart_eq_zero u p hx)
    exact ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x⟩
  choose C hC using hb
  obtain ⟨M, hM⟩ : ∃ M, ∀ p x, |windowPart (periodWindow n) u p x| ≤ M :=
    ⟨∑ q : Fin m × Bool, |C q|, fun p x ↦ (hC p x).trans ((le_abs_self (C p)).trans
      (Finset.single_le_sum (f := fun q ↦ |C q|) (fun q _ ↦ abs_nonneg _)
        (Finset.mem_univ p)))⟩
  have hbound : ∀ k : ℕ, ∀ x, ‖(∑ p : Fin m × Bool,
      ν p.1 * mollify k (windowPart (periodWindow n) u p) x ^ 2) ^ 2‖
      ≤ (Icc (-1 : ℝ) (n + 1)).indicator
          (fun _ ↦ (∑ p : Fin m × Bool, |ν p.1| * M ^ 2) ^ 2) x := by
    intro k x
    by_cases hx : x ∈ Icc (-1 : ℝ) (n + 1)
    · rw [indicator_of_mem hx]
      have h1 : |∑ p : Fin m × Bool, ν p.1 * mollify k (windowPart (periodWindow n) u p) x ^ 2|
          ≤ ∑ p : Fin m × Bool, |ν p.1| * M ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_mollify_le (hM p) k x) 2) (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [indicator_of_notMem hx]
      have h0 : ∀ p, mollify k (windowPart (periodWindow n) u p) x = 0 := fun p ↦
        mollify_eq_zero (fun y hy ↦ windowPart_eq_zero u p hy) k
          (fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp [h0]
  refine tendsto_integral_of_dominated_convergence
    ((Icc (-1 : ℝ) (n + 1)).indicator fun _ ↦ (∑ p : Fin m × Bool, |ν p.1| * M ^ 2) ^ 2)
    (fun k ↦ ?_) ?_ (fun k ↦ Eventually.of_forall (hbound k)) ?_
  · exact ((continuous_finsetSum _ fun p _ ↦ continuous_const.mul
      ((continuous_mollify (hc p).locallyIntegrable k).pow 2)).pow 2).aestronglyMeasurable
  · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  · exact Eventually.of_forall fun x ↦ (tendsto_finsetSum _ fun p _ ↦
      ((tendsto_mollify (hc p) x).pow 2).const_mul (ν p.1)).pow 2

/-- The window bound: for a torus state of `n ≥ 2` periods with density `φ²`,
`3 (n - 2)² Y² ≤ (√T_n + √(2N))² n N`, `N = ∫₀¹ φ²`, `Y = ∫₀¹ φ⁴`, `T_n = ∑_j ν_j ∫₀ⁿ ‖u_j'‖²`,
from `three_sq_integral_density_sq_le_of_bessel` on the smoothed window parts and the limit. -/
theorem three_sq_integral_sq_le_of_window {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    {S : Set ℝ} (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 n)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin m → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    3 * (((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2
      ≤ (√(∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
          + √(2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)) ^ 2 * (n * ∫ x in (0 : ℝ)..1, φ x ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk : ∀ k : ℕ, 3 * (∫ x, (∑ p : Fin m × Bool,
      ν p.1 * mollify k (windowPart (periodWindow n) u p) x ^ 2) ^ 2) ^ 2
      ≤ (√(∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
          + √(2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)) ^ 2 * (n * ∫ x in (0 : ℝ)..1, φ x ^ 2) := by
    intro k
    have h := three_sq_integral_density_sq_le_of_bessel (Finset.univ : Finset (Fin m × Bool))
      (fun p ↦ mollify k (windowPart (periodWindow n) u p))
      (fun p ↦ mollify k (windowPartDeriv n u u' p)) (fun p ↦ ν p.1)
      (fun p _ ↦ isDecaying_mollify_windowPart hn' u u' hS hu hd hi p k)
      (fun p _ ↦ hν0 p.1) (mollify_windowPart_bessel hn0 u hu horth ν hν1 k)
    refine h.trans (mul_le_mul
      (sum_mollify_windowPartDeriv_sq_le hn' u u' hu hi hi2 ν hν0 hper hρ k)
      (sum_integral_mollify_windowPart_sq_le n u hu ν hν0 hper hρ k)
      (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hν0 p.1) (integral_nonneg fun x ↦ sq_nonneg _))
      (sq_nonneg _))
  have hlim := tendsto_integral_mollify_windowDensity_sq (n := (n : ℝ)) u hu ν
  have h3 := le_of_tendsto' ((hlim.pow 2).const_mul 3) hk
  have hY : 0 ≤ ((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2 :=
    mul_nonneg (by linarith) (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _)
  have hge := integral_windowDensity_sq_ge hn u hu ν hper hρ
  nlinarith [pow_le_pow_left₀ hY hge 2]

end LiebThirringSum
