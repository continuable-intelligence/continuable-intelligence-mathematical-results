import Mathlib

/-!
# ZeroCount: counting the zeros of `ζ` in the critical strip

Self-contained assembly of verbatim copies from an earlier formalization by the authors (its parts
on Jensen's formula and on the functional equation); `import Mathlib` only.

* Part Z1: the local count. For every `T ≥ 2` the zeros of `ζ` with `0 < Re s < 1`,
  `T ≤ Im s ≤ T + 1`, counted with multiplicity, number at most `(304/3) log T`
  (`ABT.ZeroCount.zc_rect_le_log`). Route: mathlib's Jensen inequality
  (`AnalyticOnNhd.sum_divisor_le`) on the disc of radius `19/10` about `2 ± i(T + 1/2)`, the bound
  `|ζ(s)| ≤ |s|/|s - 1| + |s|/Re s` (Euler-Maclaurin, from the copy) and `|ζ(2 + iτ)| ≥ 1/3`; the
  left half `Re s < 1/2` is carried to the right half by `s ↦ 1 - s`, which keeps the order of
  every zero (functional equation, `analyticOrderAt_zeta_one_sub`).
* Part Z2: Jensen's formula averaged over a measurable set of centres (`avg_jensen`): an identity
  between the zeros, each weighted by `∫_B log⁺(r/|u - c|) dc`, and integrals of `log |f|` alone.
* Part Z3: the mass `∫_ℂ log⁺(r/|w|) dw = π r²/2` of the kernel (`integral_jk`).
* Part Z4: the same identity against a bounded measurable weight (`avg_jensen_w`).
* Part Z5: the entire completed zeta `Ξ(s) = s(s - 1)Λ₀(s) + 1`: functional equation, conjugation,
  zeros only in the open strip, with the orders of `ζ` (`analyticOrderAt_xiE`).
* Part Z6: the Poisson-Jensen lower bound for `log |f|` inside a disc (`log_norm_ge_poissonJensen`).
* Part Z7: a lower bound for `∫ log |ζ|` over the box `[1/2, 2] × [τ - 1/4, τ + 1/4]` of size
  `O(log |τ|)` (`setIntegral_log_zeta_qbox_ge`).
* Part Z8: `|log |ζ(s)|| ≤ 8 · 2^{-Re s}` for `Re s ≥ 2` (`abs_log_norm_zeta_le`) and the Lipschitz
  bound `|log |Γ(x + iy')| - log |Γ(x + iy)|| ≤ 4 |y - y'|` (`abs_log_norm_Gamma_sub_le`) from
  Euler's limit, without Stirling.
* Parts Z9–Z15: in a window `T - 1 ≤ Im s ≤ T + H + 1` free of zeros, Jensen's formula averaged
  against `trap(Re c) 1_[T,T+H](Im c)` gives `∫_θ (V + B) = 0` (`window_split`); the trapezoid and
  `Γ_ℝ(s + 2) = Γ_ℝ(s) s/2π` make the vertical part exact, `V ≥ (cos² θ/2) H (log((T-1)/2π) - 4)`
  (`V_ge`), the horizontal part is bounded by `Mh` (`edge_bound`); hence `zero_in_window` and, with
  `H₁ = 16 β`, `β = 12 + 8 (a₁ + a₂)` from the laws above, `zero_in_interval`: for `T ≥ T₀` every
  interval `[T - 1, T + H₁ + 1]` contains the ordinate of a zero of `ζ` in the strip.

No theorem carries a premise.
-/
/-! From an earlier formalization by the authors (Jensen's formula), verbatim. -/

namespace ABT.P2

open Complex Filter Topology Set MeasureTheory Asymptotics

/-- The fractional-part integral `∫_1^∞ {t} t^{-s-1} dt`. -/
noncomputable def fracInt (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

/-- The first-order Euler-Maclaurin form of zeta. -/
noncomputable def zetaEM (s : ℂ) : ℂ := s / (s - 1) - s * fracInt s

/-- The function whose Mellin transform at `-s` is `fracInt s`. -/
noncomputable def fracCut (t : ℝ) : ℂ := if 1 < t then ((Int.fract t : ℝ) : ℂ) else 0

lemma norm_fract_le (t : ℝ) : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
  exact (Int.fract_lt_one t).le

lemma norm_fracCut_le (t : ℝ) : ‖fracCut t‖ ≤ 1 := by
  unfold fracCut
  split_ifs
  · exact norm_fract_le t
  · simp

lemma measurable_fract_complex : Measurable fun t : ℝ => ((Int.fract t : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp measurable_fract

lemma measurable_fracCut : Measurable fracCut := by
  unfold fracCut
  exact Measurable.ite measurableSet_Ioi measurable_fract_complex measurable_const

lemma fracInt_eq_mellin (s : ℂ) : fracInt s = mellin fracCut (-s) := by
  unfold fracInt mellin
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  simp only [indicator, mem_Ioi, fracCut, smul_eq_mul]
  by_cases h1 : 1 < t
  · have h0 : 0 < t := zero_lt_one.trans h1
    simp only [h1, h0, if_true]
    rw [mul_comm]
    congr 2
    ring
  · simp only [h1, if_false, mul_zero]
    split_ifs <;> simp

lemma differentiableAt_fracInt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ fracInt s := by
  have hm : DifferentiableAt ℂ (mellin fracCut) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine ((locallyIntegrable_const (1 : ℂ)).mono measurable_fracCut.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)).locallyIntegrableOn _
      simpa using norm_fracCut_le t
    · refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      simpa using norm_fracCut_le t
    · simpa using hs
    · refine IsBigO.of_bound 0 ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : ¬ 1 < t := not_lt.mpr ht.2.le
      simp [fracCut, this]
    · simp
  have : fracInt = fun z => mellin fracCut (-z) := funext fracInt_eq_mellin
  rw [this]
  exact hm.comp s differentiableAt_id.neg

lemma norm_cpow_real {t : ℝ} (ht : 0 < t) (z : ℂ) : ‖(t : ℂ) ^ z‖ = t ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht z

lemma integrableOn_fract_mul {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith)
    zero_lt_one) ?_ ?_
  · refine (measurable_fract_complex.mul ?_).aestronglyMeasurable
    exact Complex.measurable_ofReal.pow_const _
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_real ht0]
    have : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [this]
    calc ‖((Int.fract t : ℝ) : ℂ)‖ * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) := by
          gcongr; exact norm_fract_le t
      _ = t ^ (-s.re - 1) := one_mul _

lemma norm_fracInt_le {s : ℂ} (hs : 0 < s.re) : ‖fracInt s‖ ≤ 1 / s.re := by
  unfold fracInt
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) zero_lt_one
  have h1 : (1 : ℝ) ^ (-s.re - 1 + 1) = 1 := Real.one_rpow _
  rw [h1, show -s.re - 1 + 1 = -s.re by ring] at hI
  calc ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
        refine norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith)
          zero_lt_one) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall
          fun t ht => ?_))
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, norm_cpow_real ht0]
        have : (-(s + 1)).re = -s.re - 1 := by simp; ring
        rw [this]
        calc ‖((Int.fract t : ℝ) : ℂ)‖ * t ^ (-s.re - 1) ≤ 1 * t ^ (-s.re - 1) := by
              gcongr; exact norm_fract_le t
          _ = t ^ (-s.re - 1) := one_mul _
    _ = 1 / s.re := by rw [hI]; field_simp

/-- `ζ = zetaEM` on `Re s > 1`. -/
lemma riemannZeta_eq_zetaEM_of_one_lt {s : ℂ} (hs : 1 < s.re) : riemannZeta s = zetaEM s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  rw [← LSeries_one_eq_riemannZeta hs]
  rw [LSeries_eq_mul_integral' (1 : ℕ → ℂ) (r := 1) zero_le_one hs ?_]
  swap
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp
  have hsplit : ∀ t ∈ Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
        (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
      simp
    have hfl : ((⌊t⌋₊ : ℝ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [natCast_floor_eq_intCast_floor ht0.le, Int.fract]
      push_cast; ring
    have hpow : (t : ℂ) ^ (-(s + 1)) * (t : ℂ) = (t : ℂ) ^ (-s) := by
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      rw [show -(s + 1) = -s + (-1 : ℂ) by ring, cpow_add _ _ htc, cpow_neg_one]
      field_simp
    rw [hsum, hfl, sub_mul, mul_comm (t : ℂ), hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one)
    (integrableOn_fract_mul hs0)]
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
  unfold zetaEM fracInt
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1s : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  simp only [ofReal_one, one_cpow]
  field_simp
  ring

end ABT.P2

/-! From an earlier formalization by the authors (Jensen's formula), verbatim (inside its own
namespace
and opens). -/

namespace ABT.Jensen

open Complex Filter Topology Set MeasureTheory Metric Real
open ABT.P2 (fracInt)

lemma zeta1_eq_of_ne {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

/-- `(s - 1) ζ(s) = s - s (s - 1) ∫_1^∞ {t} t^{-s-1} dt` on `Re s > 0`. -/
lemma zeta1_eq {s : ℂ} (hs : 0 < s.re) : riemannZeta₁ s = s - s * (s - 1) * fracInt s := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUo
  have hgd : DifferentiableOn ℂ (fun z => z - z * (z - 1) * fracInt z) U := by
    intro z hz
    have h1 := (ABT.P2.differentiableAt_fracInt hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    fun_prop
  have hg := hgd.analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt 0).isPreconnected h2 ?_ hs
  have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [hmem] with z hz
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  rw [zeta1_eq_of_ne hz1, ABT.P2.riemannZeta_eq_zetaEM_of_one_lt hz]
  unfold ABT.P2.zetaEM
  have := sub_ne_zero.mpr hz1
  field_simp

end ABT.Jensen

/-! From an earlier formalization by the authors (the functional equation), verbatim
(inside its own namespace and opens). -/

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

end ABT.FE

namespace ABT.ZeroCount

open Complex Filter Topology Set MeasureTheory Metric
open MeromorphicOn (divisor)
open scoped ENNReal Real

/-! ## Part Z1. The local count of zeros -/

/-- The zeros of `ζ` in `U`, counted with multiplicity (`analyticOrderAt`), as an element of
`[0, ∞]`. An infinite count, or a point of infinite order, gives `∞`. -/
noncomputable def zc (U : Set ℂ) : ℝ≥0∞ :=
  ∑' s : U, ((analyticOrderAt riemannZeta (s : ℂ) : ℕ∞) : ℝ≥0∞)

/-- The box `0 < Re s < 1`, `T ≤ Im s ≤ T + 1`. -/
def rect (T : ℝ) : Set ℂ := {s | 0 < s.re ∧ s.re < 1 ∧ T ≤ s.im ∧ s.im ≤ T + 1}

/-- `|ζ(s)| ≤ |s|/|s - 1| + |s|/Re s` on `Re s > 0`, `s ≠ 1`. -/
theorem norm_zeta_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  have h := ABT.Jensen.zeta1_eq hs
  rw [ABT.Jensen.zeta1_eq_of_ne hs1] at h
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hz : riemannZeta s = s / (s - 1) - s * ABT.P2.fracInt s := by
    field_simp
    linear_combination h
  rw [hz]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_mul]
  gcongr
  calc ‖s‖ * ‖ABT.P2.fracInt s‖ ≤ ‖s‖ * (1 / s.re) := by
        gcongr; exact ABT.P2.norm_fracInt_le hs
    _ = ‖s‖ / s.re := by ring

/-- `|ζ(2 + iτ)| ≥ 1/3` for every real `τ`. -/
theorem norm_zeta_two_add_ge (τ : ℝ) : 1 / 3 ≤ ‖riemannZeta (2 + τ * I)‖ := by
  set s : ℂ := 2 + τ * I with hsdef
  have hs : 1 < s.re := by simp [s]
  have hsre : s.re = 2 := by simp [s]
  have hnorm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [norm_div, norm_one]
    have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hsre]
    norm_num
  have hreal : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  have hsumm : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]
    exact hreal.summable
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsumm.tsum_eq_zero_add]
  have hrest : ‖∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ π ^ 2 / 6 - 1 := by
    have hreal2 : HasSum (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) (π ^ 2 / 6 - 1) := by
      have h := (hasSum_nat_add_iff' 1).mpr hreal
      simpa using h
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · simp_rw [hnorm]
      exact hreal2.summable
    · simp_rw [hnorm]
      exact hreal2.tsum_eq.le
  have hpi : π ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2
    have h0 := Real.pi_pos
    nlinarith
  have h0 : ((0 : ℕ) : ℂ) + 1 = 1 := by simp
  rw [h0, one_cpow, div_one]
  have := norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ s)
  rw [norm_neg, sub_neg_eq_add, norm_one] at this
  linarith

/-- `ζ` is analytic off `s = 1`. -/
theorem analyticOnNhd_zeta : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_compl_singleton
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

lemma abs_re_sub_le {z c : ℂ} {R : ℝ} (h : ‖z - c‖ ≤ R) : |z.re - c.re| ≤ R := by
  have := Complex.abs_re_le_norm (z - c)
  rw [sub_re] at this
  linarith

lemma abs_im_sub_le {z c : ℂ} {R : ℝ} (h : ‖z - c‖ ≤ R) : |z.im - c.im| ≤ R := by
  have := Complex.abs_im_le_norm (z - c)
  rw [sub_im] at this
  linarith

/-- Jensen's inequality for `ζ` on the disc of radius `8/5` about `2 + iτ`, `|τ| ≥ 5/2`, with
the outer radius `19/10`: the zeros in the closed disc of radius `8/5`, with multiplicity, number
at most `(19/3) log (93 |τ|)`. -/
theorem sum_divisor_disc_le {τ : ℝ} (hτ : 5 / 2 ≤ |τ|) :
    ((∑ᶠ u, divisor riemannZeta (closedBall ((2 : ℂ) + τ * I) (8 / 5)) u : ℤ) : ℝ) ≤
      19 / 3 * Real.log (93 * |τ|) := by
  set c : ℂ := 2 + τ * I with hc
  have hcre : c.re = 2 := by simp [c]
  have hcim : c.im = τ := by simp [c]
  have hball : closedBall c (19 / 10) ⊆ ({1}ᶜ : Set ℂ) := by
    intro z hz hz1
    rw [mem_singleton_iff] at hz1
    rw [mem_closedBall, dist_eq_norm, hz1] at hz
    have := abs_im_sub_le hz
    rw [hcim] at this
    simp only [one_im, zero_sub, abs_neg] at this
    linarith
  have hfa : AnalyticOnNhd ℂ riemannZeta (closedBall c |(19 / 10 : ℝ)|) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 19 / 10)]
    exact analyticOnNhd_zeta.mono hball
  have hζc := norm_zeta_two_add_ge τ
  have hζc0 : riemannZeta c ≠ 0 := by
    intro h0
    rw [← hc, h0, norm_zero] at hζc
    norm_num at hζc
  have hbound : ∀ z ∈ sphere c |(19 / 10 : ℝ)|, ‖riemannZeta z‖ ≤ 31 * |τ| := by
    intro z hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 19 / 10), mem_sphere, dist_eq_norm] at hz
    have hre := abs_re_sub_le hz.le
    have him := abs_im_sub_le hz.le
    rw [hcre] at hre
    rw [hcim] at him
    have hzre : 1 / 10 ≤ z.re := by
      have := neg_abs_le (z.re - 2)
      linarith
    have hzim : 3 / 5 ≤ |z.im| := by
      have h1 := abs_sub_abs_le_abs_sub τ z.im
      rw [abs_sub_comm] at h1
      linarith
    have hz1 : z ≠ 1 := by
      rintro rfl
      simp at hzim
      linarith
    have hn1 : 3 / 5 ≤ ‖z - 1‖ := by
      refine hzim.trans ?_
      have := Complex.abs_im_le_norm (z - 1)
      simpa using this
    have hnz : ‖z‖ ≤ 13 / 5 * |τ| := by
      have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        have := norm_add_le (z - c) c
        simpa using this
      have h2 : ‖c‖ ≤ 2 + |τ| := by
        have := norm_add_le (2 : ℂ) ((τ : ℂ) * I)
        rw [hc]
        refine this.trans ?_
        simp [Complex.norm_real]
      linarith
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    refine (norm_zeta_le (by linarith) hz1).trans ?_
    have e1 : ‖z‖ / ‖z - 1‖ ≤ ‖z‖ / (3 / 5) :=
      div_le_div_of_nonneg_left hz0 (by norm_num) hn1
    have e2 : ‖z‖ / z.re ≤ ‖z‖ / (1 / 10) :=
      div_le_div_of_nonneg_left hz0 (by norm_num) hzre
    have e3 : ‖z‖ / (3 / 5) + ‖z‖ / (1 / 10) = 35 / 3 * ‖z‖ := by ring
    nlinarith
  have hM : (1 : ℝ) ≤ 31 * |τ| := by linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 8 / 5) (R := 19 / 10) (M := 31 * |τ|)
    (f := riemannZeta) (by norm_num) (by norm_num) hM hfa hζc0 hbound
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)] at hJ
  refine hJ.trans ?_
  have hlogR : 3 / 19 ≤ Real.log ((19 / 10 : ℝ) / (8 / 5)) := by
    have := Real.one_sub_inv_le_log_of_pos (x := (19 / 10 : ℝ) / (8 / 5)) (by norm_num)
    norm_num at this ⊢
    linarith
  have hτ0 : 0 < |τ| := by linarith
  have hnum : Real.log (31 * |τ| / ‖riemannZeta c‖) ≤ Real.log (93 * |τ|) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlog0 : 0 ≤ Real.log (93 * |τ|) := Real.log_nonneg (by linarith)
  have hpos : 0 < Real.log ((19 / 10 : ℝ) / (8 / 5)) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-- The count of zeros along an injective map into the disc of `sum_divisor_disc_le`. -/
theorem tsum_order_comp_le {ι : Type*} (φ : ι → ℂ) (hφ : Function.Injective φ) {τ : ℝ}
    (hτ : 5 / 2 ≤ |τ|) (hsub : ∀ i, φ i ∈ closedBall ((2 : ℂ) + τ * I) (8 / 5)) :
    ∑' i, ((analyticOrderAt riemannZeta (φ i) : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal (19 / 3 * Real.log (93 * |τ|)) := by
  set c : ℂ := 2 + τ * I with hc
  set B : Set ℂ := closedBall c (8 / 5) with hB
  set D := divisor riemannZeta B with hD
  have hcim : c.im = τ := by simp [c]
  have hballB : B ⊆ ({1}ᶜ : Set ℂ) := by
    intro z hz hz1
    rw [mem_singleton_iff] at hz1
    rw [hB, mem_closedBall, dist_eq_norm, hz1] at hz
    have := abs_im_sub_le hz
    rw [hcim] at this
    simp only [one_im, zero_sub, abs_neg] at this
    linarith
  have hfa : AnalyticOnNhd ℂ riemannZeta B := analyticOnNhd_zeta.mono hballB
  have hcB : c ∈ B := mem_closedBall_self (by norm_num)
  have hζc0 : riemannZeta c ≠ 0 := by
    intro h0
    have := norm_zeta_two_add_ge τ
    rw [← hc, h0, norm_zero] at this
    norm_num at this
  have hord_c : analyticOrderAt riemannZeta c ≠ ⊤ := by
    rw [(hfa c hcB).analyticOrderAt_eq_zero.mpr hζc0]
    exact ENat.zero_ne_top
  set g : ℂ → ℝ≥0∞ := fun u => ENNReal.ofReal (D u : ℝ) with hg
  have hstep : ∀ i, ((analyticOrderAt riemannZeta (φ i) : ℕ∞) : ℝ≥0∞) = g (φ i) := by
    intro i
    have hi := hsub i
    have hne : analyticOrderAt riemannZeta (φ i) ≠ ⊤ :=
      hfa.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c (8 / 5)).isPreconnected
        hcB hi hord_c
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [hg]
    simp only
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hfa hi, ← hn]
    simp
  simp_rw [hstep]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hφ g).trans ?_
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c (8 / 5))
  have hzero : ∀ u ∉ hfin.toFinset, g u = 0 := by
    intro u hu
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
    simp [hg, hu]
  rw [tsum_eq_sum hzero]
  have hnn : ∀ u ∈ hfin.toFinset, (0 : ℝ) ≤ (D u : ℝ) := by
    intro u _
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa u
  rw [hg]
  simp only
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hJ := sum_divisor_disc_le hτ
  rw [← hc] at hJ
  refine le_trans (le_of_eq ?_) hJ
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (fun x hx => by simpa [hD] using hx)]
  push_cast
  rfl

/-- The functional equation keeps the order of every zero in the strip:
`ord_{1-s} ζ = ord_s ζ` for `0 < Re s < 1`. -/
theorem analyticOrderAt_zeta_one_sub {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    analyticOrderAt riemannZeta (1 - s) = analyticOrderAt riemannZeta s := by
  set G : ℂ → ℂ := fun z => 2 * (2 * (π : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos (π * z / 2)
    with hGdef
  set U : Set ℂ := {z | 0 < z.re ∧ z.re < 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s ∈ U := ⟨h0, h1⟩
  have hcomp : analyticOrderAt (riemannZeta ∘ fun z => 1 - z) s =
      analyticOrderAt riemannZeta (1 - s) := by
    refine analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) ?_
    have : deriv (fun z : ℂ => 1 - z) s = -1 := by
      have := ((hasDerivAt_id s).const_sub (1 : ℂ)).deriv
      simp at this ⊢
    rw [this]
    norm_num
  have hev : (riemannZeta ∘ fun z => 1 - z) =ᶠ[𝓝 s] (G * riemannZeta) := by
    filter_upwards [hUo.mem_nhds hsU] with z hz
    obtain ⟨hz0, hz1⟩ := hz
    simp only [Function.comp_apply, Pi.mul_apply, hGdef]
    refine riemannZeta_one_sub (fun n hn => ?_) (fun h => ?_)
    · have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · rw [h] at hz1
      simp at hz1
  have hGd : DifferentiableOn ℂ G {z | 0 < z.re} := by
    intro z hz
    have hz : 0 < z.re := hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have hΓ : DifferentiableAt ℂ Complex.Gamma z := by
      refine Complex.differentiableAt_Gamma z fun m hm => ?_
      rw [hm] at hz
      simp at hz
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hp : DifferentiableAt ℂ (fun w : ℂ => (2 * (π : ℂ)) ^ (-w)) z := by
      refine (differentiableAt_id.neg).const_cpow (Or.inl ?_)
      exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    simp only [hGdef]
    fun_prop
  have hGa : AnalyticAt ℂ G s :=
    hGd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0)
  have hGs : G s ≠ 0 := by
    simp only [hGdef]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h; have := congrArg Complex.re h; simp at this; linarith)).mpr
        (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    · exact Complex.Gamma_ne_zero_of_re_pos h0
    · rw [Ne, Complex.cos_eq_zero_iff]
      rintro ⟨k, hk⟩
      have hk' : s = 2 * k + 1 := by
        have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        field_simp at hk
        linear_combination hk
      have hreal : s.re = 2 * (k:ℝ) + 1 := by
        simpa using congrArg Complex.re hk'
      rw [hreal] at h0 h1
      have hk1 : (k : ℝ) < 0 := by linarith
      have hk2 : (-1 : ℝ) < k := by linarith
      have hk1' : k < 0 := by exact_mod_cast hk1
      have hk2' : -1 < k := by exact_mod_cast hk2
      omega
  have hζa : AnalyticAt ℂ riemannZeta s := analyticOnNhd_zeta s (by
    intro h; rw [mem_singleton_iff] at h; rw [h] at h1; simp at h1)
  rw [← hcomp, analyticOrderAt_congr hev, analyticOrderAt_mul hGa hζa,
    hGa.analyticOrderAt_eq_zero.mpr hGs, zero_add]

/-- **Local count.** For `T ≥ 2` the zeros of `ζ` with `0 < Re s < 1`, `T ≤ Im s ≤ T + 1`,
counted with multiplicity, number at most `(38/3) log (93 (T + 1/2))`. -/
theorem zc_rect_le {T : ℝ} (hT : 2 ≤ T) :
    zc (rect T) ≤ ENNReal.ofReal (38 / 3 * Real.log (93 * (T + 1 / 2))) := by
  set P : Set ℂ := {s | s ∈ rect T ∧ 1 / 2 ≤ s.re} with hP
  set M : Set ℂ := {s | s ∈ rect T ∧ s.re < 1 / 2} with hM
  have hPM : rect T = P ∪ M := by
    ext s
    simp only [hP, hM, mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases le_or_gt (1 / 2) s.re with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (h | h) <;> exact h.1
  have hτ : 5 / 2 ≤ |T + 1 / 2| := by rw [abs_of_pos (by linarith)]; linarith
  have hτ' : 5 / 2 ≤ |-(T + 1 / 2)| := by rw [abs_neg]; exact hτ
  have hdist : ∀ z c : ℂ, (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤ 5 / 2 →
      z ∈ closedBall c (8 / 5) := by
    intro z c h
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 ≤ (8 / 5) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, sub_im]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
  have hPb : zc P ≤ ENNReal.ofReal (19 / 3 * Real.log (93 * (T + 1 / 2))) := by
    have := tsum_order_comp_le (fun s : P => (s : ℂ)) Subtype.val_injective hτ ?_
    · rw [abs_of_pos (by linarith)] at this
      exact this
    · rintro ⟨s, ⟨⟨h0, h1, h2, h3⟩, h4⟩⟩
      refine hdist _ _ ?_
      simp only [add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, im_ofNat, mul_im, zero_add]
      nlinarith
  have hMb : zc M ≤ ENNReal.ofReal (19 / 3 * Real.log (93 * (T + 1 / 2))) := by
    have hinj : Function.Injective (fun s : M => 1 - (s : ℂ)) := by
      intro a b h
      exact Subtype.ext (by simpa using h)
    have := tsum_order_comp_le (fun s : M => 1 - (s : ℂ)) hinj hτ' ?_
    · rw [abs_neg, abs_of_pos (by linarith)] at this
      refine le_trans (le_of_eq ?_) this
      unfold zc
      refine tsum_congr fun s => ?_
      obtain ⟨s, ⟨⟨h0, h1, _, _⟩, _⟩⟩ := s
      simp only
      rw [analyticOrderAt_zeta_one_sub h0 h1]
    · rintro ⟨s, ⟨⟨h0, h1, h2, h3⟩, h4⟩⟩
      refine hdist _ _ ?_
      simp only [sub_re, one_re, add_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
        I_im, mul_one, add_zero, sub_im, one_im, zero_sub, add_im, im_ofNat, mul_im,
        zero_add, ofReal_neg, neg_re, neg_im]
      nlinarith
  have hlog : 0 ≤ Real.log (93 * (T + 1 / 2)) := Real.log_nonneg (by nlinarith)
  calc zc (rect T) = ∑' s : ↑(P ∪ M), ((analyticOrderAt riemannZeta (s : ℂ) : ℕ∞) : ℝ≥0∞) := by
        unfold zc; rw [hPM]
    _ ≤ zc P + zc M :=
        ENNReal.tsum_union_le (fun s : ℂ => ((analyticOrderAt riemannZeta s : ℕ∞) : ℝ≥0∞)) P M
    _ ≤ ENNReal.ofReal (19 / 3 * Real.log (93 * (T + 1 / 2))) +
        ENNReal.ofReal (19 / 3 * Real.log (93 * (T + 1 / 2))) := add_le_add hPb hMb
    _ = ENNReal.ofReal (38 / 3 * Real.log (93 * (T + 1 / 2))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **Local count, goal form.** `∀ T ≥ 2`, the zeros in `rect T` number at most
`(304/3) log T`. -/
theorem zc_rect_le_log {T : ℝ} (hT : 2 ≤ T) :
    zc (rect T) ≤ ENNReal.ofReal (304 / 3 * Real.log T) := by
  refine (zc_rect_le hT).trans (ENNReal.ofReal_le_ofReal ?_)
  have hT0 : 0 < T := by linarith
  have hl2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h1 : Real.log (93 * (T + 1 / 2)) ≤ Real.log (2 ^ 7 * T) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_mul (by positivity) hT0.ne', Real.log_pow] at h1
  push_cast at h1
  nlinarith

end ABT.ZeroCount
