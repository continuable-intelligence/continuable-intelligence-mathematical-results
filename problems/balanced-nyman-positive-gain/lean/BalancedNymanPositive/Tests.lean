import BalancedNymanPositive.Dilation
import BalancedNymanPositive.AH.AllTargetProfiles
import BalancedNymanPositive.Window
import BalancedNymanPositive.Dual
import BalancedNymanPositive.Zeros

/-!
# The real arithmetic tests

For a finite set `F` of upper critical zeros `rho_j = 1/2 + i tau_j` with multiplicity
`m_j = n_j + 1`, the real test at logarithmic length `T` is

    v_T = sum_{j in F} sum_{k <= n_j} b_j c_{n_j,k} Re Z_{rho_j,k,T},

`Z` the copied arithmetic jet tests, `c_{n,k}` the monomial coefficients of the endpoint kernel.

* `testVec_ann`: `v_T` annihilates every `dilR a`, `1 <= a <= N`, once `log N <= T`
  (`arithmeticTest_dilate`, read through the real part);
* `pairP_tendsto`: `P(v_T) = <chiR + etaR, v_T> -> Q_F = sum_{j in F} m_j^2 b_j^2`, from
  `projected_targets` and `Re(1/rho + 1/(1-rho)) = 1/(rho(1-rho)) = b`;
* `testVec_wave`: `||v_T - w_T|| / sqrt T -> 0` for the window model `w_T = modelVec`.
-/

set_option autoImplicit false

namespace BalancedNymanPositive
open MeasureTheory Complex Set Filter
open ArithmeticHeight.CriticalSymbols ArithmeticHeight.AbelPacket ArithmeticHeight.Endpoint
  ArithmeticHeight.LogCoordinate
open scoped ComplexConjugate ComplexInnerProductSpace Topology
open ArithmeticHeight.PacketLocalization (LogSpace)
noncomputable section

/-! ## The real part -/

/-- `Re : L^2(R, C) -> L^2(R, R)`. -/
def realPart : LogSpace →L[ℝ] LogR := Complex.reCLM.compLpL 2 volume

theorem realPart_rep (Z : LogSpace) : ⇑(realPart Z) =ᵐ[volume] fun y => (Z y).re := by
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume) Z] with y h
  exact h

/-- A real observation of the real part is the real part of the complex observation. -/
theorem inner_toLp_realPart {f : ℝ → ℝ} (hf : MemLp f 2 volume) (Z F : LogSpace)
    (hF : ⇑F =ᵐ[volume] fun y => (f y : ℂ)) :
    inner ℝ (hf.toLp f) (realPart Z) = (⟪Z, F⟫).re := by
  rw [inner_toLp, L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) Z F
  rw [← RCLike.re_to_complex, ← integral_re hi]
  refine integral_congr_ae ?_
  filter_upwards [realPart_rep Z, hF] with y h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply]

theorem chi_ofReal :
    ⇑ArithmeticHeight.TargetProfiles.chi =ᵐ[volume] fun y => (chiR y : ℂ) := by
  filter_upwards [ArithmeticHeight.TargetProfiles.chi_rep] with y h
  rw [h]
  unfold initial chiR
  by_cases hy : y ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hy, indicator_of_mem hy, Complex.ofReal_exp]
    congr 1; push_cast; ring
  · simp [hy]

theorem eta_ofReal :
    ⇑ArithmeticHeight.TargetProfiles.eta =ᵐ[volume] fun y => (etaR y : ℂ) := by
  filter_upwards [ArithmeticHeight.TargetProfiles.eta_rep] with y h
  rw [h]
  unfold initial etaR
  by_cases hy : y ∈ Iio (0:ℝ)
  · have hy' : -y ∈ Ioi (0:ℝ) := show (0:ℝ) < -y from neg_pos.mpr (show y < 0 from hy)
    rw [indicator_of_mem hy', indicator_of_mem hy, Complex.ofReal_exp]
    congr 1; push_cast; ring
  · have hy' : -y ∉ Ioi (0:ℝ) := fun h => hy (show y < 0 from neg_pos.mp (show (0:ℝ) < -y from h))
    simp [hy, hy']

theorem dil_ofReal {a : ℝ} (hθ : 0 < a⁻¹) (hθ1 : a⁻¹ ≤ 1) :
    ⇑(logarithmic (dilMem hθ hθ1)) =ᵐ[volume] fun y => (dilR a y : ℂ) := by
  filter_upwards [(memLp_lg (dilMem hθ hθ1)).coeFn_toLp] with y h
  change logarithmic (dilMem hθ hθ1) y = _ at h
  rw [h]
  simp only [lg, dilRaw, dilFn, dilR, Complex.real_smul]
  push_cast
  ring_nf

/-! ## The tests -/

/-- The frequency in cycles of a zero. -/
def zeroNu (j : UpperCriticalZero) : ℝ := j.val.im / (2 * Real.pi)

/-- `n_j = m_j - 1`. -/
def ordN (j : UpperCriticalZero) : ℕ := multiplicity j - 1

theorem ordN_succ (j : UpperCriticalZero) : ordN j + 1 = multiplicity j :=
  Nat.sub_add_cancel (multiplicity_pos j)

theorem coordinate_zeroNu (j : UpperCriticalZero) : coordinate (zeroNu j) = j.val := by
  apply Complex.ext
  · simp [j.property.2.1]
  · simp only [coordinate, zeroNu, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero]
    norm_num
    field_simp

theorem two_pi_zeroNu (j : UpperCriticalZero) : 2 * Real.pi * zeroNu j = j.val.im := by
  unfold zeroNu; field_simp

/-- `b_j c_{n_j,k}`. -/
def coef (j : UpperCriticalZero) (k : Fin (ordN j + 1)) : ℝ := b j * polynomialCoeff (ordN j) k

/-- The real test `v_T`. -/
def testVec (F : Finset UpperCriticalZero) (T : ℝ) : LogR :=
  ∑ j ∈ F, ∑ k : Fin (ordN j + 1), coef j k • realPart (arithmeticTest T (zeroNu j) k)

theorem inner_testVec (g : LogR) (F : Finset UpperCriticalZero) (T : ℝ) :
    inner ℝ g (testVec F T) = ∑ j ∈ F, ∑ k : Fin (ordN j + 1),
      coef j k * inner ℝ g (realPart (arithmeticTest T (zeroNu j) k)) := by
  simp only [testVec, inner_sum, real_inner_smul_right]

/-- Annihilation of all real dilates of `[1,N]`. -/
theorem testVec_ann (F : Finset UpperCriticalZero) {N T : ℝ} (hT : Real.log N ≤ T) :
    ∀ a ∈ Icc 1 N, ∫ y, dilR a y * testVec F T y = 0 := by
  intro a ha
  have ha0 : 0 < a := by linarith [ha.1]
  have hθ : 0 < a⁻¹ := inv_pos.mpr ha0
  have hθ1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha.1
  have hTa : -Real.log a⁻¹ ≤ T := by
    rw [Real.log_inv, neg_neg]; exact (Real.log_le_log ha0 ha.2).trans hT
  rw [← inner_toLp (dilR_memLp ha.1), inner_testVec]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  rw [inner_toLp_realPart (dilR_memLp ha.1) _ _ (dil_ofReal hθ hθ1)]
  have hm : ((multiplicity j : ℕ) : ℕ∞) ≤ analyticOrderAt riemannZeta (coordinate (zeroNu j)) := by
    rw [coordinate_zeroNu]; exact multiplicity_le_order j
  have hk : (k : ℕ) < multiplicity j := ordN_succ j ▸ k.isLt
  rw [arithmeticTest_dilate T (zeroNu j) a⁻¹ hθ hθ1 hTa hm hk]
  simp

/-! ## The target pairing -/

theorem chiEta_memLp : MemLp (fun y => chiR y + etaR y) 2 volume := chiR_memLp.add etaR_memLp

theorem pairP_eq (v : LogR) : pairP v = inner ℝ (chiEta_memLp.toLp _) v :=
  (inner_toLp chiEta_memLp v).symm

theorem pairP_realPart (Z : LogSpace) :
    inner ℝ (chiEta_memLp.toLp _) (realPart Z) =
      (⟪Z, ArithmeticHeight.TargetProfiles.chi⟫ + ⟪Z, ArithmeticHeight.TargetProfiles.eta⟫).re
      := by
  rw [← inner_add_right]
  apply inner_toLp_realPart
  filter_upwards [Lp.coeFn_add ArithmeticHeight.TargetProfiles.chi
    ArithmeticHeight.TargetProfiles.eta, chi_ofReal, eta_ofReal] with y h h1 h2
  rw [h, Pi.add_apply, h1, h2]
  push_cast; ring

theorem target_value (j : UpperCriticalZero) :
    ((j.val)⁻¹ + (1 - j.val)⁻¹).re = b j := by
  have h0 : j.val ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [j.property.2.1] at this; norm_num at this
  have h1 : 1 - j.val ≠ 0 := by
    intro h; have := congrArg Complex.re h
    simp only [sub_re, one_re, zero_re, j.property.2.1] at this; norm_num at this
  have hr : j.val * (1 - j.val) = ((1/4 + j.val.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [mul_re, mul_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im,
        j.property.2.1] <;> ring
  have e : (j.val)⁻¹ + (1 - j.val)⁻¹ = (j.val * (1 - j.val))⁻¹ := by
    field_simp; ring
  rw [e, hr, ← ofReal_inv, ofReal_re]
  simp only [b, one_div]

theorem pairP_tendsto (F : Finset UpperCriticalZero) :
    Tendsto (fun T => pairP (testVec F T)) atTop
      (𝓝 (∑ j ∈ F, (multiplicity j : ℝ) ^ 2 * b j ^ 2)) := by
  have hl : ∀ j ∈ F, ∀ k : Fin (ordN j + 1),
      Tendsto (fun T => coef j k * inner ℝ (chiEta_memLp.toLp _)
        (realPart (arithmeticTest T (zeroNu j) k))) atTop
        (𝓝 (if (k : ℕ) = 0 then coef j k * b j else 0)) := by
    intro j _ k
    obtain ⟨h1, h2⟩ := ArithmeticHeight.TargetProfiles.projected_targets (zeroNu j) k
    have h := (Complex.continuous_re.tendsto _).comp (h1.add h2)
    simp_rw [pairP_realPart]
    by_cases hk : (k : ℕ) = 0
    · simp only [hk, if_true, coordinate_zeroNu] at h ⊢
      rw [← target_value j]
      exact h.const_mul _
    · simp only [hk, if_false] at h ⊢
      simpa using h.const_mul (coef j k)
  have hs := tendsto_finsetSum F fun j hj => tendsto_finsetSum Finset.univ fun k _ => hl j hj k
  simp_rw [pairP_eq, inner_testVec]
  convert hs using 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false,
    Finset.sum_const_zero, add_zero, coef, polynomialCoeff_zero]
  have e : ((ordN j : ℝ) + 1) = (multiplicity j : ℝ) := by exact_mod_cast ordN_succ j
  rw [e]; ring

/-! ## The wave error -/

/-- Window data of the zeros. -/
def zτ (j : UpperCriticalZero) : ℝ := j.val.im

theorem realPart_jetWindow (T ν : ℝ) (k : ℕ) :
    ⇑(realPart (jetWindow T ν k)) =ᵐ[volume]
      (Ioc (0:ℝ) T).indicator (fun y => (y / T) ^ k * Real.cos (2 * Real.pi * ν * y)) := by
  filter_upwards [realPart_rep (jetWindow T ν k), jetWindow_rep T ν k] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ Ioc (0:ℝ) T
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    have e : ((y:ℂ) / T) ^ k = (((y / T) ^ k : ℝ) : ℂ) := by push_cast; ring
    have e2 : (↑(2 * Real.pi * ν) * I * ↑y : ℂ) = ((2 * Real.pi * ν * y : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, e2, re_ofReal_mul, exp_ofReal_mul_I_re]
  · simp [hy]

theorem modelVec_eq (F : Finset UpperCriticalZero) (T : ℝ) :
    modelVec F zτ b ordN T =
      ∑ j ∈ F, ∑ k : Fin (ordN j + 1), coef j k • realPart (jetWindow T (zeroNu j) k) := by
  apply Lp.ext
  have hin : ∀ j ∈ F, ∀ᵐ y ∂volume,
      (∑ k : Fin (ordN j + 1), coef j k • realPart (jetWindow T (zeroNu j) k) :
        LogR) y = ∑ k : Fin (ordN j + 1), coef j k * (Ioc (0:ℝ) T).indicator
          (fun y => (y / T) ^ (k : ℕ) * Real.cos (2 * Real.pi * zeroNu j * y)) y := by
    intro j _
    have hk : ∀ k : Fin (ordN j + 1), ∀ᵐ y ∂volume,
        (coef j k • realPart (jetWindow T (zeroNu j) k) : LogR) y =
          coef j k * (Ioc (0:ℝ) T).indicator
            (fun y => (y / T) ^ (k : ℕ) * Real.cos (2 * Real.pi * zeroNu j * y)) y := by
      intro k
      filter_upwards [Lp.coeFn_smul (coef j k) (realPart (jetWindow T (zeroNu j) k)),
        realPart_jetWindow T (zeroNu j) k] with y h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun k : Fin (ordN j + 1) => coef j k • realPart (jetWindow T (zeroNu j) k)),
      eventually_all.mpr hk] with y h hy
    rw [h]
    exact Finset.sum_congr rfl fun k _ => hy k
  filter_upwards [(modelFn_memLp F zτ b ordN T).coeFn_toLp,
    Lp.coeFn_fun_finsetSum F (fun j => ∑ k : Fin (ordN j + 1),
      coef j k • realPart (jetWindow T (zeroNu j) k)),
    (eventually_all_finset F).mpr hin] with y h1 h2 h3
  change modelVec F zτ b ordN T y = _ at h1
  rw [h1, h2, Finset.sum_congr rfl h3]
  unfold modelFn
  by_cases hy : y ∈ Ioc (0:ℝ) T
  · rw [indicator_of_mem hy]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [indicator_of_mem hy, two_pi_zeroNu]
    rw [← kernel_polynomial, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [coef, zτ]; ring
  · simp [hy]

theorem testVec_wave (F : Finset UpperCriticalZero) :
    Tendsto (fun T => ‖testVec F T - modelVec F zτ b ordN T‖ / Real.sqrt T) atTop (𝓝 0) := by
  set C : ℝ := ‖realPart‖
  have hz : ∀ j ∈ F, ∀ k : Fin (ordN j + 1), Tendsto (fun T => |coef j k| * C *
      (‖arithmeticTest T (zeroNu j) k - jetWindow T (zeroNu j) k‖ / Real.sqrt T)) atTop
      (𝓝 0) := fun j _ k => by
    simpa using (arithmeticTest_wave_limit (zeroNu j) k).const_mul (|coef j k| * C)
  have hlim := tendsto_finsetSum F fun j hj => tendsto_finsetSum Finset.univ fun k _ => hz j hj k
  simp only [Finset.sum_const_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [modelVec_eq F T, testVec, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, ← map_sub]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hT)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_div_assoc', div_mul_cancel₀ _
    (Real.sqrt_pos.mpr hT).ne', mul_assoc]
  exact mul_le_mul_of_nonneg_left (realPart.le_opNorm _) (abs_nonneg _)

end
end BalancedNymanPositive
