import BalancedNymanPositive.Tests

/-!
# Assembly and the main theorem

* `step_pos`, `step_signed`: one cutoff `N`, one annihilating test `v` (dual inequality,
  `T = log N`):
  `P(v)^2/u <= (log N) d_N^{+,2}` when `||v_+||^2/log N <= u`, and the same for `d_N^2`
  with `||v||`;
* `liminf_transfer`: the `liminf` over real `N` of such bounds;
* `finite_bounds`: for a finite set `F` of upper critical zeros with `Q_F > 0`,
  `2 Q_F <= unrestrictedLower` and `Q_F^2 / (Q_F/2 - (Q_F/(4M))^2) <= lowerConstant`, `M = S/2`;
  the positive part of the window model obeys the L-infinity gain `pos_sq_le_gain` with the
  uniform bound `|W_T| <= M_F <= M`, and the arithmetic test is `o(sqrt T)` away from it;
* `main`: exhaustion `Q_F -> Q`, and the four conjuncts of `Statement`.
-/

set_option autoImplicit false

namespace BalancedNymanPositive
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

/-! ## One cutoff -/

theorem step_pos {N : ℝ} {v : LogR} {u : ℝ} (hT : 0 < Real.log N) (hu : 0 < u)
    (hann : ∀ a ∈ Icc 1 N, ∫ y, dilR a y * v y = 0) (hP : 0 < pairP v)
    (hv : ‖Lp.posPart v‖ ^ 2 / Real.log N ≤ u) :
    ENNReal.ofReal (pairP v ^ 2 / u) ≤ ENNReal.ofReal (Real.log N) * dPlus N := by
  have hsplit : pairP v ^ 2 / u = Real.log N * (pairP v ^ 2 / (u * Real.log N)) := by
    field_simp
  rw [hsplit, ENNReal.ofReal_mul hT.le]
  refine mul_le_mul_right ?_ _
  refine le_iInf₂ fun μp μn => le_iInf fun hA => ?_
  rw [energy_eq hA.balanced]
  apply ENNReal.ofReal_le_ofReal
  have hd := dual_pos hA v hann hP
  have hv' : ‖Lp.posPart v‖ ^ 2 ≤ u * Real.log N := by rwa [div_le_iff₀ hT] at hv
  have hE : 0 ≤ ∫ y, posG μp μn y ^ 2 := integral_nonneg fun y => sq_nonneg _
  rw [div_le_iff₀ (mul_pos hu hT)]
  exact hd.trans (mul_le_mul_of_nonneg_left hv' hE)

theorem step_signed {N : ℝ} {v : LogR} {u : ℝ} (hT : 0 < Real.log N) (hu : 0 < u)
    (hann : ∀ a ∈ Icc 1 N, ∫ y, dilR a y * v y = 0)
    (hv : ‖v‖ ^ 2 / Real.log N ≤ u) :
    ENNReal.ofReal (pairP v ^ 2 / u) ≤ ENNReal.ofReal (Real.log N) * dSigned N := by
  have hsplit : pairP v ^ 2 / u = Real.log N * (pairP v ^ 2 / (u * Real.log N)) := by
    field_simp
  rw [hsplit, ENNReal.ofReal_mul hT.le]
  refine mul_le_mul_right ?_ _
  refine le_iInf₂ fun μp μn => le_iInf fun hB => ?_
  rw [energy_eq hB]
  apply ENNReal.ofReal_le_ofReal
  have hd := dual_signed hB v hann
  have hv' : ‖v‖ ^ 2 ≤ u * Real.log N := by rwa [div_le_iff₀ hT] at hv
  have hE : 0 ≤ ∫ y, posG μp μn y ^ 2 := integral_nonneg fun y => sq_nonneg _
  rw [div_le_iff₀ (mul_pos hu hT)]
  exact hd.trans (mul_le_mul_of_nonneg_left hv' hE)

theorem liminf_transfer {X : ℝ → ℝ≥0∞} {P u : ℝ → ℝ} {p c : ℝ} (hc : 0 < c)
    (hP : Tendsto P atTop (𝓝 p)) (hu : Tendsto u atTop (𝓝 c))
    (hX : ∀ᶠ N in atTop, ENNReal.ofReal (P (Real.log N) ^ 2 / u (Real.log N)) ≤ X N) :
    ENNReal.ofReal (p ^ 2 / c) ≤ liminf X atTop := by
  have hlog := Real.tendsto_log_atTop
  have hr : Tendsto (fun N => ENNReal.ofReal (P (Real.log N) ^ 2 / u (Real.log N))) atTop
      (𝓝 (ENNReal.ofReal (p ^ 2 / c))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (((hP.comp hlog).pow 2).div (hu.comp hlog) hc.ne')
  rw [← hr.liminf_eq]
  exact liminf_le_liminf hX

/-! ## Finite sets of zeros -/

/-- `Q_F = sum_{j in F} m_j^2 b_j^2`. -/
def finQ (F : Finset UpperCriticalZero) : ℝ := ∑ j ∈ F, (multiplicity j : ℝ) ^ 2 * b j ^ 2

private theorem succ_cast (j : UpperCriticalZero) : ((ordN j : ℝ) + 1) = multiplicity j := by
  exact_mod_cast ordN_succ j

theorem windowQ_eq (F : Finset UpperCriticalZero) : windowQ F b ordN = finQ F := by
  unfold windowQ finQ
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [succ_cast]; ring

theorem windowM_le (F : Finset UpperCriticalZero) : windowM F b ordN ≤ massM := by
  have h : windowM F b ordN = ∑ j ∈ F, (multiplicity j : ℝ) ^ 2 * b j := by
    unfold windowM
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [succ_cast, abs_of_pos (b_pos j)]; ring
  rw [h]
  exact summable_mb.sum_le_tsum F (fun j _ => term_nonneg j)

theorem finQ_le (F : Finset UpperCriticalZero) : finQ F ≤ quarticQ :=
  summable_mb2.sum_le_tsum F (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem finQ_nonneg (F : Finset UpperCriticalZero) : 0 ≤ finQ F :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem gainBound_half {M x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    gainBound M (x / 2) 0 = x / 2 - (x / (4 * M)) ^ 2 := by
  unfold gainBound
  rw [max_eq_right (by rw [sub_zero]; positivity)]
  congr 2; field_simp; ring

theorem gainBound_pos {x : ℝ} (hx : 0 < x) (hxM : x ≤ massM ^ 2) :
    0 < gainBound massM (x / 2) 0 := by
  have hM := massM_pos
  rw [gainBound_half hM hx.le]
  have h : (x / (4 * massM)) ^ 2 ≤ x / 16 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxM hx.le]
  linarith

private theorem posPart_norm_le (u w : LogR) :
    ‖Lp.posPart u‖ ≤ ‖Lp.posPart w‖ + ‖u - w‖ := by
  have h : |‖Lp.posPart u‖ - ‖Lp.posPart w‖| ≤ ‖u - w‖ :=
    (abs_norm_sub_norm_le _ _).trans (by simpa [Lp.posPart] using
      Lp.lipschitzWith_pos_part.norm_compLp_sub_le (max_eq_right le_rfl) u w)
  linarith [le_abs_self (‖Lp.posPart u‖ - ‖Lp.posPart w‖)]

/-- From `||w||^2 <= T a` and `||v - w|| = e sqrt T` to `||v||^2 / T <= (sqrt a + e)^2`. -/
private theorem norm_sq_div_le {T a e x y d : ℝ} (hT : 0 < T) (hy : 0 ≤ y)
    (hx : 0 ≤ x) (hxy : x ≤ y + d) (hya : y ^ 2 ≤ T * a) (he : d = e * Real.sqrt T) :
    x ^ 2 / T ≤ (Real.sqrt a + e) ^ 2 := by
  have hsT := Real.sqrt_pos.mpr hT
  have ha : 0 ≤ a := by
    by_contra h; push Not at h; nlinarith [sq_nonneg y, mul_neg_of_pos_of_neg hT h]
  have hy' : y ≤ Real.sqrt a * Real.sqrt T := by
    rw [← Real.sqrt_mul ha, ← Real.sqrt_sq hy]
    exact Real.sqrt_le_sqrt (by linarith)
  have hx' : x ≤ (Real.sqrt a + e) * Real.sqrt T := by rw [add_mul, ← he]; linarith
  have hsum : 0 ≤ (Real.sqrt a + e) * Real.sqrt T := hx.trans hx'
  rw [div_le_iff₀ hT]
  calc x ^ 2 ≤ ((Real.sqrt a + e) * Real.sqrt T) ^ 2 := pow_le_pow_left₀ hx hx' 2
    _ = (Real.sqrt a + e) ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT.le]

/-- The bounds for a finite set of zeros. -/
theorem finite_bounds (F : Finset UpperCriticalZero) (hF : 0 < finQ F) :
    ENNReal.ofReal (2 * finQ F) ≤ unrestrictedLower ∧
      ENNReal.ofReal (finQ F ^ 2 / gainBound massM (finQ F / 2) 0) ≤ lowerConstant := by
  have hτ : ∀ j ∈ F, 0 < zτ j := fun j _ => j.property.2.2
  have hinj : Set.InjOn zτ F := im_injective.injOn
  have hM := massM_pos
  set A := windowA F zτ b ordN
  set B := windowB F zτ b ordN
  set e : ℝ → ℝ := fun T => ‖testVec F T - modelVec F zτ b ordN T‖ / Real.sqrt T
  have hA : Tendsto A atTop (𝓝 (finQ F / 2)) := by
    simpa only [windowQ_eq] using windowA_tendsto F zτ b ordN hτ hinj
  have hB : Tendsto B atTop (𝓝 0) := windowB_tendsto F zτ b ordN hτ
  have he : Tendsto e atTop (𝓝 0) := testVec_wave F
  have hP : Tendsto (fun T => pairP (testVec F T)) atTop (𝓝 (finQ F)) := pairP_tendsto F
  have hlog := Real.tendsto_log_atTop
  -- the profile bounds at a fixed `T > 0`
  have hw : ∀ T, 0 < T → ‖modelVec F zτ b ordN T‖ ^ 2 = T * A T := fun T hT =>
    model_norm F zτ b ordN hT
  have hwp : ∀ T, 0 < T → ‖Lp.posPart (modelVec F zτ b ordN T)‖ ^ 2 ≤
      T * gainBound massM (A T) (B T) := by
    intro T hT
    rw [model_pos_norm F zτ b ordN hT]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    exact pos_sq_le_gain (windowW_continuous F zτ b ordN T) hM
      (fun x hx0 hx1 => (abs_window_le F zτ b ordN T hx0 hx1).trans (windowM_le F))
  have hdist : ∀ T, 0 < T →
      ‖testVec F T - modelVec F zτ b ordN T‖ = e T * Real.sqrt T := fun T hT => by
    simp only [e]; field_simp
  constructor
  · -- the signed coefficient
    set u : ℝ → ℝ := fun T => (Real.sqrt (A T) + e T) ^ 2
    have hu : Tendsto u atTop (𝓝 (finQ F / 2)) := by
      have h := ((Real.continuous_sqrt.tendsto _).comp hA).add he
      rw [add_zero] at h
      have h2 := h.pow 2
      rwa [Real.sq_sqrt (by linarith : 0 ≤ finQ F / 2)] at h2
    have hc : 0 < finQ F / 2 := by linarith
    have hX : ∀ᶠ N in atTop, ENNReal.ofReal (pairP (testVec F (Real.log N)) ^ 2 /
        u (Real.log N)) ≤ ENNReal.ofReal (Real.log N) * dSigned N := by
      filter_upwards [hlog.eventually (eventually_gt_atTop 0),
        hlog.eventually (hu.eventually (eventually_gt_nhds hc))] with N hT hu0
      refine step_signed hT hu0 (testVec_ann F le_rfl) ?_
      have h3 := norm_sub_norm_le (testVec F (Real.log N)) (modelVec F zτ b ordN (Real.log N))
      exact norm_sq_div_le hT (norm_nonneg _) (norm_nonneg _) (by linarith)
        (le_of_eq (hw _ hT)) (hdist _ hT)
    have h := liminf_transfer hc hP hu hX
    have e2 : finQ F ^ 2 / (finQ F / 2) = 2 * finQ F := by field_simp
    rwa [e2] at h
  · -- the positive coefficient
    set c := gainBound massM (finQ F / 2) 0
    have hc : 0 < c := gainBound_pos hF ((finQ_le F).trans quarticQ_le)
    set u : ℝ → ℝ := fun T => (Real.sqrt (gainBound massM (A T) (B T)) + e T) ^ 2
    have hu : Tendsto u atTop (𝓝 c) := by
      have hg : Tendsto (fun T => gainBound massM (A T) (B T)) atTop (𝓝 c) :=
        ((gainBound_continuous massM).tendsto (finQ F / 2, 0)).comp (hA.prodMk_nhds hB)
      have h := ((Real.continuous_sqrt.tendsto _).comp hg).add he
      rw [add_zero] at h
      have h2 := h.pow 2
      rwa [Real.sq_sqrt hc.le] at h2
    have hX : ∀ᶠ N in atTop, ENNReal.ofReal (pairP (testVec F (Real.log N)) ^ 2 /
        u (Real.log N)) ≤ ENNReal.ofReal (Real.log N) * dPlus N := by
      filter_upwards [hlog.eventually (eventually_gt_atTop 0),
        hlog.eventually (hu.eventually (eventually_gt_nhds hc)),
        hlog.eventually (hP.eventually (eventually_gt_nhds hF))] with N hT hu0 hP0
      refine step_pos hT hu0 (testVec_ann F le_rfl) hP0 ?_
      exact norm_sq_div_le hT (norm_nonneg _) (norm_nonneg _)
        (posPart_norm_le _ _) (hwp _ hT) (hdist _ hT)
    exact liminf_transfer hc hP hu hX

/-! ## Exhaustion and the main theorem -/

/-- `x^2 / (x/2 - (x/(4M))^2)`. -/
def gainVal (x : ℝ) : ℝ := x ^ 2 / gainBound massM (x / 2) 0

theorem gainVal_quarticQ : gainVal quarticQ = positiveGainConstant := by
  have hM := massM_pos
  have hQ := quarticQ_pos
  have hc := gainBound_pos hQ quarticQ_le
  unfold gainVal positiveGainConstant
  rw [burnolS_eq]
  rw [gainBound_half hM hQ.le] at hc ⊢
  have hd : 0 < 2 * (2 * massM) ^ 2 - quarticQ := by nlinarith [quarticQ_le]
  rw [div_eq_div_iff hc.ne' hd.ne']
  field_simp
  ring

theorem main : Statement := by
  have hM := massM_pos
  have hQ := quarticQ_pos
  have hsum : Tendsto finQ atTop (𝓝 quarticQ) := summable_mb2.hasSum
  refine ⟨summable_mb, ?_, ?_, gain_strict⟩
  · -- conjunct 2
    have hl : Tendsto (fun F => ENNReal.ofReal (2 * finQ F)) atTop
        (𝓝 (ENNReal.ofReal unrestrictedConstant)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hsum.const_mul 2)
    refine le_of_tendsto' hl fun F => ?_
    rcases (finQ_nonneg F).lt_or_eq with h | h
    · exact (finite_bounds F h).1
    · rw [← h]; simp
  · -- conjunct 3
    have hcQ := gainBound_pos hQ quarticQ_le
    have hcont : ContinuousAt gainVal quarticQ := by
      unfold gainVal
      refine (continuous_pow 2).continuousAt.div ?_ hcQ.ne'
      exact ((gainBound_continuous massM).comp
        ((continuous_id.div_const 2).prodMk continuous_const)).continuousAt
    have hl : Tendsto (fun F => ENNReal.ofReal (gainVal (finQ F))) atTop
        (𝓝 (ENNReal.ofReal positiveGainConstant)) := by
      rw [← gainVal_quarticQ]
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hcont.tendsto.comp hsum)
    refine le_of_tendsto' hl fun F => ?_
    rcases (finQ_nonneg F).lt_or_eq with h | h
    · exact (finite_bounds F h).2
    · simp [gainVal, ← h]

end
end BalancedNymanPositive
