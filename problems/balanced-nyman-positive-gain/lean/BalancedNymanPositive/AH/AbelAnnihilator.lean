import BalancedNymanPositive.AH.AbelCut

/-! Exact annihilation of the genuine compact arithmetic dilates by the
strong order-zero packet at every critical zeta zero. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology CriticalSymbols CompactGenerator
    LogCoordinate
open scoped ComplexConjugate ComplexInnerProductSpace
open PacketLocalization (LogSpace)
noncomputable section

private theorem initial_bounded (ν : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (y : ℝ) : ‖initial ν δ y‖ ≤ 1 := by
  by_cases h : 0 < y
  · simp only [initial,indicator_of_mem (show y ∈ Ioi (0:ℝ) from h),norm_exp,Real.exp_le_one_iff]
    simp [mul_re]; nlinarith [mul_nonneg hd h.le]
  · simp [initial, h]

theorem observation_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ν : ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hz : Tendsto d l (𝓝 0))
    {g : ℝ → ℂ} (hi : Integrable g)
    (supp : ∀ y < 0, g y = 0) :
    Tendsto (fun i => ∫ y : ℝ, conj (initial ν (d i) y) * g y) l (𝓝 (𝓕 g ν)) := by
  let J := fun δ y => (conj (initial ν δ y)) * g y
  have ht : Tendsto (fun i => ∫ y, J (d i) y) l (𝓝 (∫ y, J 0 y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖)
    · exact .of_forall fun i => ((Complex.continuous_conj.measurable.comp (initial_meas ν (d
        i))).aestronglyMeasurable.mul hi.1)
    · apply Eventually.of_forall; intro i; apply ae_of_all; intro y
      simp only [J,norm_mul,Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (initial_bounded ν (hd i).le y)
    · exact hi.norm
    · apply ae_of_all; intro y
      have hc : Continuous (fun δ => J δ y) := by
        by_cases hy : 0 < y
        · simp only [J, initial, mem_Ioi, hy, indicator_of_mem]
          fun_prop
        · simp only [J, initial, mem_Ioi, hy, not_false_eq_true, indicator_of_notMem,
            map_zero, zero_mul]
          fun_prop
      exact hc.continuousAt.tendsto.comp hz
  have hF : ∫ y, J 0 y = 𝓕 g ν := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · simp [J,supp y h]
    · simp only [J, initial,indicator_of_mem (show y ∈ Ioi (0:ℝ) from h), Complex.ofReal_zero,
        neg_zero,zero_add,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal,Complex.conj_I,smul_eq_mul]
      congr 2
      push_cast; ring
  change Tendsto (fun i => ∫ y, J (d i) y) _ _
  rw [← hF]; exact ht

private theorem observation {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ν : ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hz : Tendsto d l (𝓝 0))
    {g : ℝ → ℂ} (hi : Integrable g) (h₂ : MemLp g 2 volume)
    (supp : ∀ y < 0, g y = 0) :
    Tendsto (fun i => ⟪initialL2 ν (d i) (hd i),h₂.toLp g⟫) l (𝓝 (𝓕 g ν)) := by
  let J := fun δ y => (conj (initial ν δ y)) * g y
  have eq (i) : ⟪initialL2 ν (d i) (hd i),h₂.toLp g⟫ = ∫ y : ℝ, J (d i) y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(initial_memLp ν (d i) (hd i)).coeFn_toLp,h₂.coeFn_toLp] with y ha hb
    change initialL2 ν (d i) (hd i) y = _ at ha
    rw [RCLike.inner_apply',ha,hb]
  simp_rw [eq]
  exact observation_integral ν d hd hz hi supp

private def shiftedFn (h : ℝ) : ℝ → ℂ := (lg rawA) ∘ fun y : ℝ => y+h

private theorem shiftMem (h : ℝ) : MemLp (shiftedFn h) 2 volume :=
  (memLp_lg rawA_memLp).comp_measurePreserving (measurePreserving_add_right _ _)

private theorem shiftRep (h : ℝ) : (shiftMem h).toLp _ = shift h logA :=
  Lp.toLp_compMeasurePreserving (memLp_lg rawA_memLp) (measurePreserving_add_right _ _)

private theorem FT_at_zero (h ν : ℝ) (hz : riemannZeta (coordinate ν) = 0) :
    𝓕 (shiftedFn h) ν = 0 := by
  have he := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume (lg rawA) h) ν
  have e : 𝓕 (shiftedFn h) ν = Real.fourierChar (h*ν) • 𝓕 (lg rawA) ν := by
    simpa only [shiftedFn,Real.fourier_real_eq,Fourier.fourierIntegral_def] using he
  rw [e,fourier_lg]
  have hm : mellin rawA (coordinate ν) =
      (coordinate ν-1)*riemannZeta (coordinate ν)/(coordinate ν)^2 :=
    (mellin_generator (by norm_num) (by norm_num)).2
  simp [hm,hz]

/-- Exact simple-pole annihilation for all admissible physical dilates;
in particular θ can be any of the original reciprocal integers with
θ≥exp(−T). -/
theorem annihilates_dilate (T ν θ : ℝ) (hpos : 0 < θ) (hθ : θ ≤ 1) (hT : -Real.log θ ≤ T)
    (hz : riemannZeta (coordinate ν) = 0) :
    ⟪limitPacket T ν,shift (Real.log θ) logA⟫ = 0 := by
  let d := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let h := Real.log θ
  have hh : h ≤ 0 := Real.log_nonpos hpos.le hθ
  have hi : Integrable (shiftedFn h) := (integrable_lg_of_mellinConvergent
    (show MellinConvergent rawA (1/2) from (mellin_generator
        (by norm_num) (by norm_num)).1)).comp_add_right _
  have hs : ∀ y < 0, shiftedFn h y = 0 := by
    intro y hy
    have : 1 < Real.exp (-(y+h)) := Real.one_lt_exp_iff.mpr (by linarith)
    change Real.exp _ • (↑(generator (Real.exp (-(y+h)))) : ℂ) = _
    rw [vanishes this]; simp
  have hobs := observation ν d hd ht hi (shiftMem h) hs
  rw [shiftRep,FT_at_zero h ν hz] at hobs
  have he (n : ℕ) : ⟪V.symm (truncate T (V (initialL2 ν (d n) (hd n)))), shift h logA⟫ =
      ⟪initialL2 ν (d n) (hd n),shift h logA⟫ := by
    rw [←V.inner_map_map (V.symm _) (shift h logA), V.apply_symm_apply,
      ← V.inner_map_map (initialL2 ν (d n) (hd n)) (shift h logA),L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [truncate_rep T (V (initialL2 ν (d n) (hd n))),V_dilated_support θ] with y hy
        hsupport
    rw [hy]; by_cases hle : y ∈ Iic T
    · simp [hle]
    · have hh' : V (shift h logA) y = 0 := hsupport (lt_of_le_of_lt hT (lt_of_not_ge hle))
      simp [hh',hle]
  have hconv : Tendsto (fun n => ⟪V.symm (truncate T (V (initialL2 ν (d n) (hd n)))), shift h logA⟫)
      atTop (𝓝 ⟪limitPacket T ν, shift h logA⟫) :=
    (normal_abel_cut T ν d hd ht).inner tendsto_const_nhds
  exact tendsto_nhds_unique hconv (hobs.congr fun n => (he n).symm)

end
end ArithmeticHeight.AbelPacket
