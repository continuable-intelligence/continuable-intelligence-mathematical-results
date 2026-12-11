import BalancedNymanPositive.AH.AbelCut

/-! NBS17 for the first jet, from the exact physical limit and localization. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology CriticalSymbols
open scoped ComplexConjugate
open PacketLocalization (LogSpace)
noncomputable section

private def profile : ℝ → ℂ := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ))
private theorem profile_int : Integrable profile :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
private theorem profile_mem : MemLp profile 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioc _ (Or.inr (by simp))

private theorem window_wave (T ν : ℝ) (hT : 0 < T) :
    window T ν 0 le_rfl =
      (PacketLocalization.wave_memLp ν T hT profile profile_int profile_mem).toLp _ := by
  apply Lp.ext
  filter_upwards [(window_mem T ν (δ:=0) le_rfl).coeFn_toLp,
    (PacketLocalization.wave_memLp ν T hT profile profile_int profile_mem).coeFn_toLp] with y hw hv
  change window T ν 0 le_rfl y = _ at hw
  rw [hw,hv]
  have hy : y/T ∈ Ioc (0:ℝ) 1 ↔ y ∈ Ioc (0:ℝ) T := by
    simp [mem_Ioc,div_pos_iff_of_pos_right hT, div_le_one hT]
  by_cases h : y ∈ Ioc (0:ℝ) T
  · simp only [windowFn,PacketLocalization.wave,profile,indicator_of_mem h,indicator_of_mem
      (hy.mpr h),
      ofReal_zero,neg_zero,zero_add,mul_one]
    congr 1; push_cast; ring
  · simp [windowFn,PacketLocalization.wave,profile,h,mt hy.mp h]

/-- Multiplicity-free wave approximation, stated for the exact limit test.
The shape uses log time y=−log(t) and the original Fourier frequency. -/
theorem order_zero_wave (ν ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ‖W (limitPacket T ν)-w ν • window T ν 0 le_rfl‖^2 < ε*T := by
  have hd : 0 < ε/16 := by positivity
  have hv := PacketLocalization.physical_packet_localizes profile profile_int profile_mem v
    v_continuous.measurable ν v_continuous.continuousAt 1 (fun ξ => (v_norm ξ).le) _ hd
  have hw := w_localizes profile profile_int profile_mem ν _ hd
  let R := ‖regular ν 0‖
  filter_upwards [hv,hw,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (16*R^2/ε)] with T vT wT hT hR
  let g := window T ν 0 le_rfl
  have hG := window_wave T ν hT
  change g = _ at hG
  have hV : ‖V g-v ν • g‖^2 < ε/16*T := by rw [hG,V_apply]; exact vT hT
  have hW : ‖W g-w ν • g‖^2 < ε/16*T := by rw [hG,W_apply]; exact wT hT
  have hE : ‖limitPacket T ν-g‖ ≤ R + ‖V g-v ν • g‖ := by
    rw [← V.norm_map (limitPacket T ν-g),V.map_sub]
    change ‖V (V.symm (v ν • g + truncate T (regular ν 0))) - V g‖ ≤ _
    rw [V.apply_symm_apply]
    calc _ = ‖truncate T (regular ν 0)+(v ν • g-V g)‖ := by congr 1; abel
         _ ≤ ‖truncate T (regular ν 0)‖+‖v ν • g-V g‖ := norm_add_le _ _
         _ ≤ _ := by
           rw [norm_sub_rev (v ν • g)]; exact add_le_add_left (truncate_norm T (regular ν 0)) _
  have hbound : ‖W (limitPacket T ν)-w ν • g‖ ≤ R + ‖V g-v ν • g‖ + ‖W g-w ν • g‖ := by
    calc _ ≤ ‖W (limitPacket T ν)-W g‖+‖W g-w ν • g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ _ := by rw [← W.map_sub,W.norm_map]; exact add_le_add_left hE _
  have hR' := (div_lt_iff₀ hε).mp hR
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  change ‖W (limitPacket T ν)-w ν • g‖^2 < ε*T
  nlinarith [sq_nonneg (R - ‖V g-v ν • g‖),sq_nonneg (R-‖W g-w ν • g‖),
    sq_nonneg (‖V g-v ν • g‖-‖W g-w ν • g‖)]

end
end ArithmeticHeight.AbelPacket
