import BalancedNymanPositive.AH.TargetFourier
import BalancedNymanPositive.AH.JetWindow

namespace ArithmeticHeight.TargetFourier
open Complex Filter Set MeasureTheory FourierTransform Topology AbelPacket
open scoped ComplexConjugate ComplexInnerProductSpace
open PacketLocalization (LogSpace)
noncomputable section

/-- The j-th normalized sharp-window scalar pairing, including j=0. -/
theorem normalized_window_target (ν : ℝ) (t : LogSpace) {a : ℂ}
    (ht : Tendsto (fun T ↦ ⟪sharp ν T, t⟫) atTop (𝓝 a)) (r : ℕ) :
    Tendsto (fun T : ℝ ↦ ⟪jetWindow T ν r,t⟫) atTop (𝓝 (if r=0 then a else 0)) := by
  let phase (y : ℝ) := exp (-↑(2*Real.pi*ν)*I*y)
  let g (y : ℝ) := phase y * t y
  have hg (u z : ℝ) : IntervalIntegrable g volume u z := by
    apply IntervalIntegrable.continuousOn_mul (f:=⇑t)
    · apply intervalIntegrable_iff.mpr
      exact (((Lp.memLp t).locallyIntegrable
          (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
    · unfold phase; fun_prop
  have hap : Tendsto (fun T : ℝ ↦ ∫ y in 0..T, g y) atTop (𝓝 a) := by
    apply ht.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact pairing_sharp_time ν T hT t
  have hpair (T : ℝ) (hT : 0 < T) (k : ℕ) : ⟪jetWindow T ν k,t⟫ =
      ((T^k)⁻¹:ℝ) • (∫ y in 0..T, (y^k:ℝ) • g y) := by
    rw [L2.inner_def,← intervalIntegral.integral_smul,intervalIntegral.integral_of_le hT.le,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [jetWindow_rep T ν k] with y hy
    rw [hy]; by_cases h : y ∈ Ioc (0:ℝ) T
    · simp only [indicator_of_mem h,RCLike.inner_apply',map_mul,map_pow,map_div₀,
        Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,Complex.real_smul,g,phase]
      push_cast; ring_nf
    · simp [h]
  cases r with
  | zero =>
    simp only [if_true]
    apply hap.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    simp [hpair T hT 0]
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false]
    apply (TargetJets.normalized_jet k hg hap).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact (hpair T hT (k+1)).symm

end
end ArithmeticHeight.TargetFourier
