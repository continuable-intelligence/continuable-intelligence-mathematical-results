import BalancedNymanPositive.AH.JetCut

/-! # Compatibility of the arbitrary-order packet with the first Abel test -/
namespace ArithmeticHeight.AbelPacket
open Complex Filter MeasureTheory Set CriticalSymbols
open scoped Topology
noncomputable section

theorem jetL2_zero (ν δ : ℝ) (hd : 0 < δ) : jetL2 0 ν δ hd = initialL2 ν δ hd := by
  apply Lp.ext
  filter_upwards [(jet_memLp 0 ν δ hd).coeFn_toLp, (initial_memLp ν δ hd).coeFn_toLp] with y ha hb
  change jetL2 0 ν δ hd y = _ at ha
  change initialL2 ν δ hd y = _ at hb
  rw [ha,hb]
  simp [jet]

theorem limitJet_zero (T ν : ℝ) : limitJet T ν 0 = limitPacket T ν := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by dsimp [d]; positivity
  have hz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := normal_jet_cut T ν 0 d hd hz
  simp only [jetL2_zero] at h
  exact tendsto_nhds_unique h (normal_abel_cut T ν d hd hz)

end
end ArithmeticHeight.AbelPacket
