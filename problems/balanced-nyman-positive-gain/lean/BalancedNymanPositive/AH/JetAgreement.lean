import BalancedNymanPositive.AH.JetWave
import BalancedNymanPositive.AH.JetGrid

/-! The sharply localized long-wave vectors are the same arithmetic-grid annihilators. -/
namespace ArithmeticHeight.AbelPacket
open Complex Filter CriticalSymbols
open scoped Topology
noncomputable section

theorem arithmeticTest_eq_projectedJet (T ν : ℝ) (k : ℕ) :
    arithmeticTest T ν k = projectedJet T ν k := by
  simp only [arithmeticTest,projectedJet,map_smul]
  rfl

theorem arithmeticTest_wave (ν : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ‖arithmeticTest T ν k-jetWindow T ν k‖^2 < ε*T := by
  simpa only [arithmeticTest_eq_projectedJet] using projectedJet_wave ν k ε hε


theorem arithmeticTest_wave_limit (ν : ℝ) (k : ℕ) :
    Tendsto (fun T : ℝ => ‖arithmeticTest T ν k-jetWindow T ν k‖ / Real.sqrt T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [arithmeticTest_wave ν k (ε^2) (sq_pos_of_pos hε),eventually_gt_atTop (0:ℝ)]
      with T h hT
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
      div_lt_iff₀ (Real.sqrt_pos.mpr hT),←sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hε.le
          (Real.sqrt_nonneg _)),
      mul_pow,Real.sq_sqrt hT.le]
  exact h

end
end ArithmeticHeight.AbelPacket
