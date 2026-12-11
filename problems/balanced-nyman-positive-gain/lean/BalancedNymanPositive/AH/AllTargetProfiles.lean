import BalancedNymanPositive.AH.TargetProfiles
import BalancedNymanPositive.AH.JetTargets
import BalancedNymanPositive.AH.JetAgreement

/-! NBS18 for the same all-order reciprocal-grid vectors used in NBS17 and NBS19. -/
namespace ArithmeticHeight.TargetProfiles
open Complex Filter MeasureTheory Topology CriticalSymbols TargetFourier AbelPacket
open scoped ComplexConjugate ComplexInnerProductSpace
noncomputable section

/-- χ and η are probed by the actual all-order packets. The zeroth target is
ρ⁻¹ and the dual target is (1−ρ)⁻¹. All positive orders vanish. No
restriction on the carrier or the order is needed for these scalar limits. -/
theorem projected_targets (ν : ℝ) (k : ℕ) :
    Tendsto (fun T ↦ ⟪arithmeticTest T ν k,chi⟫) atTop (𝓝 (if k=0 then (coordinate ν)⁻¹ else 0)) ∧
    Tendsto (fun T ↦ ⟪arithmeticTest T ν k,eta⟫) atTop (𝓝 (if k=0 then (1-coordinate ν)⁻¹ else
        0)) := by
  obtain ⟨h₀,h₁⟩ := hardy_targets
  have hc : W.symm chi = chiOne := by rw [←h₀,W.symm_apply_apply]
  have he : W.symm eta = -chi := by
    have hη : eta = -(W chi) := by rw [h₁,neg_neg]
    rw [hη,map_neg,W.symm_apply_apply]
  have h₃ := chiOne_sharp ν; rw [← hc] at h₃
  have h₄ := (chi_sharp ν).neg
  have h₅ : Tendsto (fun T ↦ ⟪sharp ν T,W.symm eta⟫) atTop (𝓝 (-(coordinate ν)⁻¹)) := by
    simpa only [he,inner_neg_right] using h₄
  have hh₀ := projectedJet_target ν chi h₃ k
  have hh₁ := projectedJet_target ν eta h₅ k
  have hn : coordinate ν ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
  have h1 : coordinate ν-1 ≠ 0 := by intro e; have := congrArg Complex.re e; norm_num at this
  have h1' : 1-coordinate ν ≠ 0 := by simpa only [sub_ne_zero] using (sub_ne_zero.mp h1).symm
  have ec : w ν*((coordinate ν-1)/coordinate ν^2) = (coordinate ν)⁻¹ := by unfold w; field_simp
  have ee : w ν*(-(coordinate ν)⁻¹) = (1-coordinate ν)⁻¹ := by unfold w; field_simp; ring
  simp_rw [arithmeticTest_eq_projectedJet]
  exact ⟨ec ▸ hh₀, ee ▸ hh₁⟩

end
end ArithmeticHeight.TargetProfiles
