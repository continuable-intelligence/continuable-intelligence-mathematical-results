import BalancedNymanPositive.AH.JetWave
import BalancedNymanPositive.AH.JetZero
import BalancedNymanPositive.AH.WindowTargets

/-! # Target pairings of the same original-coordinate packets at every jet order -/
namespace ArithmeticHeight.TargetFourier
open Complex Filter Set MeasureTheory CriticalSymbols AbelPacket
open scoped Topology ComplexConjugate ComplexInnerProductSpace
open PacketLocalization (LogSpace)
noncomputable section

private theorem inverse_power_limit {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun T : ℝ => ((T:ℂ)^k)⁻¹) atTop (𝓝 0) := by
  have hi : Tendsto (fun T : ℝ => (T⁻¹ : ℝ)) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hc := ((Complex.continuous_ofReal.continuousAt.tendsto).comp hi).pow k
  simpa [Function.comp_def, inv_pow, hk] using hc

/-- Given an actual sharp-target scalar observation, all higher normalized jet observations
vanish and the constant jet recovers the sharp observation. -/
theorem scaled_limitJet_target (ν : ℝ) (t : LogSpace) {a : ℂ}
    (ht : Tendsto (fun T => ⟪sharp ν T, t⟫) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun T : ℝ => ⟪((T:ℂ)^k)⁻¹ • limitJet T ν k,t⟫) atTop
      (𝓝 (if k=0 then a else 0)) := by
  by_cases hk : k=0
  · subst k
    simpa only [pow_zero,inv_one,one_smul,limitJet_zero,if_true] using limitPacket_target ν t ht
  rw [if_neg hk]
  obtain ⟨b,hb⟩ := V_target_limit_exists ν t ht
  have hwin (r : ℕ) := normalized_window_target ν (V t) hb r
  have hterm (j : ℕ) : Tendsto (fun T : ℝ => conj (diagonalCoeff ν k j/(T:ℂ)^j) *
      ⟪jetWindow T ν (k-j),V t⟫) atTop (𝓝 0) := by
    by_cases hj : j=0
    · subst j
      simpa [hk] using (hwin k).const_mul (conj (diagonalCoeff ν k 0))
    · have hc := (inverse_power_limit hj).const_mul (diagonalCoeff ν k j)
      have hcc := Complex.continuous_conj.continuousAt.tendsto.comp hc
      simpa [Function.comp_def,div_eq_mul_inv] using hcc.mul (hwin (k-j))
  have hsum := tendsto_finsetSum (Finset.range (k+1)) (fun j _ => hterm j)
  have hreg := (truncate_atTop (JetRemainder.regular ν k 0)).inner (𝕜:=ℂ) (tendsto_const_nhds
      (x:=V t))
  have hc := (inverse_power_limit hk).mul_const (k.factorial:ℂ)
  have hc' := Complex.continuous_conj.continuousAt.tendsto.comp hc
  have hh := hsum.add (hc'.mul hreg)
  simp only [Finset.sum_const_zero,zero_mul,map_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←V.inner_map_map _ t,scaled_expansion T ν k hT.ne', inner_add_left,sum_inner,inner_smul_left]
  simp only [inner_smul_left]
  rfl

/-- The emitted arithmetic test uses the original W coordinate and the phase normalization
of NBS16. Here the inner product is conjugate-linear in the first slot. -/
theorem projectedJet_target (ν : ℝ) (t : LogSpace) {a : ℂ}
    (ht : Tendsto (fun T => ⟪sharp ν T, W.symm t⟫) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun T : ℝ => ⟪projectedJet T ν k,t⟫) atTop
      (𝓝 (if k=0 then w ν*a else 0)) := by
  have h := (scaled_limitJet_target ν (W.symm t) ht k).const_mul (w ν)
  rw [mul_ite,mul_zero] at h
  apply h.congr
  intro T
  rw [projectedJet,inner_smul_left (W _) t (star (w ν))]
  change w ν*⟪_,W.symm t⟫ = conj (conj (w ν))*⟪_, t⟫
  rw [Complex.conj_conj,←W.inner_map_map _ (W.symm t),W.apply_symm_apply]

end
end ArithmeticHeight.TargetFourier
