import BalancedNymanPositive.AH.AbelGrid
import BalancedNymanPositive.AH.JetCut
import BalancedNymanPositive.AH.ShiftedMoments

/-! The full multiplicity-sensitive family of exact annihilators of the
original reciprocal-integer arithmetic cutoffs. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Set Filter Complex FourierTransform Topology CriticalSymbols LogCoordinate
    CompactGenerator
open scoped ComplexConjugate ComplexInnerProductSpace
open PacketLocalization (LogSpace)
noncomputable section

private theorem shift_gen_rep (h : ℝ) :
    ⇑(shift h logA) =ᵐ[volume] fun y => lg rawA (y+h) := by
  let m := measurePreserving_add_right (volume : Measure ℝ) h
  have hp := m.quasiMeasurePreserving.ae (memLp_lg rawA_memLp).coeFn_toLp
  exact (Lp.coeFn_compMeasurePreserving logA m).trans hp

private theorem jet_obs {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (ν h : ℝ) (hh : h ≤ 0) (k : ℕ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (ht : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => ⟪jetL2 k ν (d i) (hd i),shift h logA⟫) l (𝓝 (𝓕 (shiftedMoment h k) ν)) := by
  have hs (y : ℝ) (hy : y<0) : shiftedMoment h k y = 0 := by
    have hv : 1 < Real.exp (-(y+h)) := Real.one_lt_exp_iff.mpr (by linarith)
    change _ * (Real.exp _ • (↑(generator (Real.exp (-(y+h)))):ℂ)) = 0
    rw [vanishes hv]; simp
  refine (observation_integral ν d hd ht (shiftedMoment_integrable h k) hs).congr (fun i => ?_)
  rw [L2.inner_def]; apply integral_congr_ae
  filter_upwards [(jet_memLp k ν (d i) (hd i)).coeFn_toLp,shift_gen_rep h] with y hj hg
  change jetL2 k ν (d i) (hd i) y = _ at hj
  rw [RCLike.inner_apply',hj,hg]
  simp only [shiftedMoment,jet,map_mul,map_pow,Complex.conj_ofReal]; ring

theorem limitJet_annihilates_dilate (T ν θ : ℝ) (hpos : 0 < θ) (hθ : θ ≤ 1)
    (hT : -Real.log θ ≤ T) {m k : ℕ}
    (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta (coordinate ν)) (hk : k < m) :
    ⟪limitJet T ν k, shift (Real.log θ) logA⟫ = 0 := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd n : 0 < d n := by dsimp [d]; positivity
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let h := Real.log θ
  have hh : h ≤ 0 := Real.log_nonpos hpos.le hθ
  have ho := jet_obs ν h hh k d hd ht
  rw [shiftedMoment_zero h ν hm hk] at ho
  have he (n : ℕ) : ⟪V.symm (truncate T (V (jetL2 k ν (d n) (hd n)))),shift h logA⟫ =
      ⟪jetL2 k ν (d n) (hd n),shift h logA⟫ := by
    rw [←V.inner_map_map (V.symm _) (shift h logA),V.apply_symm_apply,
      ←V.inner_map_map (jetL2 k ν (d n) (hd n)) (shift h logA),L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [truncate_rep T (V (jetL2 k ν (d n) (hd n))), V_dilated_support θ] with y hy hs
    rw [hy]; by_cases hle : y ∈ Iic T
    · simp [hle]
    · have hz : V (shift h logA) y = 0 := hs (lt_of_le_of_lt hT (lt_of_not_ge hle))
      simp [hz,hle]
  have hc : Tendsto (fun n => ⟪V.symm (truncate T (V (jetL2 k ν (d n) (hd n)))),shift h logA⟫)
      atTop (𝓝 ⟪limitJet T ν k,shift h logA⟫) :=
    (normal_jet_cut T ν k d hd ht).inner tendsto_const_nhds
  exact tendsto_nhds_unique hc (ho.congr fun n => (he n).symm)

/-- The arithmetic test in the original logarithmic coordinate, normalized
as in (NBS16), for every derivative order below zero multiplicity. -/
def arithmeticTest (T ν : ℝ) (k : ℕ) : LogSpace :=
  conj (w ν) • ((T:ℂ)^k)⁻¹ • W (limitJet T ν k)

/-- Exact orthogonality to each *actual* reciprocal-integer generator at
every active order. The formal ζ order is the only order input. -/
theorem arithmeticTest_grid (T ν : ℝ) (n : ℕ) (hT : -Real.log (Cutoff.scale n) ≤ T)
    {m k : ℕ} (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta (coordinate ν)) (hk : k < m) :
    ⟪arithmeticTest T ν k, logarithmic (gridMem n)⟫ = 0 := by
  have hp : 0 < Cutoff.scale n := by unfold Cutoff.scale; positivity
  have hle : Cutoff.scale n ≤ 1 := by
    unfold Cutoff.scale
    exact (inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h := limitJet_annihilates_dilate T ν (Cutoff.scale n) hp hle hT hm hk
  have e := W.inner_map_map (limitJet T ν k) (shift (Real.log (Cutoff.scale n)) logA)
  rw [W_shift_logA,inner_neg_right,h] at e
  simp only [arithmeticTest,grid_shift,inner_smul_left,inner_smul_right,neg_eq_zero.mp e,mul_zero]

end
end ArithmeticHeight.AbelPacket
