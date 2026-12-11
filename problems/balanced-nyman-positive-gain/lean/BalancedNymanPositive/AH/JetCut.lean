import BalancedNymanPositive.AH.JetPhysicalSplit
import BalancedNymanPositive.AH.JetWindow

/-! # Genuine sharp-cut Abel limits at all orders -/
namespace ArithmeticHeight.AbelPacket
open Complex Filter MeasureTheory Set CriticalSymbols
open scoped Topology
open PacketLocalization (LogSpace)
noncomputable section

def limitJet (T ν : ℝ) (k : ℕ) : LogSpace :=
  V.symm ((k.factorial:ℂ) • ((∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (j+1),
      physicalCoeff ν 0 k j i • windowJet T ν (k-i)) + truncate T (JetRemainder.regular ν k 0)))

theorem normal_jet_cut {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T ν : ℝ) (k : ℕ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hz : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => V.symm (truncate T (V (jetL2 k ν (d i) (hd i))))) l (𝓝 (limitJet T ν k)) := by
  have hwin (r : ℕ) : Tendsto (fun i => truncate T (jetL2 r ν (d i) (hd i))) l (𝓝 (windowJet T ν
      r)) :=
    truncate_jet_tendsto T ν r d hd hz fun i => jet_memLp r ν (d i) (hd i)
  have hterm (j i : ℕ) := ((physicalCoeff_limit ν k j i).comp hz).smul (hwin (k-i))
  have hsum := tendsto_finsetSum (Finset.range (k+1)) (fun j _ =>
    tendsto_finsetSum (Finset.range (j+1)) fun i _ => hterm j i)
  have hr := (truncate T).continuous.continuousAt.tendsto.comp ((JetRemainder.regular_limit ν
      k).comp hz)
  have ha := V.symm.continuous.continuousAt.tendsto.comp ((hsum.add hr).const_smul (k.factorial:ℂ))
  unfold limitJet
  simpa only [Function.comp_def,V_jetL2,map_smul,map_add,map_sum] using ha

/-- At the boundary only the diagonal pole coefficients survive. -/
theorem V_limitJet (T ν : ℝ) (k : ℕ) :
    V (limitJet T ν k) = (k.factorial:ℂ) • ((∑ j ∈ Finset.range (k+1),
      (JetRemainder.coefficient ν j*(-I)^j/((k-j).factorial:ℂ)) • windowJet T ν (k-j)) +
        truncate T (JetRemainder.regular ν k 0)) := by
  rw [limitJet,V.apply_symm_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp [physicalCoeff,JetRemainder.principal_zero ν le_rfl]
  · intro i hi hij
    have hij' : i ≤ j := by simpa using hi
    simp [physicalCoeff,JetRemainder.principal_zero ν hij',hij]
  · simp

end
end ArithmeticHeight.AbelPacket
