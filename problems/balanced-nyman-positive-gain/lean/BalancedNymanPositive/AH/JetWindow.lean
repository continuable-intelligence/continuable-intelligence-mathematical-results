import BalancedNymanPositive.AH.AbelGrid
import BalancedNymanPositive.AH.AbelJets

/-! Bounded polynomial weighting on the sharp window and normal Abel limits. -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology
open PacketLocalization (LogSpace)
open scoped ENNReal
noncomputable section

private def weightFn (T : ℝ) (k : ℕ) : ℝ → ℂ :=
  (Ioc (0:ℝ) T).indicator (fun y : ℝ => (y:ℂ)^k)

private theorem weight_mem (T : ℝ) (k : ℕ) : MemLp (weightFn T k) ∞ volume := by
  apply memLp_top_of_bound (C:=|T|^k)
  · exact ((Complex.measurable_ofReal.pow_const k).indicator measurableSet_Ioc).aestronglyMeasurable
  · apply ae_of_all; intro y
    by_cases h : y ∈ Ioc (0:ℝ) T
    · rw [weightFn,indicator_of_mem h,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.1]
      exact pow_le_pow_left₀ h.1.le (h.2.trans (le_abs_self T)) _
    · simp [weightFn,h]

def weight (T : ℝ) (k : ℕ) : LogSpace →L[ℂ] LogSpace :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((weight_mem T k).toLp _)

theorem weight_rep (T : ℝ) (k : ℕ) (g : LogSpace) :
    ⇑(weight T k g) =ᵐ[volume] fun y => weightFn T k y * g y := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
    ((weight_mem T k).toLp _) g (r:=2), (weight_mem T k).coeFn_toLp] with y h e
  change weight T k g y = ((weight_mem T k).toLp _) y * g y at h
  rw [h,e]

def windowJet (T ν : ℝ) (k : ℕ) : LogSpace := weight T k (window T ν 0 le_rfl)

/-- The profile with the normalization y^k/T^k used by (NBS16). -/
def jetWindow (T ν : ℝ) (k : ℕ) : LogSpace := ((T:ℂ)^k)⁻¹ • windowJet T ν k

theorem jetWindow_rep (T ν : ℝ) (k : ℕ) : ⇑(jetWindow T ν k) =ᵐ[volume]
    (Ioc (0:ℝ) T).indicator (fun y : ℝ => ((y:ℂ)/T)^k * exp (↑(2*Real.pi*ν)*I*y)) := by
  filter_upwards [Lp.coeFn_smul (((T:ℂ)^k)⁻¹) (windowJet T ν k),weight_rep T k (window T ν 0
      le_rfl),
    (window_mem T ν (δ:=0) le_rfl).coeFn_toLp] with y hs hw hb
  change jetWindow T ν k y = _ at hs; change windowJet T ν k y = _ at hw; change window T ν 0
      le_rfl y = _ at hb
  rw [hs]; change ((T:ℂ)^k)⁻¹ * windowJet T ν k y = _; rw [hw,hb]
  by_cases h : y ∈ Ioc (0:ℝ) T
  · simp only [weightFn,windowFn,indicator_of_mem h,ofReal_zero,neg_zero,zero_add,
      div_eq_mul_inv]; ring
  · simp [weightFn,windowFn,h]

theorem truncate_jet (T ν δ : ℝ) (k : ℕ) (hd : 0 < δ) (h₂ : MemLp (jet k ν δ) 2 volume) :
    truncate T (h₂.toLp _) = weight T k (window T ν δ hd.le) := by
  apply Lp.ext
  filter_upwards [truncate_rep T (h₂.toLp _),weight_rep T k (window T ν δ hd.le),h₂.coeFn_toLp,
    (window_mem T ν hd.le).coeFn_toLp] with y hc hw hn hb
  change window T ν δ hd.le y = _ at hb
  rw [hc,hw,hb]
  by_cases h : y ≤ T <;> by_cases hpos : 0 < y <;> simp [weightFn,windowFn,jet,initial,hn,h,hpos,
      mem_Ioc,mem_Iic,mem_Ioi]

/-- Strong convergence of the truncated concrete k-th jet at each window,
along every positive normal Abel approach. -/
theorem truncate_jet_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T ν : ℝ) (k : ℕ) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (hz : Tendsto d l (𝓝 0))
    (h₂ : ∀ i, MemLp (jet k ν (d i)) 2 volume) :
    Tendsto (fun i => truncate T ((h₂ i).toLp _)) l (𝓝 (windowJet T ν k)) := by
  simp_rw [truncate_jet T ν _ k (hd _)]
  exact (weight T k).continuous.continuousAt.tendsto.comp (window_converges T ν d hd hz)

end
end ArithmeticHeight.AbelPacket
