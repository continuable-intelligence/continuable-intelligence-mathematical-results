import BalancedNymanPositive.AH.JetCut

/-! # All-order long-wave approximation in original logarithmic coordinates -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set Filter FourierTransform Topology CriticalSymbols
open scoped ComplexConjugate
open PacketLocalization (LogSpace)
noncomputable section

private def monomialProfile (k : ℕ) : ℝ → ℂ := (Ioc (0:ℝ) 1).indicator (fun x : ℝ => (x:ℂ)^k)

private theorem profile_int (k : ℕ) : Integrable (monomialProfile k) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact ((show Continuous (fun x : ℝ => (x:ℂ)^k) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem profile_mem (k : ℕ) : MemLp (monomialProfile k) 2 volume := by
  refine (memLp_indicator_const (μ:=volume) (p:=2) (s:= Ioc (0:ℝ) 1) measurableSet_Ioc (1:ℝ) (Or.inr
      (by simp))).mono' ?_ ?_
  · exact ((show Continuous (fun x : ℝ => (x:ℂ)^k) by fun_prop).measurable.indicator
      measurableSet_Ioc).aestronglyMeasurable
  · apply ae_of_all; intro x
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simp [monomialProfile,hx,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1,pow_le_one₀
        hx.1.le hx.2]
    · simp [monomialProfile,hx]

private theorem jetWindow_wave (T ν : ℝ) (k : ℕ) (hT : 0 < T) :
    jetWindow T ν k =
      (PacketLocalization.wave_memLp ν T hT (monomialProfile k) (profile_int k) (profile_mem
          k)).toLp _ := by
  apply Lp.ext
  filter_upwards [jetWindow_rep T ν k,
    (PacketLocalization.wave_memLp ν T hT (monomialProfile k) (profile_int k) (profile_mem
        k)).coeFn_toLp] with y hw hv
  rw [hw,hv]
  have hy : y/T ∈ Ioc (0:ℝ) 1 ↔ y ∈ Ioc (0:ℝ) T := by
    simp [mem_Ioc,div_pos_iff_of_pos_right hT,div_le_one hT]
  by_cases h : y ∈ Ioc (0:ℝ) T
  · simp only [PacketLocalization.wave,monomialProfile,indicator_of_mem h,indicator_of_mem
      (hy.mpr h),Complex.ofReal_div]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · simp [PacketLocalization.wave,monomialProfile,h,mt hy.mp h]

private theorem norm_jetWindow (T ν : ℝ) (k : ℕ) (hT : 0 < T) :
    ‖jetWindow T ν k‖ ≤ Real.sqrt T := by
  have hE : ‖jetWindow T ν k‖^2 ≤ T := by
    rw [FourierBridge.L2_norm_sq_eq_integral]
    calc _ ≤ ∫ y : ℝ, (Ioc (0:ℝ) T).indicator (fun _ => (1:ℝ)) y := by
                apply integral_mono_ae
                · exact (memLp_two_iff_integrable_sq_norm (Lp.memLp _).1).mp (Lp.memLp _)
                · exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const
                    (by simp))
                · filter_upwards [jetWindow_rep T ν k] with y hy
                  rw [hy]
                  by_cases hi : y ∈ Ioc (0:ℝ) T
                  · simp only [indicator_of_mem hi,norm_mul,norm_exp,Complex.norm_pow,norm_div,
                      Complex.norm_real,
                      Real.norm_eq_abs,abs_of_pos hi.1,abs_of_pos hT]
                    have hp : 0 ≤ y/T := div_nonneg hi.1.le hT.le
                    have hl : y/T ≤ 1 := (div_le_one hT).mpr hi.2
                    have he : (↑(2*Real.pi*ν)*I*(y:ℂ)).re = 0 := by simp [mul_re]
                    rw [he,Real.exp_zero,mul_one]
                    exact pow_le_one₀ (pow_nonneg hp _) (pow_le_one₀ hp hl)
                  · simp [hi]
         _ = T := by simp [integral_indicator measurableSet_Ioc, hT.le]
  exact (Real.le_sqrt (norm_nonneg _) hT.le).mpr hE

def diagonalCoeff (ν : ℝ) (k j : ℕ) : ℂ :=
  (k.factorial:ℂ)* (JetRemainder.coefficient ν j*(-I)^j/((k-j).factorial:ℂ))

theorem scaled_expansion (T ν : ℝ) (k : ℕ) (hT : T ≠ 0) :
    V (((T:ℂ)^k)⁻¹ • limitJet T ν k) =
      (∑ j ∈ Finset.range (k+1), (diagonalCoeff ν k j / (T:ℂ)^j) • jetWindow T ν (k-j)) +
        (((T:ℂ)^k)⁻¹*(k.factorial:ℂ)) • truncate T (JetRemainder.regular ν k 0) := by
  have htc : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [map_smul,V_limitJet,smul_smul,smul_add,Finset.smul_sum]
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa using hj
  unfold jetWindow
  rw [smul_smul,smul_smul]
  congr 1
  unfold diagonalCoeff
  have he : (T:ℂ)^k = (T:ℂ)^j*(T:ℂ)^(k-j) := by rw [←pow_add]; congr 1; omega
  rw [he]
  field_simp [htc]

private theorem uniform_expansion (ν : ℝ) (k : ℕ) : ∃ R ≥ 0, ∀ T : ℝ, 1 ≤ T →
    ‖V (((T:ℂ)^k)⁻¹ • limitJet T ν k) - v ν • jetWindow T ν k‖ ≤ R := by
  let D := ∑ j ∈ Finset.range k, ‖diagonalCoeff ν k (j+1)‖
  let A := ((k.factorial:ℝ)*‖JetRemainder.regular ν k 0‖)
  refine ⟨D+A, add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (by dsimp [A]; positivity),?_⟩
  intro T hT
  have hp : 0 < T := zero_lt_one.trans_le hT
  have htc : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let g := jetWindow T ν
  have h₀ : (diagonalCoeff ν k 0 / (T:ℂ)^0) • g (k-0) = v ν • g k := by
    simp [diagonalCoeff]
    congr 1
    field_simp [show (k.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k]
  have htail : ‖∑ j ∈ Finset.range k, (diagonalCoeff ν k (j+1)/(T:ℂ)^(j+1)) • g (k-(j+1))‖ ≤ D := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    have h₁ : 1 ≤ T^j := one_le_pow₀ hT
    have hpow : T ≤ T^(j+1) := by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right h₁ hp.le]
    have hsq : Real.sqrt T ≤ T := by nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg T]
    have hb : ‖g (k-(j+1))‖ ≤ T^(j+1) := (norm_jetWindow T ν _ hp).trans (hsq.trans hpow)
    calc
      _ ≤ (‖diagonalCoeff ν k (j+1)‖/T^(j+1)) * T^(j+1) := by gcongr
      _ = ‖diagonalCoeff ν k (j+1)‖ := div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')
  have hr : ‖(((T:ℂ)^k)⁻¹*(k.factorial:ℂ)) • truncate T (JetRemainder.regular ν k 0)‖ ≤ A := by
    rw [norm_smul,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
        Complex.norm_natCast]
    have ht : (T^k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT)
    dsimp [A]
    gcongr
    · simpa only [one_mul] using (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ)
        k.factorial))
    · exact truncate_norm T _
  rw [scaled_expansion T ν k hp.ne',Finset.sum_range_succ']
  change ‖(_ + (diagonalCoeff ν k 0 / (T:ℂ)^0) • g (k-0)) + _ - _‖ ≤ _
  rw [h₀]
  change ‖(_ + v ν • g k) + _ - v ν • g k‖ ≤ _
  rw [add_right_comm _ (v ν • g k),add_sub_cancel_right]
  exact (norm_add_le _ _).trans (add_le_add htail hr)

/-- The normalized packet which is measured against the original target. -/
def projectedJet (T ν : ℝ) (k : ℕ) : LogSpace :=
  star (w ν) • W (((T:ℂ)^k)⁻¹ • limitJet T ν k)


/-- NBS17 for all orders: normalized squared Hilbert error tends to zero on the
same original-coordinate packets as the annihilation and target theorems. -/
theorem projectedJet_wave (ν : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ‖projectedJet T ν k - jetWindow T ν k‖^2 < ε*T := by
  obtain ⟨R,_,hR⟩ := uniform_expansion ν k
  have hd : 0 < ε/16 := by positivity
  have hv := PacketLocalization.physical_packet_localizes (monomialProfile k) (profile_int k)
      (profile_mem k)
    v v_continuous.measurable ν v_continuous.continuousAt 1 (fun ξ => (v_norm ξ).le) _ hd
  have hw := w_localizes (monomialProfile k) (profile_int k) (profile_mem k) ν _ hd
  filter_upwards [hv,hw,eventually_ge_atTop (1:ℝ),eventually_gt_atTop (16*R^2/ε)] with T vT wT hT
      hbound
  have hp : 0 < T := zero_lt_one.trans_le hT
  let g := jetWindow T ν k
  let Y := ((T:ℂ)^k)⁻¹ • limitJet T ν k
  have hG : g = _ := jetWindow_wave T ν k hp
  have hV : ‖V g-v ν • g‖^2 < ε/16*T := by rw [hG,V_apply]; exact vT hp
  have hW : ‖W g-w ν • g‖^2 < ε/16*T := by rw [hG,W_apply]; exact wT hp
  have hy : ‖Y-g‖ ≤ R+‖V g-v ν • g‖ := by
    rw [←V.norm_map (Y-g),V.map_sub]
    calc
      _ ≤ ‖V Y-v ν • g‖+‖v ν • g-V g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [norm_sub_rev (v ν • g)]; exact add_le_add_left (hR T hT) _
  have hwy : ‖W Y-w ν • g‖ ≤ R+‖V g-v ν • g‖ + ‖W g-w ν • g‖ := by
    calc
      _ ≤ ‖W Y-W g‖ + ‖W g-w ν • g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [←W.map_sub,W.norm_map]; exact add_le_add_left hy _
  have hstar : conj (w ν)*w ν = 1 := by rw [Complex.conj_mul',w_norm]; norm_num
  have hproj : ‖projectedJet T ν k-g‖ = ‖W Y-w ν • g‖ := by
    have he : projectedJet T ν k-g = conj (w ν) • (W Y-w ν • g) := by
      rw [smul_sub,smul_smul,hstar,one_smul]; rfl
    rw [he,norm_smul,Complex.norm_conj,w_norm,one_mul]
  rw [hproj]
  have hR' := (div_lt_iff₀ hε).mp hbound
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hwy 2
  nlinarith [sq_nonneg (R-‖V g-v ν • g‖),sq_nonneg (R-‖W g-w ν • g‖),
    sq_nonneg (‖V g-v ν • g‖-‖W g-w ν • g‖)]

end
end ArithmeticHeight.AbelPacket
