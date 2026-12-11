import BalancedNymanPositive.AH.LocalCount
import BalancedNymanPositive.AH.Coefficients
import BalancedNymanPositive.AH.HardyZeros

/-! Passing from the multiplicity count in unit height bands to the squared
multiplicity sum over critical ordinates. -/
open Filter Set
open scoped ENNReal
noncomputable section
namespace ArithmeticHeight.Coefficients

def criticalPoint (t : ℝ) : ℂ := 1/2 + (t:ℂ)*Complex.I
@[simp] theorem criticalPoint_re (t : ℝ) : (criticalPoint t).re = 1/2 := by simp [criticalPoint]
@[simp] theorem criticalPoint_im (t : ℝ) : (criticalPoint t).im = t := by simp [criticalPoint]

def criticalMultiplicity (t : ℝ) : ℕ := analyticOrderNatAt riemannZeta (criticalPoint t)

/-- The spectrum in the upper half-plane is nonempty, by Hardy's theorem. -/
theorem upper_zero_exists : ∃ t : ℝ, 2 ≤ t ∧ riemannZeta (criticalPoint t) = 0 :=
  ABT.FE.Hardy.hardy_zeros_unbounded 2

private theorem band_sum {ι : Type*} {t : ι → ℝ} (ht : Function.Injective t)
    {n : ℕ} (hn : 2 ≤ n) (hband : ∀ i, (n : ℝ) ≤ t i ∧ t i ≤ n + 1) (F : Finset ι) :
    (∑ i ∈ F, (criticalMultiplicity (t i) : ℝ)) ≤ (304/3) * Real.log n := by
  let emb (i : ι) : ABT.ZeroCount.rect n := ⟨criticalPoint (t i), by
    exact ⟨by norm_num, by norm_num, by simpa using (hband i).1, by simpa using (hband i).2⟩⟩
  have hi : Function.Injective emb := by
    intro i j he
    exact ht (by simpa [emb] using congrArg (fun z : ABT.ZeroCount.rect n => z.val.im) he)
  let order (z : ABT.ZeroCount.rect n) : ℝ≥0∞ := ((analyticOrderAt riemannZeta z.val : ℕ∞) : ℝ≥0∞)
  have hver (i : ι) : (criticalMultiplicity (t i) : ℝ≥0∞) ≤ order (emb i) := by
    simpa [criticalMultiplicity, analyticOrderNatAt, emb,order] using
      ENat.toENNReal_mono (ENat.natCast_toNat_le_self (analyticOrderAt riemannZeta (criticalPoint
          (t i))))
  have hb : (∑ i ∈ F, (criticalMultiplicity (t i) : ℝ≥0∞)) ≤ ENNReal.ofReal (304/3*Real.log n) :=
    (Finset.sum_le_sum (fun i _ => hver i)).trans
      ((ENNReal.sum_le_tsum F (f := fun i => order (emb i))).trans
        ((ENNReal.tsum_comp_le_tsum_of_injective hi order).trans (ABT.ZeroCount.zc_rect_le_log
            (by exact_mod_cast hn))))
  have hlog : 0 ≤ (304/3 : ℝ)*Real.log n := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hlog).mp
  simpa [ENNReal.ofReal_sum_of_nonneg] using hb

private theorem log_square_bound (n : ℕ) (hn : 2 ≤ n) :
    ((304/3 : ℝ) * Real.log n)^2 / (n:ℝ)^2 ≤
      (4*(304/3:ℝ))^2 * (n:ℝ)^(-(3/2):ℝ) := by
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.log_natCast_le_rpow_div n (by norm_num : (0:ℝ)<1/4)
  have ht : ((304/3:ℝ) * Real.log n)^2 ≤ ((4*(304/3:ℝ)) * (n:ℝ)^(1/4:ℝ))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  apply (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), mul_div_assoc,
    ← Real.rpow_sub_natCast hx.ne']
  norm_num

set_option maxHeartbeats 700000 in
-- The dyadic summability proof expands the local zero count and the analytic multiplicities.
/-- Absolute convergence of the squared-multiplicity sum, using the actual
analytic orders of zeta. The height hypothesis admits the independent
zero-free low band. The ordinates only need to be distinct. -/
theorem squared_multiplicities_summable {ι : Type*} (t : ι → ℝ) (ht : Function.Injective t)
    (h₂ : ∀ i, 2 ≤ t i) : Summable (fun i => (criticalMultiplicity (t i) : ℝ)^2 * b (t i)) := by
  classical
  let k := fun i => ⌊t i⌋₊
  let f := fun i => (criticalMultiplicity (t i) : ℝ)^2 * b (t i)
  have hf (i : ι) : 0 ≤ f i := by dsimp [f,b]; positivity
  let B := fun n : ℕ => (4*(304/3:ℝ))^2 * (n:ℝ)^(-(3/2):ℝ)
  have hB : Summable B := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left _
  have bound (n : ℕ) (F : Finset {i // k i = n}) : ∑ i ∈ F, f i.val ≤ B n := by
    by_cases h : F.Nonempty
    · obtain ⟨i₀,_⟩ := h
      have hkn (i : {i // k i = n}) : ⌊t i.val⌋₊ = n := i.property
      have hn : 2 ≤ n := (Nat.le_floor (by exact_mod_cast h₂ i₀.val)).trans_eq (hkn i₀)
      have hb (i : {i // k i = n}) : (n:ℝ) ≤ t i.val ∧ t i.val ≤ n+1 := by
        have hl := Nat.floor_le (show 0 ≤ t i.val by linarith [h₂ i.val])
        have hu := (Nat.lt_floor_add_one (t i.val)).le
        rw [hkn i] at hl hu
        exact ⟨hl,hu⟩
      have hm := band_sum (ht.comp Subtype.val_injective) hn hb F
      have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := F)
        (f := fun i : {i // k i = n} => (criticalMultiplicity (t i.val):ℝ)) (fun _ _ =>
            by positivity)
      calc
        _ ≤ ∑ i ∈ F, (criticalMultiplicity (t i.val):ℝ)^2 / (n:ℝ)^2 := by
          apply Finset.sum_le_sum
          intro i _
          change _ * (1 / (1/4+(t i.val)^2)) ≤ _
          rw [← div_eq_mul_one_div]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith [sq_nonneg (t i.val - n), mul_nonneg (sub_nonneg.mpr (hb i).1)
              (Nat.cast_nonneg (α:=ℝ) n)]
        _ ≤ ((304/3:ℝ)*Real.log n)^2 / (n:ℝ)^2 := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right (hsq.trans (pow_le_pow_left₀
              (by positivity) hm _)) (sq_nonneg _)
        _ ≤ B n := log_square_bound n hn
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
      dsimp [B]; positivity
  have ha (n : ℕ) : Summable (fun i : {i // k i = n} => f i.val) :=
    summable_of_sum_le (fun i => hf i.val) (bound n)
  let g : (Σ n : ℕ, {i : ι // k i = n}) → ℝ := fun i => f i.2.val
  have hsum : Summable (fun n : ℕ => ∑' i : {i : ι // k i = n}, f i.val) :=
    hB.of_nonneg_of_le (fun _ => tsum_nonneg fun i => hf i.val)
      (fun n => (ha n).tsum_le_of_sum_le (bound n))
  have hg : Summable g := (summable_sigma_of_nonneg (f := g) (fun i => hf i.2.val)).mpr ⟨ha,hsum⟩
  exact (Equiv.sigmaFiberEquiv k).summable_iff.mp (show Summable (f ∘ Equiv.sigmaFiberEquiv k)
      from hg)

end ArithmeticHeight.Coefficients
