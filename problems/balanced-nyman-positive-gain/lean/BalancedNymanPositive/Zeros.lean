import BalancedNymanPositive.Statement
import BalancedNymanPositive.AH.SquaredMultiplicity
import BalancedNymanPositive.AH.LowZero

/-!
# The zero sums of the statement

* `summable_mb`: `sum m^2 b` converges (the copied band count `squared_multiplicities_summable`,
  with the low-band exclusion `zeta_ne_zero_of_small_critical_ordinate` giving `tau > 2`);
* `multiplicity_pos`, `multiplicity_le_order`: every upper critical zero has finite positive order;
* `exists_zero`: one upper critical zero exists (Hardy's theorem, copied `upper_zero_exists`);
* `quarticQ_pos`, `quarticQ_le`: `0 < Q <= S^2/4`;
* `gain_strict`: `2Q < 4 Q S^2/(2S^2 - Q)`.
-/

set_option autoImplicit false

namespace BalancedNymanPositive
open Complex

theorem point_im (j : UpperCriticalZero) :
    ArithmeticHeight.Coefficients.criticalPoint j.val.im = j.val :=
  Complex.ext (by simp [j.property.2.1]) (by simp)

theorem im_gt_two (j : UpperCriticalZero) : 2 < j.val.im := by
  by_contra! h
  apply ArithmeticHeight.LowZero.zeta_ne_zero_of_small_critical_ordinate j.property.2.1 _
    j.property.1
  rwa [abs_of_pos j.property.2.2]

theorem im_injective : Function.Injective (fun j : UpperCriticalZero => j.val.im) := by
  intro i j h
  exact Subtype.ext (Complex.ext (i.property.2.1.trans j.property.2.1.symm) h)

theorem b_pos (j : UpperCriticalZero) : 0 < b j := by unfold b; positivity

theorem b_le (j : UpperCriticalZero) : b j ≤ 4 := by
  unfold b
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg j.val.im]

/-- Conjunct 1. -/
theorem summable_mb : Summable (fun j : UpperCriticalZero => (multiplicity j : ℝ) ^ 2 * b j) := by
  have h := ArithmeticHeight.Coefficients.squared_multiplicities_summable
    (fun j : UpperCriticalZero => j.val.im) im_injective (fun j => (im_gt_two j).le)
  simp only [ArithmeticHeight.Coefficients.criticalMultiplicity, point_im] at h
  exact h

private theorem ne_one (j : UpperCriticalZero) : j.val ∈ ({1}ᶜ : Set ℂ) := by
  intro h
  have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
  rw [j.property.2.1] at this
  norm_num at this

theorem order_ne_top (j : UpperCriticalZero) : analyticOrderAt riemannZeta j.val ≠ ⊤ := by
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  have h2 : (2:ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hz2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have ho2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    rw [(ABT.ZeroCount.analyticOnNhd_zeta 2 h2).analyticOrderAt_eq_zero.mpr hz2]
    exact ENat.zero_ne_top
  exact ABT.ZeroCount.analyticOnNhd_zeta.analyticOrderAt_ne_top_of_isPreconnected hU h2
    (ne_one j) ho2

theorem multiplicity_pos (j : UpperCriticalZero) : 0 < multiplicity j := by
  have h0 : analyticOrderAt riemannZeta j.val ≠ 0 :=
    (ABT.ZeroCount.analyticOnNhd_zeta j.val (ne_one j)).analyticOrderAt_ne_zero.mpr j.property.1
  apply Nat.pos_of_ne_zero
  intro h
  rcases ENat.toNat_eq_zero.mp h with h' | h'
  · exact h0 h'
  · exact order_ne_top j h'

theorem multiplicity_le_order (j : UpperCriticalZero) :
    ((multiplicity j : ℕ) : ℕ∞) ≤ analyticOrderAt riemannZeta j.val := by
  unfold multiplicity analyticOrderNatAt
  exact ENat.natCast_toNat_le_self _

theorem exists_zero : Nonempty UpperCriticalZero := by
  obtain ⟨t, ht, hz⟩ := ArithmeticHeight.Coefficients.upper_zero_exists
  refine ⟨⟨ArithmeticHeight.Coefficients.criticalPoint t, hz, by simp, ?_⟩⟩
  simp only [ArithmeticHeight.Coefficients.criticalPoint_im]
  linarith

theorem term_nonneg (j : UpperCriticalZero) : 0 ≤ (multiplicity j : ℝ) ^ 2 * b j :=
  mul_nonneg (sq_nonneg _) (b_pos j).le

theorem summable_mb2 :
    Summable (fun j : UpperCriticalZero => (multiplicity j : ℝ) ^ 2 * b j ^ 2) := by
  refine (summable_mb.mul_left 4).of_nonneg_of_le
    (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun j => ?_)
  have h := b_le j
  have hb := b_pos j
  have hm : (0:ℝ) ≤ (multiplicity j : ℝ) ^ 2 := sq_nonneg _
  calc (multiplicity j : ℝ) ^ 2 * b j ^ 2 = ((multiplicity j : ℝ) ^ 2 * b j) * b j := by ring
    _ ≤ ((multiplicity j : ℝ) ^ 2 * b j) * 4 :=
      mul_le_mul_of_nonneg_left h (mul_nonneg hm hb.le)
    _ = 4 * ((multiplicity j : ℝ) ^ 2 * b j) := by ring

/-- The sum `M = sum m^2 b = S/2`. -/
noncomputable def massM : ℝ := ∑' j : UpperCriticalZero, (multiplicity j : ℝ) ^ 2 * b j

theorem burnolS_eq : burnolS = 2 * massM := rfl

theorem quarticQ_pos : 0 < quarticQ := by
  obtain ⟨j⟩ := exists_zero
  have hm : (0:ℝ) < (multiplicity j : ℝ) := by exact_mod_cast multiplicity_pos j
  exact summable_mb2.tsum_pos (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _)) j
    (mul_pos (pow_pos hm 2) (pow_pos (b_pos j) 2))

theorem term_le_massM (j : UpperCriticalZero) : (multiplicity j : ℝ) ^ 2 * b j ≤ massM :=
  summable_mb.le_tsum j (fun i _ => term_nonneg i)

theorem massM_pos : 0 < massM := by
  obtain ⟨j⟩ := exists_zero
  have hm : (0:ℝ) < (multiplicity j : ℝ) := by exact_mod_cast multiplicity_pos j
  exact lt_of_lt_of_le (mul_pos (pow_pos hm 2) (b_pos j)) (term_le_massM j)

theorem b_le_massM (j : UpperCriticalZero) : b j ≤ massM := by
  have hm : (1:ℝ) ≤ (multiplicity j : ℝ) := by exact_mod_cast multiplicity_pos j
  refine le_trans ?_ (term_le_massM j)
  have hb := b_pos j
  have h1 : (1:ℝ) ≤ (multiplicity j : ℝ) ^ 2 := one_le_pow₀ hm
  calc b j = 1 * b j := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hb.le

/-- `Q <= M^2 = S^2/4`. -/
theorem quarticQ_le : quarticQ ≤ massM ^ 2 := by
  unfold quarticQ
  have h : ∀ j : UpperCriticalZero,
      (multiplicity j : ℝ) ^ 2 * b j ^ 2 ≤ ((multiplicity j : ℝ) ^ 2 * b j) * massM := by
    intro j
    have := b_le_massM j
    have hm : 0 ≤ (multiplicity j : ℝ) ^ 2 * b j := term_nonneg j
    calc (multiplicity j : ℝ) ^ 2 * b j ^ 2 = ((multiplicity j : ℝ) ^ 2 * b j) * b j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hm
  calc ∑' j, (multiplicity j : ℝ) ^ 2 * b j ^ 2
      ≤ ∑' j, ((multiplicity j : ℝ) ^ 2 * b j) * massM :=
        summable_mb2.tsum_le_tsum h (summable_mb.mul_right _)
    _ = massM ^ 2 := by rw [tsum_mul_right]; unfold massM; ring

/-- Conjunct 4. -/
theorem gain_strict : unrestrictedConstant < positiveGainConstant := by
  unfold unrestrictedConstant positiveGainConstant
  rw [burnolS_eq]
  have hQ := quarticQ_pos
  have hM := massM_pos
  have hle := quarticQ_le
  have hd : 0 < 2 * (2 * massM) ^ 2 - quarticQ := by nlinarith
  rw [lt_div_iff₀ hd]
  nlinarith [mul_pos hQ hQ]

end BalancedNymanPositive
