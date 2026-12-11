import BalancedNymanPositive.AH.ZetaContinuation

/-! # An explicit zero-free segment of the critical line

On each integer cell the centered fractional part has a primitive vanishing at both ends
and bounded by 1/8. A second integration by parts in the Euler continuation formula
excludes small critical ordinates. -/
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace ArithmeticHeight.LowZero
open ArithmeticHeight.ZetaContinuation ArithmeticHeight.Jensen

private def centered (s : ℂ) (x : ℝ) : ℂ :=
  (((Int.fract x : ℝ) : ℂ) - 1/2) * (x : ℂ)^(-(s+1))

private theorem exponent_lt {s : ℂ} (hs : s.re = 1 / 2) : (-(s+1)).re < -1 := by
  simp [hs]

private theorem integrable_centered {s : ℂ} (hs : s.re = 1 / 2) :
    IntegrableOn (centered s) (Ioi 1) := by
  have h₁ := integrableOn_fract_mul (show 0 < s.re by rw [hs]; norm_num)
  have h₂ := (integrableOn_Ioi_cpow_of_lt (exponent_lt hs) (zero_lt_one' ℝ)).const_mul (1/2:ℂ)
  convert h₁.sub h₂ using 1
  funext x
  simp only [centered,Pi.sub_apply,sub_mul]

private theorem cell {s : ℂ} (hs : s.re = 1 / 2) (n : ℕ) (hn : 0 < n) :
    ‖∫ x in (n:ℝ)..((n:ℝ)+1), centered s x‖ ≤
      (‖s+1‖/8) * ∫ x in (n:ℝ)..((n:ℝ)+1), x^(-(5/2):ℝ) := by
  let a : ℝ := n
  let b := a+1
  let r := -(s+1)
  let u := fun x : ℝ => (x:ℂ)^r
  let v := fun x : ℝ => (((x:ℂ)-(a:ℂ))*((x:ℂ)-(a:ℂ)-1))/2
  let v' := fun x : ℝ => (x:ℂ) - (a:ℂ) - 1/2
  let u' := fun x : ℝ => r * (x:ℂ)^(r-1)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hn
  have hab : a ≤ b := by dsimp [b]; linarith
  have hr : r ≠ 0 := by
    intro h
    have hv := congrArg Complex.re h
    simp [r,hs] at hv
    norm_num at hv
  have huc (z : ℂ) : ContinuousOn (fun x : ℝ => (x:ℂ)^z) [[a,b]] := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (Complex.continuousAt_ofReal_cpow_const x z (Or.inr (ha.trans_le
        hx.1).ne')).continuousWithinAt
  have hvc : Continuous v := by dsimp [v]; fun_prop
  have hv'c : Continuous v' := by dsimp [v']; fun_prop
  have hup : IntervalIntegrable u' volume a b :=
    (continuousOn_const.mul (huc (r-1))).intervalIntegrable
  have huv := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := u) (v := v)
    (u' := u') (v' := v') (huc r) hvc.continuousOn
    (fun x hx => hasDerivAt_ofReal_cpow_const (ne_of_gt (by
      rw [min_eq_left hab,max_eq_right hab] at hx
      exact ha.trans hx.1)) hr)
    (fun x _ => by
      have hd : HasDerivAt (fun y : ℝ => (y:ℂ)-(a:ℂ)) 1 x :=
        (Complex.ofRealCLM.hasDerivAt.sub_const (a:ℂ))
      convert (hd.mul (hd.sub_const (1:ℂ))).div_const (2:ℂ) using 1 <;> (dsimp [v,v'] <;> ring))
    hup (hv'c.intervalIntegrable a b)
  have hva : v a = 0 := by simp [v]
  have hvb : v b = 0 := by simp [v,b]
  rw [hva,hvb,mul_zero,mul_zero,sub_zero,zero_sub] at huv
  have hsub : (∫ x in a..b, centered s x) = ∫ x in a..b, u x*v' x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne b] with x hxb hx
    rw [uIoc_of_le hab] at hx
    have hx' : x < b := lt_of_le_of_ne hx.2 hxb
    have hf : ⌊x⌋ = (n:ℤ) := Int.floor_eq_iff.mpr (by
      push_cast
      exact ⟨hx.1.le,hx'⟩)
    simp only [centered,u,r,v',Int.fract]
    rw [hf]
    push_cast
    dsimp [a]
    ring
  change ‖∫ x in a..b, centered s x‖ ≤ _ * ∫ x in a..b, _
  rw [hsub,huv,norm_neg,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le
  · apply Integrable.const_mul
    apply (integrableOn_Ioi_rpow_of_lt (a := -(5/2:ℝ)) (by norm_num) (zero_lt_one' ℝ)).mono_set
    intro x hx
    have : (1:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (show 1 ≤ n from hn)
    exact this.trans_lt hx.1
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    refine .of_forall fun x hx => ?_
    have hx0 := ha.trans hx.1
    have hpoly : |(x-a)*(x-a-1)/2| ≤ (1/8:ℝ) := by
      have h₁ := hx.1.le
      have h₂ : x ≤ a+1 := hx.2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x-a-1/2),mul_nonneg (sub_nonneg.mpr h₁)
          (sub_nonneg.mpr h₂)]
    have hvx : ‖v x‖ ≤ (1/8:ℝ) := by
      convert hpoly using 1
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      dsimp [v]
      push_cast
      ring
    have hpow : (r-1).re = -(5/2:ℝ) := by dsimp [r]; simp [hs]; norm_num
    dsimp [u']
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0,hpow]
    calc
      ‖r‖ * x ^ (-(5/2):ℝ) * ‖v x‖ ≤ ‖r‖ * x ^ (-(5/2):ℝ) * (1/8) :=
        mul_le_mul_of_nonneg_left hvx (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _))
      _ = _ := by dsimp [r]; rw [norm_neg]; ring

private theorem global_bound {s : ℂ} (hs : s.re = 1 / 2) :
    ‖∫ x in Ioi (1:ℝ), centered s x‖ ≤ ‖s+1‖/12 := by
  let g := fun x : ℝ => x^(-(5/2):ℝ)
  have hf := integrable_centered hs
  have hg : IntegrableOn g (Ioi (1:ℝ)) := integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hi {F : Type} [NormedAddCommGroup F] {q : ℝ → F} (hq : IntegrableOn q (Ioi 1))
      {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hq.mono_set fun ⦃_⦄ hx =>
        ha.trans_lt (show _ ∈ Ioc a b from hx).1)
  have hsum (n : ℕ) : ‖∫ x in (1:ℝ)..((n:ℝ)+1), centered s x‖ ≤
      (‖s+1‖/8) * ∫ x in (1:ℝ)..((n:ℝ)+1), g x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h₂ : (n:ℝ)+1 ≤ ((n:ℝ)+1)+1 := by linarith
      rw [Nat.cast_succ]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi hf le_rfl h₁) (hi hf h₁ h₂),
          ← intervalIntegral.integral_add_adjacent_intervals (hi hg le_rfl h₁) (hi hg h₁ h₂),
              mul_add]
      apply (norm_add_le _ _).trans
      refine add_le_add ih ?_
      simpa [Nat.cast_succ,g] using cell hs (n+1) (by omega)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hlim := le_of_tendsto_of_tendsto'
    ((intervalIntegral_tendsto_integral_Ioi 1 hf ht).norm)
    (tendsto_const_nhds.mul (intervalIntegral_tendsto_integral_Ioi 1 hg ht)) hsum
  have hIg : (∫ x in Ioi (1:ℝ), g x) = 2/3 := by
    rw [show (∫ x in Ioi (1:ℝ), g x) = _ from integral_Ioi_rpow_of_lt (a:= -(5/2:ℝ))
        (by norm_num) zero_lt_one]
    norm_num
  rw [hIg] at hlim
  linarith

/-- An unconditional low-height exclusion obtained by cancellation between integer-cell
endpoints. -/
theorem zeta_ne_zero_of_small_critical_ordinate {s : ℂ} (hs : s.re = 1 / 2)
    (ht : |s.im| ≤ 2) : riemannZeta s ≠ 0 := by
  intro hz
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hplus : 0 < ‖s+1‖ := norm_pos_iff.mpr (by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
    norm_num at this)
  let I : ℂ := ∫ x in Ioi (1:ℝ), centered s x
  have hI : I = fracInt s - 1/(2*s) := by
    change (∫ x in Ioi (1:ℝ), _) = _
    simp only [centered, sub_mul]
    rw [integral_sub (integrableOn_fract_mul (show 0 < s.re by rw [hs]; norm_num))
        ((integrableOn_Ioi_cpow_of_lt (exponent_lt hs) (zero_lt_one' ℝ)).const_mul (1/2:ℂ)),
      integral_const_mul,integral_Ioi_cpow_of_lt (exponent_lt hs) zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    unfold fracInt
    congr 1
    rw [show -(s+1)+1 = -s by ring]
    field_simp
  have hζ := zeta1_eq (s:=s) (show 0 < s.re by rw [hs]; norm_num)
  rw [zeta1_eq_of_ne hs1, hz, mul_zero] at hζ
  have hidentity : 2*s*(s-1)*I = s+1 := by
    rw [hI]
    field_simp
    linear_combination 2*hζ
  have hmod := congrArg norm hidentity
  simp only [norm_mul] at hmod
  have hn2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [hn2] at hmod
  have hIbound : ‖I‖ ≤ ‖s+1‖/12 := global_bound hs
  have hsq : ‖s‖^2 = (1/2:ℝ)^2+s.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hs]; ring
  have hsq' : ‖s-1‖^2 = ‖s‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hs,hsq]
    norm_num
    ring
  have heq : ‖s-1‖ = ‖s‖ := by nlinarith [norm_nonneg (s-1),norm_nonneg s]
  rw [heq] at hmod
  have hbounds := abs_le.mp ht
  have hsbound : ‖s‖^2 ≤ 17/4 := by
    have aux := mul_nonneg (sub_nonneg.mpr hbounds.2) (show 0 ≤ 2+s.im by linarith [hbounds.1])
    nlinarith
  have hnorm : ‖s+1‖ ≤ 2*(17/4)*(‖s+1‖/12) := calc
    ‖s+1‖ = 2*(‖s‖^2)*‖I‖ := by rw [← hmod]; ring
    _ ≤ _ := by gcongr
  linarith

end ArithmeticHeight.LowZero
