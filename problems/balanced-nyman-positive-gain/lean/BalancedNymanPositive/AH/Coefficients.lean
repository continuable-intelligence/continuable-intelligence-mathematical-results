import Mathlib

/-! Arithmetic of the lower coefficients in NBP12 and NBP14. -/
namespace ArithmeticHeight.Coefficients

/-- The reciprocal squared modulus of `1/2 + I*t`. -/
noncomputable def b (t : ℝ) : ℝ := 1 / (1 / 4 + t ^ 2)

/-- Multiplicity-weighted signed lower coefficient, counting both conjugates. -/
noncomputable def S {ι : Type*} (τ : ι → ℝ) (m : ι → ℕ) : ℝ :=
  2 * ∑' j, (m j : ℝ) ^ 2 * b (τ j)

/-- Quartic correction, counting positive ordinates once. -/
noncomputable def Q {ι : Type*} (τ : ι → ℝ) (m : ι → ℕ) : ℝ :=
  ∑' j, (m j : ℝ) ^ 2 * b (τ j) ^ 2

private theorem b_pos (t : ℝ) : 0 < b t := by unfold b; positivity

private theorem b_lt {t : ℝ} (ht : 1 < t) : b t < 4 / 5 := by
  unfold b
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t - 1)]

private theorem term_identity (t w : ℝ) :
    4 * w ^ 2 * t ^ 2 * b t ^ 2 = 4 * (w ^ 2 * b t) - w ^ 2 * b t ^ 2 := by
  unfold b
  field_simp [show 1 / 4 + t ^ 2 ≠ (0 : ℝ) by positivity]
  ring

/-- Exhaust the odd-inversion coefficient and compare it strictly with the signed one.
The index set may carry arbitrary additive relations and multiplicities. The strict
inequality uses the existence of one index and the strip `1 < τ`. -/
theorem odd_coefficient {ι : Type*} (τ : ι → ℝ) (m : ι → ℕ) (j₀ : ι)
    (hτ : ∀ j, 1 < τ j) (hm : ∀ j, 0 < m j)
    (hs : Summable fun j ↦ (m j : ℝ) ^ 2 * b (τ j)) :
    (∑' j, 4 * (m j : ℝ) ^ 2 * τ j ^ 2 * b (τ j) ^ 2) = 2 * S τ m - Q τ m ∧
      8 / 5 * S τ m < 2 * S τ m - Q τ m ∧ S τ m < 8 / 5 * S τ m := by
  have hw (j : ι) : 0 < (m j : ℝ) ^ 2 * b (τ j) := by
    have h : (0 : ℝ) < m j := by exact_mod_cast hm j
    exact mul_pos (sq_pos_of_pos h) (b_pos _)
  have hterm (j : ι) : (m j : ℝ) ^ 2 * b (τ j) ^ 2 < 4 / 5 * ((m j : ℝ) ^ 2 * b (τ j)) := by
    simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      mul_lt_mul_of_pos_left (b_lt (hτ j)) (hw j)
  have hq : Summable fun j ↦ (m j : ℝ) ^ 2 * b (τ j) ^ 2 :=
    (hs.mul_left (4 / 5 : ℝ)).of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ (hterm j).le)
  have hlt := Summable.tsum_lt_tsum (fun j ↦ (hterm j).le) (hterm j₀) hq (hs.mul_left (4 / 5 : ℝ))
  rw [tsum_mul_left] at hlt
  have hpos := hs.tsum_pos (fun j ↦ (hw j).le) j₀ (hw j₀)
  unfold S Q
  refine ⟨?_, by linarith, by linarith⟩
  simp_rw [term_identity]
  rw [(hs.mul_left 4).tsum_sub hq, tsum_mul_left]
  ring

/-- Pass from the finite odd-inversion tests for a common (possibly infinite)
coefficient to the multiplicity-squared series on the same ordinate set. -/
theorem exhaust_finite {ι : Type*} (τ : ι → ℝ) (m : ι → ℕ) (j₀ : ι)
    (hτ : ∀ j, 1 < τ j) (hm : ∀ j, 0 < m j)
    (hs : Summable fun j ↦ (m j : ℝ) ^ 2 * b (τ j)) (L : ENNReal)
    (hfinite : ∀ F : Finset ι,
      ENNReal.ofReal (∑ j ∈ F, 4 * (m j : ℝ)^2 * τ j ^ 2 * b (τ j)^2) ≤ L) :
    ENNReal.ofReal (2 * S τ m - Q τ m) ≤ L := by
  let f := fun j ↦ 4 * (m j : ℝ)^2 * τ j ^ 2 * b (τ j)^2
  have hf (j : ι) : 0 ≤ f j := by dsimp [f]; positivity
  have hsup : Summable f := by
    refine (hs.mul_left 4).of_nonneg_of_le hf fun j ↦ ?_
    change 4 * (m j : ℝ)^2 * τ j^2 * b (τ j)^2 ≤ 4 * ((m j : ℝ)^2 * b (τ j))
    rw [term_identity]
    exact sub_le_self _ (by positivity)
  rw [← (odd_coefficient τ m j₀ hτ hm hs).1]
  change ENNReal.ofReal (∑' j, f j) ≤ L
  rw [ENNReal.ofReal_tsum_of_nonneg hf hsup, ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun F ↦ (ENNReal.ofReal_sum_of_nonneg (s := F) (fun j _ ↦ hf j)) ▸ hfinite F

/-- Once all zeros are critical, counting multiplicities linearly is a valid
lower certificate because the summands `4τ² b²` are nonnegative. -/
theorem linear_multiplicity_lower {ι : Type*} (τ : ι → ℝ) (m : ι → ℕ) (j₀ : ι)
    (hτ : ∀ j, 1 < τ j) (hm : ∀ j, 0 < m j)
    (hs : Summable fun j ↦ (m j : ℝ) ^ 2 * b (τ j)) :
    2 * (2 * ∑' j, (m j : ℝ) * b (τ j)) - (2 * ∑' j, (m j : ℝ) * b (τ j)^2) / 2 ≤
      2 * S τ m - Q τ m := by
  have hmle (j : ι) : (m j : ℝ) ≤ (m j : ℝ)^2 := by
    have h : (1 : ℝ) ≤ m j := by exact_mod_cast hm j
    nlinarith [mul_nonneg (show 0 ≤ (m j : ℝ) by positivity) (sub_nonneg.mpr h)]
  have hl := hs.of_nonneg_of_le (g := fun j ↦ (m j : ℝ) * b (τ j))
    (fun j ↦ mul_nonneg (by positivity) (b_pos _).le)
    (fun j ↦ mul_le_mul_of_nonneg_right (hmle j) (b_pos _).le)
  have hl₂ : Summable fun j ↦ (m j : ℝ) * b (τ j)^2 := by
    refine hl.of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (b_pos (τ j)).le (show 0 ≤ 1 - b (τ j) by linarith [b_lt (hτ j)])]
  have term (j : ι) : 4 * (m j : ℝ) * τ j^2 * b (τ j)^2 =
      4 * ((m j : ℝ) * b (τ j)) - (m j : ℝ) * b (τ j)^2 := by
    unfold b; field_simp [show 1 / 4 + τ j ^ 2 ≠ (0 : ℝ) by positivity]; ring
  have hs₂ : Summable fun j ↦ 4 * (m j : ℝ)^2 * τ j^2 * b (τ j)^2 := by
    refine (hs.mul_left 4).of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
    rw [term_identity]; exact sub_le_self _ (by positivity)
  have hsource : Summable fun j ↦ 4 * (m j : ℝ) * τ j^2 * b (τ j)^2 := by
    simp_rw [term]; exact (hl.mul_left 4).sub hl₂
  have hbound := hsource.tsum_le_tsum (g := fun j ↦ 4 * (m j : ℝ)^2 * τ j^2 * b (τ j)^2)
    (fun j ↦ by gcongr; exact hmle j) hs₂
  simp_rw [term] at hbound
  rw [(hl.mul_left 4).tsum_sub hl₂, tsum_mul_left, (odd_coefficient τ m j₀ hτ hm hs).1] at hbound
  linarith

/-- The closed form in NBP14, using the Laurent convention `-γ₁` at first order. -/
noncomputable def inversionConstant (γ γ₁ : ℝ) : ℝ :=
  1 + γ - γ ^ 2 - 2 * γ₁ - Real.log (4 * Real.pi) + Real.pi ^ 2 / 8

theorem closed_form (γ γ₁ : ℝ) :
    2 * (2 + γ - Real.log (4 * Real.pi)) -
        (6 + 2 * γ + 2 * γ ^ 2 + 4 * γ₁ - 2 * Real.log (4 * Real.pi) - Real.pi ^ 2 / 4) / 2 =
      inversionConstant γ γ₁ := by unfold inversionConstant; ring

/-- Direct transcendentally certified upper bound on the logarithm in NBP14. -/
theorem log_four_pi_upper : Real.log (4 * Real.pi) < 2.531024247 := by
  apply (Real.log_lt_iff_lt_exp (by positivity)).2
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2.531024247) 24)
  calc
    4 * Real.pi < 4 * 3.14159265358979323847 := by linarith [Real.pi_lt_d20]
    _ < _ := by norm_num [Finset.sum_range_succ, Nat.factorial_succ]

open Filter Topology

private theorem corrected_step (x : ℝ) (hx : 0 < x) :
    (x+1)⁻¹ - 1 / (2*(x+1)) + 1 / (12*(x+1)^2) + 1 / (2*x) - 1 / (12*x^2) ≤
      Real.log (x+1) - Real.log x := by
  let y := 1 / (2*x+1)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y < 1 := by dsimp [y]; rw [div_lt_one (by positivity)]; linarith
  have hl := Real.sum_range_le_log_div hy hy' 2
  norm_num [Finset.sum_range_succ] at hl
  have hr : (1+y)/(1-y) = (x+1)/x := by
    dsimp [y]; field_simp; ring
  rw [hr, Real.log_div (by positivity) hx.ne'] at hl
  have hr' : (x+1)⁻¹ - 1 / (2*(x+1)) + 1 / (12*(x+1)^2) + 1 / (2*x) - 1 / (12*x^2) ≤
      2 * (y + y^3/3) := by
    dsimp [y]
    field_simp
    ring_nf
    nlinarith [sq_nonneg x]
  linarith

private noncomputable def upperEuler (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - 1 / (2*n) + 1 / (12*(n:ℝ)^2)

private theorem upperEuler_step (n : ℕ) (hn : 0 < n) : upperEuler (n+1) ≤ upperEuler n := by
  have h := corrected_step (n : ℝ) (by exact_mod_cast hn)
  unfold upperEuler
  rw [harmonic_succ]
  push_cast
  linarith

/-- A two-term Euler correction makes a sixty-four-term harmonic sum sufficient. -/
theorem euler_upper : Real.eulerMascheroniConstant ≤ 0.57721567 := by
  have inv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto upperEuler atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h₁ := inv_lim.const_mul (1/2 : ℝ)
    have h₂ := (inv_lim.pow 2).const_mul (1/12 : ℝ)
    have hl := (Real.tendsto_harmonic_sub_log.sub h₁).add h₂
    unfold upperEuler
    simpa only [one_div, mul_inv_rev, inv_pow, mul_comm, mul_zero, zero_mul, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, add_zero] using hl
  have hanti : Antitone (fun n : ℕ ↦ upperEuler (n+1)) :=
    antitone_nat_of_succ_le fun n ↦ upperEuler_step _ (by omega)
  have hγ : Real.eulerMascheroniConstant ≤ upperEuler 64 := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 64] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact hanti (a := 63) (by omega)
  refine hγ.trans ?_
  have hl : Real.log 64 = 6 * Real.log 2 := by
    norm_cast; convert Real.log_pow (2 : ℝ) 6 using 1 <;> norm_num
  unfold upperEuler
  norm_num [hl, harmonic, Finset.sum_range_succ]
  linarith [Real.log_two_gt_d9]

/-- Outward-rounded interval evaluation after supplying the first Stieltjes enclosure. -/
private theorem decimal_of_upper (γ₁ : ℝ) (hs : γ₁ ≤ -0.072815830) :
    0.0923457 < inversionConstant Real.eulerMascheroniConstant γ₁ := by
  have he := euler_upper
  have he' := Real.one_half_lt_eulerMascheroniConstant
  have hg : 0.57721567 - 0.57721567 ^ 2 ≤
      Real.eulerMascheroniConstant - Real.eulerMascheroniConstant ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ Real.eulerMascheroniConstant + 0.57721567 - 1 by linarith)]
  have hp : (3.14159265358979323846 : ℝ)^2 ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le _
  unfold inversionConstant
  linarith [log_four_pi_upper]

/-- First Stieltjes constant in the Laurent convention of the manuscript. -/
noncomputable def firstStieltjes : ℝ := -(deriv riemannZeta₀ 1).re

private theorem cells_identity {s : ℝ} (hs : 1 < s) :
    (riemannZeta₀ s).re = 1 - s * ZetaAsymptotics.termTSum s := by
  have hc : (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s : ℝ) = (riemannZeta s).re := by
    have h : riemannZeta s = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), Complex.ofReal_tsum]
      apply tsum_congr; intro n
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
      norm_cast
    exact (congrArg Complex.re h).symm
  have hn : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  rw [riemannZeta₀, if_neg hn]
  have hreal : (s : ℂ) - 1 = ((s-1 : ℝ) : ℂ) := by simp
  rw [hreal, ← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re, ← hc, ← one_div]
  exact ZetaAsymptotics.zeta_limit_aux1 hs

/-- The first Stieltjes constant is the right derivative of a sum of ordinary
integrals over the positive unit intervals (the functions `ZetaAsymptotics.term`). -/
theorem firstStieltjes_cell_derivative : HasDerivWithinAt (fun s : ℝ ↦ s *
    ZetaAsymptotics.termTSum s)
    firstStieltjes (Set.Ioi 1) 1 := by
  unfold firstStieltjes
  have h := ((differentiable_riemannZeta₀ (1 : ℂ)).hasDerivAt.real_of_complex (z := (1 :
      ℝ))).const_sub (1 : ℝ)
  apply h.hasDerivWithinAt.congr
  · intro s hs
    rw [cells_identity hs]; ring
  · rw [Complex.ofReal_one, riemannZeta₀_one, Complex.ofReal_re]
    simpa [ZetaAsymptotics.termTSum] using ZetaAsymptotics.term_tsum_one.tsum_eq

/-- Conversion of the one remaining analytic numerical input to the strict decimal. -/
theorem decimal_of_firstStieltjes (h : firstStieltjes ≤ -0.072815830) :
    0.0923457 < inversionConstant Real.eulerMascheroniConstant firstStieltjes :=
  decimal_of_upper _ h

end ArithmeticHeight.Coefficients
