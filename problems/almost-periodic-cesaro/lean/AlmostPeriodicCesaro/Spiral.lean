import AlmostPeriodicCesaro.Averages

set_option autoImplicit false

/-!
# The function with a spiralling mean

`per 0 = 1`, `per (k + 1) = 2 ^ (k + 10) * per k`, `om k = 2 π / per (k + 1)`,
`amp k = 1 / (k + 2)`;
`bigA t = ∑ amp k * (1 - cos (om k * t))` and its derivative
`genA t = ∑ amp k * om k * sin (om k * t)`. The mean of `exp (i bigA)` over `[0, per n]` is close to
`R n * exp (i θ n)` with `1 / 2 ≤ R n ≤ 1` and `θ n = ∑ k < n, 1 / (k + 2)`.
-/

namespace AlmostPeriodicCesaro

open Set Filter Topology MeasureTheory

/-- The periods. -/
def per : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (k + 10) * per k

/-- The frequencies. -/
noncomputable def om (k : ℕ) : ℝ := 2 * Real.pi / per (k + 1)

/-- The amplitudes. -/
noncomputable def amp (k : ℕ) : ℝ := 1 / (k + 2)

theorem per_pos (k : ℕ) : 0 < per k := by
  induction k with
  | zero => simp [per]
  | succ k ih => rw [per]; positivity

theorem per_pos' (k : ℕ) : (0 : ℝ) < per k := by exact_mod_cast per_pos k

theorem per_dvd {k n : ℕ} (h : k ≤ n) : per k ∣ per n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n _ ih => rw [per]; exact ih.mul_left _

theorem per_le {k n : ℕ} (h : k ≤ n) : (per k : ℝ) ≤ per n := by
  exact_mod_cast Nat.le_of_dvd (per_pos n) (per_dvd h)

theorem per_ge (n : ℕ) : (n : ℝ) ≤ per n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ per n := by exact_mod_cast per_pos n
    have h2 : (2 : ℝ) ≤ 2 ^ (n + 10) := by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ (n + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    rw [per]
    push_cast
    nlinarith

theorem amp_pos (k : ℕ) : 0 < amp k := by unfold amp; positivity

theorem amp_le (k : ℕ) : amp k ≤ 1 / 2 := by
  unfold amp
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem om_pos (k : ℕ) : 0 < om k := div_pos (by positivity) (per_pos' _)

/-- The summable bound `2 π / 2 ^ (k + 10)`. -/
noncomputable def ub (k : ℕ) : ℝ := 2 * Real.pi / 2 ^ (k + 10)

/-- The tails of the bound. -/
noncomputable def tl (n : ℕ) : ℝ := 4 * Real.pi / 2 ^ (n + 10)

theorem om_mul_le {k n : ℕ} (h : n ≤ k) {t : ℝ} (ht : t ≤ per n) : om k * t ≤ ub k := by
  have h1 : t ≤ per k := ht.trans (per_le h)
  have h2 := per_pos' k
  refine (mul_le_mul_of_nonneg_left h1 (om_pos k).le).trans (le_of_eq ?_)
  rw [om, ub, per]
  push_cast
  field_simp

theorem om_le (k : ℕ) : om k ≤ ub k := by
  have h := om_mul_le (Nat.zero_le k) (t := 1) (by simp [per])
  rwa [mul_one] at h

theorem hasSum_ub (n : ℕ) : HasSum (fun k => ub (k + n)) (tl n) := by
  have h := (hasSum_geometric_two).mul_left (2 * Real.pi / 2 ^ (n + 10))
  have e : tl n = 2 * Real.pi / 2 ^ (n + 10) * 2 := by rw [tl]; ring
  rw [e]
  refine h.congr_fun fun k => ?_
  rw [ub, one_div, inv_pow, show k + n + 10 = (n + 10) + k by ring, pow_add]
  field_simp

theorem summable_ub : Summable ub := (hasSum_ub 0).summable

theorem tl_pos (n : ℕ) : 0 < tl n := by unfold tl; positivity

theorem tendsto_tl : Tendsto tl atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 10)).const_mul (4 * Real.pi)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [tl, one_div, inv_pow, div_eq_mul_inv]

theorem tl_le (n : ℕ) : tl n ≤ 1 / 60 := by
  have h1 : (2 : ℝ) ^ 10 ≤ 2 ^ (n + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := Real.pi_lt_d2
  rw [tl, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Comparison of a series with a partial sum. -/
theorem abs_tsum_sub_le {f : ℕ → ℝ} {n : ℕ} {B : ℝ} (hf : Summable f)
    (h : ∀ k, n ≤ k → |f k| ≤ B * ub k) : |(∑' k, f k) - ∑ k ∈ Finset.range n, f k| ≤ B * tl n := by
  have e := hf.sum_add_tsum_nat_add n
  rw [← e, add_sub_cancel_left]
  exact tsum_of_norm_bounded (f := fun k => f (k + n)) ((hasSum_ub n).mul_left B) fun k =>
    h (k + n) (by omega)

/-- The terms of the primitive. -/
noncomputable def termA (k : ℕ) (t : ℝ) : ℝ := amp k * (1 - Real.cos (om k * t))

/-- The terms of the generator. -/
noncomputable def termG (k : ℕ) (t : ℝ) : ℝ := amp k * om k * Real.sin (om k * t)

/-- The primitive. -/
noncomputable def bigA (t : ℝ) : ℝ := ∑' k, termA k t

/-- The generator. -/
noncomputable def genA (t : ℝ) : ℝ := ∑' k, termG k t

/-- The partial sums of the primitive. -/
noncomputable def partA (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range n, termA k t

/-- The partial sums of the generator. -/
noncomputable def partG (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range n, termG k t

theorem abs_termG_le (k : ℕ) (t : ℝ) : |termG k t| ≤ 1 * ub k := by
  rw [termG, abs_mul, abs_of_pos (mul_pos (amp_pos k) (om_pos k))]
  have h1 := Real.abs_sin_le_one (om k * t)
  have h2 := amp_le k
  have h3 := amp_pos k
  have h4 := om_pos k
  have h5 := om_le k
  have h6 : amp k ≤ 1 := by linarith
  have h7 : 0 ≤ ub k := h4.le.trans h5
  calc amp k * om k * |Real.sin (om k * t)| ≤ 1 * ub k * 1 :=
        mul_le_mul (mul_le_mul h6 h5 h4.le zero_le_one) h1 (abs_nonneg _) (by linarith)
    _ = 1 * ub k := by ring

theorem abs_termA_le (k : ℕ) (t : ℝ) : |termA k t| ≤ |om k * t| := by
  have h1 := abs_cos_sub_cos_le 0 (om k * t)
  rw [Real.cos_zero, zero_sub, abs_neg] at h1
  rw [termA, abs_mul, abs_of_pos (amp_pos k)]
  have h2 := amp_le k
  have h3 := abs_nonneg (1 - Real.cos (om k * t))
  nlinarith

theorem abs_termA_le' (k : ℕ) (t : ℝ) : |termA k t| ≤ |t| * ub k := by
  refine (abs_termA_le k t).trans ?_
  rw [abs_mul, abs_of_pos (om_pos k), mul_comm]
  exact mul_le_mul_of_nonneg_left (om_le k) (abs_nonneg t)

theorem summable_termG (t : ℝ) : Summable fun k => termG k t :=
  Summable.of_norm_bounded (summable_ub.mul_left 1) fun k => abs_termG_le k t

theorem summable_termA (t : ℝ) : Summable fun k => termA k t :=
  Summable.of_norm_bounded (summable_ub.mul_left |t|) fun k => abs_termA_le' k t

theorem abs_genA_sub_le (n : ℕ) (t : ℝ) : |genA t - partG n t| ≤ tl n := by
  have h := abs_tsum_sub_le (n := n) (summable_termG t) fun k _ => abs_termG_le k t
  rwa [one_mul] at h

theorem abs_bigA_sub_le (n : ℕ) (t : ℝ) : |bigA t - partA n t| ≤ |t| * tl n :=
  abs_tsum_sub_le (summable_termA t) fun k _ => abs_termA_le' k t

theorem abs_bigA_sub_le' {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ per n) :
    |bigA t - partA n t| ≤ tl n := by
  have h := abs_tsum_sub_le (n := n) (B := 1) (summable_termA t) fun k hk => by
    refine (abs_termA_le k t).trans ?_
    rw [abs_of_nonneg (mul_nonneg (om_pos k).le ht0), one_mul]
    exact om_mul_le hk ht
  rwa [one_mul] at h

theorem continuous_genA : Continuous genA :=
  continuous_tsum (fun k => by unfold termG; fun_prop) (summable_ub.mul_left 1)
    fun k t => abs_termG_le k t

theorem hasDerivAt_termA (k : ℕ) (t : ℝ) : HasDerivAt (termA k) (termG k t) t := by
  have h1 : HasDerivAt (fun t : ℝ => om k * t) (om k) t := by
    simpa using (hasDerivAt_id' t).const_mul (om k)
  have h2 := (h1.cos.const_sub 1).const_mul (amp k)
  refine h2.congr_deriv ?_
  rw [termG]; ring

theorem hasDerivAt_bigA (t : ℝ) : HasDerivAt bigA (genA t) t :=
  hasDerivAt_tsum (summable_ub.mul_left 1) hasDerivAt_termA (fun k y => abs_termG_le k y)
    (summable_termA 0) t

theorem bigA_zero : bigA 0 = 0 := by simp [bigA, termA]

theorem integral_genA (s t : ℝ) : ∫ r in s..t, genA r = bigA t - bigA s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_bigA r)
    (continuous_genA.intervalIntegrable _ _)

theorem om_mul_per {k n : ℕ} (h : k < n) : ∃ q : ℕ, om k * per n = q * (2 * Real.pi) := by
  obtain ⟨q, hq⟩ := per_dvd (Nat.succ_le_of_lt h)
  refine ⟨q, ?_⟩
  have h1 := per_pos' (k + 1)
  rw [om, hq]
  push_cast
  field_simp

theorem partG_add (n : ℕ) (j : ℤ) (t : ℝ) : partG n (t + j * per n) = partG n t := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨q, hq⟩ := om_mul_per (Finset.mem_range.1 hk)
  have e : om k * (t + j * per n) = om k * t + ((j * q : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [mul_add, mul_left_comm, hq]; push_cast; ring
  rw [termG, termG, e, Real.sin_add_int_mul_two_pi]

theorem partA_periodic (n : ℕ) : Function.Periodic (partA n) (per n) := by
  intro t
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨q, hq⟩ := om_mul_per (Finset.mem_range.1 hk)
  rw [termA, termA, mul_add, hq, Real.cos_add_nat_mul_two_pi]

theorem continuous_partA (n : ℕ) : Continuous (partA n) :=
  continuous_finsetSum _ fun k _ => by unfold termA; fun_prop

/-- The mean of `exp (i partA n)` over `[0, per n]`. -/
noncomputable def mn (n : ℕ) : ℂ := (per n : ℂ)⁻¹ * ∫ t in (0 : ℝ)..per n, ph (partA n t)

theorem exists_step (n : ℕ) : ∃ ρ : ℝ, 1 - amp n ^ 2 / 2 ≤ ρ ∧ ρ ≤ 1 ∧
    ‖mn (n + 1) - mn n * (ρ * ph (amp n))‖ ≤ ub n / 2 := by
  have hQ := per_pos' (n + 1)
  have hP := per_pos' n
  obtain ⟨ρ, h1, h2, h3⟩ := exists_mean_bump (amp n) hQ
  refine ⟨ρ, h1, h2, ?_⟩
  have hom := om_pos n
  have hav := norm_integral_periods_sub_le (F := fun t => ph (partA n t)) (ψ := bump (amp n) (om n))
    hP (continuous_ph.comp (continuous_partA n)) (fun t => (norm_ph _).le)
    ((partA_periodic n).comp ph) (continuous_bump _ _)
    (norm_bump_sub_le (amp_pos n).le hom.le) (mul_nonneg (amp_pos n).le hom.le) (2 ^ (n + 10))
  have eQ : ((2 ^ (n + 10) : ℕ) : ℝ) * per n = per (n + 1) := by rw [per]; push_cast; ring
  rw [eQ] at hav
  have hF : ∀ t, ph (partA n t) * bump (amp n) (om n) t = ph (partA (n + 1) t) := by
    intro t
    rw [bump, ← ph_add, partA, partA, Finset.sum_range_succ, termA]
  rw [intervalIntegral.integral_congr fun t _ => hF t] at hav
  have hPc : (per n : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hQc : (per (n + 1) : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e : mn (n + 1) - mn n * (ρ * ph (amp n)) = (per (n + 1) : ℂ)⁻¹ *
      ((∫ t in (0 : ℝ)..per (n + 1), ph (partA (n + 1) t)) -
        (per n : ℂ)⁻¹ * (∫ t in (0 : ℝ)..per (n + 1), bump (amp n) (om n) t) *
          ∫ t in (0 : ℝ)..per n, ph (partA n t)) := by
    rw [← h3, mn, mn, om]
    push_cast
    ring
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hQ]
  push_cast at hav
  refine hav.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ?_ hQ.le) (b := per (n + 1) *
    (amp n * ub n)))
  · rw [← eQ, ub, om, ← eQ]
    push_cast
    field_simp
  · have := amp_le n
    have hu : 0 ≤ ub n := by unfold ub; positivity
    nlinarith

/-- The moduli and the phases of the means. -/
theorem exists_modulus (n : ℕ) : ∃ R : ℝ, (n + 2) / (2 * (n + 1)) ≤ R ∧ R ≤ 1 ∧
    ‖mn n - R * ph (∑ k ∈ Finset.range n, amp k)‖ ≤ (∑ k ∈ Finset.range n, ub k) / 2 := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    simp [mn, partA, per, ph_zero]
  | succ n ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih
    obtain ⟨ρ, g1, g2, g3⟩ := exists_step n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) h1
    have hρ : ((n : ℝ) + 1) * (n + 3) / (n + 2) ^ 2 ≤ ρ := by
      refine le_trans ?_ g1
      rw [amp, div_pow, one_pow, div_le_iff₀ (by positivity)]
      have e : (1 - 1 / ((n : ℝ) + 2) ^ 2 / 2) * (n + 2) ^ 2 = (n + 2) ^ 2 - 1 / 2 := by
        field_simp
      rw [e]; nlinarith
    have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
    refine ⟨R * ρ, ?_, by nlinarith, ?_⟩
    · have h := mul_le_mul h1 hρ (by positivity) hR0.le
      refine le_trans (le_of_eq ?_) h
      push_cast
      field_simp
      ring
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, ph_add]
      have hb : ‖(ρ : ℂ) * ph (amp n)‖ ≤ 1 := by
        rw [norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
        exact g2
      have e : mn (n + 1) - ((R * ρ : ℝ) : ℂ) * (ph (∑ k ∈ Finset.range n, amp k) * ph (amp n)) =
          (mn (n + 1) - mn n * (ρ * ph (amp n))) +
            (mn n - R * ph (∑ k ∈ Finset.range n, amp k)) * (ρ * ph (amp n)) := by
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h4 := mul_le_mul h3 hb (norm_nonneg _) ((norm_nonneg _).trans h3)
      linarith

/-- The mean of `exp (i bigA)`. -/
noncomputable def mean (T : ℝ) : ℂ := (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, ph (bigA t)

theorem continuous_bigA : Continuous bigA :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_bigA t).continuousAt

theorem norm_mean_sub_mn (n : ℕ) : ‖mean (per n) - mn n‖ ≤ tl n := by
  have hP := per_pos' n
  have c1 : Continuous fun t => ph (bigA t) := continuous_ph.comp continuous_bigA
  have c2 : Continuous fun t => ph (partA n t) := continuous_ph.comp (continuous_partA n)
  have e : mean (per n) - mn n =
      (per n : ℂ)⁻¹ * ∫ t in (0 : ℝ)..per n, (ph (bigA t) - ph (partA n t)) := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      mean, mn, mul_sub]
    simp
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hP]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := per n)
    (f := fun t => ph (bigA t) - ph (partA n t)) (C := tl n) fun t ht => by
      rw [uIoc_of_le hP.le] at ht
      exact (norm_ph_sub_le _ _).trans (abs_bigA_sub_le' ht.1.le ht.2)
  rw [sub_zero, abs_of_pos hP] at h
  linarith

/-- The mean over `[0, per n]` is `R exp (i θ n)` up to `1 / 30`, with `1 / 2 ≤ R ≤ 1`. -/
theorem exists_mean (n : ℕ) : ∃ R : ℝ, 1 / 2 ≤ R ∧ R ≤ 1 ∧
    ‖mean (per n) - R * ph (∑ k ∈ Finset.range n, amp k)‖ ≤ 1 / 30 := by
  obtain ⟨R, h1, h2, h3⟩ := exists_modulus n
  refine ⟨R, le_trans ?_ h1, h2, ?_⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · have h4 := norm_mean_sub_mn n
    have h5 : ∑ k ∈ Finset.range n, ub k ≤ tl 0 := by
      refine sum_le_hasSum _ (fun k _ => ?_) (hasSum_ub 0)
      unfold ub; positivity
    have h6 := tl_le 0
    have h7 := tl_le n
    have e : mean (per n) - R * ph (∑ k ∈ Finset.range n, amp k) =
        (mean (per n) - mn n) + (mn n - R * ph (∑ k ∈ Finset.range n, amp k)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith

theorem tendsto_phase : Tendsto (fun n => ∑ k ∈ Finset.range n, amp k) atTop atTop := by
  have h := (Real.tendsto_sum_range_one_div_nat_succ_atTop).comp (tendsto_add_atTop_nat 1)
  have h2 := tendsto_atTop_add_const_right atTop (-1 : ℝ) h
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_range_succ']
  simp only [amp, CharP.cast_eq_zero, zero_add, div_one, add_neg_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- The means have no limit. -/
theorem not_tendsto_mean : ¬ ∃ l : ℂ, Tendsto mean atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hper : Tendsto (fun n => (per n : ℝ)) atTop atTop :=
    tendsto_atTop_mono per_ge tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hl.comp hper) (1 / 30) (by norm_num)
  set θ : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, amp k with hθ
  have hex : ∃ n, N ≤ n ∧ θ N + Real.pi / 2 ≤ θ n := by
    obtain ⟨n, h1, h2⟩ := ((tendsto_phase.eventually_ge_atTop (θ N + Real.pi / 2)).and
      (eventually_ge_atTop N)).exists
    exact ⟨n, h2, h1⟩
  classical
  obtain ⟨hn1, hn2⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hpi := Real.pi_gt_three
  have hlt : N < n := by
    refine lt_of_le_of_ne hn1 fun h => ?_
    rw [← h] at hn2
    linarith
  have hprev : θ (n - 1) < θ N + Real.pi / 2 := by
    by_contra hc
    exact Nat.find_min hex (by omega : n - 1 < n) ⟨by omega, not_lt.1 hc⟩
  have hstep : θ n = θ (n - 1) + amp (n - 1) := by
    rw [hθ]
    simp only
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
  have hcos : Real.cos (θ n - θ N) ≤ 0 := by
    have := amp_le (n - 1)
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  obtain ⟨R, r1, r2, r3⟩ := exists_mean n
  obtain ⟨S, s1, s2, s3⟩ := exists_mean N
  have d1 := hN n hlt.le
  have d2 := hN N le_rfl
  simp only [Function.comp_apply, dist_eq_norm] at d1 d2
  change ‖mean (per n) - R * ph (θ n)‖ ≤ 1 / 30 at r3
  change ‖mean (per N) - S * ph (θ N)‖ ≤ 1 / 30 at s3
  have hclose : ‖(R : ℂ) * ph (θ n) - S * ph (θ N)‖ ≤ 2 / 15 := by
    have e : (R : ℂ) * ph (θ n) - S * ph (θ N) = -(mean (per n) - R * ph (θ n)) +
        (mean (per n) - l) - (mean (per N) - l) + (mean (per N) - S * ph (θ N)) := by ring
    rw [e]
    have t1 := norm_add_le (-(mean (per n) - R * ph (θ n)) + (mean (per n) - l) -
      (mean (per N) - l)) (mean (per N) - S * ph (θ N))
    have t2 := norm_sub_le (-(mean (per n) - R * ph (θ n)) + (mean (per n) - l))
      (mean (per N) - l)
    have t3 := norm_add_le (-(mean (per n) - R * ph (θ n))) (mean (per n) - l)
    rw [norm_neg] at t3
    linarith
  have e2 : (R : ℂ) * ph (θ n) - S * ph (θ N) = (R * ph (θ n - θ N) - S) * ph (θ N) := by
    rw [sub_mul, mul_assoc, ← ph_add, sub_add_cancel]
  rw [e2, norm_mul, norm_ph, mul_one] at hclose
  have h8 := (Complex.abs_re_le_norm _).trans hclose
  rw [ph_eq] at h8
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
    sub_self, add_zero, sub_zero] at h8
  have h9 := (abs_le.1 h8).1
  nlinarith

end AlmostPeriodicCesaro
