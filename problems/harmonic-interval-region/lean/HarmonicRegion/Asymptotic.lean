import HarmonicRegion.Valuation
import HarmonicRegion.Coth

set_option autoImplicit false

namespace HarmonicRegion

theorem sum_le_telescope {f g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m, a ≤ m → f m ≤ g (m + 1) - g m) :
    ∑ m ∈ Finset.Icc a b, f m ≤ g (b + 1) - g a := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact h a le_rfl
  | succ b hb ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := h (b + 1) (by omega)
    linarith

theorem telescope_le_sum {f g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m, a ≤ m → g (m + 1) - g m ≤ f m) :
    g (b + 1) - g a ≤ ∑ m ∈ Finset.Icc a b, f m := by
  have h1 := sum_le_telescope (f := fun m => -f m) (g := fun m => -g m) hab
    fun m hm => by linarith [h m hm]
  rw [Finset.sum_neg_distrib] at h1
  linarith

theorem log_ratio_lower {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    2 * x + 2 / 3 * x ^ 3 ≤ Real.log (1 + x) - Real.log (1 - x) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  norm_num at h2
  linarith

theorem log_ratio_upper {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Real.log (1 + x) - Real.log (1 - x) ≤ 2 * x + 2 / 3 * x ^ 3 / (1 - x ^ 2) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hg := ((hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left (2 / 3 * x)).add
    (hasSum_ite_eq (0 : ℕ) (4 / 3 * x))
  have hle := hasSum_le (fun k => ?_) hs hg
  · have hne : 1 - x ^ 2 ≠ 0 := by linarith
    refine hle.trans (le_of_eq ?_)
    field_simp
    ring
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      norm_num
      linarith
    · rw [if_neg (by omega), add_zero, pow_succ, pow_mul]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h3 : 1 / (2 * (k : ℝ) + 1) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h4 : 0 ≤ (x ^ 2) ^ k * x := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 h4]

theorem log_step (m : ℕ) (hm : 1 ≤ m) :
    Real.log (2 * m + 1) - Real.log (2 * m - 1)
      = Real.log (1 + 1 / (2 * m)) - Real.log (1 - 1 / (2 * m)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e1 : (1 : ℝ) + 1 / (2 * m) = (2 * m + 1) / (2 * m) := by field_simp
  have e2 : (1 : ℝ) - 1 / (2 * m) = (2 * m - 1) / (2 * m) := by field_simp
  rw [e1, e2, Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  ring

theorem step_lower (m : ℕ) (hm : 1 ≤ m) :
    1 / (m : ℝ) + 1 / (24 * (m : ℝ) ^ 2) - 1 / (24 * ((m : ℝ) + 1) ^ 2)
      ≤ Real.log (2 * m + 1) - Real.log (2 * m - 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [log_step m hm]
  refine le_trans ?_ (log_ratio_lower (by positivity) ?_)
  · have e : 2 * (1 / (2 * (m : ℝ))) + 2 / 3 * (1 / (2 * (m : ℝ))) ^ 3
        - (1 / (m : ℝ) + 1 / (24 * (m : ℝ) ^ 2) - 1 / (24 * ((m : ℝ) + 1) ^ 2))
        = (3 * (m : ℝ) + 2) / (24 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (3 * (m : ℝ) + 2) / (24 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2) := by positivity
    linarith
  · rw [div_lt_one (by positivity)]
    linarith

theorem step_upper (m : ℕ) (hm : 1 ≤ m) :
    Real.log (2 * m + 1) - Real.log (2 * m - 1)
      ≤ 1 / (m : ℝ) + 1 / (6 * (2 * (m : ℝ) - 1) ^ 2) - 1 / (6 * (2 * (m : ℝ) + 1) ^ 2) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [log_step m hm]
  refine (log_ratio_upper (by positivity) ?_).trans ?_
  · rw [div_lt_one (by positivity)]
    linarith
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * (m : ℝ) - 1 := ⟨_, rfl⟩
    have hs0 : 0 < s := by linarith
    have hm2 : (m : ℝ) = (s + 1) / 2 := by rw [hs]; ring
    have hp : 2 * ((s + 1) / 2) + 1 = s + 2 := by ring
    have hq : 2 * ((s + 1) / 2) - 1 = s := by ring
    have hx : 1 / (2 * ((s + 1) / 2)) = 1 / (s + 1) := by
      field_simp
    rw [hm2, hp, hq, hx]
    have e0 : 1 - (1 / (s + 1)) ^ 2 = s * (s + 2) / (s + 1) ^ 2 := by
      field_simp
      ring
    have e : 1 / ((s + 1) / 2) + 1 / (6 * s ^ 2) - 1 / (6 * (s + 2) ^ 2)
        - (2 * (1 / (s + 1)) + 2 / 3 * (1 / (s + 1)) ^ 3 / (s * (s + 2) / (s + 1) ^ 2))
        = 2 / (3 * (s + 1) * s ^ 2 * (s + 2) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ 2 / (3 * (s + 1) * s ^ 2 * (s + 2) ^ 2) := by positivity
    rw [e0]
    linarith

theorem log_lower {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) + 1 / (24 * (a : ℝ) ^ 2) - 1 / (24 * ((b : ℝ) + 1) ^ 2)
      ≤ Real.log (2 * b + 1) - Real.log (2 * a - 1) := by
  have h := sum_le_telescope (f := fun m => 1 / (m : ℝ))
    (g := fun m => Real.log (2 * m - 1) + 1 / (24 * (m : ℝ) ^ 2)) hab fun m hm => by
      have h1 := step_lower m (ha.trans hm)
      have e : 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * m + 1 := by push_cast; ring
      simp only [e]
      push_cast
      linarith
  have e : 2 * ((b + 1 : ℕ) : ℝ) - 1 = 2 * b + 1 := by push_cast; ring
  simp only [e] at h
  push_cast at h
  linarith

theorem log_upper {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (2 * b + 1) - Real.log (2 * a - 1)
      ≤ ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) + 1 / (6 * (2 * (a : ℝ) - 1) ^ 2)
        - 1 / (6 * (2 * (b : ℝ) + 1) ^ 2) := by
  have h := telescope_le_sum (f := fun m => 1 / (m : ℝ))
    (g := fun m => Real.log (2 * m - 1) + 1 / (6 * (2 * (m : ℝ) - 1) ^ 2)) hab fun m hm => by
      have h1 := step_upper m (ha.trans hm)
      have e : 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * m + 1 := by push_cast; ring
      simp only [e]
      linarith
  have e : 2 * ((b + 1 : ℕ) : ℝ) - 1 = 2 * b + 1 := by push_cast; ring
  simp only [e] at h
  linarith

/-- The equation read over the reals. -/
theorem sum_real {a b k : ℕ} (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) :
    ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) = 1 - 1 / k := by
  have h : ((∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [hk]
  push_cast at h
  linarith

theorem half_le {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : 3 * a ≤ 2 * b + 2 := by
  have hs := sum_real hk
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hk1 : (2 : ℝ) ≤ k := by
    have hpos : 0 < ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) := by
      refine Finset.sum_pos (fun m hm => ?_) ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩⟩
      have : 0 < m := by have := (Finset.mem_Icc.1 hm).1; omega
      positivity
    have : k ≠ 1 := by
      rintro rfl
      rw [hs] at hpos
      norm_num at hpos
    have : 2 ≤ k := by omega
    exact_mod_cast this
  have hle : ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) ≤ (b + 1 - a : ℕ) * (1 / (a : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.Icc a b) (fun m => 1 / (m : ℝ)) (1 / (a : ℝ))
      fun m hm => by
        refine one_div_le_one_div_of_le (by linarith) ?_
        exact_mod_cast (Finset.mem_Icc.1 hm).1
    rwa [Nat.card_Icc, nsmul_eq_mul] at this
  have h1 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk1
  rw [mul_one_div, le_div_iff₀ (by linarith)] at hle
  have h3 : (a : ℝ) ≤ 2 * (b + 1 - a : ℕ) := by nlinarith
  have h4 : a ≤ 2 * (b + 1 - a) := by exact_mod_cast h3
  omega

/-- A short interval has a small sum. -/
theorem sum_lt_of_short {a b : ℕ} (ha : 6 ≤ a) (hab : a ≤ b) (hlt : b < 2 * a) :
    ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) < 3 / 4 := by
  have hl := log_lower (by omega : 1 ≤ a) hab
  have haR : (6 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbR : (b : ℝ) + 1 ≤ 2 * a := by exact_mod_cast hlt
  have hmono : 1 / (24 * ((b : ℝ) + 1) ^ 2) ≤ 1 / (24 * (a : ℝ) ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
    linarith
  have hp : Real.log (2 * b + 1) ≤ Real.log (2 * a - 1) + Real.log 2 + 1 / 20 := by
    have hq : (0 : ℝ) < 2 * a - 1 := by linarith
    have e1 : Real.log (2 * b + 1) ≤ Real.log ((2 * a - 1) * 2 * (21 / 20)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul hq.ne' (by norm_num)] at e1
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 21 / 20 by norm_num)
    linarith
  have hlog := Real.log_two_lt_d9
  linarith

/-- From `a = 16` on the interval reaches `2 a`. -/
theorem two_mul_le {a b k : ℕ} (ha : 16 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : 2 * a ≤ b := by
  have h1 := half_le (by omega) hab hk0 hk
  have h2 := length_lt (by omega) hab hk0 hk
  by_contra hlt
  push Not at hlt
  have h3 := sum_lt_of_short (by omega) hab hlt
  rw [sum_real hk] at h3
  have hk4 : 1 / (k : ℝ) ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : 4 ≤ k := by omega
    exact_mod_cast this
  linarith

/-- The scaled error `N (N z - M)` for `N = b + 1 - a`, `M = a + b`. -/
noncomputable def err (a b : ℕ) : ℝ :=
  ((b : ℝ) + 1 - a) * (((b : ℝ) + 1 - a) * cothHalf - (a + b))

theorem err_mul (a b : ℕ) :
    err a b * (Real.exp 1 - 1)
      = ((b : ℝ) + 1 - a) * ((2 * b + 1) - (2 * a - 1) * Real.exp 1) := by
  have h : Real.exp 1 - 1 ≠ 0 := by
    have := Real.add_one_lt_exp (one_ne_zero)
    linarith
  unfold err cothHalf
  field_simp
  ring

theorem exp_le_of_le {η t : ℝ} (h : η ≤ t) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 1000) :
    Real.exp η ≤ 1 + 101 / 100 * t := by
  have h1 : Real.exp η ≤ Real.exp t := Real.exp_le_exp.2 h
  have h2 := Real.add_one_le_exp (-t)
  have h3 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp t * (1 - t) ≤ 1 := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos t).le
  have h5 : 1 ≤ (1 + 101 / 100 * t) * (1 - t) := by nlinarith
  exact h1.trans (le_of_mul_le_mul_right (h4.trans h5) (by linarith))

theorem upper_core {N q p E u t : ℝ} (hq : 0 < q) (hN : 2 * N = p - q) (hN0 : 0 ≤ N)
    (hE1 : 2.7182818283 < E) (hE2 : E < 2.7182818286) (hpq : p = q * E * u) (hu0 : 0 < u)
    (hu : u ≤ 1 + 101 / 100 * t) (ht : t ≤ 1 / 1000) (hqt : q ^ 2 * t = 1 / 6) :
    N * (p - q * E) < 1 / 4 * (E - 1) ∧ N ≤ 9 / 10 * q := by
  have e : p - q * E = q * E * (u - 1) := by rw [hpq]; ring
  have h2 : N ≤ 9 / 10 * q := by
    have h5 : E * u ≤ 28 / 10 := by
      have : E * u ≤ 2.7182818286 * (1 + 101 / 100 * (1 / 1000)) :=
        mul_le_mul hE2.le (by linarith) (by linarith) (by norm_num)
      norm_num at this ⊢
      linarith
    have h4 : p ≤ q * (28 / 10) := by
      rw [hpq, mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 hq.le
    linarith
  refine ⟨?_, h2⟩
  rcases le_total u 1 with hu1 | hu1
  · have h0 : p - q * E ≤ 0 := by
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le (by linarith)) (by linarith)
    have := mul_nonpos_of_nonneg_of_nonpos hN0 h0
    linarith
  have h0 : 0 ≤ p - q * E := by
    rw [e]
    exact mul_nonneg (mul_nonneg hq.le (by linarith)) (by linarith)
  have h1 : q * (p - q * E) ≤ E * (101 / 600) := by
    rw [e]
    calc q * (q * E * (u - 1)) ≤ q * (q * E * (101 / 100 * t)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ?_) hq.le
          exact mul_nonneg hq.le (by linarith)
      _ = E * (101 / 100) * (q ^ 2 * t) := by ring
      _ = E * (101 / 600) := by rw [hqt]; ring
  have h6 : N * (p - q * E) ≤ 9 / 10 * q * (p - q * E) := mul_le_mul_of_nonneg_right h2 h0
  have h7 : 9 / 10 * q * (p - q * E) = 9 / 10 * (q * (p - q * E)) := by ring
  linarith

theorem weak_core {A N q p E u η : ℝ} (hA : 38 ≤ A) (hq : q = 2 * A - 1) (hN0 : 0 ≤ N)
    (hN : N ≤ 9 / 10 * q) (hE1 : 2.7182818283 < E)
    (hpq : p = q * E * u) (hu : 1 + η ≤ u) (hη : 1 / 32 - 2 / A ≤ A ^ 2 * η) :
    -(1 / 4) * (E - 1) < N * (p - q * E) := by
  have hq0 : 0 < q := by linarith
  have e : p - q * E = q * E * (u - 1) := by rw [hpq]; ring
  have h1 : q * E * η ≤ p - q * E := by
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hq0.le (by linarith))
  have h2 : N * (q * E * η) ≤ N * (p - q * E) := mul_le_mul_of_nonneg_left h1 hN0
  have h3 : 2 / A ≤ 1 / 19 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h4 : -(22 / 1000) ≤ A ^ 2 * η := by linarith
  have h5 : -(8 / 100) ≤ N * q * η := by
    rcases le_total 0 η with h0 | h0
    · have : 0 ≤ N * q * η := mul_nonneg (mul_nonneg hN0 hq0.le) h0
      linarith
    · have g1 : N * q ≤ 36 / 10 * A ^ 2 := by nlinarith
      have g2 : 36 / 10 * A ^ 2 * η ≤ N * q * η := mul_le_mul_of_nonpos_right g1 h0
      linarith
  have h6 : -(8 / 100) * E ≤ N * q * η * E := mul_le_mul_of_nonneg_right h5 (by linarith)
  have h7 : N * (q * E * η) = N * q * η * E := by ring
  linarith

theorem strong_core {A N q p E u η : ℝ} (hA : 128 ≤ A) (hq : q = 2 * A - 1)
    (hN : 2 * N = p - q) (hE1 : 2.7182818283 < E)
    (hpq : p = q * E * u) (hu : 1 + η ≤ u) (hη : 1 / 32 - 2 / A ≤ A ^ 2 * η) :
    2 / 25 * (E - 1) ≤ N * (p - q * E) := by
  have hq0 : 0 < q := by linarith
  have e : p - q * E = q * E * (u - 1) := by rw [hpq]; ring
  have h3 : 2 / A ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h4 : 1 / 64 ≤ A ^ 2 * η := by linarith
  have hη0 : 0 < η := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) hneg
    linarith
  have h1 : q * E * η ≤ p - q * E := by
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hq0.le (by linarith))
  have hqE : 0 < q * E * η := mul_pos (mul_pos hq0 (by linarith)) hη0
  have h2 : q * (E - 1) / 2 ≤ N := by
    have : q * E ≤ p := by linarith
    linarith
  have h5 : q * (E - 1) / 2 * (q * E * η) ≤ N * (p - q * E) :=
    mul_le_mul h2 h1 hqE.le (le_trans (by
      exact div_nonneg (mul_nonneg hq0.le (by linarith)) (by norm_num)) h2)
  have h6 : 396 / 100 * A ^ 2 ≤ q ^ 2 := by
    rw [hq]
    nlinarith
  have h7 : 396 / 100 * (1 / 64) ≤ q ^ 2 * η := by
    have := mul_le_mul_of_nonneg_right h6 hη0.le
    linarith
  have h8 : 2 / 25 ≤ q ^ 2 * η * E / 2 := by
    have : 396 / 100 * (1 / 64) * 2.7182818283 ≤ q ^ 2 * η * E :=
      mul_le_mul h7 hE1.le (by norm_num) (by positivity)
    norm_num at this ⊢
    linarith
  have h9 : 2 / 25 * (E - 1) ≤ q ^ 2 * η * E / 2 * (E - 1) :=
    mul_le_mul_of_nonneg_right h8 (by linarith)
  have h10 : q * (E - 1) / 2 * (q * E * η) = q ^ 2 * η * E / 2 * (E - 1) := by ring
  linarith

theorem eta_low {A B κ η l : ℝ} (hA : 1 ≤ A) (hB : 2 * A ≤ B) (hκ0 : 0 < κ)
    (hκ : B ^ 3 < 16 * κ)
    (hl : 1 - 1 / κ + 1 / (24 * A ^ 2) - 1 / (24 * (B + 1) ^ 2) ≤ l) (hη : η = l - 1) :
    1 / 32 - 2 / A ≤ A ^ 2 * η := by
  have hA0 : 0 < A := by linarith
  have hklow : 1 / κ ≤ 2 / A ^ 3 := by
    rw [div_le_div_iff₀ hκ0 (by positivity)]
    have h1 : (2 * A) ^ 3 ≤ B ^ 3 := by gcongr
    have h2 : (2 * A) ^ 3 = 8 * A ^ 3 := by ring
    linarith
  have hBlow : 1 / (24 * (B + 1) ^ 2) ≤ 1 / (96 * A ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (2 * A) ^ 2 ≤ (B + 1) ^ 2 := by
      gcongr
      linarith
    have h2 : (2 * A) ^ 2 = 4 * A ^ 2 := by ring
    linarith
  have h1 : 1 / (24 * A ^ 2) - 1 / (96 * A ^ 2) - 2 / A ^ 3 ≤ η := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg A)
  have h3 : A ^ 2 * (1 / (24 * A ^ 2) - 1 / (96 * A ^ 2) - 2 / A ^ 3) = 1 / 32 - 2 / A := by
    field_simp
    ring
  linarith

/-- The ratio of the ends in exponential form. -/
theorem exists_eta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p = q * Real.exp 1 * Real.exp (Real.log p - Real.log q - 1) := by
  rw [mul_assoc, ← Real.exp_add, add_sub_cancel, Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  field_simp

/-- The facts about a solution with `38 ≤ a` that enter the estimates. -/
theorem large_facts {a b k : ℕ} (ha : 38 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) :
    (38 : ℝ) ≤ a ∧ 2 * (a : ℝ) ≤ b ∧ (0 : ℝ) < k ∧ (b : ℝ) ^ 3 < 16 * k ∧
      1 - 1 / (k : ℝ) + 1 / (24 * (a : ℝ) ^ 2) - 1 / (24 * ((b : ℝ) + 1) ^ 2)
        ≤ Real.log (2 * b + 1) - Real.log (2 * a - 1) ∧
      Real.log (2 * b + 1) - Real.log (2 * a - 1)
        ≤ 1 - 1 / (k : ℝ) + 1 / (6 * (2 * (a : ℝ) - 1) ^ 2) - 1 / (6 * (2 * (b : ℝ) + 1) ^ 2) := by
  have h2a := two_mul_le (by omega) hab hk0 hk
  have ha1 : 1 ≤ a := by omega
  have hcube := cube_lt ha1 hk0 h2a (by omega) hk
  have hs := sum_real hk
  have hl := log_lower ha1 hab
  have hu := log_upper ha1 hab
  rw [hs] at hl hu
  exact ⟨by exact_mod_cast ha, by exact_mod_cast h2a, by exact_mod_cast hk0,
    by exact_mod_cast hcube, hl, hu⟩

/-- The scaled error is smaller than `1 / 4`, and from `a = 128` on at least `2 / 25`. -/
theorem err_bounds {a b k : ℕ} (ha : 38 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) :
    |err a b| < 1 / 4 ∧ (128 ≤ a → 2 / 25 ≤ err a b) := by
  obtain ⟨hA, hB, hκ0, hκ, hl, hu⟩ := large_facts ha hab hk0 hk
  have herr := err_mul a b
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  have hq0 : (0 : ℝ) < 2 * a - 1 := by linarith
  have hp0 : (0 : ℝ) < 2 * b + 1 := by linarith
  have hpq := exists_eta hp0 hq0
  have hlow := eta_low (by linarith) hB hκ0 hκ hl rfl
  have hup : Real.log (2 * b + 1) - Real.log (2 * a - 1) - 1
      ≤ 1 / (6 * (2 * (a : ℝ) - 1) ^ 2) := by
    have h1 : 0 ≤ 1 / (6 * (2 * (b : ℝ) + 1) ^ 2) := by positivity
    have h2 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have ht0 : 0 ≤ 1 / (6 * (2 * (a : ℝ) - 1) ^ 2) := by positivity
  have ht : 1 / (6 * (2 * (a : ℝ) - 1) ^ 2) ≤ 1 / 1000 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have hqt : (2 * (a : ℝ) - 1) ^ 2 * (1 / (6 * (2 * (a : ℝ) - 1) ^ 2)) = 1 / 6 := by
    field_simp
  have hu1 := Real.add_one_le_exp (Real.log (2 * b + 1) - Real.log (2 * a - 1) - 1)
  have hexp := exp_le_of_le hup ht0 ht
  have hupos := Real.exp_pos (Real.log (2 * (b : ℝ) + 1) - Real.log (2 * a - 1) - 1)
  have hE : 0 < Real.exp 1 - 1 := by linarith
  have hN0 : (0 : ℝ) ≤ (b : ℝ) + 1 - a := by linarith
  have hN : 2 * ((b : ℝ) + 1 - a) = 2 * b + 1 - (2 * a - 1) := by ring
  obtain ⟨g1, g2⟩ := upper_core hq0 hN hN0 hE1 hE2 hpq hupos hexp ht hqt
  have g3 := weak_core hA rfl hN0 g2 hE1 hpq (by linarith) hlow
  rw [← herr] at g1 g3
  refine ⟨abs_lt.2 ⟨?_, lt_of_mul_lt_mul_right g1 hE.le⟩, fun h128 => ?_⟩
  · exact lt_of_mul_lt_mul_right g3 hE.le
  · have h128R : (128 : ℝ) ≤ a := by exact_mod_cast h128
    have g4 := strong_core h128R rfl hN hE1 hpq (by linarith) hlow
    rw [← herr] at g4
    exact le_of_mul_le_mul_right g4 hE

end HarmonicRegion
