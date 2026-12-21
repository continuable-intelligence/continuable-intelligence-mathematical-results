import HarmonicIntervalTwo.Valuation
import HarmonicIntervalTwo.Lambert

/-!
# Asymptotics of a solution of `H(a, b) + 1/k = 2`

The telescoping bounds of the harmonic sum by `log((2b + 1)/(2a - 1))`, `exp_le_of_le` and
`lower_core` are copied from our value-one result; the rest is the value-two analogue: `2a ≤ b`,
`b ≤ 9a`, and the window `1/64 ≤ err < 2/3` for the scaled error `err = N (N coth 1 - M)`.
-/

set_option autoImplicit false

namespace HarmonicIntervalTwo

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

theorem lower_core {A B q p E u η : ℝ} (hA : 8192 ≤ A) (hq : q = 2 * A - 1) (hB : 2 * A ≤ B)
    (hE : 1 ≤ E) (hpq : p = q * E * u) (hu : 1 + η ≤ u) (hη : 1 / (64 * A ^ 2) ≤ η) :
    1 / 64 * (E - 1) ≤ (B + 1 - A) * (p - q * E) := by
  have hA0 : 0 < A := by linarith
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hq0 : A ≤ q := by linarith
  have h1 : q * E * η ≤ p - q * E := by
    have e : p - q * E = q * E * (u - 1) := by rw [hpq]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h2 : A * E * η ≤ q * E * η := by gcongr
  have h3 : A * (A * E * η) ≤ (B + 1 - A) * (p - q * E) :=
    mul_le_mul (by linarith) (h2.trans h1) (by positivity) (by linarith)
  have h4 : 1 / 64 ≤ A ^ 2 * η := by
    have e : (1 : ℝ) / 64 = A ^ 2 * (1 / (64 * A ^ 2)) := by field_simp
    rw [e]
    gcongr
  have h5 : 1 / 64 * E ≤ A ^ 2 * η * E := by gcongr
  have h6 : A * (A * E * η) = A ^ 2 * η * E := by ring
  linarith

/-- The equation read over the reals. -/
theorem sum_real {a b k : ℕ} (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 2) :
    ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) = 2 - 1 / k := by
  have h : ((∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k : ℚ) : ℝ) = ((2 : ℚ) : ℝ) := by rw [hk]
  push_cast at h
  linarith

/-- The logarithm of the ratio of the ends is at least `1`. -/
theorem one_le_log {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 2) :
    1 ≤ Real.log (2 * b + 1) - Real.log (2 * a - 1) := by
  have hs := sum_real hk
  have hl := log_lower ha hab
  rw [hs] at hl
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hk1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hk0)]
    exact_mod_cast hk0
  have hmono : 1 / (24 * ((b : ℝ) + 1) ^ 2) ≤ 1 / (24 * (a : ℝ) ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
    linarith
  linarith

/-- For `a ≥ 3` the interval reaches `2 a`. -/
theorem two_mul_le {a b k : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 2) : 2 * a ≤ b := by
  have h := one_le_log (by omega) hab hk0 hk
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hq : (0 : ℝ) < 2 * a - 1 := by linarith
  have hp : (0 : ℝ) < 2 * b + 1 := by positivity
  have h1 : Real.exp 1 ≤ (2 * (b : ℝ) + 1) / (2 * a - 1) := by
    rw [← Real.exp_log (div_pos hp hq), Real.log_div hp.ne' hq.ne']
    exact Real.exp_le_exp.2 h
  rw [le_div_iff₀ hq] at h1
  have h2 := Real.exp_one_gt_d9
  have h3 : (2 * a : ℝ) ≤ b := by nlinarith
  exact_mod_cast h3

/-- The right end is at most nine times the left end. -/
theorem le_nine_mul {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 2) : b ≤ 9 * a := by
  have hs := sum_real hk
  have hu := log_upper ha hab
  rw [hs] at hu
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 : 1 / (6 * (2 * (a : ℝ) - 1) ^ 2) ≤ 1 / 6 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have h2 : 0 ≤ 1 / (6 * (2 * (b : ℝ) + 1) ^ 2) := by positivity
  have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hq : (0 : ℝ) < 2 * a - 1 := by linarith
  have hp : (0 : ℝ) < 2 * b + 1 := by positivity
  have h4 : Real.log (2 * b + 1) - Real.log (2 * a - 1) ≤ 2 + 1 / 6 := by linarith
  have h5 : (2 * (b : ℝ) + 1) / (2 * a - 1) ≤ Real.exp 2 * Real.exp (1 / 6) := by
    rw [← Real.exp_add, ← Real.exp_log (div_pos hp hq), Real.log_div hp.ne' hq.ne']
    exact Real.exp_le_exp.2 h4
  have h6 : Real.exp (1 / 6) ≤ 6 / 5 := by
    have h7 := Real.add_one_le_exp (-(1 / 6 : ℝ))
    have h8 : Real.exp (1 / 6) * Real.exp (-(1 / 6)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 6 : ℝ)]
  have h9 := exp_two_lt
  have h10 : Real.exp 2 * Real.exp (1 / 6) ≤ 7.389057 * (6 / 5) :=
    mul_le_mul h9.le h6 (Real.exp_pos _).le (by norm_num)
  rw [div_le_iff₀ hq] at h5
  have h11 : (b : ℝ) ≤ 9 * a := by nlinarith
  exact_mod_cast h11

/-- The threshold for `a` in the asymptotic estimates. -/
@[irreducible] def bigA : ℕ := 16 * threshold + 8192

theorem bigA_le {a : ℕ} (ha : bigA ≤ a) : 16 * threshold + 16 ≤ a ∧ 8192 ≤ a := by
  unfold bigA at ha
  generalize threshold = T at *
  omega

/-- The scaled error `N (N z - M)` for `N = b + 1 - a`, `M = a + b`, `z = coth 1`. -/
noncomputable def err (a b : ℕ) : ℝ :=
  ((b : ℝ) + 1 - a) * (((b : ℝ) + 1 - a) * cothOne - (a + b))

theorem err_mul (a b : ℕ) :
    err a b * (Real.exp 2 - 1)
      = ((b : ℝ) + 1 - a) * ((2 * b + 1) - (2 * a - 1) * Real.exp 2) := by
  have h : Real.exp 2 - 1 ≠ 0 := by
    have := exp_two_gt
    linarith
  unfold err cothOne
  field_simp
  ring

theorem upper_core {N q p E u t : ℝ} (hq : 0 < q) (hN : 2 * N = p - q)
    (hE1 : 7.389056 < E) (hE2 : E < 7.389057) (hpq : p = q * E * u) (hu0 : 1 ≤ u)
    (hu : u ≤ 1 + 101 / 100 * t) (ht : t ≤ 1 / 1000) (hqt : q ^ 2 * t = 1 / 6) :
    N * (p - q * E) < 2 / 3 * (E - 1) := by
  have e : p - q * E = q * E * (u - 1) := by rw [hpq]; ring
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
  have h2 : N ≤ 32 / 10 * q := by
    have h5 : E * u ≤ 74 / 10 := by
      have : E * u ≤ 7.389057 * (1 + 101 / 100 * (1 / 1000)) :=
        mul_le_mul hE2.le (by linarith) (by linarith) (by norm_num)
      norm_num at this ⊢
      linarith
    have h4 : p ≤ q * (74 / 10) := by
      rw [hpq, mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 hq.le
    linarith
  have h6 : N * (p - q * E) ≤ 32 / 10 * q * (p - q * E) := mul_le_mul_of_nonneg_right h2 h0
  have h7 : 32 / 10 * q * (p - q * E) = 32 / 10 * (q * (p - q * E)) := by ring
  nlinarith

theorem eta_low {A B κ η l : ℝ} (hA : 8192 ≤ A) (hB : 2 * A ≤ B) (hκ0 : 0 < κ)
    (hκ : B ^ 3 < 512 * κ)
    (hl : 2 - 1 / κ + 1 / (24 * A ^ 2) - 1 / (24 * (B + 1) ^ 2) ≤ l) (hη : η = l - 2) :
    1 / (64 * A ^ 2) ≤ η := by
  have hA0 : 0 < A := by linarith
  have hklow : 1 / κ ≤ 64 / A ^ 3 := by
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
  have hAcube : 64 / A ^ 3 ≤ 1 / (64 * A ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 8192 * A ^ 2 ≤ A * A ^ 2 := by gcongr
    have h2 : A * A ^ 2 = A ^ 3 := by ring
    have h3 : 0 ≤ A ^ 2 := by positivity
    linarith
  have e24 : 1 / (24 * A ^ 2) - 1 / (96 * A ^ 2) - 1 / (64 * A ^ 2) = 1 / (64 * A ^ 2) := by
    field_simp
    norm_num
  linarith

/-- The ratio of the ends in exponential form. -/
theorem exists_eta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p = q * Real.exp 2 * Real.exp (Real.log p - Real.log q - 2) := by
  rw [mul_assoc, ← Real.exp_add, add_sub_cancel, Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  field_simp

/-- The facts about a solution with large `a` that enter the estimates. -/
theorem large_facts {a b k : ℕ} (ha : bigA ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 2) :
    (8192 : ℝ) ≤ a ∧ 2 * (a : ℝ) ≤ b ∧ (0 : ℝ) < k ∧ (b : ℝ) ^ 3 < 512 * k ∧
      2 - 1 / (k : ℝ) + 1 / (24 * (a : ℝ) ^ 2) - 1 / (24 * ((b : ℝ) + 1) ^ 2)
        ≤ Real.log (2 * b + 1) - Real.log (2 * a - 1) ∧
      Real.log (2 * b + 1) - Real.log (2 * a - 1)
        ≤ 2 - 1 / (k : ℝ) + 1 / (6 * (2 * (a : ℝ) - 1) ^ 2) - 1 / (6 * (2 * (b : ℝ) + 1) ^ 2) := by
  obtain ⟨hT, h8⟩ := bigA_le ha
  have ha1 : 1 ≤ a := by omega
  have h2a := two_mul_le (by omega) hab hk0 hk
  have hb1 : 16 * threshold + 16 ≤ b := hT.trans hab
  have hcube := cube_lt ha1 hk0 h2a hb1 hk
  have hs := sum_real hk
  have hl := log_lower ha1 hab
  have hu := log_upper ha1 hab
  rw [hs] at hl hu
  exact ⟨by exact_mod_cast h8, by exact_mod_cast h2a, by exact_mod_cast hk0,
    by exact_mod_cast hcube, hl, hu⟩

/-- For large `a` the scaled error of a solution lies between `1/64` and `2/3`. -/
theorem err_bounds {a b k : ℕ} (ha : bigA ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 2) :
    1 / 64 ≤ err a b ∧ err a b < 2 / 3 := by
  obtain ⟨hA, hB, hκ0, hκ, hl, hu⟩ := large_facts ha hab hk0 hk
  have herr := err_mul a b
  have hE1 := exp_two_gt
  have hE2 := exp_two_lt
  have hq0 : (0 : ℝ) < 2 * a - 1 := by linarith
  have hp0 : (0 : ℝ) < 2 * b + 1 := by linarith
  have hpq := exists_eta hp0 hq0
  have hlow := eta_low hA hB hκ0 hκ hl rfl
  have hA0 : (0 : ℝ) < a := by linarith
  have hη0 : 0 < Real.log (2 * b + 1) - Real.log (2 * a - 1) - 2 :=
    lt_of_lt_of_le (by positivity) hlow
  have hup : Real.log (2 * b + 1) - Real.log (2 * a - 1) - 2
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
  have hu1 := Real.add_one_le_exp (Real.log (2 * b + 1) - Real.log (2 * a - 1) - 2)
  have hexp := exp_le_of_le hup ht0 ht
  have hE : 0 < Real.exp 2 - 1 := by linarith
  constructor
  · refine le_of_mul_le_mul_right ?_ hE
    rw [herr]
    exact lower_core hA rfl hB (by linarith) hpq (by linarith) hlow
  · refine lt_of_mul_lt_mul_right ?_ hE.le
    rw [herr]
    exact upper_core hq0 (by ring) hE1 hE2 hpq (by linarith) hexp ht hqt

end HarmonicIntervalTwo
