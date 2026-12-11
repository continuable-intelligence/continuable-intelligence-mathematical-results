import HarmonicRegion.Asymptotic

set_option autoImplicit false

namespace HarmonicRegion

/-- The sum over an interval. -/
def total (a b : ℕ) : ℚ := ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m

theorem total_self (a : ℕ) : total a a = 1 / a := by
  simp [total]

theorem total_succ {a b : ℕ} (h : a ≤ b) : total a (b + 1) = total a b + 1 / ((b + 1 : ℕ) : ℚ) := by
  unfold total
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem total_mono {a b c : ℕ} (h : b ≤ c) : total a b ≤ total a c :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun m _ _ => by positivity

/-- The fraction `n / d` is not `1 - 1 / k`. -/
def bad (n d : ℕ) : Bool := Nat.ble d n || !Nat.beq (d % (d - n)) 0

theorem bad_sound {n d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) (h : bad n d = true) :
    (n : ℚ) / d + 1 / k ≠ 1 := by
  intro heq
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have h1 : (n : ℚ) * k + d = d * k := by
    field_simp at heq
    linarith
  have h2 : n * k + d = d * k := by exact_mod_cast h1
  have h3 : n < d := by
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul_right k hge
    omega
  have h4 : d = (d - n) * k := by
    rw [Nat.sub_mul]
    omega
  have h5 : d % (d - n) = 0 := Nat.mod_eq_zero_of_dvd (Dvd.intro k h4.symm)
  unfold bad at h
  rw [Bool.or_eq_true, h5] at h
  rcases h with h | h
  · have := Nat.le_of_ble_eq_true h
    omega
  · exact Bool.false_ne_true h

theorem total_first {a b : ℕ} (h : a ≤ b) : total a b = 1 / a + total (a + 1) b := by
  unfold total
  rw [← Finset.insert_Icc_succ_left_eq_Icc h, Finset.sum_insert (by simp)]
  rfl

/-- The sums over `[a, 2 a - 1]` decrease. -/
theorem total_half_succ {a : ℕ} (ha : 1 ≤ a) : total (a + 1) (2 * a + 1) ≤ total a (2 * a - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have h1 : total (c + 1) (2 * (c + 1) + 1) = total (c + 1) (2 * c + 1)
      + 1 / ((2 * c + 1 + 1 : ℕ) : ℚ) + 1 / ((2 * c + 1 + 1 + 1 : ℕ) : ℚ) := by
    rw [← total_succ (by omega), ← total_succ (by omega)]
    rfl
  have h2 := total_first (show c + 1 ≤ 2 * (c + 1) + 1 by omega)
  have h3 : (1 : ℚ) / ((2 * c + 1 + 1 : ℕ) : ℚ) + 1 / ((2 * c + 1 + 1 + 1 : ℕ) : ℚ)
      ≤ 1 / ((c + 1 : ℕ) : ℚ) := by
    push_cast
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have : (0 : ℚ) ≤ c := Nat.cast_nonneg c
    nlinarith
  rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega]
  linarith

theorem total_half_anti {a₀ a : ℕ} (h₀ : 1 ≤ a₀) (h : a₀ ≤ a) :
    total a (2 * a - 1) ≤ total a₀ (2 * a₀ - 1) := by
  induction a, h using Nat.le_induction with
  | base => exact le_rfl
  | succ a h ih =>
    have h1 := total_half_succ (a := a) (by omega)
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega]
    exact h1.trans ih

theorem total_three_five : total 3 5 = 47 / 60 := by
  rw [total_succ (by norm_num), total_succ (by norm_num), total_self]
  norm_num

theorem total_five_nine : total 5 9 = 1879 / 2520 := by
  rw [total_succ (by norm_num), total_succ (by norm_num), total_succ (by norm_num),
    total_succ (by norm_num), total_self]
  norm_num

/-- For a short interval `k` is small. -/
theorem k_le_of_short {a b k : ℕ} (ha : 3 ≤ a) (hab : b < 2 * a) (hk0 : 1 ≤ k)
    (hk : total a b + 1 / k = 1) : k ≤ 4 ∧ (5 ≤ a → k ≤ 3) := by
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk0
  have h1 := total_mono (a := a) (show b ≤ 2 * a - 1 by omega)
  constructor
  · have h2 := total_half_anti (by norm_num : 1 ≤ 3) ha
    rw [show 2 * 3 - 1 = 5 from rfl, total_three_five] at h2
    by_contra hlt
    have h3 : (5 : ℚ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    have h4 : (1 : ℚ) / k ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h3
    linarith
  · intro h5
    have h2 := total_half_anti (by norm_num : 1 ≤ 5) h5
    rw [show 2 * 5 - 1 = 9 from rfl, total_five_nine] at h2
    by_contra hlt
    have h3 : (4 : ℚ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    have h4 : (1 : ℚ) / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h3
    linarith

/-- A prime with a unique multiple in the interval, the prime itself, divides `k`. -/
theorem prime_self_dvd {p a b k : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (hb : b < 2 * p) (hk : total a b + 1 / k = 1) : p ∣ k := by
  have h := pow_dvd (t := 1) (m₀ := p) hp le_rfl (Finset.mem_Icc.2 ⟨hap, hpb⟩) ha
    (by rw [pow_one]) (fun m hm hd => by
      rw [pow_one] at hd
      obtain ⟨j, rfl⟩ := hd
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
      have hj2 : j < 2 := by
        by_contra hge
        push Not at hge
        have := Nat.mul_le_mul_left p hge
        omega
      have hj1 : j ≠ 0 := by
        rintro rfl
        omega
      rw [show j = 1 by omega, Nat.mul_one]) hk
  rwa [pow_one] at h

/-- There is no solution with `3 ≤ a` and `b < 2 a`. -/
theorem no_short {a b k : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hb : b < 2 * a) (hk0 : 1 ≤ k)
    (hk : total a b + 1 / k = 1) : False := by
  obtain ⟨hk4, hk3⟩ := k_le_of_short ha hb hk0 hk
  have haQ : (3 : ℚ) ≤ a := by exact_mod_cast ha
  rcases Nat.eq_or_lt_of_le hab with heq | hlt
  · subst heq
    rw [total_self] at hk
    have h1 : (1 : ℚ) / a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) haQ
    have h2 : (0 : ℚ) < 1 / a := by positivity
    rcases Nat.eq_or_lt_of_le hk0 with h | h
    · rw [← h] at hk
      norm_num at hk
      omega
    · have h3 : (2 : ℚ) ≤ k := by exact_mod_cast h
      have h4 : (1 : ℚ) / k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h3
      linarith
  obtain ⟨t, ht, hlen, hmax⟩ := exists_two_pow (by omega) hab hk
  have ht1 : 1 ≤ t := by
    by_contra h0
    have h1 : t = 0 := by omega
    subst h1
    norm_num at hlen
    omega
  have h2k : 2 ∣ k := (dvd_pow_self 2 (by omega)).trans ht
  have hcases : k = 2 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl
  · have ht1' : t = 1 := by
      by_contra hne
      have h1 : 2 ^ 2 ∣ 2 := (pow_dvd_pow 2 (by omega)).trans ht
      omega
    subst ht1'
    norm_num at hlen hmax
    have hno4 : ∀ j, a ≤ 4 * j → b < 4 * j := fun j hj => hmax j hj
    rcases (show b = a + 1 ∨ b = a + 2 by omega) with rfl | rfl
    · rw [total_succ le_rfl, total_self] at hk
      have h3 : a ≠ 3 := by
        rintro rfl
        have := hno4 1 (by norm_num)
        omega
      have h4 : (4 : ℚ) ≤ a := by exact_mod_cast (show 4 ≤ a by omega)
      have h5 : (1 : ℚ) / a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      have h6 : (1 : ℚ) / ((a + 1 : ℕ) : ℚ) ≤ 1 / 5 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        push_cast
        linarith
      push_cast at hk h6
      linarith
    · rw [show a + 2 = a + 1 + 1 from rfl, total_succ (by omega), total_succ le_rfl,
        total_self] at hk
      have h3 : a ≠ 3 ∧ a ≠ 4 := by
        constructor <;> rintro rfl <;> · have := hno4 1 (by norm_num); omega
      have h5 : a ≠ 5 := by
        rintro rfl
        norm_num at hk
      have h4 : (6 : ℚ) ≤ a := by exact_mod_cast (show 6 ≤ a by omega)
      have h6 : (1 : ℚ) / a ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h4
      have h7 : (1 : ℚ) / ((a + 1 : ℕ) : ℚ) ≤ 1 / 7 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        push_cast
        linarith
      have h8 : (1 : ℚ) / ((a + 1 + 1 : ℕ) : ℚ) ≤ 1 / 8 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        push_cast
        linarith
      push_cast at hk h7 h8
      linarith
  · have ha4 : a ≤ 4 := by
      by_contra h5
      have := hk3 (by omega)
      omega
    rcases Nat.lt_or_ge b 5 with h5 | h5
    · have h3 := prime_self_dvd Nat.prime_three (by omega) (by omega) (by omega) (by omega) hk
      omega
    · have h3 := prime_self_dvd Nat.prime_five (by omega) (by omega) h5 (by omega) hk
      omega

/-- Follow the sums to the last one below `1` and test it. -/
def lastBelow : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, b, n, d =>
    if d * (b + 1) ≤ n * (b + 1) + d then bad n d || Nat.beq b 6
    else lastBelow f (b + 1) (n * (b + 1) + d) (d * (b + 1))

theorem lastBelow_sound {a : ℕ} (f : ℕ) : ∀ b n d c k : ℕ, a ≤ b → 0 < d → total a b = (n : ℚ) / d →
    lastBelow f b n d = true → b ≤ c → 1 ≤ k → total a c + 1 / k = 1 → 1 ≤ total a (c + 1) →
    c = 6 := by
  induction f with
  | zero => intro b n d c k _ _ _ h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro b n d c k hab hd htot h hbc hk0 hk hc
    have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
    have hkQ : (0 : ℚ) < 1 / k := by
      have : (0 : ℚ) < k := by exact_mod_cast hk0
      positivity
    have hnext : total a (b + 1) = ((n * (b + 1) + d : ℕ) : ℚ) / ((d * (b + 1) : ℕ) : ℚ) := by
      rw [total_succ hab, htot]
      push_cast
      field_simp
    have hd' : 0 < d * (b + 1) := Nat.mul_pos hd (Nat.succ_pos b)
    have hd'Q : (0 : ℚ) < ((d * (b + 1) : ℕ) : ℚ) := by exact_mod_cast hd'
    rw [lastBelow] at h
    by_cases hle : d * (b + 1) ≤ n * (b + 1) + d
    · rw [if_pos hle, Bool.or_eq_true] at h
      have hge : 1 ≤ total a (b + 1) := by
        rw [hnext, one_le_div hd'Q]
        exact_mod_cast hle
      have hcb : c = b := by
        by_contra hne
        have := total_mono (a := a) (show b + 1 ≤ c by omega)
        linarith
      subst hcb
      rcases h with h | h
      · rw [htot] at hk
        exact absurd hk (bad_sound hd hk0 h)
      · exact Nat.eq_of_beq_eq_true h
    · rw [if_neg hle] at h
      push Not at hle
      have hlt : total a (b + 1) < 1 := by
        rw [hnext, div_lt_one hd'Q]
        exact_mod_cast hle
      have hne : c ≠ b := fun he => by
        rw [he] at hc
        linarith
      exact ih (b + 1) _ _ c k (by omega) hd' hnext h (by omega) hk0 hk hc

/-- For every `a` from `3` to `37` the only right end `b` with the sum over `[a, b]` below `1` and
the sum over `[a, b + 1]` at least `1` is tested. -/
theorem lastBelow_certificate : ∀ a < 38, 3 ≤ a → lastBelow 100 a 1 a = true := by
  decide +kernel

theorem long_case {a b k : ℕ} (ha : 3 ≤ a) (ha' : a < 38) (hab : 2 * a ≤ b) (hb : 5 ≤ b)
    (hk0 : 1 ≤ k) (hk : total a b + 1 / k = 1) : b = 6 := by
  have hsq := sq_lt (by omega) hk0 hab (by omega) hk
  have hkb : b + 1 ≤ k := by nlinarith
  refine lastBelow_sound 100 a 1 a b k le_rfl (by omega) (by rw [total_self, Nat.cast_one])
    (lastBelow_certificate a ha' ha) (by omega) hk0 hk ?_
  rw [total_succ (by omega)]
  have h1 : (1 : ℚ) / k ≤ 1 / ((b + 1 : ℕ) : ℚ) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast hkb
  linarith

/-- All solutions with `a < 38`. -/
theorem small_case {a b k : ℕ} (ha : 1 ≤ a) (ha' : a < 38) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) :
    (a, b) = (2, 2) ∨ (a, b) = (2, 3) ∨ (a, b) = (3, 6) := by
  have hk' : total a b + 1 / k = 1 := hk
  have hkQ : (0 : ℚ) < 1 / k := by
    have : (0 : ℚ) < k := by exact_mod_cast hk0
    positivity
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have h1 : a = 1 := by omega
    subst h1
    have h2 := total_mono (a := 1) hab
    rw [total_self] at h2
    norm_num at h2
    linarith
  rcases Nat.eq_or_lt_of_le ha2 with rfl | ha3
  · have hb : b < 4 := by
      by_contra hge
      push Not at hge
      have h2 := total_mono (a := 2) hge
      rw [total_succ (by norm_num), total_succ (by norm_num), total_self] at h2
      norm_num at h2
      linarith
    rcases (show b = 2 ∨ b = 3 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases Nat.lt_or_ge b (2 * a) with hlt | hge
    · exact (no_short ha3 hab hlt hk0 hk').elim
    · have h6 := long_case ha3 ha' hge (by omega) hk0 hk'
      have h3 : a = 3 := by omega
      exact Or.inr (Or.inr (by rw [h3, h6]))

/-- The position of the last right end: the interval determines `2 b + 1` up to a bounded error. -/
theorem last_end_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (h1 : ∑ m ∈ Finset.Icc a b, 1 / (m : ℝ) < 1)
    (h2 : 1 ≤ ∑ m ∈ Finset.Icc a (b + 1), 1 / (m : ℝ)) :
    (2 * (a : ℝ) - 1) * Real.exp 1 - 2 < 2 * b + 1 ∧
      2 * (b : ℝ) + 1 < (2 * a - 1) * Real.exp 1 + 1 / (2 * a - 1) := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hq0 : (0 : ℝ) < 2 * a - 1 := by linarith
  have hE := Real.exp_one_lt_d9
  constructor
  · have hl := log_lower ha (show a ≤ b + 1 by omega)
    push_cast at hl
    have h3 : 1 / (24 * ((b : ℝ) + 1 + 1) ^ 2) ≤ 1 / (24 * (a : ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      gcongr
      linarith
    have h4 : 1 + Real.log (2 * a - 1) ≤ Real.log (2 * ((b : ℝ) + 1) + 1) := by linarith
    have h5 := Real.exp_le_exp.2 h4
    rw [Real.exp_add, Real.exp_log hq0, Real.exp_log (by positivity)] at h5
    have h6 : Real.exp 1 * (2 * a - 1) ≠ 2 * ((b : ℝ) + 1) + 1 := fun he => by
      have h7 : 1 / (24 * ((b : ℝ) + 1 + 1) ^ 2) < 1 / (24 * (a : ℝ) ^ 2) := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        gcongr
        linarith
      have h8 : Real.log (2 * ((b : ℝ) + 1) + 1) = 1 + Real.log (2 * a - 1) := by
        rw [← he, Real.log_mul (Real.exp_pos 1).ne' hq0.ne', Real.log_exp]
      linarith
    have h9 := lt_of_le_of_ne h5 h6
    linarith
  · have ha2 : 2 ≤ a := by
      by_contra hlt
      have h3 : a = 1 := by omega
      subst h3
      have h4 : ∑ m ∈ Finset.Icc (1 : ℕ) 1, 1 / (m : ℝ)
          ≤ ∑ m ∈ Finset.Icc (1 : ℕ) b, 1 / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
          fun m _ _ => by positivity
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one] at h4
      linarith
    have ha2R : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    have hu := log_upper ha hab
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * (a : ℝ) - 1 := ⟨_, rfl⟩
    rw [← hq] at hq0 hu ⊢
    have hq3 : 3 ≤ q := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (6 * q ^ 2) := ⟨_, rfl⟩
    rw [← ht] at hu
    have ht0 : 0 < t := by rw [ht]; positivity
    have ht1 : t ≤ 1 / 54 := by
      rw [ht]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith
    have hpos : 0 ≤ 1 / (6 * (2 * (b : ℝ) + 1) ^ 2) := by positivity
    have h3 : Real.log (2 * (b : ℝ) + 1) < 1 + t + Real.log q := by linarith
    have h4 := Real.exp_lt_exp.2 h3
    rw [Real.exp_add, Real.exp_add, Real.exp_log hq0, Real.exp_log (by positivity)] at h4
    have h5 : Real.exp t ≤ 1 + 54 / 53 * t := by
      have e1 := Real.add_one_le_exp (-t)
      have e2 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have e3 : Real.exp t * (1 - t) ≤ 1 := by
        rw [← e2]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos t).le
      have e4 : 1 ≤ (1 + 54 / 53 * t) * (1 - t) := by nlinarith
      exact le_of_mul_le_mul_right (e3.trans e4) (by linarith)
    have h6 : Real.exp 1 * Real.exp t * q ≤ Real.exp 1 * (1 + 54 / 53 * t) * q := by gcongr
    have h7 : t * q = 1 / 6 * (1 / q) := by
      rw [ht]
      field_simp
    have h8 : Real.exp 1 * (1 + 54 / 53 * t) * q
        = q * Real.exp 1 + Real.exp 1 * (54 / 53) * (1 / 6 * (1 / q)) := by
      rw [← h7]
      ring
    have h9 : Real.exp 1 * (54 / 53) * (1 / 6 * (1 / q)) ≤ 1 / q := by
      have h10 : 0 < 1 / q := by positivity
      nlinarith
    linarith

end HarmonicRegion
