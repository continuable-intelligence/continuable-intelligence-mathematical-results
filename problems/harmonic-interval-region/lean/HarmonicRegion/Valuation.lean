import Mathlib

set_option autoImplicit false

namespace HarmonicRegion

theorem padicNorm_one_div {p : ℕ} [Fact p.Prime] {m : ℕ} (h : ¬ p ∣ m) :
    padicNorm p ((1 : ℚ) / m) = 1 := by
  rw [padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff m).2 h, div_one]

/-- A nonempty sum of reciprocals of integers up to `c` is a unit for large primes. -/
theorem padicNorm_sum_eq_one {p : ℕ} [hp : Fact p.Prime] {c : ℕ} {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 c) (hne : J.Nonempty) (hc : c * c.factorial < p) :
    padicNorm p (∑ j ∈ J, (1 : ℚ) / j) = 1 := by
  have hmem : ∀ j ∈ J, 1 ≤ j ∧ j ≤ c := fun j hj => Finset.mem_Icc.1 (hJ hj)
  set S : ℕ := ∑ j ∈ J, c.factorial / j with hS
  have hfac : 0 < c.factorial := c.factorial_pos
  have hsum : ∑ j ∈ J, (1 : ℚ) / j = (S : ℚ) / (c.factorial : ℕ) := by
    rw [hS, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := hmem j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have : j ≠ 0 := by omega
      exact_mod_cast this
    have hf0 : ((c.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hfac.ne'
    rw [Nat.cast_div (Nat.dvd_factorial h1.1 h1.2) hj0]
    field_simp
  have hSpos : 0 < S := by
    refine Finset.sum_pos (fun j hj => ?_) hne
    have h1 := hmem j hj
    exact Nat.div_pos (h1.2.trans (Nat.self_le_factorial c)) h1.1
  have hSle : S ≤ c * c.factorial := by
    calc S ≤ ∑ j ∈ J, c.factorial := Finset.sum_le_sum fun j _ => Nat.div_le_self _ _
      _ = J.card * c.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ c * c.factorial := by
        refine Nat.mul_le_mul_right _ ?_
        have := Finset.card_le_card hJ
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  have hc1 : 1 ≤ c := by
    obtain ⟨j, hj⟩ := hne
    exact (hmem j hj).1.trans (hmem j hj).2
  have h1 : ¬ p ∣ S := fun h => by
    have := Nat.le_of_dvd hSpos h
    omega
  have h2 : ¬ p ∣ c.factorial := fun h => by
    have h3 := Nat.le_of_dvd hfac h
    have h4 := Nat.le_mul_of_pos_left c.factorial hc1
    omega
  rw [hsum, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h1,
    (padicNorm.nat_eq_one_iff _).2 h2, div_one]

/-- A large prime with a multiple in the interval divides `k`. -/
theorem prime_dvd {p a b c k : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hc : c * c.factorial < p)
    (hb : b < (c + 1) * p) (hm : ∃ j, a ≤ p * j ∧ p * j ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : p ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hpk
  have hp0 : 0 < p := hp.pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  set J : Finset ℕ := (Finset.Icc 1 c).filter fun j => a ≤ p * j ∧ p * j ≤ b with hJ
  have hT : (Finset.Icc a b).filter (fun m => p ∣ m) = J.image fun j => p * j := by
    ext m
    simp only [hJ, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨⟨?_, ?_⟩, h1, h2⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · subst h
          omega
        · exact h
      · have h3 : p * j < p * (c + 1) := by
          rw [Nat.mul_comm p (c + 1)]
          omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)
    · rintro ⟨j, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, Dvd.intro j rfl⟩
  have hne : J.Nonempty := by
    obtain ⟨j, h3, h4⟩ := hm
    refine ⟨j, ?_⟩
    simp only [hJ, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, h3, h4⟩
    · rcases Nat.eq_zero_or_pos j with h | h
      · rw [h] at h3
        omega
      · exact h
    · have h5 : p * j < p * (c + 1) := by
        rw [Nat.mul_comm p (c + 1)]
        omega
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h5)
  have hone := padicNorm_sum_eq_one (p := p) (Finset.filter_subset _ _ : J ⊆ _) hne hc
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) (fun m => p ∣ m)
    (fun m => (1 : ℚ) / m)
  have himg : ∑ m ∈ J.image (fun j => p * j), (1 : ℚ) / m
      = (∑ j ∈ J, (1 : ℚ) / j) / p := by
    rw [Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [div_div, mul_comm]
  rw [hT, himg] at hsplit
  set X : ℚ := ∑ j ∈ J, (1 : ℚ) / j with hX
  set R : ℚ := ∑ m ∈ (Finset.Icc a b).filter (fun m => ¬ p ∣ m), (1 : ℚ) / m with hR
  have hXeq : X = p * (1 - 1 / k - R) := by
    have h1 : X / p = 1 - 1 / k - R := by linarith
    rw [← h1]
    field_simp
  have hRle : padicNorm p R ≤ 1 := by
    refine padicNorm.sum_le' (fun m hm => ?_) zero_le_one
    exact (padicNorm_one_div (Finset.mem_filter.1 hm).2).le
  have hkle : padicNorm p ((1 : ℚ) / k) ≤ 1 := (padicNorm_one_div hpk).le
  have h1 : padicNorm p (1 - 1 / k) ≤ 1 :=
    padicNorm.sub.trans (max_le padicNorm.one.le hkle)
  have h2 : padicNorm p (1 - 1 / k - R) ≤ 1 := padicNorm.sub.trans (max_le h1 hRle)
  have h3 : padicNorm p X < 1 := by
    rw [hXeq, padicNorm.mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (padicNorm.nonneg _)
      padicNorm.padicNorm_p_lt_one_of_prime h2
  exact h3.ne hone

/-- A prime power with exactly one multiple in the interval divides `k`. -/
theorem pow_dvd {p t a b k m₀ : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (h₀ : m₀ ∈ Finset.Icc a b)
    (ha : 1 ≤ a) (hd : p ^ t ∣ m₀)
    (hu : ∀ m ∈ Finset.Icc a b, p ^ t ∣ m → m = m₀)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : p ^ t ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hpk
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hlt : ∀ m : ℕ, ¬ p ^ t ∣ m → padicNorm p ((1 : ℚ) / m) < (p : ℚ) ^ t := by
    intro m hm
    have h1 : (p : ℚ) ^ (-(t : ℤ)) < padicNorm p (m : ℚ) := by
      have h2 := (padicNorm.dvd_iff_norm_le (p := p) (n := t) (z := (m : ℤ))).not
      rw [Int.natCast_dvd_natCast, not_le] at h2
      exact_mod_cast h2.1 hm
    rw [padicNorm.div, padicNorm.one]
    rw [zpow_neg, zpow_natCast] at h1
    have h3 : (0 : ℚ) < (p : ℚ) ^ t := by positivity
    rw [div_lt_iff₀ (lt_trans (by positivity) h1)]
    have h4 := mul_lt_mul_of_pos_left h1 h3
    rwa [mul_inv_cancel₀ h3.ne'] at h4
  have hm0 : m₀ ≠ 0 := by
    have := (Finset.mem_Icc.1 h₀).1
    omega
  have hge : (p : ℚ) ^ t ≤ padicNorm p ((1 : ℚ) / m₀) := by
    have h2 := (padicNorm.dvd_iff_norm_le (p := p) (n := t) (z := (m₀ : ℤ))).1
      (Int.natCast_dvd_natCast.2 hd)
    rw [padicNorm.div, padicNorm.one]
    rw [zpow_neg, zpow_natCast, Int.cast_natCast] at h2
    have h0 : 0 < padicNorm p (m₀ : ℚ) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by exact_mod_cast hm0)).symm
    have h3 : (0 : ℚ) < (p : ℚ) ^ t := by positivity
    rw [le_div_iff₀ h0]
    have h4 := mul_le_mul_of_nonneg_left h2 h3.le
    rwa [mul_inv_cancel₀ h3.ne'] at h4
  have hsplit := Finset.add_sum_erase (Finset.Icc a b) (fun m => (1 : ℚ) / m) h₀
  have heq : (1 : ℚ) / m₀ = 1 - 1 / k - ∑ m ∈ (Finset.Icc a b).erase m₀, (1 : ℚ) / m := by
    linarith
  have hpt : (1 : ℚ) < (p : ℚ) ^ t := one_lt_pow₀ hp1 (by omega)
  have h1 : padicNorm p (1 - 1 / k) < (p : ℚ) ^ t :=
    padicNorm.sub.trans_lt (max_lt (by rw [padicNorm.one]; exact hpt) (hlt k hpk))
  have h2 : padicNorm p (∑ m ∈ (Finset.Icc a b).erase m₀, (1 : ℚ) / m) < (p : ℚ) ^ t := by
    refine padicNorm.sum_lt' (fun m hm => hlt m fun hdm => ?_) (by positivity)
    exact (Finset.mem_erase.1 hm).1 (hu m (Finset.mem_erase.1 hm).2 hdm)
  have h3 : padicNorm p ((1 : ℚ) / m₀) < (p : ℚ) ^ t := by
    rw [heq]
    exact padicNorm.sub.trans_lt (max_lt h1 h2)
  exact absurd hge (not_le.2 h3)

/-- The largest power of two with a multiple in the interval divides `k`. -/
theorem exists_two_pow {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : ∃ t : ℕ, 2 ^ t ∣ k ∧
      b + 1 - a < 2 ^ (t + 1) ∧ ¬ ∃ j, a ≤ 2 ^ (t + 1) * j ∧ 2 ^ (t + 1) * j ≤ b := by
  obtain ⟨t, ⟨j, hj1, hj2⟩, hmax⟩ : ∃ t, (∃ j, a ≤ 2 ^ t * j ∧ 2 ^ t * j ≤ b) ∧
      ¬ ∃ j, a ≤ 2 ^ (t + 1) * j ∧ 2 ^ (t + 1) * j ≤ b := by
    by_contra hno
    push Not at hno
    have hall : ∀ t, ∃ j, a ≤ 2 ^ t * j ∧ 2 ^ t * j ≤ b := by
      intro t
      induction t with
      | zero => exact ⟨a, by simp, by simpa using hab⟩
      | succ t ih =>
        obtain ⟨j, h1, h2⟩ := ih
        exact hno t ⟨j, h1, h2⟩
    obtain ⟨j, h1, h2⟩ := hall b
    have h3 : b < 2 ^ b := Nat.lt_two_pow_self
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at h1
      omega
    · have := Nat.le_mul_of_pos_right (2 ^ b) h0
      omega
  have hlen : b + 1 - a < 2 ^ (t + 1) := by
    by_contra hge
    push Not at hge
    refine hmax ⟨b / 2 ^ (t + 1), ?_, Nat.mul_div_le _ _⟩
    have h1 := Nat.div_add_mod b (2 ^ (t + 1))
    have h2 := Nat.mod_lt b (show 0 < 2 ^ (t + 1) by positivity)
    omega
  have hdvd : 2 ^ t ∣ k := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0]
      exact one_dvd k
    refine pow_dvd Nat.prime_two h0 (Finset.mem_Icc.2 ⟨hj1, hj2⟩) ha (Dvd.intro j rfl) ?_ hk
    rintro m hm ⟨i, rfl⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hm
    have key : ∀ u v : ℕ, u < v → a ≤ 2 ^ t * u → 2 ^ t * v ≤ b → False := by
      intro u v huv hu hv
      have h1 : 2 ^ t * (u + 1) ≤ 2 ^ t * v := Nat.mul_le_mul_left _ huv
      have h2 : 2 ^ t * u ≤ 2 ^ t * (u + 1) := Nat.mul_le_mul_left _ (Nat.le_succ u)
      rcases Nat.even_or_odd' u with ⟨w, hw | hw⟩
      · refine hmax ⟨w, ?_, ?_⟩
        · rw [pow_succ, Nat.mul_assoc, ← hw]
          exact hu
        · rw [pow_succ, Nat.mul_assoc, ← hw]
          omega
      · refine hmax ⟨w + 1, ?_, ?_⟩
        · rw [pow_succ, Nat.mul_assoc, show 2 * (w + 1) = u + 1 by omega]
          omega
        · rw [pow_succ, Nat.mul_assoc, show 2 * (w + 1) = u + 1 by omega]
          omega
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (key i j h hi1 hj2).elim
    · rw [h]
    · exact (key j i h hj1 hi2).elim
  exact ⟨t, hdvd, hlen, hmax⟩

/-- The first bound: `k` exceeds half the length of the interval. -/
theorem length_lt {a b k : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hk0 : 1 ≤ k)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : b + 1 - a < 2 * k := by
  obtain ⟨t, hdvd, hlen, -⟩ := exists_two_pow ha hab hk
  have h1 := Nat.le_of_dvd hk0 hdvd
  rw [pow_succ] at hlen
  omega

/-- For `2 a ≤ b` a power of two and a prime divide `k`. -/
theorem exists_dvd {a b k : ℕ} (ha : 1 ≤ a) (hab : 2 * a ≤ b) (hb : 3 ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) :
    ∃ t p : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ t ∧ b < 2 * 2 ^ t ∧ b < 2 * p ∧ 2 ^ t ∣ k ∧ p ∣ k := by
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 2) (by omega)
  have hp2' : p ≠ 2 ∨ b = 3 := by omega
  obtain ⟨p, hp, hpne, hp1, hp2⟩ : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ b < 2 * p ∧ p ≤ b := by
    rcases hp2' with h | h
    · exact ⟨p, hp, h, by omega, by omega⟩
    · exact ⟨3, Nat.prime_three, by norm_num, by omega, by omega⟩
  have hlog1 : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by omega)
  have hlog2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have hlog0 : 1 ≤ Nat.log 2 b := Nat.log_pos (by norm_num) (by omega)
  rw [pow_succ, Nat.mul_comm] at hlog2
  refine ⟨Nat.log 2 b, p, hp, hpne, hlog0, hlog2, hp1, ?_, ?_⟩
  · refine pow_dvd Nat.prime_two hlog0 (Finset.mem_Icc.2 ⟨by omega, hlog1⟩) ha dvd_rfl ?_ hk
    rintro m hm ⟨i, rfl⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hm
    rcases Nat.lt_trichotomy i 1 with h | h | h
    · have : i = 0 := by omega
      rw [this] at hi1
      omega
    · rw [h, Nat.mul_one]
    · have : 2 ^ Nat.log 2 b * 2 ≤ 2 ^ Nat.log 2 b * i := Nat.mul_le_mul_left _ h
      omega
  · have hc : 1 * Nat.factorial 1 < p := by
      rw [Nat.factorial_one]
      exact hp.one_lt
    exact prime_dvd hp ha hc (by omega) ⟨1, by omega, by omega⟩ hk

/-- The quadratic bound for `k`. -/
theorem sq_lt {a b k : ℕ} (ha : 1 ≤ a) (hk0 : 1 ≤ k) (hab : 2 * a ≤ b) (hb : 3 ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : b ^ 2 < 4 * k := by
  obtain ⟨t, p, hp, hpne, ht, h1, h2, d1, d2⟩ := exists_dvd ha hab hb hk
  have hc : Nat.Coprime (2 ^ t) p :=
    Nat.Coprime.pow_left t ((Nat.coprime_primes Nat.prime_two hp).2 hpne.symm)
  have hle := Nat.le_of_dvd hk0 (hc.mul_dvd_of_dvd_of_dvd d1 d2)
  calc b ^ 2 = b * b := by ring
    _ < (2 * 2 ^ t) * (2 * p) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    _ = 4 * (2 ^ t * p) := by ring
    _ ≤ 4 * k := Nat.mul_le_mul_left _ hle

/-- The cubic bound for `k`. -/
theorem cube_lt {a b k : ℕ} (ha : 1 ≤ a) (hk0 : 1 ≤ k) (hab : 2 * a ≤ b) (hb : 76 ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : b ^ 3 < 16 * k := by
  obtain ⟨t, p, hp, hpne, ht, h1, h2, d1, d2⟩ := exists_dvd ha hab (by omega) hk
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 4) (by omega)
  have hc : 3 * Nat.factorial 3 < q := by
    have : 3 * Nat.factorial 3 = 18 := rfl
    omega
  have d3 : q ∣ k := prime_dvd hq ha hc (by omega) ⟨2, by omega, by omega⟩ hk
  have c1 : Nat.Coprime (2 ^ t) p :=
    Nat.Coprime.pow_left t ((Nat.coprime_primes Nat.prime_two hp).2 hpne.symm)
  have c2 : Nat.Coprime (2 ^ t) q :=
    Nat.Coprime.pow_left t ((Nat.coprime_primes Nat.prime_two hq).2 (by omega))
  have c3 : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  have hd : 2 ^ t * p * q ∣ k :=
    (Nat.Coprime.mul_left c2 c3).mul_dvd_of_dvd_of_dvd (c1.mul_dvd_of_dvd_of_dvd d1 d2) d3
  have hle := Nat.le_of_dvd hk0 hd
  have h3 : b < 4 * q := by omega
  calc b ^ 3 = b * b * b := by ring
    _ < (2 * 2 ^ t) * (2 * p) * (4 * q) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
    _ = 16 * (2 ^ t * p * q) := by ring
    _ ≤ 16 * k := Nat.mul_le_mul_left _ hle

end HarmonicRegion
