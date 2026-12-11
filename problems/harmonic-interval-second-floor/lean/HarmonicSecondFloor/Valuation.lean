import Mathlib

set_option autoImplicit false

namespace HarmonicSecondFloor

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

/-- A large prime which is not longer than the interval divides `k`. -/
theorem prime_dvd {p a b c k : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hc : c * c.factorial < p)
    (hb : b < (c + 1) * p) (hN : p + a ≤ b + 1)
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
    have h1 := Nat.div_add_mod b p
    have h2 := Nat.mod_lt b hp0
    have h3 : a ≤ p * (b / p) := by omega
    have h4 : p * (b / p) ≤ b := by omega
    refine ⟨b / p, ?_⟩
    simp only [hJ, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, h3, h4⟩
    · rcases Nat.eq_zero_or_pos (b / p) with h | h
      · rw [h] at h3
        omega
      · exact h
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp0).2 hb)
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

/-- The threshold for the primes used below. -/
@[irreducible] def threshold : ℕ := 15 * Nat.factorial 15

/-- The first bound: `k` exceeds half the length of the interval. -/
theorem length_lt {a b k : ℕ} (ha : 1 ≤ a) (hk0 : 1 ≤ k) (hN : 3 * a ≤ 2 * b + 2)
    (hab : a ≤ b) (hbig : 2 * threshold + 2 ≤ b + 1 - a)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : b + 1 - a < 2 * k := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ((b + 1 - a) / 2) (by omega)
  have hc : threshold < p := by omega
  unfold threshold at hc
  have h3 := Nat.le_of_dvd hk0 (prime_dvd hp ha hc (by omega) (by omega) hk)
  omega

/-- The second bound: `k` is at least of cubic size. -/
theorem cube_lt {a b k : ℕ} (ha : 1 ≤ a) (hk0 : 1 ≤ k) (hab : 2 * a ≤ b)
    (hbig : 16 * threshold + 16 ≤ b)
    (hk : ∑ m ∈ Finset.Icc a b, (1 : ℚ) / m + 1 / k = 1) : b ^ 3 < 512 * k := by
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 4) (by omega)
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 8) (by omega)
  obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 16) (by omega)
  have key : ∀ s : ℕ, s.Prime → b / 16 < s → s ≤ b / 2 → s ∣ k := by
    intro s hs h1 h2
    have hc : threshold < s := by omega
    unfold threshold at hc
    exact prime_dvd hs ha hc (by omega) (by omega) hk
  have dp := key p hp (by omega) (by omega)
  have dq := key q hq (by omega) (by omega)
  have dr := key r hr (by omega) (by omega)
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 (by omega)
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (by omega)
  have hd : p * q * r ∣ k :=
    (Nat.Coprime.mul_left cpr cqr).mul_dvd_of_dvd_of_dvd (cpq.mul_dvd_of_dvd_of_dvd dp dq) dr
  have hle := Nat.le_of_dvd hk0 hd
  have e1 : b < 4 * p := by omega
  have e2 : b < 8 * q := by omega
  have e3 : b < 16 * r := by omega
  calc b ^ 3 = b * b * b := by ring
    _ < (4 * p) * (8 * q) * (16 * r) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt e1 e2) e3
    _ = 512 * (p * q * r) := by ring
    _ ≤ 512 * k := Nat.mul_le_mul_left _ hle

end HarmonicSecondFloor
