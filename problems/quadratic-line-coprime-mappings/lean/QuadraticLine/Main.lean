import QuadraticLine.Base
import QuadraticLine.Scales
import QuadraticLine.Classes

/-!
# The base interval and the main theorem
-/

set_option autoImplicit false

namespace QuadraticLine

open Finset Filter Topology

variable {a b : ℤ}

theorem harm_le (L : ℕ) (hL : 1 ≤ L) : harm L ≤ 1 + Real.log L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have h1 : harm (m + 1) = ((harmonic m : ℚ) : ℝ) := by
    rw [harm, sum_range_succ', harmonic]
    push_cast
    simp
  rw [h1]
  refine (harmonic_le_one_add_log m).trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (0 : ℝ) < m := by exact_mod_cast hm
    gcongr
    linarith

/-- A power with ratio above one eventually dominates a cubic polynomial. -/
theorem eventually_cubic (c : ℝ) : ∃ i₁ : ℕ, ∀ i : ℕ, i₁ ≤ i →
    c * ((i : ℝ) + 1) ^ 3 ≤ (109 / 100 : ℝ) ^ i := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 109 / 100)
  have hε : (0 : ℝ) < 1 / (8 * (|c| + 1)) := by positivity
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  refine ⟨i₁ + 1, fun i hi => ?_⟩
  have h1 := hi₁ i (by omega)
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have hw : (0 : ℝ) < (109 / 100 : ℝ) ^ i := by positivity
  rw [div_lt_div_iff₀ hw (by positivity), one_mul] at h1
  have h2 : ((i : ℝ) + 1) ^ 3 ≤ 8 * (i : ℝ) ^ 3 := by
    calc ((i : ℝ) + 1) ^ 3 ≤ (2 * i) ^ 3 := by
          gcongr
          linarith
      _ = _ := by ring
  calc c * ((i : ℝ) + 1) ^ 3 ≤ (|c| + 1) * ((i : ℝ) + 1) ^ 3 := by
        gcongr
        linarith [le_abs_self c]
    _ ≤ (|c| + 1) * (8 * (i : ℝ) ^ 3) := by gcongr
    _ ≤ _ := by linarith

/-- The first numerical condition. -/
theorem numeric_first {R Φ K Y i z n H : ℝ} (hR : 1 ≤ R) (hΦ : 1 ≤ Φ) (hK1 : 1 ≤ K) (hY0 : 0 < Y)
    (hiR : 600 ≤ i) (hzR : i ≤ 200 * z) (hH0 : 0 ≤ H) (hharm : H ≤ K * (i + 1))
    (hn2 : n ≤ 2 * R * Y) (h5 : 1000000000000000 * (R * Φ) ≤ i)
    (h2 : 1200000000 * K ^ 2 * Φ * (i + 1) ^ 3 ≤ Y) :
    1000000 * (20 * n / z ^ 2 + 4 * H ^ 2 + 2) ≤ Y / (Φ * (i + 1)) / 100 := by
  have hz0 : 0 < z := by linarith
  have hi0 : 0 < i + 1 := by linarith
  have hΦ0 : 0 < Φ := by linarith
  have hR0 : 0 < R := by linarith
  have p1 : 1000000 * (20 * n / z ^ 2) ≤ Y / (Φ * (i + 1)) / 200 := by
    have q1 : i ^ 2 ≤ 40000 * z ^ 2 := by
      calc i ^ 2 ≤ (200 * z) ^ 2 := pow_le_pow_left₀ (by linarith) hzR 2
        _ = _ := by ring
    have q2 : 320000000000000 * (R * Φ) * (i + 1) ≤ i ^ 2 := by
      have q3 : 1000000000000000 * (R * Φ) * (i + 1) ≤ i * (i + 1) :=
        mul_le_mul_of_nonneg_right h5 hi0.le
      have q5 : i * (i + 1) ≤ 2 * i ^ 2 := by nlinarith
      have q6 : 0 ≤ R * Φ * (i + 1) := by positivity
      linarith
    have q4 : 8000000000 * (R * Φ) * (i + 1) ≤ z ^ 2 := by linarith
    rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1000000 * (20 * n) * (Φ * (i + 1) * 200)
        ≤ 1000000 * (20 * (2 * R * Y)) * (Φ * (i + 1) * 200) := by gcongr
      _ = Y * (8000000000 * (R * Φ) * (i + 1)) := by ring
      _ ≤ Y * z ^ 2 := mul_le_mul_of_nonneg_left q4 hY0.le
  have p2 : 1000000 * (4 * H ^ 2 + 2) ≤ Y / (Φ * (i + 1)) / 200 := by
    have q3 : 1 ≤ K * (i + 1) := by nlinarith
    have q2 : H ^ 2 ≤ (K * (i + 1)) ^ 2 := pow_le_pow_left₀ hH0 hharm 2
    have q1 : 4 * H ^ 2 + 2 ≤ 6 * K ^ 2 * (i + 1) ^ 2 := by nlinarith
    rw [div_div, le_div_iff₀ (by positivity)]
    calc 1000000 * (4 * H ^ 2 + 2) * (Φ * (i + 1) * 200)
        ≤ 1000000 * (6 * K ^ 2 * (i + 1) ^ 2) * (Φ * (i + 1) * 200) := by gcongr
      _ = 1200000000 * K ^ 2 * Φ * (i + 1) ^ 3 := by ring
      _ ≤ Y := h2
  linarith

/-- The second numerical condition. -/
theorem numeric_second {R Φ K Y i n H w q : ℝ} (hR : 1 ≤ R) (hΦ : 1 ≤ Φ) (hK1 : 1 ≤ K)
    (hY0 : 0 < Y) (hiR : 600 ≤ i) (hH0 : 0 ≤ H) (hharm : H ≤ K * (i + 1))
    (hn2 : n ≤ 2 * R * Y) (h3 : 1400000 * R * K * Φ ^ 2 * (i + 1) ^ 3 ≤ w) (hq : 0 ≤ q)
    (hqw : q * w ≤ Y) :
    100000 * (q * (n + 2 * n * H + 4 * n)) ≤ (Y / (Φ * (i + 1))) ^ 2 := by
  have hi0 : 0 < i + 1 := by linarith
  have q3 : 1 ≤ K * (i + 1) := by nlinarith
  have q1 : 1 + 2 * H + 4 ≤ 7 * K * (i + 1) := by linarith
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc 100000 * (q * (n + 2 * n * H + 4 * n)) * (Φ * (i + 1)) ^ 2
      = 100000 * (q * (n * (1 + 2 * H + 4))) * (Φ * (i + 1)) ^ 2 := by ring
    _ ≤ 100000 * (q * (2 * R * Y * (7 * K * (i + 1)))) * (Φ * (i + 1)) ^ 2 := by gcongr
    _ = q * (1400000 * R * K * Φ ^ 2 * (i + 1) ^ 3) * Y := by ring
    _ ≤ q * w * Y := by gcongr
    _ ≤ Y * Y := by gcongr
    _ = Y ^ 2 := (sq Y).symm

/-- The numerical conditions of `good_of_windows` at a large scale. -/
theorem numeric {R Φ : ℝ} (hR : 1 ≤ R) (hΦ : 1 ≤ Φ) : ∃ i₁ : ℕ, ∀ i : ℕ, i₁ ≤ i → ∀ n : ℕ,
    R * (6 / 5 : ℝ) ^ i ≤ n → (n : ℝ) ≤ 2 * R * (6 / 5 : ℝ) ^ i →
    6 ≤ i / 100 ∧
    1000000 * (20 * n / ((i / 100 : ℕ) : ℝ) ^ 2 + 4 * harm (2 * n) ^ 2 + 2)
      ≤ (6 / 5 : ℝ) ^ i / (Φ * (i + 1)) / 100 ∧
    100000 * (2 ^ (i / 100) * (n + 2 * n * harm (2 * n) + 4 * n))
      ≤ ((6 / 5 : ℝ) ^ i / (Φ * (i + 1))) ^ 2 ∧
    (16 : ℝ) ^ (i / 100) + 5 ≤ n / 3000 := by
  set K : ℝ := 1 + Real.log (4 * R) with hK
  have hK1 : 1 ≤ K := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * R)
    linarith
  have hRΦ : 0 < R * Φ := by positivity
  obtain ⟨i₂, hi₂⟩ := eventually_cubic (1200000000 * K ^ 2 * Φ)
  obtain ⟨i₃, hi₃⟩ := eventually_cubic (1400000 * R * K * Φ ^ 2)
  obtain ⟨i₄, hi₄⟩ := eventually_cubic 18000
  obtain ⟨i₅, hi₅⟩ := exists_nat_ge (1000000000000000 * (R * Φ))
  refine ⟨i₂ + i₃ + i₄ + i₅ + 600, fun i hi n hn1 hn2 => ?_⟩
  have h2 := hi₂ i (by omega)
  have h3 := hi₃ i (by omega)
  have h4 := hi₄ i (by omega)
  have h5 : 1000000000000000 * (R * Φ) ≤ i := hi₅.trans (by exact_mod_cast (by omega : i₅ ≤ i))
  set w : ℝ := (109 / 100 : ℝ) ^ i with hw
  set Y : ℝ := (6 / 5 : ℝ) ^ i with hY
  have hiR : (600 : ℝ) ≤ i := by exact_mod_cast (by omega : 600 ≤ i)
  have hw0 : 0 < w := by positivity
  have hY0 : 0 < Y := by positivity
  have hwY : w ≤ Y := by
    rw [hw, hY]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
  set z : ℕ := i / 100 with hz
  have hz1 : 100 * z ≤ i := by omega
  have hz2 : 6 ≤ z := by omega
  have hzR : (i : ℝ) ≤ 200 * z := by exact_mod_cast (by omega : i ≤ 200 * z)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hnn : 1 ≤ n := by
    have : 0 < n := by exact_mod_cast hn0
    omega
  -- the harmonic sum
  have hharm : harm (2 * n) ≤ K * (i + 1) := by
    refine (harm_le _ (by omega)).trans ?_
    have e1 : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log (4 * R * Y) := by
      apply Real.log_le_log
      · push_cast
        linarith
      · push_cast
        linarith
    have e2 : Real.log (4 * R * Y) = Real.log (4 * R) + i * Real.log (6 / 5) := by
      rw [Real.log_mul (by positivity) (by positivity), hY, Real.log_pow]
    have e3 : Real.log (6 / 5) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5)
      linarith
    have e4 : (i : ℝ) * Real.log (6 / 5) ≤ i * 1 := by gcongr
    nlinarith
  have hH0 := harm_nonneg (2 * n)
  -- the powers of two and four
  have h16z : (16 : ℝ) ^ z * w ≤ Y := by
    have q1 : Y = (120 / 109 : ℝ) ^ i * w := by
      rw [hY, hw, ← mul_pow]
      norm_num
    have q2 : (16 : ℝ) ^ z ≤ (120 / 109 : ℝ) ^ i := by
      calc (16 : ℝ) ^ z ≤ ((120 / 109 : ℝ) ^ 32) ^ z :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) z
        _ = (120 / 109 : ℝ) ^ (32 * z) := (pow_mul _ _ _).symm
        _ ≤ (120 / 109 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [q1]
    gcongr
  have h2z : (2 : ℝ) ^ z * w ≤ Y := by
    refine le_trans ?_ h16z
    gcongr
    norm_num
  refine ⟨hz2, ?_, ?_, ?_⟩
  · exact numeric_first hR hΦ hK1 hY0 hiR hzR hH0 hharm hn2 h5 (h2.trans hwY)
  · exact numeric_second hR hΦ hK1 hY0 hiR hH0 hharm hn2 h3 (by positivity) h2z
  · have q1 : (18000 : ℝ) ≤ w := by
      refine le_trans ?_ h4
      have : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have q2 : (1 : ℝ) ≤ 16 ^ z := one_le_pow₀ (by norm_num)
    rw [le_div_iff₀ (by norm_num)]
    calc ((16 : ℝ) ^ z + 5) * 3000 ≤ (16 : ℝ) ^ z * 18000 := by linarith
      _ ≤ (16 : ℝ) ^ z * w := by gcongr
      _ ≤ Y := h16z
      _ ≤ R * Y := le_mul_of_one_le_left hY0.le hR
      _ ≤ n := hn1

/-- There are arbitrarily large base intervals of good lengths. -/
theorem exists_base {α₀ δ : QuadraticAlgebra ℤ a b} (h : IsCoprime α₀ δ) {m c : ℕ}
    (hm : 0 < m) (hc : Nat.Coprime c m)
    (hcls : ∀ p : ℕ, p.Prime → p ≡ c [MOD m] → ¬ IsSquare ((b ^ 2 + 4 * a : ℤ) : ZMod p))
    (hΔ : lineDet α₀ δ ≠ 0) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpi : IsInert (b ^ 2 + 4 * a) (lineDet α₀ δ) p)
    (hqi : IsInert (b ^ 2 + 4 * a) (lineDet α₀ δ) q) (B₀ : ℕ) :
    ∃ B : ℕ, B₀ ≤ B ∧ ∀ n, B ≤ n → 100 * n ≤ 102 * B → Good α₀ δ n := by
  obtain ⟨R₀, hR₀⟩ := exists_pow_mul_pow hp hq hpq (θ := 201 / 200) (by norm_num)
  obtain ⟨R, hR⟩ := exists_nat_ge (max 1 (2 * R₀))
  have hR1 : (1 : ℝ) ≤ R := (le_max_left _ _).trans hR
  have hR2 : 2 * R₀ ≤ R := (le_max_right _ _).trans hR
  obtain ⟨x₁, y₁, hM1, hM1'⟩ := hR₀ (6 / 10 * R) (by linarith)
  obtain ⟨x₂, y₂, hM2, hM2'⟩ := hR₀ (105 / 100 * R) (by linarith)
  set M₁ : ℕ := p ^ x₁ * q ^ y₁ with hM₁
  set M₂ : ℕ := p ^ x₂ * q ^ y₂ with hM₂
  have c1 : (M₁ : ℝ) = (p : ℝ) ^ x₁ * (q : ℝ) ^ y₁ := by rw [hM₁]; push_cast; rfl
  have c2 : (M₂ : ℝ) = (p : ℝ) ^ x₂ * (q : ℝ) ^ y₂ := by rw [hM₂]; push_cast; rfl
  rw [← c1] at hM1 hM1'
  rw [← c2] at hM2 hM2'
  have i1 : IsInert (b ^ 2 + 4 * a) (lineDet α₀ δ) M₁ := (hpi.pow x₁).mul (hqi.pow y₁)
  have i2 : IsInert (b ^ 2 + 4 * a) (lineDet α₀ δ) M₂ := (hpi.pow x₂).mul (hqi.pow y₂)
  have hM₁0 : 0 < M₁ := by rw [hM₁]; exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hM₂0 : 0 < M₂ := by rw [hM₂]; exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hΦ : (1 : ℝ) ≤ 2 * m.totient := by
    have h1 : 1 ≤ m.totient := Nat.totient_pos.2 hm
    have h2 : (1 : ℝ) ≤ m.totient := by exact_mod_cast h1
    linarith
  obtain ⟨i₁, hi₁⟩ := numeric hR1 hΦ
  obtain ⟨i₂, hi₂⟩ := eventually_cubic 200
  obtain ⟨i, hi, T, hT, hTc⟩ := exists_scale hm hc hΔ (l := 6 / 5) (by norm_num)
    (i₁ + i₂ + B₀)
  set Y : ℝ := (6 / 5 : ℝ) ^ i with hY
  have hY0 : 0 < Y := by positivity
  have hYi : 200 * ((i : ℝ) + 1) ≤ Y := by
    have h1 := hi₂ i (by omega)
    have h2 : (109 / 100 : ℝ) ^ i ≤ Y := by
      rw [hY]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
    have h3 : (i : ℝ) + 1 ≤ ((i : ℝ) + 1) ^ 3 := by
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      exact le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hRY : Y ≤ R * Y := le_mul_of_one_le_left hY0.le hR1
  have hB₀i : (B₀ : ℝ) ≤ i := by exact_mod_cast (by omega : B₀ ≤ i)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  refine ⟨⌈(R : ℝ) * Y⌉₊, ?_, ?_⟩
  · have : (B₀ : ℝ) ≤ (⌈(R : ℝ) * Y⌉₊ : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      linarith
    exact_mod_cast this
  intro n hn1 hn2
  have hB1 : (R : ℝ) * Y ≤ (⌈(R : ℝ) * Y⌉₊ : ℝ) := Nat.le_ceil _
  have hB2 : (⌈(R : ℝ) * Y⌉₊ : ℝ) < R * Y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn1' : (⌈(R : ℝ) * Y⌉₊ : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2' : 100 * (n : ℝ) ≤ 102 * (⌈(R : ℝ) * Y⌉₊ : ℝ) := by exact_mod_cast hn2
  obtain ⟨hz, C1, C2, C3⟩ := hi₁ i (by omega) n (hB1.trans hn1') (by linarith)
  have hm₀ : 0 < Y / (2 * m.totient * ((i : ℝ) + 1)) := by positivity
  have hbig : 200 ≤ (R : ℝ) * Y := by linarith
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine good_of_windows h hn3 hz hm₀ (T := T.image (M₁ * ·)) (T' := T.image (M₂ * ·))
    ?_ ?_ ?_ ?_ C1 C2 C3
  · intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
    obtain ⟨a1, a2, a3, a4, a5⟩ := hT y hy
    rw [pow_succ] at a5
    have u1 : 6 / 10 * R * Y ≤ (M₁ : ℝ) * y := by gcongr
    have u2 : (M₁ : ℝ) * y ≤ 201 / 200 * (6 / 10 * R) * (Y * (6 / 5)) := by gcongr
    refine ⟨i1.mul (isInert_prime a1 (hcls y a1 a2) a3), ?_, ?_⟩
    · have : (n : ℝ) + 8 ≤ 2 * (M₁ * y) := by linarith
      exact_mod_cast this
    · have : (M₁ : ℝ) * y + 3 ≤ n := by linarith
      exact_mod_cast this
  · intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
    obtain ⟨a1, a2, a3, a4, a5⟩ := hT y hy
    rw [pow_succ] at a5
    have u1 : 105 / 100 * R * Y ≤ (M₂ : ℝ) * y := by gcongr
    have u2 : (M₂ : ℝ) * y ≤ 201 / 200 * (105 / 100 * R) * (Y * (6 / 5)) := by gcongr
    refine ⟨i2.mul (isInert_prime a1 (hcls y a1 a2) a3), ?_, ?_⟩
    · have : (n : ℝ) + 1 ≤ M₂ * y := by linarith
      exact_mod_cast this
    · have : 2 * ((M₂ : ℝ) * y) + 8 ≤ 3 * n := by linarith
      exact_mod_cast this
  · rwa [card_image_of_injective _ fun _ _ hab => Nat.eq_of_mul_eq_mul_left hM₁0 hab]
  · rwa [card_image_of_injective _ fun _ _ hab => Nat.eq_of_mul_eq_mul_left hM₂0 hab]

theorem exists_inert_prime {m c : ℕ} (hm : 0 < m) (hc : Nat.Coprime c m) {D d : ℤ}
    (hcls : ∀ p : ℕ, p.Prime → p ≡ c [MOD m] → ¬ IsSquare ((D : ℤ) : ZMod p)) (hd : d ≠ 0)
    (N : ℕ) : ∃ p : ℕ, N < p ∧ p.Prime ∧ IsInert D d p := by
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (N + d.natAbs) hm.ne' hc
  refine ⟨p, by omega, hp, isInert_prime hp (hcls p hp hmod) fun hdvd => ?_⟩
  have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hd) (Int.natCast_dvd.1 hdvd)
  omega

theorem pt_injective {α₀ δ : QuadraticAlgebra ℤ a b} (hδ : IsCoprime δ.re δ.im) :
    Function.Injective (pt α₀ δ) := by
  intro i j hij
  have hre := congrArg QuadraticAlgebra.re hij
  have him := congrArg QuadraticAlgebra.im hij
  rw [pt_re, pt_re] at hre
  rw [pt_im, pt_im] at him
  have h0 : (0 : ℤ) ∣ i - j := dvd_of_dvd_direction hδ
    ⟨0, by linear_combination hre⟩ ⟨0, by linear_combination him⟩
  have := zero_dvd_iff.1 h0
  linarith

/-- Good lengths give coprime mappings of Gaussian integers. -/
theorem Good.mapping {α₀ δ : QuadraticAlgebra ℤ a b} (hδ : IsCoprime δ.re δ.im) {n : ℕ}
    (hn : Good α₀ δ n) (k : ℤ) : ∃ f : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b,
      Set.BijOn f (segment α₀ δ k n) (segment α₀ δ (k + n) n) ∧
        ∀ α ∈ segment α₀ δ k n, IsCoprime α (f α) := by
  obtain ⟨g, hg, hc⟩ := hn k
  have hinj := pt_injective (α₀ := α₀) hδ
  have hleft := Function.leftInverse_invFun hinj
  have e : (k : ℤ) + n + n = k + 2 * n := by ring
  refine ⟨fun α => pt α₀ δ (g (Function.invFun (pt α₀ δ) α)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    dsimp only
    rw [hleft j]
    refine ⟨g j, ?_, rfl⟩
    rw [e]
    exact hg.mapsTo hj
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    dsimp only at hij
    rw [hleft i, hleft j] at hij
    rw [hg.injOn hi hj (hinj hij)]
  · rintro _ ⟨j, hj, rfl⟩
    rw [e] at hj
    obtain ⟨i, hi, rfl⟩ := hg.surjOn hj
    refine ⟨pt α₀ δ i, ⟨i, hi, rfl⟩, ?_⟩
    dsimp only
    rw [hleft i]
  · rintro _ ⟨j, hj, rfl⟩
    dsimp only
    rw [hleft j]
    exact hc j hj

/-- Coprime mappings exist between all long contiguous intervals of every primitive line of nonzero
determinant in a quadratic ring whose discriminant is not a square. -/
theorem main : Statement := by
  intro a b hD α₀ δ hδ h hΔ
  obtain ⟨m, c, hm, hc, hcls⟩ := exists_class hD
  obtain ⟨p, -, hp, hpi⟩ := exists_inert_prime hm hc hcls hΔ 0
  obtain ⟨q, hqp, hq, hqi⟩ := exists_inert_prime hm hc hcls hΔ p
  have hpq : p ≠ q := hqp.ne
  obtain ⟨B₀, hB₀⟩ := good_of_base h hp hq hpq hpi hqi
  obtain ⟨B, hB, hbase⟩ := exists_base h hm hc hcls hΔ hp hq hpq hpi hqi B₀
  exact ⟨B, fun n hn k => (hB₀ B hB hbase n hn.le).mapping hδ k⟩

end QuadraticLine
