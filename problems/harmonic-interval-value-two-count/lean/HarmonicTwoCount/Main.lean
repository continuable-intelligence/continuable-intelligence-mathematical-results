import HarmonicTwoCount.Window

/-!
# The main theorems

* `nearSet n₀`: the solutions with `a < bigA` or with a convergent index below `n₀` lie in
  the box `a ≤ nearSide n₀`, `b ≤ 9 · nearSide n₀`, `nearSide n₀ = bigA + (2 n₀ + 5) Q n₀`
  (`d² = err · (m + fpart n) < (2/3)(2n + 5)`, `den = Q (n+1) ≤ Q n₀`, `a < b + 1 - a`).
* `main_convergent : ConvergentStatement` from `exists_conv_of_quality`, `convergent_eq`, `window`
  and the tail of the window (`exists_tail`).
* Far out (`n ≥ 32`, window of width `1`): two solutions with indices `n < n'` have
  `7 (2n + 3) < 5 (2n' + 3)` (the integer `d² m' - d'² m` would lie in `(0, 1)`: its main term is
  `2 s (m'/m - m/m') ≤ 2 s (7/5 - 5/7) < 0.837`), and equal indices give equal solutions.
* `main_explicit : count ≤ nearBound + 3 log (log X) + 6`, `nearBound = (L + 1)(9 L + 1)`
  for `L = nearSide 32`: the far solutions are mapped injectively to `⌊log m / log (7/5)⌋`,
  `m ≤ 5 log X` (`3ⁿ ≤ Q (n+1) ≤ X`), `1 / log (7/5) < 3`, `3 log 5 < 5`; then `main`.
-/

set_option autoImplicit false

namespace HarmonicTwoCount

open HarmonicIntervalTwo (P Q cothOne ratio err err_bounds bigA bigA_le le_nine_mul two_mul_le
  Q_nonneg Q_mono log_ratio_lower)

/-- The fraction of `x` is the convergent `P (n+1) / Q (n+1)`. -/
def IsConvAt (x : ℕ × ℕ) (n : ℕ) : Prop :=
  ((ratio x.1 x.2).den : ℤ) = Q (n + 1) ∧ (ratio x.1 x.2).num = P (n + 1)

/-- The solutions with small `a` or with a convergent index below `n₀`. -/
def nearSet (n₀ : ℕ) : Set (ℕ × ℕ) :=
  {x | x ∈ solutions ∧ (x.1 < bigA ∨ ∃ n < n₀, IsConvAt x n)}

/-- The side of the box that contains `nearSet n₀`. -/
noncomputable def nearSide (n₀ : ℕ) : ℕ := bigA + (2 * n₀ + 5) * (Q n₀).toNat

/-- The near solutions lie in an explicit box. -/
theorem nearSet_subset (n₀ : ℕ) : nearSet n₀ ⊆
    ((Finset.Icc 0 (nearSide n₀) ×ˢ Finset.Icc 0 (9 * nearSide n₀) : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) := by
  rintro ⟨a, b⟩ ⟨hx, hor⟩
  have hx' := hx
  obtain ⟨ha, hab, k, hk0, hk⟩ := hx'
  simp only at ha hab hk hor
  have hb := le_nine_mul ha hab hk
  have haL : a ≤ nearSide n₀ := by
    unfold nearSide
    rcases hor with h | ⟨n, hn, hc⟩
    · generalize (2 * n₀ + 5) * (Q n₀).toNat = W
      omega
    · by_cases hbig : bigA ≤ a
      · have he2 := (err_bounds hbig hab hk0 hk).2
        have he1 := (err_bounds hbig hab hk0 hk).1
        have hq := err_eq_qual hx hbig hc.1 hc.2
        have hex := quality_exact n
        have hf2 := fpart_le_two n
        have hf0 := fpart_nonneg n
        simp only at hq
        have hd2 : ((divisor (a, b) : ℕ) : ℝ) ^ 2 < 2 * n + 5 := by
          have e : ((divisor (a, b) : ℕ) : ℝ) ^ 2 = err a b * ((2 * n + 3 : ℝ) + fpart n) := by
            rw [hq, mul_assoc, mul_comm (qual n), hex, mul_one]
          rw [e]
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        have hd : divisor (a, b) ≤ 2 * n₀ + 5 := by
          have h1 : (1 : ℝ) ≤ (divisor (a, b) : ℝ) := by exact_mod_cast divisor_pos hx
          have h2 : ((divisor (a, b) : ℕ) : ℝ) < 2 * n + 5 := by nlinarith
          have h3 : divisor (a, b) < 2 * n + 5 := by exact_mod_cast h2
          omega
        have hden : (ratio a b).den ≤ (Q n₀).toNat := by
          have h1 : ((ratio a b).den : ℤ) ≤ Q n₀ := hc.1 ▸ Q_mono (by omega)
          have h2 : (((Q n₀).toNat : ℕ) : ℤ) = Q n₀ := Int.toNat_of_nonneg (Q_nonneg n₀)
          have h3 : ((ratio a b).den : ℤ) ≤ (((Q n₀).toNat : ℕ) : ℤ) := by rw [h2]; exact h1
          exact_mod_cast h3
        have hlen := length_eq ha hab
        have hmul : b + 1 - a ≤ (2 * n₀ + 5) * (Q n₀).toNat := by
          rw [hlen]
          exact Nat.mul_le_mul hd hden
        have h2a := two_mul_le (show 3 ≤ a by unfold bigA at hbig; omega) hab hk0 hk
        generalize (2 * n₀ + 5) * (Q n₀).toNat = W at hmul ⊢
        omega
      · generalize (2 * n₀ + 5) * (Q n₀).toNat = W
        omega
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  omega

theorem nearSet_finite (n₀ : ℕ) : (nearSet n₀).Finite :=
  (Finset.finite_toSet _).subset (nearSet_subset n₀)

theorem nearSet_ncard_le (n₀ : ℕ) :
    (nearSet n₀).ncard ≤ (nearSide n₀ + 1) * (9 * nearSide n₀ + 1) := by
  have h := Set.ncard_le_ncard (nearSet_subset n₀) (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Finset.card_product, Nat.card_Icc, Nat.card_Icc] at h

/-! ### The limit law -/

/-- The window shrinks: for every `ε > 0` it is at most `ε` from some index on. -/
theorem exists_tail (ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    33 / (2 * (n : ℝ) + 3) + 21636 * (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) / Q (n + 1)
      ≤ ε := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1 : ℝ) < 3 by norm_num)
  have h1 := h.eventually_le_const (show (0 : ℝ) < ε / (2 * 21636 * 2401) by positivity)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 h1
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (33 / ε)
  refine ⟨max (max 3 n₁) n₂, le_trans (le_max_left _ _) (le_max_left _ _), fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn2R : (n₂ : ℝ) ≤ n := by exact_mod_cast hn2
  have hA : 33 / (2 * (n : ℝ) + 3) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn₂
    nlinarith
  have hpow : (3 : ℝ) ^ n ≤ Q (n + 1) := by exact_mod_cast Q_ge_pow n
  have hQ := Q_succ_pos n
  have h4 := hn₁ n hn1
  rw [div_le_iff₀ (by positivity)] at h4
  have hm : (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) ≤ 2401 * (n : ℝ) ^ 4 := by
    have e1 : (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) ≤ (2 * (n : ℝ) + 5) ^ 4 := by
      have : (2 * (n : ℝ) + 3) ^ 3 ≤ (2 * (n : ℝ) + 5) ^ 3 := by gcongr; linarith
      calc (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) ≤ (2 * (n : ℝ) + 5) ^ 3 * (2 * n + 5) :=
            mul_le_mul this (by linarith) (by positivity) (by positivity)
        _ = (2 * (n : ℝ) + 5) ^ 4 := by ring
    have e2 : (2 * (n : ℝ) + 5) ^ 4 ≤ (7 * (n : ℝ)) ^ 4 := by gcongr; linarith
    linarith [show (7 * (n : ℝ)) ^ 4 = 2401 * (n : ℝ) ^ 4 by ring]
  have hB : 21636 * (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) / Q (n + 1) ≤ ε / 2 := by
    rw [div_le_iff₀ hQ]
    have h5 : 21636 * (2 * (n : ℝ) + 3) ^ 3 * ((2 * n + 3) + 2) ≤ 21636 * (2401 * (n : ℝ) ^ 4) := by
      linarith
    have h6 : 21636 * (2401 * (n : ℝ) ^ 4) ≤ ε / 2 * 3 ^ n := by
      have := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 21636 * 2401 by norm_num)
      have e : 21636 * 2401 * (ε / (2 * 21636 * 2401) * 3 ^ n) = ε / 2 * 3 ^ n := by
        field_simp
      linarith
    have h7 : ε / 2 * 3 ^ n ≤ ε / 2 * (Q (n + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith
  linarith

theorem ratio_eq_cast (x : ℕ × ℕ) (hab : x.1 ≤ x.2) :
    ratio x.1 x.2 = ((x.1 + x.2 : ℚ) / ((x.2 : ℚ) - x.1 + 1) : ℚ) := by
  unfold ratio
  rw [Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

theorem ratio_eq_conv {x : ℕ × ℕ} {n : ℕ} (hc : IsConvAt x n) :
    ratio x.1 x.2 = (P (n + 1) : ℚ) / Q (n + 1) := by
  have h := Rat.num_div_den (ratio x.1 x.2)
  have hden : ((ratio x.1 x.2).den : ℚ) = (Q (n + 1) : ℚ) := by exact_mod_cast hc.1
  have hnum : ((ratio x.1 x.2).num : ℚ) = (P (n + 1) : ℚ) := by exact_mod_cast hc.2
  rw [← h, hden, hnum]

/-- All but finitely many solutions satisfy the limit law. -/
theorem main_convergent : ConvergentStatement := by
  intro ε hε
  obtain ⟨n₀, h3, hn₀⟩ := exists_tail ε hε
  refine (nearSet_finite n₀).subset ?_
  rintro x ⟨hx, hne⟩
  refine ⟨hx, ?_⟩
  by_contra hfar
  push Not at hfar
  obtain ⟨ha, hfar⟩ := hfar
  obtain ⟨n, hc1, hc2⟩ := far_conv hx ha
  have hnn : n₀ ≤ n := by
    by_contra hlt
    push Not at hlt
    exact hfar n hlt ⟨hc1, hc2⟩
  have hw := window hx ha hc1 hc2 (h3.trans hnn)
  apply hne
  refine ⟨n, ?_, ?_⟩
  · rw [convergent_eq, ← ratio_eq_cast x hx.2.1]
    exact ratio_eq_conv ⟨hc1, hc2⟩
  · rw [limitErr_eq, show 6 * (Real.sinh 2 / 6) = Real.sinh 2 by ring] at hw
    exact hw.trans (hn₀ n hnn)

/-! ### Lacunarity of the far indices -/

/-- The algebra of `far_gap`: two windows of width `1` at `m + 2 ≤ m' ≤ (7/5) m` put the number
`u m' - u' m` strictly between `0` and `1`. -/
theorem gap_alg {s m m' u u' : ℝ} (hs1 : 3 / 5 < s) (hs2 : s < 61 / 100) (hm : 67 ≤ m)
    (hmm : m + 2 ≤ m') (hr : 5 * m' ≤ 7 * m)
    (hA : |m ^ 3 * (u - s * (m + 2 / m)) - 6 * s| ≤ 1)
    (hA' : |m' ^ 3 * (u' - s * (m' + 2 / m')) - 6 * s| ≤ 1) :
    0 < u * m' - u' * m ∧ u * m' - u' * m < 1 := by
  have hm0 : 0 < m := by linarith
  have hm'0 : 0 < m' := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = m ^ 3 * (u - s * (m + 2 / m)) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = m' ^ 3 * (u' - s * (m' + 2 / m')) := ⟨_, rfl⟩
  rw [← hB] at hA
  rw [← hB'] at hA'
  obtain ⟨b1, b2⟩ := abs_le.1 hA
  obtain ⟨b1', b2'⟩ := abs_le.1 hA'
  have hu : u = s * (m + 2 / m) + B / m ^ 3 := by rw [hB]; field_simp; ring
  have hu' : u' = s * (m' + 2 / m') + B' / m' ^ 3 := by rw [hB']; field_simp; ring
  have hW : 0 < m ^ 3 * m' ^ 3 := by positivity
  have hid : (u * m' - u' * m) * (m ^ 3 * m' ^ 3)
      = 2 * s * m ^ 2 * m' ^ 2 * (m' ^ 2 - m ^ 2) + m' ^ 4 * B - m ^ 4 * B' := by
    rw [hu, hu']
    field_simp
    ring
  have hmm' : 0 ≤ m + 2 := by linarith
  have k2 : (m + 2) ^ 2 ≤ m' ^ 2 := pow_le_pow_left₀ hmm' hmm 2
  have k1 : 4 * m + 4 ≤ m' ^ 2 - m ^ 2 := by nlinarith
  have k0 : 0 ≤ m' ^ 2 - m ^ 2 := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hB'0 : 0 ≤ B' := by linarith
  have hm2 : 0 < m ^ 2 := by positivity
  have hm'2 : 0 < m' ^ 2 := by positivity
  have hmm2 : m ^ 2 ≤ m' ^ 2 := by linarith
  constructor
  · have l0 : m ^ 2 * (4 * m + 4) ≤ m' ^ 2 * (m' ^ 2 - m ^ 2) :=
      mul_le_mul hmm2 k1 (by positivity) hm'2.le
    have l1 := mul_le_mul_of_nonneg_left l0 (show 0 ≤ 2 * s * m ^ 2 by positivity)
    have e1 : 2 * s * m ^ 2 * (m' ^ 2 * (m' ^ 2 - m ^ 2))
        = 2 * s * m ^ 2 * m' ^ 2 * (m' ^ 2 - m ^ 2) := by
      ring
    have e2 : 2 * s * m ^ 2 * (m ^ 2 * (4 * m + 4)) - m ^ 4 * (6 * s + 1)
        = m ^ 4 * (8 * s * m + 2 * s - 1) := by ring
    have l2 : m ^ 4 * B' ≤ m ^ 4 * (6 * s + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have l3 : 0 ≤ m' ^ 4 * B := by positivity
    have l4 : 0 < m ^ 4 * (8 * s * m + 2 * s - 1) := by
      have : 0 < 8 * s * m := by positivity
      have : 0 < 8 * s * m + 2 * s - 1 := by linarith
      positivity
    have hpos : 0 < (u * m' - u' * m) * (m ^ 3 * m' ^ 3) := by rw [hid]; linarith
    exact pos_of_mul_pos_left hpos hW.le
  · have hr' : 0 ≤ (m' - m) * (7 * m - 5 * m') :=
      mul_nonneg (by linarith) (by linarith)
    have t1 : 5 * (m' ^ 2 - m ^ 2) ≤ 12 * m * (m' - m) := by nlinarith
    have a1 : 2 * s * (m' ^ 2 - m ^ 2) ≤ 366 / 125 * m * (m' - m) := by
      have : 2 * s * (m' ^ 2 - m ^ 2) ≤ 61 / 50 * (m' ^ 2 - m ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) k0
      linarith
    have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ m ^ 2 * m' ^ 2 by positivity)
    have e3 : m ^ 2 * m' ^ 2 * (2 * s * (m' ^ 2 - m ^ 2))
        = 2 * s * m ^ 2 * m' ^ 2 * (m' ^ 2 - m ^ 2) := by ring
    have e4 : m ^ 2 * m' ^ 2 * (366 / 125 * m * (m' - m))
        = m' ^ 2 * (366 / 125 * m ^ 3 * (m' - m)) := by ring
    have t3 : m' ^ 4 * B ≤ m' ^ 4 * (233 / 50) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e5 : m' ^ 4 * (233 / 50) = m' ^ 2 * (233 / 50 * m' ^ 2) := by ring
    have t4 : 0 ≤ m ^ 4 * B' := by positivity
    have v : 241 / 125 * m' - 366 / 125 * m ≤ -(143 / 625) * m := by linarith
    have u1 := mul_le_mul_of_nonneg_left v (show 0 ≤ m ^ 3 by positivity)
    have e6 : m ^ 3 * (241 / 125 * m' - 366 / 125 * m) = 366 / 125 * m ^ 3 * (m' - m) - m ^ 3 * m'
        + 0 := by ring
    have e7 : m ^ 3 * (-(143 / 625) * m) = -(143 / 625) * m ^ 4 := by ring
    have u2 : m' ^ 2 ≤ (7 / 5 * m) ^ 2 := pow_le_pow_left₀ hm'0.le (by linarith) 2
    have e8 : (7 / 5 * m) ^ 2 = 49 / 25 * m ^ 2 := by ring
    have hm4489 : 4489 ≤ m ^ 2 := by nlinarith
    have u3 := mul_le_mul_of_nonneg_left hm4489 (show 0 ≤ m ^ 2 by positivity)
    have e9 : m ^ 2 * m ^ 2 = m ^ 4 := by ring
    have t5 : 366 / 125 * m ^ 3 * (m' - m) + 233 / 50 * m' ^ 2 < m ^ 3 * m' := by
      linarith
    have t6 := mul_lt_mul_of_pos_left t5 hm'2
    have e10 : m' ^ 2 * (m ^ 3 * m') = 1 * (m ^ 3 * m' ^ 3) := by ring
    have e11 : m' ^ 2 * (366 / 125 * m ^ 3 * (m' - m) + 233 / 50 * m' ^ 2)
        = m' ^ 2 * (366 / 125 * m ^ 3 * (m' - m)) + m' ^ 2 * (233 / 50 * m' ^ 2) := by ring
    have hlt : (u * m' - u' * m) * (m ^ 3 * m' ^ 3) < 1 * (m ^ 3 * m' ^ 3) := by
      rw [hid]
      linarith
    exact lt_of_mul_lt_mul_right hlt hW.le

/-- Two windows of width `1` at the same `m ≥ 67` put `u` and `u'` within distance `< 1`. -/
theorem eq_alg {s m u u' : ℝ} (hm : 67 ≤ m)
    (hA : |m ^ 3 * (u - s * (m + 2 / m)) - 6 * s| ≤ 1)
    (hA' : |m ^ 3 * (u' - s * (m + 2 / m)) - 6 * s| ≤ 1) : |u - u'| < 1 := by
  have hm3 : 2 < m ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hm 3
    norm_num at this
    linarith
  obtain ⟨b1, b2⟩ := abs_le.1 hA
  obtain ⟨b1', b2'⟩ := abs_le.1 hA'
  have e : m ^ 3 * (u - s * (m + 2 / m)) - m ^ 3 * (u' - s * (m + 2 / m)) = m ^ 3 * (u - u') := by
    ring
  have h1 : |m ^ 3 * (u - u')| ≤ 2 := by
    rw [← e, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < m ^ 3)] at h1
  by_contra hne
  push Not at hne
  have := mul_le_mul_of_nonneg_left hne (show 0 ≤ m ^ 3 by linarith)
  linarith

/-- The window of width `1` of a far solution. -/
theorem window_one {x : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1)
    (hc : IsConvAt x n) (hn : 32 ≤ n) :
    |(2 * (n : ℝ) + 3) ^ 3 * ((divisor x : ℝ) ^ 2 - limitErr * ((2 * n + 3) + 2 / (2 * n + 3)))
        - 6 * limitErr| ≤ 1 :=
  (window hx ha hc.1 hc.2 (by omega)).trans (window_le_one hn)

/-- Far out, a larger index is larger by the factor `7/5`. -/
theorem far_gap {x y : ℕ × ℕ} {n n' : ℕ} (hx : x ∈ solutions) (hy : y ∈ solutions)
    (hxa : bigA ≤ x.1) (hya : bigA ≤ y.1) (hcx : IsConvAt x n) (hcy : IsConvAt y n')
    (hn : 32 ≤ n) (hlt : n < n') : 7 * (2 * n + 3) < 5 * (2 * n' + 3) := by
  by_contra hle
  push Not at hle
  have wx := window_one hx hxa hcx hn
  have wy := window_one hy hya hcy (by omega)
  obtain ⟨s1, s2⟩ := limitErr_bounds
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hltR : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
  have hleR : 5 * (2 * (n' : ℝ) + 3) ≤ 7 * (2 * n + 3) := by exact_mod_cast hle
  obtain ⟨g1, g2⟩ := gap_alg (m := 2 * (n : ℝ) + 3) (m' := 2 * (n' : ℝ) + 3) s1 s2 (by linarith)
    (by linarith) hleR wx wy
  set z : ℤ := (divisor x : ℤ) ^ 2 * (2 * n' + 3) - (divisor y : ℤ) ^ 2 * (2 * n + 3) with hz
  have hzR : (z : ℝ) = (divisor x : ℝ) ^ 2 * (2 * (n' : ℝ) + 3)
      - (divisor y : ℝ) ^ 2 * (2 * (n : ℝ) + 3) := by
    rw [hz]
    push_cast
    ring
  rw [← hzR] at g1 g2
  have h1 : (0 : ℤ) < z := by exact_mod_cast g1
  have h2 : z < 1 := by exact_mod_cast g2
  omega

/-- Far out, equal indices give equal solutions. -/
theorem far_eq {x y : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions) (hy : y ∈ solutions)
    (hxa : bigA ≤ x.1) (hya : bigA ≤ y.1) (hcx : IsConvAt x n) (hcy : IsConvAt y n)
    (hn : 32 ≤ n) : x = y := by
  have wx := window_one hx hxa hcx hn
  have wy := window_one hy hya hcy hn
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := eq_alg (by linarith) wx wy
  have hdZ : |((divisor x : ℤ) ^ 2 - (divisor y : ℤ) ^ 2 : ℤ)| < 1 := by
    have : ((|((divisor x : ℤ) ^ 2 - (divisor y : ℤ) ^ 2 : ℤ)| : ℤ) : ℝ) < 1 := by
      push_cast
      exact hd
    exact_mod_cast this
  have hd2 : (divisor x : ℤ) ^ 2 = (divisor y : ℤ) ^ 2 := by
    rw [abs_lt] at hdZ
    omega
  have hdd : divisor x = divisor y := by
    have h3 : divisor x ^ 2 = divisor y ^ 2 := by exact_mod_cast hd2
    exact Nat.pow_left_injective (by norm_num) h3
  have hr : ratio x.1 x.2 = ratio y.1 y.2 := by
    rw [ratio_eq_conv hcx, ratio_eq_conv hcy]
  have hl : x.2 + 1 - x.1 = y.2 + 1 - y.1 := by
    rw [length_eq hx.1 hx.2.1, length_eq hy.1 hy.2.1, hr]
    exact congrArg (· * (ratio y.1 y.2).den) hdd
  have hxab := hx.2.1
  have hyab := hy.2.1
  have hs : x.1 + x.2 = y.1 + y.2 := by
    unfold ratio at hr
    rw [hl] at hr
    have h0 : ((y.2 + 1 - y.1 : ℕ) : ℚ) ≠ 0 := by
      have : y.2 + 1 - y.1 ≠ 0 := by omega
      exact_mod_cast this
    have := (div_left_inj' h0).1 hr
    exact_mod_cast this
  refine Prod.ext ?_ ?_ <;> omega

/-! ### The count -/

theorem log_bound : 1 / 50 ≤ Real.log (Real.log 3) ∧ 1 < Real.log 3 := by
  have h1 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 := Real.log_two_gt_d9
  have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  norm_num at h3
  have h4 : 1.025 < Real.log 3 := by
    rw [h1]
    norm_num at h2 ⊢
    linarith
  have h5 := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log 3 by linarith)
  have h6 : (Real.log 3)⁻¹ ≤ 1 / 1.025 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4.le
  norm_num at h6
  constructor <;> linarith

/-- `log (7/5) > 1/3`, from `log ((1 + x)/(1 - x)) ≥ 2x + (2/3) x³` at `x = 1/6`. -/
theorem log_seven_fifths : 1 / 3 < Real.log (7 / 5) := by
  have h := log_ratio_lower (show (0 : ℝ) < 1 / 6 by norm_num) (show (1 : ℝ) / 6 < 1 by norm_num)
  have e : Real.log (1 + 1 / 6) - Real.log (1 - 1 / 6) = Real.log (7 / 5) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [e] at h
  norm_num at h
  linarith

/-- `3 log 5 < 5`, from `log 5 = 2 log 2 + log (5/4) ≤ 2 log 2 + 1/4`. -/
theorem log_five_lt : 3 * Real.log 5 < 5 := by
  have h1 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (5 : ℝ) = 2 ^ 2 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    ring_nf
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  rw [h1]
  norm_num at h2 h3 ⊢
  linarith

/-- The index of a far solution with right end at most `X`: `2 n + 3 ≤ 5 log X`. -/
theorem index_le_log {x : ℕ × ℕ} {n : ℕ} {X : ℕ} (hx : x ∈ solutions) (hc : IsConvAt x n)
    (hX : x.2 ≤ X) (hX3 : 3 ≤ X) : 2 * (n : ℝ) + 3 ≤ 5 * Real.log X := by
  have hlen := length_eq hx.1 hx.2.1
  have hab := hx.2.1
  have h1 : (Q (n + 1) : ℤ) ≤ X := by
    rw [← hc.1]
    have h2 : (ratio x.1 x.2).den ≤ x.2 + 1 - x.1 := by
      rw [hlen]
      exact Nat.le_mul_of_pos_left _ (divisor_pos hx)
    have h3 : x.2 + 1 - x.1 ≤ X := by have := hx.1; omega
    exact_mod_cast h2.trans h3
  have h4 : (3 : ℝ) ^ n ≤ X := by
    have := (Q_ge_pow n).trans h1
    exact_mod_cast this
  have hXR : (3 : ℝ) ≤ X := by exact_mod_cast hX3
  obtain ⟨l1, l2⟩ := log_bound
  have hlog3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) hXR
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h6 : (n : ℝ) ≤ Real.log X := by nlinarith
  linarith

/-- The constant of the near part. -/
noncomputable def nearBound : ℕ := (nearSide 32 + 1) * (9 * nearSide 32 + 1)

/-- The explicit count. -/
theorem main_explicit (X : ℕ) (hX : 3 ≤ X) :
    (({x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ X}.ncard : ℕ) : ℝ)
      ≤ nearBound + 3 * Real.log (Real.log X) + 6 := by
  set S : Set (ℕ × ℕ) := {x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ X} with hS
  set F : Set (ℕ × ℕ) := {x | x ∈ S ∧ x ∉ nearSet 32} with hF
  have hXR : (3 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨l1, l2⟩ := log_bound
  have hlogX : 1 < Real.log X := lt_of_lt_of_le l2 (Real.log_le_log (by norm_num) hXR)
  have hfar : ∀ x ∈ F, bigA ≤ x.1 := fun x hx => by
    by_contra h
    push Not at h
    exact hx.2 ⟨hx.1.1, Or.inl h⟩
  have hdata : ∀ x : ℕ × ℕ, ∃ n : ℕ, x ∈ F → IsConvAt x n ∧ 32 ≤ n := fun x => by
    by_cases hx : x ∈ F
    · obtain ⟨n, hn⟩ := far_conv hx.1.1 (hfar x hx)
      refine ⟨n, fun _ => ⟨hn, ?_⟩⟩
      by_contra hlt
      push Not at hlt
      exact hx.2 ⟨hx.1.1, Or.inr ⟨n, hlt, hn⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose n hn using hdata
  set L : ℝ := Real.log (7 / 5) with hL
  have hL3 := log_seven_fifths
  have hL0 : 0 < L := by linarith
  set j : ℕ × ℕ → ℕ := fun x => ⌊Real.log (2 * (n x : ℝ) + 3) / L⌋₊ with hj
  have hinj : Set.InjOn j F := fun x hx z hz hxz => by
    obtain ⟨c1, i1⟩ := hn x hx
    obtain ⟨c2, i2⟩ := hn z hz
    rcases lt_trichotomy (n x) (n z) with h | h | h
    · exfalso
      have g := far_gap hx.1.1 hz.1.1 (hfar x hx) (hfar z hz) c1 c2 i1 h
      have gR : 7 * (2 * (n x : ℝ) + 3) < 5 * (2 * (n z : ℝ) + 3) := by exact_mod_cast g
      have hl := Real.log_lt_log (by positivity) gR
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
        at hl
      have e : Real.log 7 - Real.log 5 = L := by
        rw [hL, Real.log_div (by norm_num) (by norm_num)]
      have h1 : Real.log (2 * (n x : ℝ) + 3) / L + 1 < Real.log (2 * (n z : ℝ) + 3) / L := by
        rw [div_add_one hL0.ne', div_lt_div_iff_of_pos_right hL0]
        linarith
      have h2 := Nat.floor_le (show 0 ≤ Real.log (2 * (n x : ℝ) + 3) / L by
        have : 0 ≤ Real.log (2 * (n x : ℝ) + 3) :=
          Real.log_nonneg (by linarith [(Nat.cast_nonneg (n x) : (0 : ℝ) ≤ n x)])
        positivity)
      have h3 : (j x : ℝ) + 1 ≤ Real.log (2 * (n z : ℝ) + 3) / L := by
        simp only [hj] at h2 ⊢
        linarith
      have h4 : j x + 1 ≤ j z := by
        simp only [hj]
        exact Nat.le_floor (by push_cast; simpa [hj] using h3)
      omega
    · exact far_eq hx.1.1 hz.1.1 (hfar x hx) (hfar z hz) c1 (h ▸ c2) i1
    · exfalso
      have g := far_gap hz.1.1 hx.1.1 (hfar z hz) (hfar x hx) c2 c1 i2 h
      have gR : 7 * (2 * (n z : ℝ) + 3) < 5 * (2 * (n x : ℝ) + 3) := by exact_mod_cast g
      have hl := Real.log_lt_log (by positivity) gR
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
        at hl
      have e : Real.log 7 - Real.log 5 = L := by
        rw [hL, Real.log_div (by norm_num) (by norm_num)]
      have h1 : Real.log (2 * (n z : ℝ) + 3) / L + 1 < Real.log (2 * (n x : ℝ) + 3) / L := by
        rw [div_add_one hL0.ne', div_lt_div_iff_of_pos_right hL0]
        linarith
      have h2 := Nat.floor_le (show 0 ≤ Real.log (2 * (n z : ℝ) + 3) / L by
        have : 0 ≤ Real.log (2 * (n z : ℝ) + 3) :=
          Real.log_nonneg (by linarith [(Nat.cast_nonneg (n z) : (0 : ℝ) ≤ n z)])
        positivity)
      have h3 : (j z : ℝ) + 1 ≤ Real.log (2 * (n x : ℝ) + 3) / L := by
        simp only [hj] at h2 ⊢
        linarith
      have h4 : j z + 1 ≤ j x := by
        simp only [hj]
        exact Nat.le_floor (by push_cast; simpa [hj] using h3)
      omega
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log (Real.log X) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.log_nonneg hlogX.le
  have hmap : ∀ x ∈ F, j x ∈ (Finset.range (⌊3 * y + 5⌋₊ + 1) : Set ℕ) := fun x hx => by
    obtain ⟨c1, i1⟩ := hn x hx
    have hm := index_le_log hx.1.1 c1 hx.1.2 hX
    have hlm : Real.log (2 * (n x : ℝ) + 3) ≤ Real.log 5 + y := by
      rw [hy, ← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by positivity) hm
    have hlm0 : 0 ≤ Real.log (2 * (n x : ℝ) + 3) :=
          Real.log_nonneg (by linarith [(Nat.cast_nonneg (n x) : (0 : ℝ) ≤ n x)])
    have h1 : Real.log (2 * (n x : ℝ) + 3) / L ≤ 3 * y + 5 := by
      rw [div_le_iff₀ hL0]
      have h5 := log_five_lt
      nlinarith
    rw [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor h1)
  have hcard : F.ncard ≤ ⌊3 * y + 5⌋₊ + 1 := by
    have h1 := Set.ncard_le_ncard_of_injOn j hmap hinj (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at h1
  have hFfin : F.Finite := Set.Finite.of_injOn hmap hinj (Finset.finite_toSet _)
  have hsub : S ⊆ nearSet 32 ∪ F := fun x hx => by
    by_cases h : x ∈ nearSet 32
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have htot : S.ncard ≤ (nearSet 32).ncard + F.ncard :=
    (Set.ncard_le_ncard hsub ((nearSet_finite 32).union hFfin)).trans (Set.ncard_union_le _ _)
  have hnear : ((nearSet 32).ncard : ℝ) ≤ nearBound := by
    exact_mod_cast nearSet_ncard_le 32
  have htotR : (S.ncard : ℝ) ≤ (nearSet 32).ncard + F.ncard := by exact_mod_cast htot
  have hcR : (F.ncard : ℝ) ≤ 3 * y + 5 + 1 := by
    have h1 : (F.ncard : ℝ) ≤ ((⌊3 * y + 5⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.2 hcard
    push_cast at h1
    have h2 := Nat.floor_le (show 0 ≤ 3 * y + 5 by linarith)
    linarith
  rw [← hy]
  linarith

/-- **The count.** The number of solutions with right end at most `X` is `O (log log X)`. -/
theorem main : Statement := by
  refine ⟨50 * ((nearBound : ℝ) + 6) + 3, fun X hX => ?_⟩
  have h := main_explicit X hX
  have hXR : (3 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨l1, l2⟩ := log_bound
  have hy : 1 / 50 ≤ Real.log (Real.log X) :=
    l1.trans (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hXR))
  have h0 : (0 : ℝ) ≤ nearBound := Nat.cast_nonneg _
  nlinarith

end HarmonicTwoCount
