import ZarembaSeven.OddSideSizeLawDepth

set_option autoImplicit false

/-!
# Closed forms solving `N1Block`

`n1Block_sat`: for every `N ≥ 20` the block `N1Block` of the 3-block of C_C has a solution at every
level by closed forms (connectors `x = 2`, `x0 = 1`, all signs `1`, all half cofactors of depth
three `3`, at `A'`, `β = 0` the forced `(1, 1)`); `n1Block_of_sys` (OddSideSizeLawDepth) makes
`N1Block` necessary.

What it refutes: the approach "`SideK` through `N1Block`" (the necessary block of depth three does
not exclude C_C). What it does not refute: `SideK`, the cofactor bound, or the question. Companion of `n0Block_sat`
(OddSideSizeLawNo) one depth further.

decide sites: none (no `decide`, no `interval_cases`, no `native_decide`).
-/

namespace ZarembaSeven

/-- `a` of `Y0A` and `Y1A`. -/
def alC (n : ℕ) : ℤ := 76 * 7 ^ (n - 2) + 3 * 7 ^ ((n + 1) / 2) + 1
/-- `a` of `Y0A'`. -/
def ccC (n : ℕ) : ℤ := (125 * 7 ^ (n - 2) + 1) / 3 + 7 ^ ((n + 1) / 2)
/-- `b` of `Y0A`. -/
def bYC (n : ℕ) : ℤ := 125 * 7 ^ (n - 2) + 3 * 7 ^ ((n + 1) / 2) - 1
/-- `b` of `X0A`. -/
def bXC (n : ℕ) : ℤ := 27 * 7 ^ (n - 2) + 3 * 7 ^ ((n + 1) / 2) - 1
/-- `b` of `A`. -/
def bAC (m : ℕ) : ℤ := 7 ^ ((m + 1) / 2) * alC (m / 2) - 1
/-- `b` of `A'`. -/
def bA'C (m : ℕ) : ℤ := bAC m + 7 ^ m
/-- `a` of `A`. -/
def aAC (m : ℕ) : ℤ := 7 ^ ((m + 1) / 2) * (alC (m / 2) - 7 ^ (m / 2)) + 1
/-- `a` of `A'`. -/
def aA'C (m : ℕ) : ℤ := bA'C m + 2
/-- `a` of the X-halves of `Y0A`, `Y1A`. -/
def fXY0C (_ : ℕ) (n : ℕ) : ℤ := 76 * 7 ^ (n - 2) + 3
/-- `a` of the Y-halves of `Y0A`. -/
def fYY0C (_ : ℕ) (n : ℕ) : ℤ := 125 * 7 ^ (n - 2) + 3
/-- `a` of the Y-halves of `X0A`. -/
def fYX0C (_ : ℕ) (n : ℕ) : ℤ := 27 * 7 ^ (n - 2) + 3
/-- `a` of the X-halves of `A`. -/
def fXAC (_ : ℕ) (n : ℕ) : ℤ := alC n - 7 ^ n
/-- `a` of the X-halves of `A'`. -/
def fXA'C (β : ℕ) (n : ℕ) : ℤ := if β = 0 then ccC n else 3 * ccC n
/-- Half cofactors `3`, signs `1`. -/
def d33 : HalfData := ⟨fun _ => 3, fun _ => 3, fun _ => 1, fun _ => 1⟩
/-- Half data of `A'`: cofactors `(1, 1)` at `β = 0`, `(3, 3)` at `β = 1`, signs `1`. -/
def dA'C : HalfData :=
  ⟨fun β => if β = 0 then 1 else 3, fun β => if β = 0 then 1 else 3, fun _ => 1, fun _ => 1⟩

theorem p7 (n k : ℕ) (h : k ≤ n) : (7 : ℤ) ^ n = 7 ^ k * 7 ^ (n - k) := by
  rw [← pow_add]; congr 1; omega

theorem six_dvd_pow (k : ℕ) : ∃ j : ℤ, (7 : ℤ) ^ k = 1 + 6 * j := by
  obtain ⟨j, hj⟩ : (6 : ℤ) ∣ 7 ^ k - 1 := by
    simpa using sub_dvd_pow_sub_pow (7 : ℤ) 1 k
  exact ⟨j, by linarith⟩

theorem cc3 (n : ℕ) (hn : 2 ≤ n) : 3 * ccC n = alC n + 7 ^ n := by
  obtain ⟨j, hj⟩ := six_dvd_pow (n - 2)
  have hP : (7 : ℤ) ^ n = 49 * 7 ^ (n - 2) := by
    rw [p7 n 2 (by omega)]; norm_num
  have h3 : (125 : ℤ) * 7 ^ (n - 2) + 1 = 3 * (42 + 250 * j) := by rw [hj]; ring
  simp only [ccC, alC]
  rw [h3, Int.mul_ediv_cancel_left _ (by norm_num), hP, hj]
  ring

theorem bA_eq (n β : ℕ) (hβ : β < 2) : bAC (2 * n + β) = 7 ^ (n + β) * alC n - 1 := by
  simp only [bAC]
  rw [show (2 * n + β + 1) / 2 = n + β by omega, show (2 * n + β) / 2 = n by omega]

theorem aA_eq (n β : ℕ) (hβ : β < 2) :
    aAC (2 * n + β) = 7 ^ (n + β) * (alC n - 7 ^ n) + 1 := by
  simp only [aAC]
  rw [show (2 * n + β + 1) / 2 = n + β by omega, show (2 * n + β) / 2 = n by omega]

theorem cop_add (a c : ℤ) (hc : IsCoprime c 7) : IsCoprime (c + 7 * a) 7 :=
  hc.add_mul_left_left a

theorem cop3 : IsCoprime (3 : ℤ) 7 := ⟨-2, 1, by norm_num⟩

theorem cop1 : IsCoprime (1 : ℤ) 7 := isCoprime_one_left

/-- The forms at one level `n ≥ 20` with `p = 7 ^ (n - 4)`. -/
theorem level_forms (n : ℕ) (hn : 20 ≤ n) :
    (7 : ℤ) ^ n = 2401 * 7 ^ (n - 4) ∧ (7 : ℤ) ^ (n - 2) = 49 * 7 ^ (n - 4) ∧
      (7 : ℤ) ^ ((n + 1) / 2) ≤ 7 ^ (n - 4) ∧
      (7 : ℤ) ^ ((n + 1) / 2 + (n / 2 + 1) / 2) ≤ 7 ^ (n - 4) ∧
      (1 : ℤ) ≤ 7 ^ (n - 4) ∧ 0 ≤ (7 : ℤ) ^ ((n + 1) / 2) ∧
      0 ≤ (7 : ℤ) ^ ((n + 1) / 2 + (n / 2 + 1) / 2) := by
  refine ⟨?_, ?_, pow_le_pow_right₀ (by norm_num) (by omega),
    pow_le_pow_right₀ (by norm_num) (by omega), one_le_pow₀ (by norm_num), by positivity,
    by positivity⟩
  · rw [p7 n 4 (by omega)]; norm_num
  · rw [show n - 2 = n - 4 + 2 by omega, pow_add]; ring

theorem bA_split (m : ℕ) (hm : 4 ≤ m) :
    bAC m = 76 * 7 ^ (m - 2) + 3 * 7 ^ ((m + 1) / 2 + (m / 2 + 1) / 2) + 7 ^ ((m + 1) / 2) - 1 := by
  have e1 : (7 : ℤ) ^ ((m + 1) / 2) * 7 ^ (m / 2 - 2) = 7 ^ (m - 2) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (7 : ℤ) ^ ((m + 1) / 2) * 7 ^ ((m / 2 + 1) / 2) =
      7 ^ ((m + 1) / 2 + (m / 2 + 1) / 2) := (pow_add _ _ _).symm
  simp only [bAC, alC]
  linear_combination 76 * e1 + 3 * e2

theorem aA_split (m : ℕ) (hm : 4 ≤ m) :
    aAC m = 27 * 7 ^ (m - 2) + 3 * 7 ^ ((m + 1) / 2 + (m / 2 + 1) / 2) + 7 ^ ((m + 1) / 2) + 1 := by
  have e1 : (7 : ℤ) ^ ((m + 1) / 2) * 7 ^ (m / 2 - 2) = 7 ^ (m - 2) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (7 : ℤ) ^ ((m + 1) / 2) * 7 ^ ((m / 2 + 1) / 2) =
      7 ^ ((m + 1) / 2 + (m / 2 + 1) / 2) := (pow_add _ _ _).symm
  have e3 : (7 : ℤ) ^ ((m + 1) / 2) * 7 ^ (m / 2) = 49 * 7 ^ (m - 2) := by
    rw [← pow_add, show (m + 1) / 2 + m / 2 = m - 2 + 2 by omega, pow_add]; ring
  simp only [aAC, alC]
  linear_combination 76 * e1 + 3 * e2 - e3

/-- (Obstruction of `N1Block`) The block `N1Block` of the 3-block of C_C has a solution at
every level for every `N ≥ 20`, by closed forms (connectors `x = 2`, `x0 = 1`, all signs
`1`, all half cofactors of depth three `3`, at `A'`, `β = 0` the forced `(1, 1)`). -/
theorem n1Block_sat (N : ℕ) (hN : 20 ≤ N) :
    N1Block N 2 1 1 1 1 1 1 alC alC ccC bA'C bAC bXC bYC aAC aA'C d33 d33 d33 d33 dA'C
      fXY0C fYY0C fYX0C fXY0C fXAC fXA'C := by
  -- digit laws of the productions of Y0A, X0A, Y1A
  have dAl : DigitA N 3 d33 alC fXY0C := fun n hn β hβ => by
    refine ⟨?_, ?_⟩
    · simp only [d33, fXY0C, alC]
      rw [show (2 * n + β + 1) / 2 = n + β by omega,
        show 2 * n + β - 2 = n + β + (n - 2) by omega, pow_add (7 : ℤ) (n + β) (n - 2)]
      ring
    · rw [show fXY0C β n = 3 + 7 * (76 * 7 ^ (n - 3)) by
        simp only [fXY0C]; rw [show n - 2 = n - 3 + 1 by omega, pow_succ]; ring]
      exact cop_add _ _ cop3
  have dbY : DigitB N 3 d33 bYC fYY0C := fun n hn β hβ => by
    refine ⟨?_, ?_⟩
    · simp only [d33, fYY0C, bYC]
      rw [show (2 * n + β + 1) / 2 = n + β by omega,
        show 2 * n + β - 2 = n + β + (n - 2) by omega, pow_add (7 : ℤ) (n + β) (n - 2)]
      ring
    · rw [show fYY0C β n = 3 + 7 * (125 * 7 ^ (n - 3)) by
        simp only [fYY0C]; rw [show n - 2 = n - 3 + 1 by omega, pow_succ]; ring]
      exact cop_add _ _ cop3
  have dbX : DigitB N 3 d33 bXC fYX0C := fun n hn β hβ => by
    refine ⟨?_, ?_⟩
    · simp only [d33, fYX0C, bXC]
      rw [show (2 * n + β + 1) / 2 = n + β by omega,
        show 2 * n + β - 2 = n + β + (n - 2) by omega, pow_add (7 : ℤ) (n + β) (n - 2)]
      ring
    · rw [show fYX0C β n = 3 + 7 * (27 * 7 ^ (n - 3)) by
        simp only [fYX0C]; rw [show n - 2 = n - 3 + 1 by omega, pow_succ]; ring]
      exact cop_add _ _ cop3
  have dAA : DigitA N 3 d33 aAC fXAC := fun n hn β hβ => by
    refine ⟨?_, ?_⟩
    · simp only [d33, fXAC]; rw [aA_eq n β hβ]; ring
    · have hP : (7 : ℤ) ^ n = 49 * 7 ^ (n - 2) := by
        rw [p7 n 2 (by omega)]; norm_num
      rw [show fXAC β n = 1 + 7 * (27 * 7 ^ (n - 3) + 3 * 7 ^ ((n + 1) / 2 - 1)) by
        have h72 : (7 : ℤ) ^ (n - 2) = 7 * 7 ^ (n - 3) := by
          rw [← pow_succ']; congr 1; omega
        have hw7 : (7 : ℤ) ^ ((n + 1) / 2) = 7 * 7 ^ ((n + 1) / 2 - 1) := by
          rw [← pow_succ']; congr 1; omega
        simp only [fXAC, alC]
        rw [hP, h72, hw7]
        ring]
      exact cop_add _ _ cop1
  have dAA' : DigitA N 3 dA'C aA'C fXA'C := fun n hn β hβ => by
    have hc := cc3 n (by omega)
    have hcop : IsCoprime (3 * ccC n) 7 := by
      have hP : (7 : ℤ) ^ n = 49 * 7 ^ (n - 2) := by
        rw [p7 n 2 (by omega)]; norm_num
      rw [hc, show alC n + 7 ^ n = 1 + 7 * (125 * 7 ^ (n - 3) + 3 * 7 ^ ((n + 1) / 2 - 1)) by
        have h72 : (7 : ℤ) ^ (n - 2) = 7 * 7 ^ (n - 3) := by
          rw [← pow_succ']; congr 1; omega
        have hw7 : (7 : ℤ) ^ ((n + 1) / 2) = 7 * 7 ^ ((n + 1) / 2 - 1) := by
          rw [← pow_succ']; congr 1; omega
        simp only [alC]
        rw [hP, h72, hw7]
        ring]
      exact cop_add _ _ cop1
    have hE : aA'C (2 * n + β) = 7 ^ (n + β) * (3 * ccC n) + 1 := by
      simp only [aA'C, bA'C]
      rw [bA_eq n β hβ, hc, show 2 * n + β = n + β + n by omega, pow_add]
      ring
    rcases (by omega : β = 0 ∨ β = 1) with rfl | rfl
    · refine ⟨?_, hcop.of_mul_left_right⟩
      simp only [dA'C, fXA'C, if_true]
      rw [hE]; ring
    · refine ⟨?_, ?_⟩
      · simp only [dA'C, fXA'C, show (1 : ℕ) ≠ 0 by norm_num, if_false]
        rw [hE]; ring
      · simp only [fXA'C, show (1 : ℕ) ≠ 0 by norm_num, if_false]
        exact hcop
  refine ⟨?_, dAl, dbY, dbX, dAl, dAA, dAA', Or.inl rfl, Or.inl rfl, fun m hm => ?_⟩
  · -- the block `N0Block`
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inl rfl,
      Or.inl rfl, fun n hn => ?_⟩
    obtain ⟨h7n, hu, hw, hw2, hp1, hw0, hw20⟩ := level_forms n (by omega)
    have hc := cc3 n (by omega)
    have hbA := bA_split n (by omega)
    obtain ⟨j, hj⟩ := six_dvd_pow (n - 4)
    obtain ⟨i, hi⟩ := six_dvd_pow ((n + 1) / 2 - 2)
    have hw49 : (7 : ℤ) ^ ((n + 1) / 2) = 49 * 7 ^ ((n + 1) / 2 - 2) := by
      rw [p7 ((n + 1) / 2) 2 (by omega)]; norm_num
    have hww : (7 : ℤ) ^ ((n + 1) / 2) * 7 ^ ((n + 1) / 2) = 7 ^ n * 7 ^ (n % 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    simp only [Win]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [bA'C]; ring
    · have := bA_eq n 0 (by norm_num); simpa using this
    · exact bA_eq n 1 (by norm_num)
    · have := bA_eq n 0 (by norm_num)
      simp only [bA'C]
      rw [show 2 * n = 2 * n + 0 by ring, this, show 2 * n + 0 = n + n by ring, pow_add]
      linear_combination (-(7 : ℤ) ^ n) * hc
    · simp only [bXC, bYC]; rw [h7n, hu]; ring
    · refine ⟨3167 + 19000 * j + 201 * 7 ^ ((n + 1) / 2 - 2) + 3 * 7 ^ (n % 2), ?_⟩
      simp only [alC, bYC]
      rw [h7n] at hww ⊢
      rw [hu] at *
      linear_combination 9 * hww + 603 * 49 * 7 ^ (n - 4) * hw49 + 9500 * 2401 * 7 ^ (n - 4) * hj
    all_goals
      simp only [bA'C, bXC, bYC, alC] at *
      first
      | (rw [hbA, h7n, hu]; nlinarith)
      | (rw [h7n, hu]; nlinarith)
      | (rw [h7n]; nlinarith)
  · -- determinants of A and A', window of the forward end of A
    obtain ⟨n, β, hβ, rfl⟩ : ∃ n β, β < 2 ∧ m = 2 * n + β := ⟨m / 2, m % 2, by omega, by omega⟩
    have hc := cc3 n (by omega)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := six_dvd_pow (n - 2)
      obtain ⟨i, hi⟩ := six_dvd_pow ((n + 1) / 2)
      obtain ⟨l, hl⟩ := six_dvd_pow β
      have hP : (7 : ℤ) ^ n = 49 * 7 ^ (n - 2) := by
        rw [p7 n 2 (by omega)]; norm_num
      have hm' : (7 : ℤ) ^ (2 * n + β) = 7 ^ n * 7 ^ n * 7 ^ β := by
        rw [show 2 * n + β = n + n + β by ring, pow_add, pow_add]
      have hz : (7 : ℤ) ^ (n + β) = 7 ^ n * 7 ^ β := pow_add _ _ _
      rw [aA_eq n β hβ, bA_eq n β hβ, hm', hz]
      simp only [alC]
      rw [hP, hj, hi, hl]
      exact ⟨827 + 2 * (31 * (76 * j + 3 * i) + 80 * (27 * j + 3 * i)) +
        12 * (27 * j + 3 * i) * (76 * j + 3 * i) +
        2 * l * (31 + 6 * (27 * j + 3 * i)) * (80 + 6 * (76 * j + 3 * i)), by ring⟩
    · refine ⟨3 * 7 ^ β * ccC n ^ 2, ?_⟩
      have hb1 : bA'C (2 * n + β) + 1 = 7 ^ (n + β) * (3 * ccC n) := by
        simp only [bA'C]
        rw [bA_eq n β hβ, hc, show 2 * n + β = n + β + n by omega, pow_add]
        ring
      have : aA'C (2 * n + β) * bA'C (2 * n + β) + 1 = (bA'C (2 * n + β) + 1) ^ 2 := by
        simp only [aA'C]; ring
      rw [this, hb1, show 2 * n + β = n + β + n by omega, pow_add, pow_add]
      ring
    · obtain ⟨h7n, hu, hw, hw2, hp1, hw0, hw20⟩ := level_forms (2 * n + β) (by omega)
      have ha := aA_split (2 * n + β) (by omega)
      simp only [Win]
      rw [ha, h7n, hu]
      constructor <;> nlinarith

end ZarembaSeven
