import ZarembaSeven.FiveWordMass
import ZarembaSeven.LevelStepTransducer
import ZarembaSeven.ClassCount
import ZarembaSeven.Junction
import ZarembaSeven.TranslateFolds

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The base-seven shadow of the words with letters from one to five, and its size.

For a word `w` with letters from one to five the value is `num w / den w`. The `k`-digit
shadow `digitShadow k` is the set of `j ≤ 7 ^ k` with
`j / 7 ^ k ≤ num w / den w < (j + 1) / 7 ^ k` for some such word: the first `k` base-seven digits
of the values. The top windows `topWindows k m` are the numbers `num w / 7 ^ m` over the words
with letters from one to five and `den w = 7 ^ (m + k)`; they lie in the shadow
(`topWindows_subset`), and at two digits in `goodTwo`, the set of 29 of the 49 pairs of digits
(`topWindows_two_subset`).

The shadow is closed under dropping the last digit (`digitShadow_div_seven`) and every member has
a continuation by one digit (`digitShadow_extend`), so it is nonempty at every length
(`digitShadow_nonempty`).

The size: every word with letters from one to five splits as `p ++ s` with `den p ≤ 6 Q` and either
`s = []` or `Q ≤ den p` (`exists_letters_cut`); the cross identity
`num (p ++ s) den p - num p den (p ++ s) = num s det (mat p)` with `den p den s ≤ den (p ++ s)`
(`cross_cut`) puts the value within `1 / den p ^ 2` of `num p / den p`, so for `7 ^ k ≤ Q ^ 2` every
member of the shadow is one of the three integers next to `7 ^ k num p / den p`
(`digitShadow_near_cut`). The prefixes are counted by `count_cut_le`, which gives
`#digitShadow k ≤ 3 (5 ^ m / 4 + 12 (6 Q) ^ 2 (5 / 6) ^ m)` (`digitShadow_card_le`), with
`Q = 7 ^ ((k + 1) / 2)` and `36 7 ^ (k + 1) ≤ 6 ^ m` the bound `37 5 ^ m`
(`digitShadow_card_le_pow`), and with the least such `m` the bound
`185 252 ^ α (7 ^ k) ^ α`, `α = log 5 / log 6` (`digitShadow_card_le_rpow`).
-/

open Classical in
/-- The `k`-digit base-seven shadow of the values of the words with letters from one to five. -/
noncomputable def digitShadow (k : ℕ) : Finset ℕ :=
  (Finset.range (7 ^ k + 1)).filter fun j =>
    ∃ w, Letters w ∧ j * den w ≤ 7 ^ k * num w ∧ 7 ^ k * num w < (j + 1) * den w

open Classical in
/-- The top `k` base-seven digits `num w / 7 ^ m` of the numerators of the words with letters from
one to five and denominator `7 ^ (m + k)`. -/
noncomputable def topWindows (k m : ℕ) : Finset ℕ :=
  (Finset.range (7 ^ k + 1)).filter fun j =>
    ∃ w, Letters w ∧ den w = 7 ^ (m + k) ∧ num w / 7 ^ m = j

/-- The admissible pairs of top digits: `8, ..., 41` without `16, 23, 24, 25, 32`. -/
def goodTwo : Finset ℕ := Finset.Icc 8 41 \ {16, 23, 24, 25, 32}

/-- `goodTwo` has 29 members (`decide` on one fixed finite set). -/
theorem goodTwo_card : goodTwo.card = 29 := by decide

theorem mem_digitShadow (k j : ℕ) : j ∈ digitShadow k ↔
    ∃ w, Letters w ∧ j * den w ≤ 7 ^ k * num w ∧ 7 ^ k * num w < (j + 1) * den w := by
  classical
  simp only [digitShadow, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨w, hw, h1, h2⟩
    refine ⟨?_, w, hw, h1, h2⟩
    have hd : 0 < den w := den_pos_of_letters w (fun x hx => (hw x hx).1)
    have hn := (num_le_den_pos w (fun x hx => (hw x hx).1)).1
    have h3 : j * den w ≤ 7 ^ k * den w := le_trans h1 (Nat.mul_le_mul_left _ hn)
    have := Nat.le_of_mul_le_mul_right h3 hd
    omega

theorem mem_topWindows (k m j : ℕ) : j ∈ topWindows k m ↔
    ∃ w, Letters w ∧ den w = 7 ^ (m + k) ∧ num w / 7 ^ m = j := by
  classical
  simp only [topWindows, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨w, hw, hd, rfl⟩
    refine ⟨?_, w, hw, hd, rfl⟩
    have hn := (num_le_den_pos w (fun x hx => (hw x hx).1)).1
    rw [hd, pow_add] at hn
    have := Nat.div_le_of_le_mul hn
    omega

/-- Every top window is in the shadow. -/
theorem topWindows_subset (k m : ℕ) : topWindows k m ⊆ digitShadow k := by
  intro j hj
  obtain ⟨w, hw, hd, rfl⟩ := (mem_topWindows k m j).1 hj
  rw [mem_digitShadow]
  have hpos : 0 < 7 ^ m := by positivity
  have e1 : num w / 7 ^ m * 7 ^ m ≤ num w := Nat.div_mul_le_self _ _
  have e2 : num w < num w / 7 ^ m * 7 ^ m + 7 ^ m := Nat.lt_div_mul_add hpos
  refine ⟨w, hw, ?_, ?_⟩
  · rw [hd, pow_add]
    calc num w / 7 ^ m * (7 ^ m * 7 ^ k) = (num w / 7 ^ m * 7 ^ m) * 7 ^ k := by ring
      _ ≤ num w * 7 ^ k := Nat.mul_le_mul_right _ e1
      _ = 7 ^ k * num w := by ring
  · rw [hd, pow_add]
    have hk : 0 < 7 ^ k := by positivity
    calc 7 ^ k * num w = num w * 7 ^ k := by ring
      _ < (num w / 7 ^ m * 7 ^ m + 7 ^ m) * 7 ^ k := Nat.mul_lt_mul_of_pos_right e2 hk
      _ = (num w / 7 ^ m + 1) * (7 ^ m * 7 ^ k) := by ring

/-- At two digits the top windows lie in `goodTwo` (the law `top_two_digits_law`). -/
theorem topWindows_two_subset (m : ℕ) : topWindows 2 m ⊆ goodTwo := by
  intro j hj
  obtain ⟨w, hw, hd, rfl⟩ := (mem_topWindows 2 m j).1 hj
  obtain ⟨h1, h2, h3, h4, h5⟩ := top_two_digits_law m w hw hd
  have hpos : 0 < 7 ^ m := by positivity
  have e1 : num w / 7 ^ m * 7 ^ m ≤ num w := Nat.div_mul_le_self _ _
  have e2 : num w < num w / 7 ^ m * 7 ^ m + 7 ^ m := Nat.lt_div_mul_add hpos
  generalize num w / 7 ^ m = q at e1 e2 ⊢
  generalize 7 ^ m = t at h1 h2 h3 h4 h5 e1 e2 hpos
  generalize num w = x at h1 h2 h3 h4 h5 e1 e2
  simp only [goodTwo, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  have hq8 : 8 ≤ q := by
    by_contra hc
    have : q + 1 ≤ 8 := by omega
    have : (q + 1) * t ≤ 8 * t := Nat.mul_le_mul_right _ this
    nlinarith
  have hq41 : q ≤ 41 := by
    by_contra hc
    have : 42 ≤ q := by omega
    have : 42 * t ≤ q * t := Nat.mul_le_mul_right _ this
    omega
  refine ⟨⟨hq8, hq41⟩, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact h3 ⟨e1, by omega⟩
  · exact h4 ⟨e1, by omega⟩
  · exact h4 ⟨by omega, by omega⟩
  · exact h4 ⟨by omega, by omega⟩
  · exact h5 ⟨e1, by omega⟩

/-- Dropping the last digit keeps a member of the shadow in the shadow. -/
theorem digitShadow_div_seven (k j : ℕ) (h : j ∈ digitShadow (k + 1)) :
    j / 7 ∈ digitShadow k := by
  obtain ⟨w, hw, h1, h2⟩ := (mem_digitShadow (k + 1) j).1 h
  rw [mem_digitShadow]
  refine ⟨w, hw, ?_, ?_⟩
  · have e : 7 * (j / 7) ≤ j := Nat.mul_div_le j 7
    have : 7 * (j / 7 * den w) ≤ 7 * (7 ^ k * num w) := by
      calc 7 * (j / 7 * den w) = (7 * (j / 7)) * den w := by ring
        _ ≤ j * den w := Nat.mul_le_mul_right _ e
        _ ≤ 7 ^ (k + 1) * num w := h1
        _ = 7 * (7 ^ k * num w) := by ring
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  · have e : j + 1 ≤ 7 * (j / 7 + 1) := by omega
    have : 7 * (7 ^ k * num w) < 7 * ((j / 7 + 1) * den w) := by
      calc 7 * (7 ^ k * num w) = 7 ^ (k + 1) * num w := by ring
        _ < (j + 1) * den w := h2
        _ ≤ (7 * (j / 7 + 1)) * den w := Nat.mul_le_mul_right _ e
        _ = 7 * ((j / 7 + 1) * den w) := by ring
    exact Nat.lt_of_mul_lt_mul_left this

/-- Every member of the shadow has a continuation by one digit. -/
theorem digitShadow_extend (k j : ℕ) (h : j ∈ digitShadow k) :
    ∃ d, d < 7 ∧ 7 * j + d ∈ digitShadow (k + 1) := by
  obtain ⟨w, hw, h1, h2⟩ := (mem_digitShadow k j).1 h
  have hd : 0 < den w := den_pos_of_letters w (fun x hx => (hw x hx).1)
  set J := 7 ^ (k + 1) * num w / den w with hJ
  have a1 : 7 * j ≤ J := by
    rw [hJ, Nat.le_div_iff_mul_le hd]
    calc 7 * j * den w = 7 * (j * den w) := by ring
      _ ≤ 7 * (7 ^ k * num w) := Nat.mul_le_mul_left _ h1
      _ = 7 ^ (k + 1) * num w := by ring
  have a2 : J < 7 * j + 7 := by
    rw [hJ, Nat.div_lt_iff_lt_mul hd]
    calc 7 ^ (k + 1) * num w = 7 * (7 ^ k * num w) := by ring
      _ < 7 * ((j + 1) * den w) := Nat.mul_lt_mul_of_pos_left h2 (by norm_num)
      _ = (7 * j + 7) * den w := by ring
  refine ⟨J - 7 * j, by omega, ?_⟩
  rw [mem_digitShadow]
  have e : 7 * j + (J - 7 * j) = J := by omega
  rw [e]
  refine ⟨w, hw, Nat.div_mul_le_self _ _, ?_⟩
  have := Nat.lt_div_mul_add (a := 7 ^ (k + 1) * num w) hd
  rw [← hJ] at this
  calc 7 ^ (k + 1) * num w < J * den w + den w := this
    _ = (J + 1) * den w := by ring

/-- The shadow is nonempty at every length. -/
theorem digitShadow_nonempty (k : ℕ) : (digitShadow k).Nonempty := by
  induction k with
  | zero =>
    refine ⟨0, (mem_digitShadow 0 0).2 ⟨[2], ?_, ?_, ?_⟩⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      omega
    · simp [den, num]
    · simp [den, num]
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨d, _, hd⟩ := digitShadow_extend k j hj
    exact ⟨_, hd⟩

/-- A word with letters from one to five splits as `p ++ s` with `den p ≤ 6 Q`, where either `s` is
empty or `Q ≤ den p`. -/
theorem exists_letters_cut (Q : ℕ) (hQ : 1 ≤ Q) (w : List ℕ) (hw : Letters w) :
    ∃ p s, w = p ++ s ∧ Letters p ∧ Letters s ∧ den p ≤ 6 * Q ∧ (s = [] ∨ Q ≤ den p) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨[], [], rfl, fun x hx => absurd hx List.not_mem_nil,
      fun x hx => absurd hx List.not_mem_nil, ?_, Or.inl rfl⟩
    change 1 ≤ 6 * Q
    omega
  | append_singleton v k ih =>
    have hv : Letters v := fun x hx => hw x (List.mem_append_left _ hx)
    have hk : 1 ≤ k ∧ k ≤ 5 := hw k (List.mem_append_right _ (List.mem_singleton_self k))
    obtain ⟨p, s, rfl, hp, hs, hpQ, hcut⟩ := ih hv
    rcases hcut with rfl | hcut
    · by_cases hQp : Q ≤ den p
      · refine ⟨p, [k], by simp, hp, ?_, hpQ, Or.inr hQp⟩
        intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]
        exact hk
      · refine ⟨p ++ [k], [], by simp, ?_, fun x hx => absurd hx List.not_mem_nil, ?_,
          Or.inl rfl⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hp x hx
          · rw [List.mem_singleton] at hx
            rw [hx]
            exact hk
        · have e1 := (mat_append_letter p k).1
          have e2 := (mat_den (p ++ [k])).1
          have e3 := (mat_den p).1
          have hb := b_le_q p (fun x hx => (hp x hx).1)
          have hk5 : (k : ℤ) ≤ 5 := by exact_mod_cast hk.2
          have hq0 : (0 : ℤ) ≤ (mat p).q := by rw [e3]; positivity
          have hlt : (den p : ℤ) < Q := by exact_mod_cast (not_le.1 hQp)
          have : (den (p ++ [k]) : ℤ) ≤ 6 * Q := by
            rw [← e2, e1]
            rw [e3] at hb hq0 ⊢
            nlinarith
          exact_mod_cast this
    · refine ⟨p, s ++ [k], by simp, hp, ?_, hpQ, Or.inr hcut⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact hk

/-- The cross identity of a cut: `num (p ++ s) den p - num p den (p ++ s) = num s det (mat p)`, and
`den p den s ≤ den (p ++ s)`. -/
theorem cross_cut (p s : List ℕ) (hp : Letters p) :
    (num (p ++ s) : ℤ) * den p - num p * den (p ++ s) = num s * det (mat p) ∧
      (den p : ℤ) * den s ≤ den (p ++ s) := by
  have e := mat_append p s
  have h1 := mat_den (p ++ s)
  have h2 := mat_den p
  have h3 := mat_den s
  rw [e] at h1
  simp only [Mat.mul] at h1
  have hb := b_le_q p (fun x hx => (hp x hx).1)
  have ha : (0 : ℤ) ≤ (mat s).a := by rw [h3.2]; positivity
  constructor
  · rw [← h1.1, ← h1.2, ← h2.1, ← h2.2, ← h3.2]
    simp only [Mat.det]
    ring
  · rw [← h1.1, ← h2.1, ← h3.1]
    nlinarith [mul_nonneg hb.1 ha]

/-- At a cut with `7 ^ k ≤ Q ^ 2` the value of the word is within `1 / den p ^ 2` of the value of
the prefix, scaled by `7 ^ k`:
`7 ^ k |num (p ++ s) den p - num p den (p ++ s)| ≤ den p den (p ++ s)`. -/
theorem cut_cross_bound (k Q : ℕ) (hk : 7 ^ k ≤ Q ^ 2) (p s : List ℕ) (hp : Letters p)
    (hs : Letters s) (hcut : s = [] ∨ Q ≤ den p) :
    |(7 : ℤ) ^ k * ((num (p ++ s) : ℤ) * den p - num p * den (p ++ s))| ≤
      (den p : ℤ) * den (p ++ s) := by
  obtain ⟨hx, hden⟩ := cross_cut p s hp
  rw [hx]
  have hns := (num_le_den_pos s (fun x hx => (hs x hx).1)).1
  have habs : |(7 : ℤ) ^ k * (num s * det (mat p))| = (7 : ℤ) ^ k * num s := by
    rcases det_mat_unit p with h | h <;> rw [h] <;> simp [abs_mul]
  rw [habs]
  have hP0 : (0 : ℤ) ≤ den p := by positivity
  rcases hcut with rfl | hcut
  · simp only [num, Nat.cast_zero, mul_zero]
    positivity
  · have hK : (7 : ℤ) ^ k ≤ (den p : ℤ) ^ 2 := by
      have : 7 ^ k ≤ den p ^ 2 := le_trans hk (Nat.pow_le_pow_left hcut 2)
      exact_mod_cast this
    have hns' : (num s : ℤ) ≤ den s := by exact_mod_cast hns
    have hn0 : (0 : ℤ) ≤ num s := by positivity
    calc (7 : ℤ) ^ k * num s ≤ (den p : ℤ) ^ 2 * num s := mul_le_mul_of_nonneg_right hK hn0
      _ ≤ (den p : ℤ) ^ 2 * den s := mul_le_mul_of_nonneg_left hns' (by positivity)
      _ = den p * (den p * den s) := by ring
      _ ≤ den p * den (p ++ s) := mul_le_mul_of_nonneg_left hden hP0

/-- Two floors `j = ⌊K N / D⌋` and `f = ⌊K n / P⌋` with `|K (N P - n D)| ≤ P D` differ by at most
one. -/
theorem floor_near (K N D n P j f : ℤ) (hD : 0 < D) (hP : 0 < P) (h1 : j * D ≤ K * N)
    (h2 : K * N < (j + 1) * D) (h3 : f * P ≤ K * n) (h4 : K * n < (f + 1) * P)
    (h : |K * (N * P - n * D)| ≤ P * D) : j ≤ f + 1 ∧ f ≤ j + 1 := by
  have ha := abs_le.1 h
  constructor
  · by_contra hc
    have hc' : f + 2 ≤ j := by omega
    have e1 : (f + 2) * D * P ≤ j * D * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hD.le) hP.le
    have e2 : j * D * P ≤ K * N * P := mul_le_mul_of_nonneg_right h1 hP.le
    have e3 : K * n * D < (f + 1) * P * D := mul_lt_mul_of_pos_right h4 hD
    nlinarith [ha.2]
  · by_contra hc
    have hc' : j + 2 ≤ f := by omega
    have e1 : (j + 2) * P * D ≤ f * P * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hP.le) hD.le
    have e2 : f * P * D ≤ K * n * D := mul_le_mul_of_nonneg_right h3 hD.le
    have e3 : K * N * P < (j + 1) * D * P := mul_lt_mul_of_pos_right h2 hP
    nlinarith [ha.1]

/-- For `7 ^ k ≤ Q ^ 2` every member of the shadow is one of the three integers next to
`7 ^ k num p / den p` for a word `p` with letters from one to five and `den p ≤ 6 Q`. -/
theorem digitShadow_near_cut (k Q j : ℕ) (hQ : 1 ≤ Q) (hk : 7 ^ k ≤ Q ^ 2)
    (hj : j ∈ digitShadow k) :
    ∃ p, Letters p ∧ den p ≤ 6 * Q ∧ j ≤ 7 ^ k * num p / den p + 1 ∧
      7 ^ k * num p / den p ≤ j + 1 := by
  obtain ⟨w, hw, hj1, hj2⟩ := (mem_digitShadow k j).1 hj
  obtain ⟨p, s, rfl, hp, hs, hpQ, hcut⟩ := exists_letters_cut Q hQ _ hw
  refine ⟨p, hp, hpQ, ?_⟩
  have hP : 0 < den p := den_pos_of_letters p (fun x hx => (hp x hx).1)
  have hD : 0 < den (p ++ s) := den_pos_of_letters _ (fun x hx => (hw x hx).1)
  have f1 : 7 ^ k * num p / den p * den p ≤ 7 ^ k * num p := Nat.div_mul_le_self _ _
  have f2 : 7 ^ k * num p < 7 ^ k * num p / den p * den p + den p := Nat.lt_div_mul_add hP
  generalize 7 ^ k * num p / den p = f at f1 f2 ⊢
  have hb := cut_cross_bound k Q hk p s hp hs hcut
  have r := floor_near ((7 : ℤ) ^ k) (num (p ++ s)) (den (p ++ s)) (num p) (den p) j f
    (by exact_mod_cast hD) (by exact_mod_cast hP) (by exact_mod_cast hj1)
    (by exact_mod_cast hj2) (by exact_mod_cast f1)
    (by linarith [(by exact_mod_cast f2 : ((7 ^ k * num p : ℕ) : ℤ) <
      ((f * den p + den p : ℕ) : ℤ))])
    hb
  omega

/-- The size of the shadow: for `1 ≤ Q` with `7 ^ k ≤ Q ^ 2` and every `m`,
`#digitShadow k ≤ 3 (5 ^ m / 4 + 12 (6 Q) ^ 2 (5 / 6) ^ m)`, by `count_cut_le`. -/
theorem digitShadow_card_le (k Q m : ℕ) (hQ : 1 ≤ Q) (hk : 7 ^ k ≤ Q ^ 2) :
    ((digitShadow k).card : ℚ) ≤
      3 * (5 ^ m / 4 + 12 * ((6 * Q : ℕ) : ℚ) ^ 2 * (5 / 6) ^ m) := by
  classical
  set P : Finset (List ℕ) := (Finset.range (6 * Q + 1)).biUnion
    fun n => ((fiveWords n).filter fun w => den w ≤ 6 * Q).toFinset with hPdef
  have hsub : digitShadow k ⊆
      (P ×ˢ Finset.range 3).image fun x => 7 ^ k * num x.1 / den x.1 + x.2 - 1 := by
    intro j hj
    obtain ⟨p, hp, hpQ, h1, h2⟩ := digitShadow_near_cut k Q j hQ hk hj
    rw [Finset.mem_image]
    refine ⟨(p, j + 1 - 7 ^ k * num p / den p), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · rw [hPdef, Finset.mem_biUnion]
        refine ⟨p.length, ?_, ?_⟩
        · rw [Finset.mem_range]
          have := length_le_den p (fun x hx => (hp x hx).1)
          omega
        · rw [List.mem_toFinset, List.mem_filter, mem_fiveWords]
          exact ⟨⟨rfl, hp⟩, by simpa using hpQ⟩
      · change j + 1 - 7 ^ k * num p / den p < 3
        generalize 7 ^ k * num p / den p = f at h1 h2 ⊢
        omega
    · change 7 ^ k * num p / den p + (j + 1 - 7 ^ k * num p / den p) - 1 = j
      generalize 7 ^ k * num p / den p = f at h1 h2 ⊢
      omega
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_image_le (s := P ×ˢ Finset.range 3)
    (f := fun x : List ℕ × ℕ => 7 ^ k * num x.1 / den x.1 + x.2 - 1)
  rw [Finset.card_product, Finset.card_range] at hc2
  have hc3 : P.card ≤ ∑ n ∈ Finset.range (6 * Q + 1),
      ((fiveWords n).filter fun w => den w ≤ 6 * Q).length := by
    rw [hPdef]
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun n _ => ?_)
    exact List.toFinset_card_le _
  have hcut := count_cut_le (6 * Q) m (6 * Q + 1)
  have h4 : (digitShadow k).card ≤ 3 * ∑ n ∈ Finset.range (6 * Q + 1),
      ((fiveWords n).filter fun w => den w ≤ 6 * Q).length := by
    calc (digitShadow k).card ≤ P.card * 3 := le_trans hc1 hc2
      _ = 3 * P.card := mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left 3 hc3
  have h5 : ((digitShadow k).card : ℚ) ≤ 3 * ((∑ n ∈ Finset.range (6 * Q + 1),
      ((fiveWords n).filter fun w => den w ≤ 6 * Q).length : ℕ) : ℚ) := by
    exact_mod_cast h4
  calc ((digitShadow k).card : ℚ) ≤ _ := h5
    _ ≤ 3 * (5 ^ m / 4 + 12 * ((6 * Q : ℕ) : ℚ) ^ 2 * (5 / 6) ^ m) := by gcongr

/-- With `36 7 ^ (k + 1) ≤ 6 ^ m` the shadow has at most `37 5 ^ m` members. -/
theorem digitShadow_card_le_pow (k m : ℕ) (hm : 36 * 7 ^ (k + 1) ≤ 6 ^ m) :
    (digitShadow k).card ≤ 37 * 5 ^ m := by
  have hQ : 1 ≤ 7 ^ ((k + 1) / 2) := Nat.one_le_pow _ _ (by norm_num)
  have hk : 7 ^ k ≤ (7 ^ ((k + 1) / 2)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ2 : (7 ^ ((k + 1) / 2)) ^ 2 ≤ 7 ^ (k + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := digitShadow_card_le k (7 ^ ((k + 1) / 2)) m hQ hk
  have h6n : (6 * 7 ^ ((k + 1) / 2)) ^ 2 ≤ 6 ^ m := by
    calc (6 * 7 ^ ((k + 1) / 2)) ^ 2 = 36 * (7 ^ ((k + 1) / 2)) ^ 2 := by ring
      _ ≤ 36 * 7 ^ (k + 1) := Nat.mul_le_mul_left 36 hQ2
      _ ≤ 6 ^ m := hm
  have h6 : (((6 * 7 ^ ((k + 1) / 2) : ℕ) : ℚ)) ^ 2 ≤ (6 : ℚ) ^ m := by exact_mod_cast h6n
  have h56 : (6 : ℚ) ^ m * (5 / 6) ^ m = 5 ^ m := by
    rw [← mul_pow]
    norm_num
  have h5 : (0 : ℚ) < 5 ^ m := by positivity
  have : ((digitShadow k).card : ℚ) ≤ 37 * 5 ^ m := by
    calc ((digitShadow k).card : ℚ)
        ≤ 3 * (5 ^ m / 4 + 12 * ((6 * 7 ^ ((k + 1) / 2) : ℕ) : ℚ) ^ 2 * (5 / 6) ^ m) := h
      _ ≤ 3 * (5 ^ m / 4 + 12 * (6 : ℚ) ^ m * (5 / 6) ^ m) := by gcongr
      _ = 3 * (5 ^ m / 4 + 12 * 5 ^ m) := by rw [mul_assoc 12, h56]
      _ ≤ 37 * 5 ^ m := by linarith
  exact_mod_cast this

/-- The shadow has at most `185 252 ^ α (7 ^ k) ^ α` members, `α = log 5 / log 6`. -/
theorem digitShadow_card_le_rpow (k : ℕ) :
    ((digitShadow k).card : ℝ) ≤
      185 * (252 : ℝ) ^ (Real.log 5 / Real.log 6) *
        ((7 : ℝ) ^ k) ^ (Real.log 5 / Real.log 6) := by
  classical
  have hex : ∃ m, 36 * 7 ^ (k + 1) ≤ 6 ^ m :=
    ⟨36 * 7 ^ (k + 1), (Nat.lt_pow_self (by norm_num)).le⟩
  have hm : 36 * 7 ^ (k + 1) ≤ 6 ^ Nat.find hex := Nat.find_spec hex
  have h7 : 1 ≤ 7 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hmin : ¬ (36 * 7 ^ (k + 1) ≤ 6 ^ n) := Nat.find_min hex (by omega)
  rw [hn] at hm
  have hc := digitShadow_card_le_pow k (n + 1) hm
  have h65 : (6 : ℝ) ^ (Real.log 5 / Real.log 6) = 5 := by
    have e : Real.log 5 / Real.log 6 = Real.logb 6 5 := rfl
    rw [e]
    exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hpow : ((6 : ℝ) ^ n) ^ (Real.log 5 / Real.log 6) = (5 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (6 : ℝ) n, ← Real.rpow_mul (by norm_num),
      mul_comm (n : ℝ), Real.rpow_mul (by norm_num), h65, Real.rpow_natCast]
  have hα : 0 ≤ Real.log 5 / Real.log 6 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hle6 : 6 ^ n ≤ 252 * 7 ^ k := by
    have : 36 * 7 ^ (k + 1) = 252 * 7 ^ k := by ring
    omega
  have hle : (5 : ℝ) ^ n ≤ (252 : ℝ) ^ (Real.log 5 / Real.log 6) *
      ((7 : ℝ) ^ k) ^ (Real.log 5 / Real.log 6) := by
    rw [← hpow, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hα
    exact_mod_cast hle6
  calc ((digitShadow k).card : ℝ) ≤ 37 * 5 ^ (n + 1) := by exact_mod_cast hc
    _ = 185 * 5 ^ n := by ring
    _ ≤ 185 * ((252 : ℝ) ^ (Real.log 5 / Real.log 6) *
        ((7 : ℝ) ^ k) ^ (Real.log 5 / Real.log 6)) := by gcongr
    _ = _ := by ring

/-- The top windows at every `m` obey the same bound:
`#{num w / 7 ^ m : Letters w, den w = 7 ^ (m + k)} ≤ 185 252 ^ α (7 ^ k) ^ α`,
`α = log 5 / log 6`. -/
theorem topWindows_card_le_rpow (k m : ℕ) :
    ((topWindows k m).card : ℝ) ≤
      185 * (252 : ℝ) ^ (Real.log 5 / Real.log 6) *
        ((7 : ℝ) ^ k) ^ (Real.log 5 / Real.log 6) :=
  le_trans (by exact_mod_cast Finset.card_le_card (topWindows_subset k m))
    (digitShadow_card_le_rpow k)

end ZarembaSeven
