import ZarembaSeven.ClassCount
import ZarembaSeven.CuspBand

set_option autoImplicit false

namespace ZarembaSeven

open Finset

/-! The column of a word determines the word up to its last letter.

For words of positive letters, `num w ≤ den w`; `num w = 0` only for the empty word and
`num w = den w` only for `[1]`. The Euclid step `den (a :: u) = a den u + num u`,
`num (a :: u) = den u` carries two words of one column `(den, num)` to the columns of their tails:
equal first letters descend, and distinct first letters `a < a'` force `num u = den u` and
`num u' = 0`, so `u = [1]`, `u' = []` and `a' = a + 1` (the two expansions `[.., a, 1]` and
`[.., a + 1]` of one value), whose lengths differ in parity. So the column and the parity of the
length determine the word (`word_eq_of_column`), every finite set of words of positive letters
has at most two words in a column (`column_card_le_two`), and the class words with the columns
`(den, num)` form a `ColumnFamily` with `M = 2` (`classWords_columnFamily`). With the count at
the exponent `21 / 20` of the classes of `C*(2)`, `C*(3)`, `C*(4)` (`count_zero_two`,
`count_zero_three`, `count_zero_four`), every twisted bound at level one for their class words at
that exponent has saving at most `1 / 2`, already on the bands `[7 ^ k, 7 ^ (k + 1)]`
(`class_level_one_sigma_le_two`, `class_band_sigma_le_two` and the same at three and four).

At one level `a`: when no column of a finite set has its denominator divisible by `7 ^ a`, the
twisted sum of the cusp function is exactly minus the share of the cusp times the number of
objects, so a bound on that sum below the square root of the share times the number forces such a
column (`cusp_column_of_bound`); a twisted bound at the level `a` and the bound `T` with a count at
the same exponent gives a word of `S T` whose denominator is divisible by `7 ^ a` as soon as
`|C| 7 ^ ((a + 1) / 2) < c₀ 6 ^ (1 / 2) T ^ σ` (`cusp_column_of_level`).

No decide site. -/

/-- A word of positive letters has numerator zero exactly when it is empty. -/
theorem num_eq_zero_iff_nil (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x) : num w = 0 ↔ w = [] := by
  cases w with
  | nil => simp [num]
  | cons k l =>
    have h := (num_le_den_pos l fun x hx => hw x (List.mem_cons_of_mem _ hx)).2
    constructor
    · intro h0
      change den l = 0 at h0
      omega
    · intro h0
      exact absurd h0 (List.cons_ne_nil k l)

/-- A word of positive letters has numerator equal to its denominator exactly when it is `[1]`. -/
theorem num_eq_den_iff (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x) : num w = den w ↔ w = [1] := by
  cases w with
  | nil => simp [num, den]
  | cons k l =>
    have hl : ∀ x ∈ l, 1 ≤ x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hd := (num_le_den_pos l hl).2
    rw [den_cons]
    change den l = k * den l + num l ↔ k :: l = [1]
    constructor
    · intro h
      have hk1 : k = 1 := by
        by_contra hne
        have hk : 1 ≤ k := hw k List.mem_cons_self
        have h2 : 2 ≤ k := by omega
        have h3 : 2 * den l ≤ k * den l := Nat.mul_le_mul_right _ h2
        omega
      subst hk1
      have hn : num l = 0 := by omega
      rw [(num_eq_zero_iff_nil l hl).1 hn]
    · intro h
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
      simp [num, den]

/-- Two words of positive letters with one column `(den, num)` and lengths of one parity are
equal. -/
theorem word_eq_of_column : ∀ (w w' : List ℕ), (∀ x ∈ w, 1 ≤ x) → (∀ x ∈ w', 1 ≤ x) →
    den w = den w' → num w = num w' → w.length % 2 = w'.length % 2 → w = w'
  | [], w', _, hw', _, hn, _ => by
    have h0 : num w' = 0 := by rw [← hn]; rfl
    exact ((num_eq_zero_iff_nil w' hw').1 h0).symm
  | a :: u, [], hw, _, _, hn, _ => by
    have h0 : num (a :: u) = 0 := hn
    exact absurd ((num_eq_zero_iff_nil _ hw).1 h0) (List.cons_ne_nil a u)
  | a :: u, a' :: u', hw, hw', hd, hn, hp => by
    have hu : ∀ x ∈ u, 1 ≤ x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hu' : ∀ x ∈ u', 1 ≤ x := fun x hx => hw' x (List.mem_cons_of_mem _ hx)
    have hD : den u = den u' := hn
    obtain ⟨hnu, hDu⟩ := num_le_den_pos u hu
    obtain ⟨hnu', -⟩ := num_le_den_pos u' hu'
    rw [den_cons, den_cons, ← hD] at hd
    rw [← hD] at hnu'
    have hp' : u.length % 2 = u'.length % 2 := by
      simp only [List.length_cons] at hp
      omega
    rcases lt_trichotomy a a' with hlt | heq | hgt
    · exfalso
      have hm : a * den u + den u ≤ a' * den u := by
        have h1 := Nat.mul_le_mul_right (den u) (show a + 1 ≤ a' from hlt)
        rwa [add_mul, one_mul] at h1
      have h1 : num u = den u := by omega
      have h2 : num u' = 0 := by omega
      have e1 := (num_eq_den_iff u hu).1 h1
      have e2 := (num_eq_zero_iff_nil u' hu').1 h2
      subst e1
      subst e2
      simp at hp'
    · subst heq
      have hnum : num u = num u' := by omega
      rw [word_eq_of_column u u' hu hu' hD hnum hp']
    · exfalso
      have hm : a' * den u + den u ≤ a * den u := by
        have h1 := Nat.mul_le_mul_right (den u) (show a' + 1 ≤ a from hgt)
        rwa [add_mul, one_mul] at h1
      have h1 : num u' = den u := by omega
      have h2 : num u = 0 := by omega
      have e1 := (num_eq_den_iff u' hu').1 (h1.trans hD)
      have e2 := (num_eq_zero_iff_nil u hu).1 h2
      subst e1
      subst e2
      simp at hp'

/-- A finite set of words of positive letters has at most two words in each column. -/
theorem column_card_le_two (S : Finset (List ℕ)) (hS : ∀ w ∈ S, ∀ x ∈ w, 1 ≤ x) (q p : ℕ) :
    (S.filter fun w => den w = q ∧ num w = p).card ≤ 2 := by
  calc (S.filter fun w => den w = q ∧ num w = p).card ≤ (range 2).card := by
        refine card_le_card_of_injOn (fun w => w.length % 2) ?_ ?_
        · intro w _
          exact mem_range.2 (Nat.mod_lt _ (by norm_num))
        · intro w hw w' hw' h
          have hw1 := mem_filter.1 hw
          have hw2 := mem_filter.1 hw'
          exact word_eq_of_column w w' (hS w hw1.1) (hS w' hw2.1)
            (hw1.2.1.trans hw2.2.1.symm) (hw1.2.2.trans hw2.2.2.symm) h
    _ = 2 := card_range 2

/-- The class words along edges with letters in `1..5` have positive letters. -/
theorem classWords_letters (E : List (ℕ × ℕ × ℕ)) (hlet : ∀ e ∈ E, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5)
    (i T : ℕ) : ∀ w ∈ classWords E i T, ∀ x ∈ w, 1 ≤ x := by
  intro w hw x hx
  obtain ⟨⟨n, -, hn⟩, -⟩ := mem_classWords.mp hw
  exact (wordsIdx_letters_five E hlet n i w hn x hx).1

/-- The class words with their columns `(den, num)` form a column family with two words per
column. -/
theorem classWords_columnFamily (E : List (ℕ × ℕ × ℕ)) (hlet : ∀ e ∈ E, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5)
    (i : ℕ) : ColumnFamily (classWords E i) (fun w => (den w, num w)) 2 where
  col_le T w hw :=
    ⟨(num_le_den_pos w (classWords_letters E hlet i T w hw)).2, (mem_classWords.mp hw).2⟩
  trunc T₁ T₂ h := by
    ext w
    simp only [mem_filter, mem_classWords]
    constructor
    · rintro ⟨⟨n, hn, hw⟩, hd⟩
      exact ⟨⟨⟨n, hn.trans h, hw⟩, hd.trans h⟩, hd⟩
    · rintro ⟨⟨⟨n, -, hw⟩, -⟩, hd⟩
      have hlen := wordsIdx_length E n i w hw
      have hl := length_le_den w fun x hx => (wordsIdx_letters_five E hlet n i w hw x hx).1
      exact ⟨⟨n, by omega, hw⟩, hd⟩
  jump T := by
    refine le_trans (card_le_card_of_injOn (fun w => (num w, w.length % 2))
      (t := (range (T + 2)) ×ˢ (range 2)) ?_ ?_) ?_
    · intro w hw
      have hw' := mem_filter.1 hw
      have hle := (num_le_den_pos w (classWords_letters E hlet i (T + 1) w hw'.1)).1
      have hd : den w ≤ T + 1 := (mem_classWords.mp hw'.1).2
      have h1 : num w < T + 2 := by omega
      exact mem_product.2 ⟨mem_range.2 h1, mem_range.2 (Nat.mod_lt _ (by norm_num))⟩
    · intro w hw w' hw' h
      have h1 := mem_filter.1 hw
      have h2 := mem_filter.1 hw'
      have hd1 : den w ≤ T + 1 := (mem_classWords.mp h1.1).2
      have hd2 : den w' ≤ T + 1 := (mem_classWords.mp h2.1).2
      have hn1 : ¬ den w ≤ T := h1.2
      have hn2 : ¬ den w' ≤ T := h2.2
      simp only [Prod.mk.injEq] at h
      exact word_eq_of_column w w' (classWords_letters E hlet i (T + 1) w h1.1)
        (classWords_letters E hlet i (T + 1) w' h2.1) (by omega) h.1 h.2
    · rw [card_product, card_range, card_range]
      omega

/-- The edges of the class of `C*(2)` carry letters in `1..5`. -/
theorem edges_letters_two : ∀ e ∈ edgesTwo, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5 :=
  fun e he => edgeOk_letters (List.all_eq_true.mp edges_ok_two e he)

/-- The edges of the class of `C*(3)` carry letters in `1..5`. -/
theorem edges_letters_three : ∀ e ∈ edgesThree, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5 :=
  fun e he => edgeOk_letters (List.all_eq_true.mp edges_ok_three e he)

/-- The edges of the class of `C*(4)` carry letters in `1..5`. -/
theorem edges_letters_four : ∀ e ∈ edgesFour, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5 :=
  fun e he => edgeOk_letters (List.all_eq_true.mp edges_ok_four e he)

/-- A twisted bound at level one for the class words of `C*(2)` at the exponent `21 / 20` has
saving at most `1 / 2`, already on the bands `[7 ^ k, 7 ^ (k + 1)]`. -/
theorem class_band_sigma_le_two {σ C : ℝ} {T₁ : ℕ}
    (h : LevelOneBandBound (classWords edgesTwo 0) (fun w => (den w, num w)) ((21 : ℝ) / 20)
      σ C T₁) : σ ≤ 1 / 2 := by
  rcases level_band_sigma_le _ _ (classWords_columnFamily edgesTwo edges_letters_two 0) h
    count_zero_two (by norm_num) with h' | h'
  · exact h'
  · norm_num at h'

/-- A twisted bound at level one for the class words of `C*(3)` at the exponent `21 / 20` has
saving at most `1 / 2`, already on the bands `[7 ^ k, 7 ^ (k + 1)]`. -/
theorem class_band_sigma_le_three {σ C : ℝ} {T₁ : ℕ}
    (h : LevelOneBandBound (classWords edgesThree 0) (fun w => (den w, num w)) ((21 : ℝ) / 20)
      σ C T₁) : σ ≤ 1 / 2 := by
  rcases level_band_sigma_le _ _ (classWords_columnFamily edgesThree edges_letters_three 0) h
    count_zero_three (by norm_num) with h' | h'
  · exact h'
  · norm_num at h'

/-- A twisted bound at level one for the class words of `C*(4)` at the exponent `21 / 20` has
saving at most `1 / 2`, already on the bands `[7 ^ k, 7 ^ (k + 1)]`. -/
theorem class_band_sigma_le_four {σ C : ℝ} {T₁ : ℕ}
    (h : LevelOneBandBound (classWords edgesFour 0) (fun w => (den w, num w)) ((21 : ℝ) / 20)
      σ C T₁) : σ ≤ 1 / 2 := by
  rcases level_band_sigma_le _ _ (classWords_columnFamily edgesFour edges_letters_four 0) h
    count_zero_four (by norm_num) with h' | h'
  · exact h'
  · norm_num at h'

/-- `LevelOneBound` for the class words of `C*(2)` at the exponent `21 / 20` gives `σ ≤ 1 / 2`. -/
theorem class_level_one_sigma_le_two {σ C : ℝ} {T₁ : ℕ}
    (h : LevelOneBound (classWords edgesTwo 0) (fun w => (den w, num w)) ((21 : ℝ) / 20)
      σ C T₁) : σ ≤ 1 / 2 :=
  class_band_sigma_le_two (levelOneBound_band h)

/-- `LevelOneBound` for the class words of `C*(3)` at the exponent `21 / 20` gives `σ ≤ 1 / 2`. -/
theorem class_level_one_sigma_le_three {σ C : ℝ} {T₁ : ℕ}
    (h : LevelOneBound (classWords edgesThree 0) (fun w => (den w, num w)) ((21 : ℝ) / 20)
      σ C T₁) : σ ≤ 1 / 2 :=
  class_band_sigma_le_three (levelOneBound_band h)

/-- `LevelOneBound` for the class words of `C*(4)` at the exponent `21 / 20` gives `σ ≤ 1 / 2`. -/
theorem class_level_one_sigma_le_four {σ C : ℝ} {T₁ : ℕ}
    (h : LevelOneBound (classWords edgesFour 0) (fun w => (den w, num w)) ((21 : ℝ) / 20)
      σ C T₁) : σ ≤ 1 / 2 :=
  class_band_sigma_le_four (levelOneBound_band h)

/-- At one level `a ≥ 1`: a bound `B` on the twisted sum of the cusp function over a finite set of
columns, with `|B|` below the square root of the share of the cusp times the number of objects,
gives a column whose denominator is divisible by `7 ^ a`. -/
theorem cusp_column_of_bound {α : Type*} (S : Finset α) (col : α → ℕ × ℕ) (a : ℕ) (ha : 1 ≤ a)
    (B : ℝ)
    (hB : |∑ x ∈ S, cuspFun a (((col x).1 : ZMod (7 ^ a)), ((col x).2 : ZMod (7 ^ a)))| ≤
      B * Real.sqrt ((∑ v ∈ primVec a, cuspFun a v ^ 2) / (primVec a).card))
    (hlt : |B| < Real.sqrt (cuspShare a) * S.card) :
    ∃ x ∈ S, 7 ^ a ∣ (col x).1 := by
  by_contra hno
  push Not at hno
  have hval : ∀ x ∈ S,
      cuspFun a (((col x).1 : ZMod (7 ^ a)), ((col x).2 : ZMod (7 ^ a))) = -cuspShare a := by
    intro x hx
    have hne : ((col x).1 : ZMod (7 ^ a)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hno x hx
    simp [cuspFun, hne]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul] at hB
  have hm : 0 < cuspShare a :=
    lt_of_lt_of_le (by positivity) (cuspShare_ge a ha)
  have hN : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have habs : |(S.card : ℝ) * -cuspShare a| = cuspShare a * S.card := by
    rw [abs_mul, abs_neg, abs_of_nonneg hN, abs_of_pos hm, mul_comm]
  rw [habs] at hB
  set r := Real.sqrt ((∑ v ∈ primVec a, cuspFun a v ^ 2) / (primVec a).card) with hr
  set s := Real.sqrt (cuspShare a) with hs
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 < s := Real.sqrt_pos.2 hm
  have hrs : r ≤ s := Real.sqrt_le_sqrt (cuspFun_norm_le a)
  have hss : s * s = cuspShare a := Real.mul_self_sqrt hm.le
  have h1 : B * r ≤ |B| * r := mul_le_mul_of_nonneg_right (le_abs_self B) hr0
  have h2 : |B| * r ≤ |B| * s := mul_le_mul_of_nonneg_left hrs (abs_nonneg B)
  have h3 : |B| * s < s * S.card * s := mul_lt_mul_of_pos_right hlt hs0
  have h4 : s * S.card * s = cuspShare a * S.card := by rw [← hss]; ring
  linarith

/-- The level form: a twisted bound at the level `a` and the bound `T`, with a count at the same
exponent, gives a word of `S T` whose denominator is divisible by `7 ^ a` as soon as
`|C| 7 ^ ((a + 1) / 2) < c₀ 6 ^ (1 / 2) T ^ σ`. -/
theorem cusp_column_of_level {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) (a T : ℕ)
    (ha : 1 ≤ a) (hT : 1 ≤ T) {β σ C c₀ : ℝ}
    (hgap : ∀ f : ZMod (7 ^ a) × ZMod (7 ^ a) → ℝ, UnitInvariant a f →
      ∑ v ∈ primVec a, f v = 0 →
      |∑ x ∈ S T, f (((col x).1 : ZMod (7 ^ a)), ((col x).2 : ZMod (7 ^ a)))| ≤
        C * (T : ℝ) ^ (β - σ) * Real.sqrt ((∑ v ∈ primVec a, f v ^ 2) / (primVec a).card))
    (hcount : c₀ * (T : ℝ) ^ β ≤ (S T).card)
    (hlt : |C| * Real.sqrt ((7 : ℝ) ^ (a + 1)) < c₀ * Real.sqrt 6 * (T : ℝ) ^ σ) :
    ∃ x ∈ S T, 7 ^ a ∣ (col x).1 := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set P := (T : ℝ) ^ (β - σ) with hP
  set Q := (T : ℝ) ^ σ with hQ
  have hP0 : 0 < P := Real.rpow_pos_of_pos hT0 _
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hT0 _
  have hPQ : P * Q = (T : ℝ) ^ β := by
    rw [hP, hQ, ← Real.rpow_add hT0, sub_add_cancel]
  set s7 := Real.sqrt ((7 : ℝ) ^ (a + 1)) with hs7
  have hs70 : 0 < s7 := Real.sqrt_pos.2 (by positivity)
  have hm : 6 / (7 : ℝ) ^ (a + 1) ≤ cuspShare a := cuspShare_ge a ha
  have hsm : Real.sqrt 6 / s7 ≤ Real.sqrt (cuspShare a) := by
    rw [hs7, ← Real.sqrt_div (by norm_num)]
    exact Real.sqrt_le_sqrt hm
  have hsm' : Real.sqrt 6 ≤ Real.sqrt (cuspShare a) * s7 := by
    rwa [div_le_iff₀ hs70] at hsm
  have hc₀ : 0 < c₀ := by
    by_contra hc
    push Not at hc
    have h6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
    have : c₀ * Real.sqrt 6 * Q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc h6) hQ0.le
    have : 0 ≤ |C| * s7 := mul_nonneg (abs_nonneg C) hs70.le
    linarith
  have hB := hgap (cuspFun a) (cuspFun_unitInvariant a) (cuspFun_sum a)
  refine cusp_column_of_bound (S T) col a ha (C * P) hB ?_
  rw [abs_mul, abs_of_pos hP0]
  have hTb : 0 < (T : ℝ) ^ β := by rw [← hPQ]; positivity
  have k1 : |C| * s7 * P < c₀ * Real.sqrt 6 * Q * P := mul_lt_mul_of_pos_right hlt hP0
  have k2 : c₀ * Real.sqrt 6 * Q * P = c₀ * (T : ℝ) ^ β * Real.sqrt 6 := by
    rw [← hPQ]; ring
  have k3 : c₀ * (T : ℝ) ^ β * Real.sqrt 6 ≤
      c₀ * (T : ℝ) ^ β * (Real.sqrt (cuspShare a) * s7) :=
    mul_le_mul_of_nonneg_left hsm' (by positivity)
  have k4 : c₀ * (T : ℝ) ^ β * (Real.sqrt (cuspShare a) * s7) ≤
      (S T).card * (Real.sqrt (cuspShare a) * s7) :=
    mul_le_mul_of_nonneg_right hcount (by positivity)
  have k5 : |C| * P * s7 < Real.sqrt (cuspShare a) * (S T).card * s7 := by
    nlinarith
  exact lt_of_mul_lt_mul_right k5 hs70.le

end ZarembaSeven
