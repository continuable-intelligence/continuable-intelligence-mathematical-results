import ZarembaSeven.InsertionRoots

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Insertions of two letters.

For `u = [k₁, k₂]` the matrix is `mat u = ⟨k₁ k₂ + 1, k₁, k₂, 1⟩` (`mat_pair`). With
`X = q_x q_y`, `Y = b_x a_y`, `U = q_x a_y`, `V = b_x q_y` the denominators of `x ++ u ++ y` and
`x ++ y` are `(k₁ k₂ + 1) X + k₁ U + k₂ V + Y` and `X + Y`. Between words with letters from one
to five the relation `j den (x ++ u ++ y) = 7 den (x ++ y)` holds only at `j = 1` with the pairs
`(1, 4)`, `(4, 1)`, `(2, 3)`, `(3, 2)`, or for `k₁ k₂ ∈ {1, 2, 5}` (`pair_window_core`); for these
products `t ^ 2 - (k₁ k₂ + 2) t + 1` has no root modulo seven (`pair_char_no_root`), so at `a ≥ 2`
only the four pairs remain (`pair_insertion_index`).

The column law of `(1, 4)` is `8 c = μ (6 b_x - q_x, 4 b_x - 2 q_x)` with `μ ∣ 8` and
`μ (q_x ^ 2 - 4 q_x b_x - 4 b_x ^ 2) = -8 * 7 ^ (a - 1)` (`pair_one_four_column`); the column of a
word puts the row in the window `b_x ≤ q_x < 2 b_x`. The column law of `(2, 3)` is
`3 q_y = μ (q_x - 3 b_x)`, `2 a_y = -μ b_x` with `μ ∣ 6` and
`μ (2 q_x ^ 2 - 6 q_x b_x - 3 b_x ^ 2) = 6 * 7 ^ (a - 1)` (`pair_two_three_column`), with the
window `b_x ≤ q_x`, `2 q_x ≤ 3 b_x`. At `a = 3` each window puts `b_x ^ 2` strictly between two
consecutive squares, except `b_x = 5` for `(1, 4)` at `μ = 2`, whose column is not integral; the
pairs `(4, 1)` and `(3, 2)` are `(1, 4)` and `(2, 3)` of the reversed words
(`pair_insertion_level_three_empty`).

The classes `(1, 4)` and `(2, 3)` are not empty at `a = 2` (`pair_insertion_witness_two`); the
class `(1, 4)` and the class of one letter are not empty at `a = 4`
(`pair_insertion_witness_four`, `two_insertion_witness_four`).

Decide sites: six; three on fixed polynomials over `ZMod 7` in `pair_char_no_root`, one on fixed
words in each of `pair_insertion_witness_two`, `pair_insertion_witness_four`,
`two_insertion_witness_four`. -/

/-- The matrix of a word of two letters. -/
theorem mat_pair (k₁ k₂ : ℕ) : mat [k₁, k₂] = ⟨(k₁ : ℤ) * k₂ + 1, k₁, k₂, 1⟩ := by
  ext <;> simp [mat]

theorem letters_nil : Letters [] := fun _ hz => by cases hz

theorem letters_cons (k : ℕ) (l : List ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hl : Letters l) :
    Letters (k :: l) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨hk1, hk5⟩
  · exact hl z hz

/-- The polynomials `t ^ 2 - (k₁ k₂ + 2) t + 1` for `k₁ k₂ = 1, 2, 5` have no root modulo seven.
Decide sites: three, one fixed polynomial over `ZMod 7` each. -/
theorem pair_char_no_root :
    (∀ t : ZMod 7, t ^ 2 - 3 * t + 1 ≠ 0) ∧ (∀ t : ZMod 7, t ^ 2 - 4 * t + 1 ≠ 0) ∧
      (∀ t : ZMod 7, t ^ 2 - 7 * t + 1 ≠ 0) :=
  ⟨by decide, by decide, by decide⟩

/-- The window of two inserted letters: with `1 ≤ Y ≤ U, V ≤ X` and `U + V ≤ X + Y`, the relation
`j ((k₁ k₂ + 1) X + k₁ U + k₂ V + Y) = 7 (X + Y)` for letters from one to five holds only at
`j = 1` with `(k₁, k₂)` one of `(1, 4)`, `(4, 1)`, `(2, 3)`, `(3, 2)`, or for
`k₁ k₂ ∈ {1, 2, 5}`. -/
theorem pair_window_core (X Y U V k₁ k₂ j : ℤ) (hY : 1 ≤ Y) (hU : Y ≤ U) (hV : Y ≤ V)
    (hUX : U ≤ X) (hVX : V ≤ X) (hUV : U + V ≤ X + Y) (hj : 0 ≤ j) (h1 : 1 ≤ k₁)
    (h1' : k₁ ≤ 5) (h2 : 1 ≤ k₂) (h2' : k₂ ≤ 5)
    (h : j * ((k₁ * k₂ + 1) * X + k₁ * U + k₂ * V + Y) = 7 * (X + Y)) :
    (j = 1 ∧ ((k₁ = 1 ∧ k₂ = 4) ∨ (k₁ = 4 ∧ k₂ = 1) ∨ (k₁ = 2 ∧ k₂ = 3) ∨
        (k₁ = 3 ∧ k₂ = 2))) ∨
      ((k₁ = 1 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 5) ∨
        (k₁ = 5 ∧ k₂ = 1)) := by
  have hA : 0 ≤ (k₁ * k₂ + 1) * X + k₁ * U + k₂ * V + Y := by
    have e0 : 0 ≤ k₁ * k₂ := mul_nonneg (by linarith) (by linarith)
    have e1 : 0 ≤ (k₁ * k₂ + 1) * X := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ k₁ * U := mul_nonneg (by linarith) (by linarith)
    have e3 : 0 ≤ k₂ * V := mul_nonneg (by linarith) (by linarith)
    linarith
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj2
  · exfalso
    linarith
  · interval_cases k₁ <;> interval_cases k₂ <;>
      first
        | (exfalso; linarith)
        | (left; norm_num; done)
        | (right; norm_num)
  · have h2A := mul_le_mul_of_nonneg_right hj2 hA
    rw [h] at h2A
    interval_cases k₁ <;> interval_cases k₂ <;>
      first
        | (exfalso; linarith)
        | (right; norm_num)

/-- Two letters from one to five inserted into a word of denominator `j * 7 ^ (a - 1)`, `a ≥ 2`,
with letters from one to five on both sides, giving the denominator `7 ^ a`: `j = 1` and the pair
is `(1, 4)`, `(4, 1)`, `(2, 3)` or `(3, 2)`. -/
theorem pair_insertion_index (a j k₁ k₂ : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ 5) (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ 5)
    (hd : den (x ++ y) = j * 7 ^ (a - 1)) (h : den (x ++ [k₁, k₂] ++ y) = 7 ^ a) :
    j = 1 ∧ ((k₁ = 1 ∧ k₂ = 4) ∨ (k₁ = 4 ∧ k₂ = 1) ∨ (k₁ = 2 ∧ k₂ = 3) ∨
      (k₁ = 3 ∧ k₂ = 2)) := by
  have hkl : Letters [k₁, k₂] :=
    letters_cons k₁ _ hk₁ hk₁' (letters_cons k₂ _ hk₂ hk₂' letters_nil)
  have hx0 : x ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a j ha y [k₁, k₂] hy hkl (List.cons_ne_nil _ _)
      (by simpa using hd)).2 (by simpa using h)
  have hy0 : y ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a j ha x [k₁, k₂] hx hkl (List.cons_ne_nil _ _)
      (by simpa using hd)).1 (by simpa using h)
  obtain ⟨hB1, hBQ, -, -, -⟩ := mat_bounds x hx0 (pos_of_letters hx)
  obtain ⟨-, -, -, -, hayq⟩ := mat_bounds y hy0 (pos_of_letters hy)
  have hay := one_le_mat_a y hy0 (pos_of_letters hy)
  have e1 := mat_append_q x y
  have e2 : (mat (x ++ [k₁, k₂] ++ y)).q =
      ((k₁ : ℤ) * k₂ + 1) * ((mat x).q * (mat y).q) + k₁ * ((mat x).q * (mat y).a)
        + k₂ * ((mat x).b * (mat y).q) + (mat x).b * (mat y).a := by
    rw [mat_append, mat_append, mat_pair]; simp only [mul]; ring
  have h1 : (mat (x ++ y)).q = (j : ℤ) * 7 ^ (a - 1) := by
    have e := den_eq_mat_q (x ++ y)
    rw [hd] at e
    push_cast at e
    linarith
  have h2 : (mat (x ++ [k₁, k₂] ++ y)).q = (7 : ℤ) ^ a := by
    have e := den_eq_mat_q (x ++ [k₁, k₂] ++ y)
    rw [h] at e
    push_cast at e
    linarith
  have h7 : (7 : ℤ) ^ a = 7 * 7 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have key : (j : ℤ) * (((k₁ : ℤ) * k₂ + 1) * ((mat x).q * (mat y).q)
        + k₁ * ((mat x).q * (mat y).a) + k₂ * ((mat x).b * (mat y).q) + (mat x).b * (mat y).a)
      = 7 * ((mat x).q * (mat y).q + (mat x).b * (mat y).a) := by
    rw [← e2, ← e1, h1, h2, h7]; ring
  have hc := pair_window_core ((mat x).q * (mat y).q) ((mat x).b * (mat y).a)
    ((mat x).q * (mat y).a) ((mat x).b * (mat y).q) k₁ k₂ j (by nlinarith)
    (mul_le_mul_of_nonneg_right hBQ (by linarith)) (mul_le_mul_of_nonneg_left hayq (by linarith))
    (mul_le_mul_of_nonneg_left hayq (by linarith)) (mul_le_mul_of_nonneg_right hBQ (by linarith))
    (by nlinarith [mul_nonneg (sub_nonneg.2 hBQ) (sub_nonneg.2 hayq)]) (by positivity)
    (by exact_mod_cast hk₁) (by exact_mod_cast hk₁') (by exact_mod_cast hk₂)
    (by exact_mod_cast hk₂') key
  rcases hc with ⟨hj, hk⟩ | hk
  · exact ⟨by omega, by omega⟩
  · exfalso
    obtain ⟨t, ht⟩ := middle_ascent_root a j ha x [k₁, k₂] y hd h
    rw [mat_pair] at ht
    simp only [det] at ht
    obtain ⟨n₁, n₂, n₅⟩ := pair_char_no_root
    have hk' : (k₁ = 1 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 1) ∨
        (k₁ = 1 ∧ k₂ = 5) ∨ (k₁ = 5 ∧ k₂ = 1) := by omega
    rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      push_cast at ht
    · exact n₁ t (by linear_combination ht)
    · exact n₂ t (by linear_combination ht)
    · exact n₂ t (by linear_combination ht)
    · exact n₅ t (by linear_combination ht)
    · exact n₅ t (by linear_combination ht)

/-- No integer square lies strictly between two consecutive squares. -/
theorem sq_strict_between (B m : ℤ) (hB : 0 ≤ B) (hm : 0 ≤ m) (h1 : m ^ 2 < B ^ 2)
    (h2 : B ^ 2 < (m + 1) ^ 2) : False := by
  rcases le_or_gt B m with h3 | h3
  · nlinarith
  · nlinarith

/-- The column law of the pair `(1, 4)`: `8 c = μ (6 b_x - q_x, 4 b_x - 2 q_x)`, `μ ∣ 8` and
`μ (q_x ^ 2 - 4 q_x b_x - 4 b_x ^ 2) = -8 * 7 ^ (a - 1)`. -/
theorem pair_one_four_column (a : ℕ) (ha : 1 ≤ a) (x y : List ℕ)
    (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    ∃ μ : ℤ, μ ∣ 8 ∧ 8 * (mat y).q = μ * (6 * (mat x).b - (mat x).q) ∧
      8 * (mat y).a = μ * (4 * (mat x).b - 2 * (mat x).q) ∧
      μ * ((mat x).q ^ 2 - 4 * (mat x).q * (mat x).b - 4 * (mat x).b ^ 2)
        = -(8 * 7 ^ (a - 1)) := by
  have h1 : (mat (x ++ y)).q = 1 * (7 : ℤ) ^ (a - 1) := by
    have e := den_eq_mat_q (x ++ y)
    rw [hd] at e
    push_cast at e
    linarith
  have h7 : (7 : ℤ) ^ a = 7 * 7 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2 : 1 * (mat (x ++ [1, 4] ++ y)).q = 7 * (mat (x ++ y)).q := by
    have e := den_eq_mat_q (x ++ [1, 4] ++ y)
    rw [h] at e
    push_cast at e
    linarith
  obtain ⟨μ, hA, hB, hC⟩ := insertion_exact_law x [1, 4] y 1 (7 ^ (a - 1)) one_ne_zero h1 h2
  rw [mat_pair] at hA hB hC
  simp only [rowForm] at hC
  push_cast at hA hB hC
  have hq8 : 8 * (mat y).q = μ * (6 * (mat x).b - (mat x).q) := by
    linear_combination (-6) * hA - hB
  have ha8 : 8 * (mat y).a = μ * (4 * (mat x).b - 2 * (mat x).q) := by
    linear_combination (-4) * hA - 2 * hB
  obtain ⟨s, t, hst⟩ := isCoprime_mat_q_a y
  refine ⟨μ, ⟨s * (6 * (mat x).b - (mat x).q) + t * (4 * (mat x).b - 2 * (mat x).q), ?_⟩,
    hq8, ha8, ?_⟩
  · linear_combination s * hq8 + t * ha8 - 8 * hst
  · linear_combination hC

/-- The column law of the pair `(2, 3)`: `3 q_y = μ (q_x - 3 b_x)`, `2 a_y = -μ b_x`, `μ ∣ 6` and
`μ (2 q_x ^ 2 - 6 q_x b_x - 3 b_x ^ 2) = 6 * 7 ^ (a - 1)`. -/
theorem pair_two_three_column (a : ℕ) (ha : 1 ≤ a) (x y : List ℕ)
    (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ∃ μ : ℤ, μ ∣ 6 ∧ 3 * (mat y).q = μ * ((mat x).q - 3 * (mat x).b) ∧
      2 * (mat y).a = -(μ * (mat x).b) ∧
      μ * (2 * (mat x).q ^ 2 - 6 * (mat x).q * (mat x).b - 3 * (mat x).b ^ 2)
        = 6 * 7 ^ (a - 1) := by
  have h1 : (mat (x ++ y)).q = 1 * (7 : ℤ) ^ (a - 1) := by
    have e := den_eq_mat_q (x ++ y)
    rw [hd] at e
    push_cast at e
    linarith
  have h7 : (7 : ℤ) ^ a = 7 * 7 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2 : 1 * (mat (x ++ [2, 3] ++ y)).q = 7 * (mat (x ++ y)).q := by
    have e := den_eq_mat_q (x ++ [2, 3] ++ y)
    rw [h] at e
    push_cast at e
    linarith
  obtain ⟨μ, hA, hB, hC⟩ := insertion_exact_law x [2, 3] y 1 (7 ^ (a - 1)) one_ne_zero h1 h2
  rw [mat_pair] at hA hB hC
  simp only [rowForm] at hC
  push_cast at hA hB hC
  have h3q : 3 * (mat y).q = μ * ((mat x).q - 3 * (mat x).b) := by
    linear_combination hB + 3 * hA
  have h2a : 2 * (mat y).a = -(μ * (mat x).b) := by
    linear_combination hA
  obtain ⟨s, t, hst⟩ := isCoprime_mat_q_a y
  refine ⟨μ, ⟨2 * s * ((mat x).q - 3 * (mat x).b) - 3 * t * (mat x).b, ?_⟩, h3q, h2a, ?_⟩
  · linear_combination 2 * s * h3q + 3 * t * h2a - 6 * hst
  · linear_combination hC

/-- No word of denominator `7 ^ 3` with letters from one to five is the pair `(1, 4)` inserted
into a word of denominator `7 ^ 2`. -/
theorem pair_one_four_level_three_empty (x y : List ℕ) (hx : Letters x) (hy : Letters y)
    (hd : den (x ++ y) = 7 ^ 2) : den (x ++ [1, 4] ++ y) ≠ 7 ^ 3 := by
  intro h
  have hkl : Letters [1, 4] :=
    letters_cons 1 _ le_rfl (by norm_num)
      (letters_cons 4 _ (by norm_num) (by norm_num) letters_nil)
  have hd' : den (x ++ y) = 1 * 7 ^ (3 - 1) := by norm_num [hd]
  have hx0 : x ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty 3 1 (by norm_num) y [1, 4] hy hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).2 (by simpa using h)
  have hy0 : y ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty 3 1 (by norm_num) x [1, 4] hx hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).1 (by simpa using h)
  obtain ⟨hB1, hBQ, -, -, -⟩ := mat_bounds x hx0 (pos_of_letters hx)
  obtain ⟨-, -, -, -, haq⟩ := mat_bounds y hy0 (pos_of_letters hy)
  have ha1 := one_le_mat_a y hy0 (pos_of_letters hy)
  obtain ⟨μ, hμ, hq8, ha8, hn⟩ :=
    pair_one_four_column 3 (by norm_num) x y (by norm_num [hd]) h
  norm_num at hn
  have e0 : 0 ≤ μ * (2 * (mat x).b + (mat x).q) := by linarith
  have hμ0 : 0 < μ := by
    rcases lt_trichotomy μ 0 with hm | hm | hm
    · nlinarith
    · subst hm
      linarith
    · exact hm
  have hQ2 : (mat x).q < 2 * (mat x).b := by
    rcases lt_or_ge (mat x).q (2 * (mat x).b) with hq | hq
    · exact hq
    · nlinarith
  have e1 : ((mat x).q - (mat x).b) * ((mat x).q - 3 * (mat x).b) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hBQ) (by linarith : (0 : ℤ) ≤ 3 * (mat x).b - (mat x).q)]
  have e2 : 0 < (2 * (mat x).b - (mat x).q) ^ 2 := pow_pos (by linarith) 2
  have hμ8 : μ ≤ 8 := Int.le_of_dvd (by norm_num) hμ
  have hB0 : (0 : ℤ) ≤ (mat x).b := by linarith
  interval_cases μ
  · exact sq_strict_between _ 7 hB0 (by norm_num) (by nlinarith) (by nlinarith)
  · have hB5 : (mat x).b = 5 := by
      rcases le_or_gt (mat x).b 4 with h4 | h4
      · nlinarith
      · rcases le_or_gt (mat x).b 5 with h5 | h5
        · omega
        · nlinarith
    rw [hB5] at hn hQ2 hq8
    have e : ((mat x).q - 8) * ((mat x).q - 12) = 0 := by linarith
    rcases mul_eq_zero.mp e with e | e
    · have hQ8 : (mat x).q = 8 := by linarith
      rw [hQ8] at hq8
      omega
    · linarith
  · norm_num at hμ
  · exact sq_strict_between _ 3 hB0 (by norm_num) (by nlinarith) (by nlinarith)
  · norm_num at hμ
  · norm_num at hμ
  · norm_num at hμ
  · exact sq_strict_between _ 2 hB0 (by norm_num) (by nlinarith) (by nlinarith)

/-- No word of denominator `7 ^ 3` with letters from one to five is the pair `(2, 3)` inserted
into a word of denominator `7 ^ 2`. -/
theorem pair_two_three_level_three_empty (x y : List ℕ) (hx : Letters x) (hy : Letters y)
    (hd : den (x ++ y) = 7 ^ 2) : den (x ++ [2, 3] ++ y) ≠ 7 ^ 3 := by
  intro h
  have hkl : Letters [2, 3] :=
    letters_cons 2 _ (by norm_num) (by norm_num)
      (letters_cons 3 _ (by norm_num) (by norm_num) letters_nil)
  have hd' : den (x ++ y) = 1 * 7 ^ (3 - 1) := by norm_num [hd]
  have hx0 : x ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty 3 1 (by norm_num) y [2, 3] hy hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).2 (by simpa using h)
  have hy0 : y ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty 3 1 (by norm_num) x [2, 3] hx hkl (List.cons_ne_nil _ _)
      (by simpa using hd')).1 (by simpa using h)
  obtain ⟨hB1, hBQ, -, -, -⟩ := mat_bounds x hx0 (pos_of_letters hx)
  obtain ⟨-, -, -, -, haq⟩ := mat_bounds y hy0 (pos_of_letters hy)
  have ha1 := one_le_mat_a y hy0 (pos_of_letters hy)
  obtain ⟨μ, hμ, h3q, h2a, hn⟩ :=
    pair_two_three_column 3 (by norm_num) x y (by norm_num [hd]) h
  norm_num at hn
  have hμ0 : μ < 0 := by
    rcases lt_trichotomy μ 0 with hm | hm | hm
    · exact hm
    · subst hm
      linarith
    · nlinarith
  have hQ : 2 * (mat x).q ≤ 3 * (mat x).b := by
    rcases le_or_gt (2 * (mat x).q) (3 * (mat x).b) with hq | hq
    · exact hq
    · nlinarith
  have e1 : ((mat x).q - (mat x).b) * ((mat x).q - 2 * (mat x).b) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hBQ) (by linarith : (0 : ℤ) ≤ 2 * (mat x).b - (mat x).q)]
  have e2 : 0 ≤ (2 * (mat x).q - 3 * (mat x).b) ^ 2 := sq_nonneg _
  have hμ6 : -6 ≤ μ := by
    have := Int.le_of_dvd (by norm_num) (neg_dvd.mpr hμ)
    linarith
  have hB0 : (0 : ℤ) ≤ (mat x).b := by linarith
  interval_cases μ
  · exact sq_strict_between _ 2 hB0 (by norm_num) (by nlinarith) (by nlinarith)
  · norm_num at hμ
  · norm_num at hμ
  · exact sq_strict_between _ 3 hB0 (by norm_num) (by nlinarith) (by nlinarith)
  · exact sq_strict_between _ 4 hB0 (by norm_num) (by nlinarith) (by nlinarith)
  · exact sq_strict_between _ 6 hB0 (by norm_num) (by nlinarith) (by nlinarith)

/-- No word of denominator `7 ^ 3` with letters from one to five is two letters from one to five
inserted into a word of denominator `j * 7 ^ 2`. -/
theorem pair_insertion_level_three_empty (j k₁ k₂ : ℕ) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ 5) (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ 5)
    (hd : den (x ++ y) = j * 7 ^ 2) : den (x ++ [k₁, k₂] ++ y) ≠ 7 ^ 3 := by
  intro h
  obtain ⟨hj, hk⟩ := pair_insertion_index 3 j k₁ k₂ (by norm_num) x y hx hy hk₁ hk₁' hk₂ hk₂'
    (by simpa using hd) h
  subst hj
  have hd1 : den (x ++ y) = 7 ^ 2 := by simpa using hd
  have hxr : Letters x.reverse := fun z hz => hx z (List.mem_reverse.mp hz)
  have hyr : Letters y.reverse := fun z hz => hy z (List.mem_reverse.mp hz)
  have hdr : den (y.reverse ++ x.reverse) = 7 ^ 2 := by
    rw [← List.reverse_append, den_reverse, hd1]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pair_one_four_level_three_empty x y hx hy hd1 h
  · apply pair_one_four_level_three_empty y.reverse x.reverse hyr hxr hdr
    have e : y.reverse ++ [1, 4] ++ x.reverse = (x ++ [4, 1] ++ y).reverse := by simp
    rw [e, den_reverse, h]
  · exact pair_two_three_level_three_empty x y hx hy hd1 h
  · apply pair_two_three_level_three_empty y.reverse x.reverse hyr hxr hdr
    have e : y.reverse ++ [2, 3] ++ x.reverse = (x ++ [3, 2] ++ y).reverse := by simp
    rw [e, den_reverse, h]

/-- The classes `(1, 4)` and `(2, 3)` are not empty at `a = 2`: `x = [1]` with `y = [2, 2]` and
with `y = [1, 3]`. Decide site: one, on the fixed words `[1, 2, 2]`, `[1, 1, 4, 2, 2]`,
`[1, 1, 3]`, `[1, 2, 3, 1, 3]`. -/
theorem pair_insertion_witness_two :
    Letters [1] ∧ Letters [2, 2] ∧ Letters [1, 3] ∧
      (den ([1] ++ [2, 2]) = 7 ^ (2 - 1) ∧ den ([1] ++ [1, 4] ++ [2, 2]) = 7 ^ 2 ∧
        den ([1] ++ [1, 3]) = 7 ^ (2 - 1) ∧ den ([1] ++ [2, 3] ++ [1, 3]) = 7 ^ 2) :=
  ⟨letters_cons 1 _ le_rfl (by norm_num) letters_nil,
    letters_cons 2 _ (by norm_num) (by norm_num)
      (letters_cons 2 _ (by norm_num) (by norm_num) letters_nil),
    letters_cons 1 _ le_rfl (by norm_num)
      (letters_cons 3 _ (by norm_num) (by norm_num) letters_nil),
    by decide⟩

/-- The class `(1, 4)` is not empty at `a = 4`: `x = [2, 2, 1, 2, 1]`, `y = [3, 1, 2]`. Decide
site: one, on the fixed words `[2, 2, 1, 2, 1, 3, 1, 2]` and `[2, 2, 1, 2, 1, 1, 4, 3, 1, 2]`. -/
theorem pair_insertion_witness_four :
    Letters [2, 2, 1, 2, 1] ∧ Letters [3, 1, 2] ∧
      (den ([2, 2, 1, 2, 1] ++ [3, 1, 2]) = 7 ^ (4 - 1) ∧
        den ([2, 2, 1, 2, 1] ++ [1, 4] ++ [3, 1, 2]) = 7 ^ 4) :=
  ⟨letters_cons 2 _ (by norm_num) (by norm_num) (letters_cons 2 _ (by norm_num) (by norm_num)
      (letters_cons 1 _ le_rfl (by norm_num) (letters_cons 2 _ (by norm_num) (by norm_num)
        (letters_cons 1 _ le_rfl (by norm_num) letters_nil)))),
    letters_cons 3 _ (by norm_num) (by norm_num) (letters_cons 1 _ le_rfl (by norm_num)
      (letters_cons 2 _ (by norm_num) (by norm_num) letters_nil)),
    by decide⟩

/-- The class of one letter is not empty at `a = 4`: `x = [1, 5, 3, 1]`, `y = [1, 1, 4, 3]`, the
row `(25, 19)` with `q ^ 2 - 2 q b - b ^ 2 = -686` and the column `(29, 16)`. Decide site: one,
on the fixed words `[1, 5, 3, 1, 1, 1, 4, 3]` and `[1, 5, 3, 1, 2, 1, 1, 4, 3]`. -/
theorem two_insertion_witness_four :
    Letters [1, 5, 3, 1] ∧ Letters [1, 1, 4, 3] ∧
      (den ([1, 5, 3, 1] ++ [1, 1, 4, 3]) = 3 * 7 ^ (4 - 1) ∧
        den ([1, 5, 3, 1] ++ [2] ++ [1, 1, 4, 3]) = 7 ^ 4) :=
  ⟨letters_cons 1 _ le_rfl (by norm_num) (letters_cons 5 _ (by norm_num) le_rfl
      (letters_cons 3 _ (by norm_num) (by norm_num)
        (letters_cons 1 _ le_rfl (by norm_num) letters_nil))),
    letters_cons 1 _ le_rfl (by norm_num) (letters_cons 1 _ le_rfl (by norm_num)
      (letters_cons 4 _ (by norm_num) (by norm_num)
        (letters_cons 3 _ (by norm_num) (by norm_num) letters_nil))),
    by decide⟩

end ZarembaSeven
