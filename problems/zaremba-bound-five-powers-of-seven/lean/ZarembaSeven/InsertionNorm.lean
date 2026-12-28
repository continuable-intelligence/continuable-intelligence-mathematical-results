import ZarembaSeven.CuspPullback

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The norm equation of an insertion.

For words `x`, `u`, `y` the denominators of `x ++ y` and `x ++ u ++ y` are `r c` and `r U c`,
with `r = (q_x, b_x)` the row of `mat x`, `c = (q_y, a_y)` the column of `mat y` and
`U = mat u`. The relation `j den (x ++ u ++ y) = 7 den (x ++ y)` reads `r (j U - 7) c = 0`; the
row is primitive, so `(j U - 7) c = μ (-b_x, q_x)`, and the adjugate of `j U - 7` gives
`μ rowForm U q_x b_x = -det (j U - 7) N` when `den (x ++ y) = j N` (`insertion_exact_law`).

For one letter between words with letters from one to five and `a ≥ 2` the window
`1 ≤ b_x ≤ q_x`, `1 ≤ a_y ≤ q_y` leaves only the letter two with `j = 3`
(`one_letter_insertion_index`). Then `2 c = μ (3 q_x - 7 b_x, q_x - 3 b_x)` with `μ ∣ 2` and
`μ (q_x ^ 2 - 2 q_x b_x - b_x ^ 2) = 2 * 7 ^ (a - 1)` (`two_insertion_column`): the norm of
`q_x - (1 + √2) b_x` in `ℤ[√2]`. The column is positive, so the row lies outside the sector
`2 b_x ≤ q_x ≤ 3 b_x` (`two_insertion_sector`). Appending the letter two multiplies the form by
`-1` (`two_form_snoc`, the unit `1 + √2`) and carries every row into that sector, so `x` never
ends with the letter two (`two_insertion_last_ne_two`). Conversely a row on the norm class and a
word of the forced column give the denominator `7 ^ a` (`two_insertion_of_column`). The class
is not empty at `a = 2` (`two_insertion_witness`).

Zeros of `p ^ 2 - 2 p r - r ^ 2` modulo `7 ^ m` on primitive rows that agree modulo seven agree
modulo `7 ^ m` (`two_form_zero_lift`); the rows of `(3 + √2) ^ m` and `(3 - √2) ^ m` are zeros
on the two branches at every `m` (`piRow_form`, `piRow_branch`, `pibarRow_form`,
`pibarRow_branch`).

Decide sites: one, in `two_insertion_witness`, on the fixed words `[4, 5]` and `[4, 2, 5]`. -/

/-- The exact law of an insertion: with `M = j mat u - 7`, `M c = μ (-b_x, q_x)` and
`μ rowForm (mat u) q_x b_x = -det M N` when `den (x ++ y) = j N`. -/
theorem insertion_exact_law (x u y : List ℕ) (j N : ℤ) (hj : j ≠ 0)
    (h1 : (mat (x ++ y)).q = j * N)
    (h2 : j * (mat (x ++ u ++ y)).q = 7 * (mat (x ++ y)).q) :
    ∃ μ : ℤ,
      (j * (mat u).q - 7) * (mat y).q + j * (mat u).b * (mat y).a = -μ * (mat x).b ∧
      j * (mat u).a * (mat y).q + (j * (mat u).s - 7) * (mat y).a = μ * (mat x).q ∧
      μ * rowForm (mat u) (mat x).q (mat x).b =
        -(((j * (mat u).q - 7) * (j * (mat u).s - 7) - j * (mat u).a * (j * (mat u).b)) * N) := by
  obtain ⟨α, β, hab⟩ := isCoprime_mat_b_q x
  have e1 := mat_append_q x y
  have e2 : (mat (x ++ u ++ y)).q =
      ((mat x).q * (mat u).q + (mat x).b * (mat u).a) * (mat y).q
        + ((mat x).q * (mat u).b + (mat x).b * (mat u).s) * (mat y).a := by
    rw [mat_append, mat_append]; simp only [mul]
  have hz : (mat x).q * ((j * (mat u).q - 7) * (mat y).q + j * (mat u).b * (mat y).a)
      + (mat x).b * (j * (mat u).a * (mat y).q + (j * (mat u).s - 7) * (mat y).a) = 0 := by
    rw [e2, e1] at h2; linear_combination h2
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤ, μ = β * (j * (mat u).a * (mat y).q + (j * (mat u).s - 7) * (mat y).a)
      - α * ((j * (mat u).q - 7) * (mat y).q + j * (mat u).b * (mat y).a) := ⟨_, rfl⟩
  have hA : (j * (mat u).q - 7) * (mat y).q + j * (mat u).b * (mat y).a = -μ * (mat x).b := by
    rw [hμ]
    linear_combination (-((j * (mat u).q - 7) * (mat y).q + j * (mat u).b * (mat y).a)) * hab
      + β * hz
  have hB : j * (mat u).a * (mat y).q + (j * (mat u).s - 7) * (mat y).a = μ * (mat x).q := by
    rw [hμ]
    linear_combination (-(j * (mat u).a * (mat y).q + (j * (mat u).s - 7) * (mat y).a)) * hab
      + α * hz
  refine ⟨μ, hA, hB, ?_⟩
  have key : j * (μ * rowForm (mat u) (mat x).q (mat x).b
      + ((j * (mat u).q - 7) * (j * (mat u).s - 7) - j * (mat u).a * (j * (mat u).b)) * N)
      = 0 := by
    rw [e1] at h1
    simp only [rowForm]
    linear_combination ((mat x).q * (j * (mat u).s - 7) - (mat x).b * (j * (mat u).a)) * hA
      + ((mat x).b * (j * (mat u).q - 7) - (mat x).q * (j * (mat u).b)) * hB
      - ((j * (mat u).q - 7) * (j * (mat u).s - 7) - j * (mat u).a * (j * (mat u).b)) * h1
  have h0 := (mul_eq_zero.mp key).resolve_left hj
  linear_combination h0

/-- The window of one inserted letter `k ∈ {2, 5}`: the relation
`j ((k q + b) q_y + q a_y) = 7 (q q_y + b a_y)` with `1 ≤ b ≤ q` and `1 ≤ a_y ≤ q_y` holds only
at `k = 2`, `j = 3`, or at `k = 5`, `j = 2` with `q = b` and `q_y = a_y`. -/
theorem insertion_window_core (Q B qy ay k j : ℤ) (hB : 1 ≤ B) (hBQ : B ≤ Q) (hay : 1 ≤ ay)
    (hayq : ay ≤ qy) (hj : 0 ≤ j) (hk : k = 2 ∨ k = 5)
    (h : j * ((k * Q + B) * qy + Q * ay) = 7 * (Q * qy + B * ay)) :
    (k = 2 ∧ j = 3) ∨ (k = 5 ∧ j = 2 ∧ Q = B ∧ qy = ay) := by
  have p1 : 0 ≤ (Q - B) * (qy - ay) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (Q - B) * ay := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ B * (qy - ay) := mul_nonneg (by linarith) (by linarith)
  have p4 : 1 ≤ B * ay := by nlinarith
  have p5 : 0 ≤ (Q - B) * qy := mul_nonneg (by linarith) (by linarith)
  have p6 : 0 ≤ Q * (qy - ay) := mul_nonneg (by linarith) (by linarith)
  rcases hk with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have hX : 0 ≤ (2 * Q + B) * qy + Q * ay := by nlinarith
    rcases (show j ≤ 2 ∨ j = 3 ∨ 4 ≤ j by omega) with hj2 | hj3 | hj4
    · exfalso
      have q1 : 0 ≤ (2 - j) * ((2 * Q + B) * qy + Q * ay) := mul_nonneg (by linarith) hX
      nlinarith
    · exact hj3
    · exfalso
      have q1 : 0 ≤ (j - 4) * ((2 * Q + B) * qy + Q * ay) := mul_nonneg (by linarith) hX
      nlinarith
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj3
    · exfalso; nlinarith
    · exfalso; nlinarith
    · right
      refine ⟨rfl, rfl, ?_, ?_⟩
      · have e3 : (Q - B) * ay = 0 := by nlinarith
        rcases mul_eq_zero.mp e3 with e | e
        · linarith
        · linarith
      · have e2 : B * (qy - ay) = 0 := by nlinarith
        rcases mul_eq_zero.mp e2 with e | e
        · linarith
        · linarith
    · exfalso
      have hX : 0 ≤ (5 * Q + B) * qy + Q * ay := by nlinarith
      have q1 : 0 ≤ (j - 3) * ((5 * Q + B) * qy + Q * ay) := mul_nonneg (by linarith) hX
      nlinarith

theorem mat_single (k : ℕ) : mat [k] = ⟨k, 1, 1, 0⟩ := by ext <;> simp [mat]

/-- One letter from one to five inserted into a word of denominator `j 7 ^ (a - 1)`, `a ≥ 2`,
with letters from one to five on both sides, giving the denominator `7 ^ a`: the letter is two
and `j = 3`. -/
theorem one_letter_insertion_index (a j k : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (hd : den (x ++ y) = j * 7 ^ (a - 1))
    (h : den (x ++ [k] ++ y) = 7 ^ a) : k = 2 ∧ j = 3 := by
  have hk25 : k = 2 ∨ k = 5 := by
    by_contra hne
    exact one_letter_ascent_empty a j k ha (by omega) x y hd h
  have hkl : Letters [k] := by
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨hk1, hk5⟩
  have hx0 : x ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a j ha y [k] hy hkl (List.cons_ne_nil _ _)
      (by simpa using hd)).2 (by simpa using h)
  have hy0 : y ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a j ha x [k] hx hkl (List.cons_ne_nil _ _)
      (by simpa using hd)).1 (by simpa using h)
  obtain ⟨hB1, hBQ, -, -, -⟩ := mat_bounds x hx0 (pos_of_letters hx)
  obtain ⟨-, -, -, -, hayq⟩ := mat_bounds y hy0 (pos_of_letters hy)
  have hay := one_le_mat_a y hy0 (pos_of_letters hy)
  have e1 := mat_append_q x y
  have e2 : (mat (x ++ [k] ++ y)).q =
      ((k : ℤ) * (mat x).q + (mat x).b) * (mat y).q + (mat x).q * (mat y).a := by
    rw [mat_append, mat_append, mat_single]; simp only [mul]; ring
  have h1 : (mat (x ++ y)).q = (j : ℤ) * 7 ^ (a - 1) := by
    rw [← den_eq_mat_q, hd]; push_cast; ring
  have h2 : (mat (x ++ [k] ++ y)).q = (7 : ℤ) ^ a := by
    rw [← den_eq_mat_q, h]; push_cast; ring
  have h7 : (7 : ℤ) ^ a = 7 * 7 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have key : (j : ℤ) * (((k : ℤ) * (mat x).q + (mat x).b) * (mat y).q + (mat x).q * (mat y).a)
      = 7 * ((mat x).q * (mat y).q + (mat x).b * (mat y).a) := by
    rw [← e2, ← e1, h1, h2, h7]; ring
  have hkz : (k : ℤ) = 2 ∨ (k : ℤ) = 5 := by
    rcases hk25 with h' | h' <;> simp [h']
  rcases insertion_window_core _ _ _ _ _ _ hB1 hBQ hay hayq (by positivity) hkz key with
    ⟨hk2, hj3⟩ | ⟨hk5', -, hQB, hqa⟩
  · exact ⟨by exact_mod_cast hk2, by exact_mod_cast hj3⟩
  · exfalso
    have hB : (mat x).b = 1 := by
      have hc := isCoprime_mat_b_q x
      rw [hQB] at hc
      rcases Int.isUnit_iff.mp (isCoprime_self.mp hc) with e | e
      · exact e
      · linarith
    have hq : (mat y).q = 1 := by
      have hc := isCoprime_mat_q_a y
      rw [hqa] at hc
      rcases Int.isUnit_iff.mp (isCoprime_self.mp hc) with e | e
      · linarith
      · linarith
    have h49 : (7 : ℤ) ^ 2 ≤ 7 ^ a := pow_le_pow_right₀ (by norm_num) ha
    rw [e2, hk5', hQB, hB, ← hqa, hq] at h2
    linarith

/-- The column law of the letter two: `2 c = μ (3 q_x - 7 b_x, q_x - 3 b_x)`, `μ ∣ 2`, and the
norm equation `μ (q_x ^ 2 - 2 q_x b_x - b_x ^ 2) = 2 * 7 ^ (a - 1)`. -/
theorem two_insertion_column (a : ℕ) (ha : 1 ≤ a) (x y : List ℕ)
    (hd : den (x ++ y) = 3 * 7 ^ (a - 1)) (h : den (x ++ [2] ++ y) = 7 ^ a) :
    ∃ μ : ℤ, μ ∣ 2 ∧ 2 * (mat y).q = μ * (3 * (mat x).q - 7 * (mat x).b) ∧
      2 * (mat y).a = μ * ((mat x).q - 3 * (mat x).b) ∧
      μ * ((mat x).q ^ 2 - 2 * (mat x).q * (mat x).b - (mat x).b ^ 2) = 2 * 7 ^ (a - 1) := by
  have h1 : (mat (x ++ y)).q = 3 * (7 : ℤ) ^ (a - 1) := by
    rw [← den_eq_mat_q, hd]; push_cast; ring
  have h7 : (7 : ℤ) ^ a = 7 * 7 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2 : 3 * (mat (x ++ [2] ++ y)).q = 7 * (mat (x ++ y)).q := by
    rw [← den_eq_mat_q, h, h1]; push_cast; rw [h7]; ring
  obtain ⟨μ, hA, hB, hC⟩ := insertion_exact_law x [2] y 3 (7 ^ (a - 1)) (by norm_num) h1 h2
  rw [mat_single] at hA hB hC
  simp only [rowForm] at hC
  push_cast at hA hB hC
  have hq2 : 2 * (mat y).q = μ * (3 * (mat x).q - 7 * (mat x).b) := by
    linear_combination 7 * hA + 3 * hB
  have ha2 : 2 * (mat y).a = μ * ((mat x).q - 3 * (mat x).b) := by
    linear_combination 3 * hA + hB
  obtain ⟨s, t, hst⟩ := isCoprime_mat_q_a y
  refine ⟨μ, ⟨s * (3 * (mat x).q - 7 * (mat x).b) + t * ((mat x).q - 3 * (mat x).b), ?_⟩,
    hq2, ha2, ?_⟩
  · linear_combination s * hq2 + t * ha2 - 2 * hst
  · linear_combination hC

/-- The upper row of a word with positive letters: `0 ≤ b ≤ q`. -/
theorem mat_row_bounds (w : List ℕ) (hw : Pos w) : 0 ≤ (mat w).b ∧ (mat w).b ≤ (mat w).q := by
  rcases w with _ | ⟨k, l⟩
  · simp [mat]
  · obtain ⟨h1, h2, -, -, -⟩ := mat_bounds (k :: l) (List.cons_ne_nil _ _) hw
    exact ⟨by linarith, h2⟩

/-- The row of the prefix lies outside the sector `2 b_x ≤ q_x ≤ 3 b_x`. -/
theorem two_insertion_sector (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 3 * 7 ^ (a - 1)) (h : den (x ++ [2] ++ y) = 7 ^ a) :
    3 * (mat x).b < (mat x).q ∨ (mat x).q < 2 * (mat x).b := by
  have hkl : Letters [2] := by
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨by norm_num, by norm_num⟩
  have hy0 : y ≠ [] := by
    rintro rfl
    exact (one_sided_ascent_empty a 3 ha x [2] hx hkl (List.cons_ne_nil _ _)
      (by simpa using hd)).1 (by simpa using h)
  obtain ⟨-, -, -, -, hayq⟩ := mat_bounds y hy0 (pos_of_letters hy)
  have hay := one_le_mat_a y hy0 (pos_of_letters hy)
  obtain ⟨hB0, hBQ⟩ := mat_row_bounds x (pos_of_letters hx)
  obtain ⟨μ, -, hq2, ha2, -⟩ := two_insertion_column a (by omega) x y hd h
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  obtain ⟨hc1, hc2⟩ := hc
  rcases lt_trichotomy μ 0 with hμ | hμ | hμ
  · have hle : (mat x).q ≤ 2 * (mat x).b := by nlinarith
    have hQB : (mat x).q = 2 * (mat x).b := le_antisymm hle hc2
    have hB : (mat x).b = 1 := by
      obtain ⟨u, v, huv⟩ := isCoprime_mat_b_q x
      rw [hQB] at huv
      have e : (mat x).b * (u + 2 * v) = 1 := by linear_combination huv
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e with e' | e'
      · exact e'
      · linarith
    rw [hQB, hB] at hq2 ha2
    have hqa : (mat y).q = (mat y).a := by linarith
    have hq : (mat y).q = 1 := by
      have hc := isCoprime_mat_q_a y
      rw [hqa] at hc
      rcases Int.isUnit_iff.mp (isCoprime_self.mp hc) with e | e
      · linarith
      · linarith
    have e2 : (mat (x ++ [2] ++ y)).q =
        (2 * (mat x).q + (mat x).b) * (mat y).q + (mat x).q * (mat y).a := by
      rw [mat_append, mat_append, mat_single]; simp only [mul]; push_cast; ring
    have h2 : (mat (x ++ [2] ++ y)).q = (7 : ℤ) ^ a := by
      rw [← den_eq_mat_q, h]; push_cast; ring
    have h49 : (7 : ℤ) ^ 2 ≤ 7 ^ a := pow_le_pow_right₀ (by norm_num) ha
    rw [e2, hQB, hB, ← hqa, hq] at h2
    linarith
  · rw [hμ] at ha2; linarith
  · nlinarith

/-- Appending the letter two: the row `(q, b)` goes to `(2 q + b, q)` and the form changes
sign; this is the unit `1 + √2` of norm `-1`. -/
theorem two_form_snoc (x : List ℕ) :
    (mat (x ++ [2])).q = 2 * (mat x).q + (mat x).b ∧ (mat (x ++ [2])).b = (mat x).q ∧
      (mat (x ++ [2])).q ^ 2 - 2 * (mat (x ++ [2])).q * (mat (x ++ [2])).b
          - (mat (x ++ [2])).b ^ 2
        = -((mat x).q ^ 2 - 2 * (mat x).q * (mat x).b - (mat x).b ^ 2) := by
  have eq : (mat (x ++ [2])).q = 2 * (mat x).q + (mat x).b := by
    rw [mat_append, mat_single]; simp only [mul]; push_cast; ring
  have eb : (mat (x ++ [2])).b = (mat x).q := by
    rw [mat_append, mat_single]; simp only [mul]; ring
  refine ⟨eq, eb, ?_⟩
  rw [eq, eb]; ring

/-- The prefix of an insertion of the letter two never ends with the letter two. -/
theorem two_insertion_last_ne_two (a j : ℕ) (ha : 2 ≤ a) (t y : List ℕ)
    (ht : Letters (t ++ [2])) (hy : Letters y) (hd : den (t ++ [2] ++ y) = j * 7 ^ (a - 1)) :
    den (t ++ [2] ++ [2] ++ y) ≠ 7 ^ a := by
  intro h
  obtain ⟨-, hj⟩ := one_letter_insertion_index a j 2 ha (t ++ [2]) y ht hy (by norm_num)
    (by norm_num) hd h
  subst hj
  have hs := two_insertion_sector a ha (t ++ [2]) y ht hy hd h
  obtain ⟨eq, eb, -⟩ := two_form_snoc t
  have htp : Pos t := fun z hz => (ht z (List.mem_append_left _ hz)).1
  obtain ⟨hb0, hbq⟩ := mat_row_bounds t htp
  rw [eq, eb] at hs
  rcases hs with hs | hs <;> linarith

/-- The converse: a row on the norm class and a word with the forced column give the
denominators `3 * 7 ^ (a - 1)` and `7 ^ a`. -/
theorem two_insertion_of_column (a : ℕ) (ha : 1 ≤ a) (x y : List ℕ) (μ : ℤ)
    (hq2 : 2 * (mat y).q = μ * (3 * (mat x).q - 7 * (mat x).b))
    (ha2 : 2 * (mat y).a = μ * ((mat x).q - 3 * (mat x).b))
    (hn : μ * ((mat x).q ^ 2 - 2 * (mat x).q * (mat x).b - (mat x).b ^ 2) = 2 * 7 ^ (a - 1)) :
    den (x ++ [2] ++ y) = 7 ^ a ∧ den (x ++ y) = 3 * 7 ^ (a - 1) := by
  have h7 : (7 : ℤ) ^ a = 7 * 7 ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : (mat (x ++ [2] ++ y)).q =
      (2 * (mat x).q + (mat x).b) * (mat y).q + (mat x).q * (mat y).a := by
    rw [mat_append, mat_append, mat_single]; simp only [mul]; push_cast; ring
  have e1 := mat_append_q x y
  have k2 : 2 * ((2 * (mat x).q + (mat x).b) * (mat y).q + (mat x).q * (mat y).a)
      = 2 * 7 ^ a := by
    linear_combination (2 * (mat x).q + (mat x).b) * hq2 + (mat x).q * ha2 + 7 * hn - 2 * h7
  have k1 : 2 * ((mat x).q * (mat y).q + (mat x).b * (mat y).a) = 2 * (3 * 7 ^ (a - 1)) := by
    linear_combination (mat x).q * hq2 + (mat x).b * ha2 + 3 * hn
  constructor
  · have : ((den (x ++ [2] ++ y) : ℕ) : ℤ) = ((7 ^ a : ℕ) : ℤ) := by
      rw [den_eq_mat_q, e2]; push_cast; linarith
    exact_mod_cast this
  · have : ((den (x ++ y) : ℕ) : ℤ) = ((3 * 7 ^ (a - 1) : ℕ) : ℤ) := by
      rw [den_eq_mat_q, e1]; push_cast; linarith
    exact_mod_cast this

/-- The positive case of the insertion of the letter two at the level `a`: words `x` and
`t ++ [e]`, `e ≥ 2`, with letters from one to five and the column law give
`IsZaremba 5 (7 ^ a)`. -/
theorem isZaremba_of_two_insertion (a : ℕ) (ha : 1 ≤ a) (x t : List ℕ) (e : ℕ) (he : 2 ≤ e)
    (hx : Letters x) (hy : Letters (t ++ [e])) (μ : ℤ)
    (hq2 : 2 * (mat (t ++ [e])).q = μ * (3 * (mat x).q - 7 * (mat x).b))
    (ha2 : 2 * (mat (t ++ [e])).a = μ * ((mat x).q - 3 * (mat x).b))
    (hn : μ * ((mat x).q ^ 2 - 2 * (mat x).q * (mat x).b - (mat x).b ^ 2) = 2 * 7 ^ (a - 1)) :
    IsZaremba 5 (7 ^ a) := by
  obtain ⟨hden, -⟩ := two_insertion_of_column a ha x (t ++ [e]) μ hq2 ha2 hn
  refine isZaremba_word (x ++ [2] ++ t) e (7 ^ a) he ?_ ?_
  · intro z hz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact hx z hz
    · subst hz; exact ⟨by norm_num, by norm_num⟩
    · exact hy z (List.mem_append_left _ hz)
    · exact hy z (List.mem_append_right _ (by simp [hz]))
  · rw [← hden]; simp [List.append_assoc]

/-- The class of the letter two is not empty at `a = 2`: `den [4, 5] = 3 * 7` and
`den [4, 2, 5] = 7 ^ 2`. Decide site: one, on these fixed words. -/
theorem two_insertion_witness :
    Letters [4] ∧ Letters [5] ∧ den ([4] ++ [5]) = 3 * 7 ^ (2 - 1) ∧
      den ([4] ++ [2] ++ [5]) = 7 ^ 2 := by
  refine ⟨?_, ?_, by decide⟩
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨by norm_num, by norm_num⟩
  · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact ⟨by norm_num, by norm_num⟩

/-- Two zeros of `p ^ 2 - 2 p r - r ^ 2` modulo `7 ^ m`, `m ≥ 1`, on primitive rows that agree
modulo seven agree modulo `7 ^ m`. -/
theorem two_form_zero_lift (m : ℕ) (hm : 1 ≤ m) (p r p' r' : ℤ) (hc : IsCoprime p r)
    (hc' : IsCoprime p' r') (h : (7 : ℤ) ^ m ∣ p ^ 2 - 2 * p * r - r ^ 2)
    (h' : (7 : ℤ) ^ m ∣ p' ^ 2 - 2 * p' * r' - r' ^ 2) (h7 : (7 : ℤ) ∣ p * r' - p' * r) :
    (7 : ℤ) ^ m ∣ p * r' - p' * r := by
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have n2 : ¬ (7 : ℤ) ∣ 2 := by norm_num
  have d1 : (7 : ℤ) ∣ p ^ 2 - 2 * p * r - r ^ 2 := (dvd_pow_self 7 (by omega)).trans h
  have d1' : (7 : ℤ) ∣ p' ^ 2 - 2 * p' * r' - r' ^ 2 := (dvd_pow_self 7 (by omega)).trans h'
  have nr : ∀ P R : ℤ, IsCoprime P R → (7 : ℤ) ∣ P ^ 2 - 2 * P * R - R ^ 2 → ¬ (7 : ℤ) ∣ R := by
    intro P R hPR hF hR
    have hP2 : (7 : ℤ) ∣ P ^ 2 := by
      have e : P ^ 2 = (P ^ 2 - 2 * P * R - R ^ 2) + R * (2 * P + R) := by ring
      rw [e]; exact dvd_add hF (dvd_mul_of_dvd_left hR _)
    exact hp7.not_isUnit (hPR.isUnit_of_dvd' (hp7.dvd_of_dvd_pow hP2) hR)
  have hr := nr p r hc d1
  have hr' := nr p' r' hc' d1'
  have ns : ¬ (7 : ℤ) ∣ p * r' + p' * r - 2 * r * r' := by
    intro hs
    have e1 : (7 : ℤ) ∣ 2 * r' * (p - r) := by
      have e : 2 * r' * (p - r) = (p * r' + p' * r - 2 * r * r') + (p * r' - p' * r) := by ring
      rw [e]; exact dvd_add hs h7
    have e2 : (7 : ℤ) ∣ p - r := by
      rcases hp7.dvd_or_dvd e1 with e3 | e3
      · rcases hp7.dvd_or_dvd e3 with e4 | e4
        · exact absurd e4 n2
        · exact absurd e4 hr'
      · exact e3
    have e3 : (7 : ℤ) ∣ 2 * r ^ 2 := by
      have e : 2 * r ^ 2 = (p - r) ^ 2 - (p ^ 2 - 2 * p * r - r ^ 2) := by ring
      rw [e]; exact dvd_sub (dvd_pow e2 two_ne_zero) d1
    rcases hp7.dvd_or_dvd e3 with e4 | e4
    · exact n2 e4
    · exact hr (hp7.dvd_of_dvd_pow e4)
  have hcop : IsCoprime ((7 : ℤ) ^ m) (p * r' + p' * r - 2 * r * r') :=
    ((Irreducible.coprime_iff_not_dvd hp7.irreducible).mpr ns).pow_left
  have hprod : (7 : ℤ) ^ m ∣ (p * r' - p' * r) * (p * r' + p' * r - 2 * r * r') := by
    have e : (p * r' - p' * r) * (p * r' + p' * r - 2 * r * r') =
        r' ^ 2 * (p ^ 2 - 2 * p * r - r ^ 2) - r ^ 2 * (p' ^ 2 - 2 * p' * r' - r' ^ 2) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h' _)
  exact hcop.dvd_of_dvd_mul_right hprod

/-- Multiplication of a row by `3 + √2` and by `3 - √2` multiplies the form by seven. -/
theorem two_form_mul_seven (p r : ℤ) :
    (2 * p - r) ^ 2 - 2 * (2 * p - r) * (4 * r - p) - (4 * r - p) ^ 2
        = 7 * (p ^ 2 - 2 * p * r - r ^ 2) ∧
      (4 * p + r) ^ 2 - 2 * (4 * p + r) * (p + 2 * r) - (p + 2 * r) ^ 2
        = 7 * (p ^ 2 - 2 * p * r - r ^ 2) :=
  ⟨by ring, by ring⟩

/-- The row of `(3 + √2) ^ m`. -/
def piRow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => (2 * (piRow m).1 - (piRow m).2, 4 * (piRow m).2 - (piRow m).1)

/-- The row of `(3 - √2) ^ m`. -/
def pibarRow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => (4 * (pibarRow m).1 + (pibarRow m).2, (pibarRow m).1 + 2 * (pibarRow m).2)

theorem piRow_form (m : ℕ) :
    (piRow m).1 ^ 2 - 2 * (piRow m).1 * (piRow m).2 - (piRow m).2 ^ 2 = 7 ^ m := by
  induction m with
  | zero => simp [piRow]
  | succ m ih =>
    simp only [piRow]
    rw [(two_form_mul_seven _ _).1, ih, pow_succ]; ring

theorem pibarRow_form (m : ℕ) :
    (pibarRow m).1 ^ 2 - 2 * (pibarRow m).1 * (pibarRow m).2 - (pibarRow m).2 ^ 2 = 7 ^ m := by
  induction m with
  | zero => simp [pibarRow]
  | succ m ih =>
    simp only [pibarRow]
    rw [(two_form_mul_seven _ _).2, ih, pow_succ]; ring

/-- The rows of `(3 + √2) ^ m`, `m ≥ 1`, lie on the zero `p = 5 r` modulo seven with `r` prime
to seven. -/
theorem piRow_branch (m : ℕ) (hm : 1 ≤ m) :
    (7 : ℤ) ∣ (piRow m).1 - 5 * (piRow m).2 ∧ ¬ (7 : ℤ) ∣ (piRow m).2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [piRow]
      norm_num
    · obtain ⟨h1, h2⟩ := ih hpos
      refine ⟨⟨(piRow m).1 - 3 * (piRow m).2, by simp only [piRow]; ring⟩, ?_⟩
      intro h3
      apply h2
      simp only [piRow] at h3
      have e : (piRow m).2 =
          -((piRow m).1 - 5 * (piRow m).2) - (4 * (piRow m).2 - (piRow m).1) := by ring
      rw [e]
      exact dvd_sub (dvd_neg.mpr h1) h3

/-- The rows of `(3 - √2) ^ m`, `m ≥ 1`, lie on the zero `p = 4 r` modulo seven with `r` prime
to seven. -/
theorem pibarRow_branch (m : ℕ) (hm : 1 ≤ m) :
    (7 : ℤ) ∣ (pibarRow m).1 - 4 * (pibarRow m).2 ∧ ¬ (7 : ℤ) ∣ (pibarRow m).2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp only [pibarRow]
      norm_num
    · obtain ⟨h1, h2⟩ := ih hpos
      refine ⟨⟨-(pibarRow m).2, by simp only [pibarRow]; ring⟩, ?_⟩
      intro h3
      apply h2
      simp only [pibarRow] at h3
      have h6 : (7 : ℤ) ∣ 6 * (pibarRow m).2 := by
        have e : 6 * (pibarRow m).2 = ((pibarRow m).1 + 2 * (pibarRow m).2)
            - ((pibarRow m).1 - 4 * (pibarRow m).2) := by ring
        rw [e]; exact dvd_sub h3 h1
      have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      rcases hp7.dvd_or_dvd h6 with h | h
      · exact absurd h (by norm_num)
      · exact h

end ZarembaSeven
