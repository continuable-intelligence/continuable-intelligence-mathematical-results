import ZarembaSeven.ShapedLevelsEmpty

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The odd fold rows at one level.

A fold `junctionMat (mat u) x (-1) (mat v)` of two shaped lists with denominators `s_u 7 ^ a` and
`s_v 7 ^ a` has the denominator `7 ^ (2 a + 1)` exactly when
`x s_u s_v 7 ^ a + b_u s_v - s_u b_v = 7 ^ (a + 1)`. With a connector from two to five and the
reversed values `b / q` of both halves in `[1/5, 4/5]` this row has exactly four forms, each with
one half of cofactor one (`fold_row`): the reversed value of the other half is the reversed value
of the pure half moved by `± 1 / s`, `s ∈ {2, 3, 4}`. Conversely each such pair folds into a
shaped list of `7 ^ (2 a + 1)` (`fold_of_row`, `fold_translate_iff`). At `a = 37` this is the
fold of `7 ^ 75` at the level `37` (`fold_seventy_five_iff`); it contains a shaped list of
`7 ^ 37` (`fold_seventy_five_pure`). -/

/-- The four rows of an odd fold with a connector from two to five, in both orientations: the
cofactors `s_u`, `s_v`, the connector `x` and the upper right entries `b_u`, `b_v` of the halves,
with `Q = 7 ^ a`. -/
def FoldRow (Q Bu Bv su sv x : ℤ) : Prop :=
  (su = 1 ∧ ((sv = 2 ∧ x = 3 ∧ Bv = 2 * Bu - Q) ∨ (sv = 2 ∧ x = 4 ∧ Bv = 2 * Bu + Q) ∨
      (sv = 3 ∧ x = 2 ∧ Bv = 3 * Bu - Q) ∨ (sv = 4 ∧ x = 2 ∧ Bv = 4 * Bu + Q))) ∨
    (sv = 1 ∧ ((su = 2 ∧ x = 3 ∧ Bu = 2 * Bv + Q) ∨ (su = 2 ∧ x = 4 ∧ Bu = 2 * Bv - Q) ∨
      (su = 3 ∧ x = 2 ∧ Bu = 3 * Bv + Q) ∨ (su = 4 ∧ x = 2 ∧ Bu = 4 * Bv - Q)))

/-- The integer form of the row law. The windows `s Q ≤ 5 b ≤ 4 s Q` on both halves, `Q > 0`
prime to two and to five, a connector from two to five and the row
`x s_u s_v Q + b_u s_v - s_u b_v = 7 Q` give one of the four rows. The windows bound
`(5 x - 3) s_u s_v ≤ 35 ≤ (5 x + 3) s_u s_v`; the case split runs over these bounds, which do
not depend on `Q`. -/
theorem fold_row_core (Q Bu Bv su sv x : ℤ) (hQ : 0 < Q) (h2 : ¬ (2 : ℤ) ∣ Q)
    (h5 : ¬ (5 : ℤ) ∣ Q) (h45 : ¬ (5 : ℤ) ∣ 4 * Q) (hsu : 0 ≤ su) (hsv : 0 ≤ sv)
    (wu1 : su * Q ≤ 5 * Bu) (wu2 : 5 * Bu ≤ 4 * (su * Q)) (wv1 : sv * Q ≤ 5 * Bv)
    (wv2 : 5 * Bv ≤ 4 * (sv * Q)) (hx2 : 2 ≤ x) (hx5 : x ≤ 5)
    (hE : x * su * sv * Q + Bu * sv - su * Bv = 7 * Q) : FoldRow Q Bu Bv su sv x := by
  have a1 := mul_le_mul_of_nonneg_right wu1 hsv
  have a2 := mul_le_mul_of_nonneg_left wv2 hsu
  have a3 := mul_le_mul_of_nonneg_right wu2 hsv
  have a4 := mul_le_mul_of_nonneg_left wv1 hsu
  have hlow : (5 * x - 3) * (su * sv) * Q ≤ 35 * Q := by linarith
  have hupp : 35 * Q ≤ (5 * x + 3) * (su * sv) * Q := by linarith
  have hl := le_of_mul_le_mul_right hlow hQ
  have hu := le_of_mul_le_mul_right hupp hQ
  have hP0 : 0 ≤ su * sv := mul_nonneg hsu hsv
  have hP5 : su * sv ≤ 5 := by linarith [mul_nonneg (sub_nonneg.2 hx2) hP0]
  have hP1 : 1 ≤ su * sv := by linarith [mul_nonneg (sub_nonneg.2 hx5) hP0]
  have hsu1 : 1 ≤ su := by
    by_contra h
    have h0 : su = 0 := by omega
    rw [h0, zero_mul] at hP1
    omega
  have hsv1 : 1 ≤ sv := by
    by_contra h
    have h0 : sv = 0 := by omega
    rw [h0, mul_zero] at hP1
    omega
  have hsu5 : su ≤ 5 := by linarith [mul_le_mul_of_nonneg_left hsv1 hsu]
  have hsv5 : sv ≤ 5 := by linarith [mul_le_mul_of_nonneg_right hsu1 hsv]
  clear a1 a2 a3 a4 hlow hupp hP0 hP5 hP1
  unfold FoldRow
  interval_cases x <;> interval_cases su <;> interval_cases sv <;>
    first
    | (exfalso; omega)
    | (norm_num; omega)

/-- The row law of an odd fold at the level `a`: two shaped lists with denominators `s_u 7 ^ a`
and `s_v 7 ^ a`, folded with a connector from two to five into `7 ^ (2 a + 1)`, form one of the
four rows `FoldRow`. -/
theorem fold_row (a : ℕ) {u v : List ℕ} (su sv x : ℕ) (hu : oddOrb_shapedList u)
    (hv : oddOrb_shapedList v) (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a)
    (hx2 : 2 ≤ x) (hx5 : x ≤ 5)
    (hW : (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ (2 * a + 1)) :
    FoldRow (7 ^ a) (mat u).b (mat v).b su sv x := by
  obtain ⟨wu1, wu2⟩ := shaped_reverse_window hu
  obtain ⟨wv1, wv2⟩ := shaped_reverse_window hv
  have hQu : (mat u).q = (su : ℤ) * 7 ^ a := by rw [(mat_den u).1, hqu]; push_cast; ring
  have hQv : (mat v).q = (sv : ℤ) * 7 ^ a := by rw [(mat_den v).1, hqv]; push_cast; ring
  rw [hQu] at wu1 wu2
  rw [hQv] at wv1 wv2
  rw [junctionMat_q, hQu, hQv] at hW
  have hQ : (0 : ℤ) < 7 ^ a := by positivity
  have key : (7 : ℤ) ^ a *
      ((x : ℤ) * su * sv * 7 ^ a + (mat u).b * sv - su * (mat v).b - 7 * 7 ^ a) = 0 := by
    linear_combination hW
  have hE : (x : ℤ) * su * sv * 7 ^ a + (mat u).b * sv - su * (mat v).b = 7 * 7 ^ a := by
    have := (mul_eq_zero.1 key).resolve_left hQ.ne'
    linarith
  have hc5 : IsCoprime (5 : ℤ) (7 ^ a) :=
    IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
  have hc45 : IsCoprime (5 : ℤ) (4 * 7 ^ a) :=
    IsCoprime.mul_right (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) hc5
  have hc2 : IsCoprime (2 : ℤ) (7 ^ a) :=
    IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
  have nd : ∀ p n : ℤ, IsCoprime p n → 2 ≤ p → ¬ p ∣ n := by
    intro p n hpn hp hd
    rcases Int.isUnit_iff.1 (hpn.isUnit_of_dvd' dvd_rfl hd) with h | h <;> omega
  exact fold_row_core _ _ _ _ _ _ hQ (nd _ _ hc2 le_rfl) (nd _ _ hc5 (by norm_num))
    (nd _ _ hc45 (by norm_num)) (by positivity) (by positivity) wu1 wu2 wv1 wv2
    (by exact_mod_cast hx2) (by exact_mod_cast hx5) hE

/-- A fold with a connector from two to five of two shaped lists into `7 ^ (2 a + 1)` has a half
of cofactor one, so `7 ^ a` is shaped. -/
theorem fold_row_pure_half (a : ℕ) {u v : List ℕ} (su sv x : ℕ) (hu : oddOrb_shapedList u)
    (hv : oddOrb_shapedList v) (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a)
    (hx2 : 2 ≤ x) (hx5 : x ≤ 5)
    (hW : (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ (2 * a + 1)) :
    Shaped (7 ^ a) := by
  rcases fold_row a su sv x hu hv hqu hqv hx2 hx5 hW with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h1' : su = 1 := by exact_mod_cast h1
    have h := oddOrb_shaped_of_list hu
    rwa [hqu, h1', one_mul] at h
  · have h1' : sv = 1 := by exact_mod_cast h1
    have h := oddOrb_shaped_of_list hv
    rwa [hqv, h1', one_mul] at h

/-- A fold of two shaped lists with a connector from two to five whose upper left entry is
`7 ^ N` makes `7 ^ N` shaped. -/
theorem shaped_of_fold {u v : List ℕ} (x N : ℕ) (hu : oddOrb_shapedList u)
    (hv : oddOrb_shapedList v) (hx2 : 2 ≤ x) (hx5 : x ≤ 5)
    (hW : (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ N) : Shaped (7 ^ N) := by
  obtain ⟨w, hw, hmw⟩ := oddOrb_fold_shaped hu hv x hx2 hx5
  have h1 : ((den w : ℕ) : ℤ) = ((7 ^ N : ℕ) : ℤ) := by
    rw [← (mat_den w).1, hmw, hW]
    push_cast
    ring
  have h2 : den w = 7 ^ N := by exact_mod_cast h1
  have h := oddOrb_shaped_of_list hw
  rwa [h2] at h

/-- Conversely, two shaped lists with denominators `s_u 7 ^ a` and `s_v 7 ^ a` whose cofactors,
connector and upper right entries form one of the four rows fold into `7 ^ (2 a + 1)`, and
`7 ^ (2 a + 1)` is shaped. -/
theorem fold_of_row (a : ℕ) {u v : List ℕ} (su sv x : ℕ) (hu : oddOrb_shapedList u)
    (hv : oddOrb_shapedList v) (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a)
    (hr : FoldRow (7 ^ a) (mat u).b (mat v).b su sv x) :
    (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ (2 * a + 1) ∧
      Shaped (7 ^ (2 * a + 1)) := by
  have hQu : (mat u).q = (su : ℤ) * 7 ^ a := by rw [(mat_den u).1, hqu]; push_cast; ring
  have hQv : (mat v).q = (sv : ℤ) * 7 ^ a := by rw [(mat_den v).1, hqv]; push_cast; ring
  have hx : (2 : ℤ) ≤ x ∧ (x : ℤ) ≤ 5 := by
    unfold FoldRow at hr
    omega
  have hE : (x : ℤ) * su * sv * 7 ^ a + (mat u).b * sv - su * (mat v).b = 7 * 7 ^ a := by
    unfold FoldRow at hr
    rcases hr with ⟨h1, h⟩ | ⟨h1, h⟩
    · rcases h with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;>
        rw [h1, h2, h3] <;> linarith
    · rcases h with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;>
        rw [h1, h2, h3] <;> linarith
  have hW : (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ (2 * a + 1) := by
    rw [junctionMat_q, hQu, hQv]
    linear_combination (7 : ℤ) ^ a * hE
  exact ⟨hW, shaped_of_fold x _ hu hv (by exact_mod_cast hx.1) (by exact_mod_cast hx.2) hW⟩

/-- The rows with the pure half on the left as a translate: `b_v = s b_u + ε Q`, `ε = ± 1`. -/
theorem row_translate_left {Q Bu Bv sv x : ℤ}
    (h : (sv = 2 ∧ x = 3 ∧ Bv = 2 * Bu - Q) ∨ (sv = 2 ∧ x = 4 ∧ Bv = 2 * Bu + Q) ∨
      (sv = 3 ∧ x = 2 ∧ Bv = 3 * Bu - Q) ∨ (sv = 4 ∧ x = 2 ∧ Bv = 4 * Bu + Q)) :
    2 ≤ sv ∧ sv ≤ 4 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Bv = sv * Bu + ε * Q := by
  rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · exact ⟨by norm_num, by norm_num, -1, by norm_num, by ring⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num, by ring⟩
  · exact ⟨by norm_num, by norm_num, -1, by norm_num, by ring⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num, by ring⟩

/-- The rows with the pure half on the right as a translate: `b_u = s b_v + ε Q`, `ε = ± 1`. -/
theorem row_translate_right {Q Bu Bv su x : ℤ}
    (h : (su = 2 ∧ x = 3 ∧ Bu = 2 * Bv + Q) ∨ (su = 2 ∧ x = 4 ∧ Bu = 2 * Bv - Q) ∨
      (su = 3 ∧ x = 2 ∧ Bu = 3 * Bv + Q) ∨ (su = 4 ∧ x = 2 ∧ Bu = 4 * Bv - Q)) :
    2 ≤ su ∧ su ≤ 4 ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Bu = su * Bv + ε * Q := by
  rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num, by ring⟩
  · exact ⟨by norm_num, by norm_num, -1, by norm_num, by ring⟩
  · exact ⟨by norm_num, by norm_num, 1, by norm_num, by ring⟩
  · exact ⟨by norm_num, by norm_num, -1, by norm_num, by ring⟩

/-- A fold of two shaped lists at the level `a` with a connector from two to five into
`7 ^ (2 a + 1)` exists exactly when there is a translate pair at the level `a`: a shaped list `p`
of `7 ^ a` and a shaped list `r` of `s 7 ^ a`, `s ∈ {2, 3, 4}`, with `b_r = s b_p ± 7 ^ a`, i.e.
`b_r / q_r = b_p / q_p ± 1 / s`. -/
theorem fold_translate_iff (a : ℕ) :
    (∃ (u v : List ℕ) (su sv x : ℕ), oddOrb_shapedList u ∧ oddOrb_shapedList v ∧
      den u = su * 7 ^ a ∧ den v = sv * 7 ^ a ∧ 2 ≤ x ∧ x ≤ 5 ∧
      (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ (2 * a + 1)) ↔
    ∃ (p r : List ℕ) (s : ℕ) (ε : ℤ), oddOrb_shapedList p ∧ oddOrb_shapedList r ∧
      den p = 7 ^ a ∧ den r = s * 7 ^ a ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ a := by
  constructor
  · rintro ⟨u, v, su, sv, x, hu, hv, hqu, hqv, hx2, hx5, hW⟩
    rcases fold_row a su sv x hu hv hqu hqv hx2 hx5 hW with ⟨h1, h⟩ | ⟨h1, h⟩
    · obtain ⟨hs2, hs4, ε, hε, hb⟩ := row_translate_left h
      have h1' : su = 1 := by exact_mod_cast h1
      exact ⟨u, v, sv, ε, hu, hv, by rw [hqu, h1', one_mul], hqv, by exact_mod_cast hs2,
        by exact_mod_cast hs4, hε, hb⟩
    · obtain ⟨hs2, hs4, ε, hε, hb⟩ := row_translate_right h
      have h1' : sv = 1 := by exact_mod_cast h1
      exact ⟨v, u, su, ε, hv, hu, by rw [hqv, h1', one_mul], hqu, by exact_mod_cast hs2,
        by exact_mod_cast hs4, hε, hb⟩
  · rintro ⟨p, r, s, ε, hp, hr, hqp, hqr, hs2, hs4, hε, hb⟩
    have hqp' : den p = 1 * 7 ^ a := by rw [hqp, one_mul]
    interval_cases s <;> rcases hε with rfl | rfl <;> push_cast at hb
    · refine ⟨p, r, 1, 2, 4, hp, hr, hqp', hqr, by norm_num, by norm_num,
        (fold_of_row a 1 2 4 hp hr hqp' hqr ?_).1⟩
      exact Or.inl ⟨by norm_num, Or.inr (Or.inl ⟨by norm_num, by norm_num, by linarith⟩)⟩
    · refine ⟨p, r, 1, 2, 3, hp, hr, hqp', hqr, by norm_num, by norm_num,
        (fold_of_row a 1 2 3 hp hr hqp' hqr ?_).1⟩
      exact Or.inl ⟨by norm_num, Or.inl ⟨by norm_num, by norm_num, by linarith⟩⟩
    · refine ⟨r, p, 3, 1, 2, hr, hp, hqr, hqp', by norm_num, by norm_num,
        (fold_of_row a 3 1 2 hr hp hqr hqp' ?_).1⟩
      exact Or.inr ⟨by norm_num, Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, by linarith⟩))⟩
    · refine ⟨p, r, 1, 3, 2, hp, hr, hqp', hqr, by norm_num, by norm_num,
        (fold_of_row a 1 3 2 hp hr hqp' hqr ?_).1⟩
      exact Or.inl ⟨by norm_num, Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, by linarith⟩))⟩
    · refine ⟨p, r, 1, 4, 2, hp, hr, hqp', hqr, by norm_num, by norm_num,
        (fold_of_row a 1 4 2 hp hr hqp' hqr ?_).1⟩
      exact Or.inl ⟨by norm_num, Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by linarith⟩))⟩
    · refine ⟨r, p, 4, 1, 2, hr, hp, hqr, hqp', by norm_num, by norm_num,
        (fold_of_row a 4 1 2 hr hp hqr hqp' ?_).1⟩
      exact Or.inr ⟨by norm_num, Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by linarith⟩))⟩

/-- The fold of `7 ^ 75` at the level `37`: a fold of two shaped lists with denominators
`s_u 7 ^ 37`, `s_v 7 ^ 37` and a connector from two to five into `7 ^ 75` exists exactly when
there is a translate pair at the level `37`. -/
theorem fold_seventy_five_iff :
    (∃ (u v : List ℕ) (su sv x : ℕ), oddOrb_shapedList u ∧ oddOrb_shapedList v ∧
      den u = su * 7 ^ 37 ∧ den v = sv * 7 ^ 37 ∧ 2 ≤ x ∧ x ≤ 5 ∧
      (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ 75) ↔
    ∃ (p r : List ℕ) (s : ℕ) (ε : ℤ), oddOrb_shapedList p ∧ oddOrb_shapedList r ∧
      den p = 7 ^ 37 ∧ den r = s * 7 ^ 37 ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ 37 :=
  fold_translate_iff 37

/-- A fold of `7 ^ 75` at the level `37` with a connector from two to five contains a shaped list
of `7 ^ 37`. -/
theorem fold_seventy_five_pure {u v : List ℕ} (su sv x : ℕ) (hu : oddOrb_shapedList u)
    (hv : oddOrb_shapedList v) (hqu : den u = su * 7 ^ 37) (hqv : den v = sv * 7 ^ 37)
    (hx2 : 2 ≤ x) (hx5 : x ≤ 5)
    (hW : (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ 75) : Shaped (7 ^ 37) :=
  fold_row_pure_half 37 su sv x hu hv hqu hqv hx2 hx5 hW

/-- A translate pair at the level `37` gives a numerator of `7 ^ 75` with partial quotients at
most five. -/
theorem zaremba_seventy_five_of_translate {p r : List ℕ} (s : ℕ) (ε : ℤ)
    (hp : oddOrb_shapedList p) (hr : oddOrb_shapedList r) (hqp : den p = 7 ^ 37)
    (hqr : den r = s * 7 ^ 37) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 37) : IsZaremba 5 (7 ^ 75) := by
  obtain ⟨u, v, -, -, x, hu, hv, -, -, hx2, hx5, hW⟩ :=
    fold_seventy_five_iff.2 ⟨p, r, s, ε, hp, hr, hqp, hqr, hs2, hs4, hε, hb⟩
  exact (shaped_of_fold x 75 hu hv hx2 hx5 hW).isZaremba

end ZarembaSeven
