import HadwigerAndPlane.CapFlagMeasure

set_option autoImplicit false

/-!
# Pairs of solids and the flag measure of a cap of 42 points in PG(4, 4)

For a cap of `x` points in `PG(4, 4)` let `n k` count the solids with `k` points, `m k t` the
flags (a solid with `k` points, a plane in it with `t` points) and `r k k' t` the ordered pairs
of distinct solids with `k` and `k'` points meeting in a plane with `t` points. Two distinct
solids meet in a plane, a plane lies in five solids, and these five solids carry `x + 4 t` points
together, so double counting gives the pair law `capPairLaw`:

* `∑ t, r k k' t = n k * (n k' - [k = k'])`;
* `∑ k', r k k' t = 4 * m k t`;
* `∑ k', k' * r k k' t = (x + 4 t - k) * m k t`.

* `exists_capFlagLaw_capPairLaw_seventeen`: the counts of the elliptic quadric of one solid, a
  cap of `17` points of `PG(4, 4)` (`68` solids with one point, `272` with five, one with all
  `17`), meet the flag law and the pair law.
* `not_capPairLaw_flagMeasure`: the fixed measure of `exists_capFlagLaw_forty_two` admits no
  pair counts. Its solids with `7` points have planes with `4` and `5` points; by the last two
  rows the four other solids through such a plane carry on average `51 / 4` and `55 / 4` points,
  and among the sizes `1, 7, 10, 12, 16` of the measure this needs more pairs with solids of `16`
  points than the `n 7 * n 16` that the first row allows.

The exclusion is one linear combination of nine rows and of the signs of the pair counts; the
counts of the quadric are checked row by row.
-/

namespace HadwigerAndPlane

open Finset

/-- The pair law of a cap of `x` points in `PG(4, 4)` with solid counts `n`, flag counts `m` and
pair counts `r`. -/
def capPairLaw (x : ℚ) (n : ℕ → ℚ) (m : ℕ → ℕ → ℚ) (r : ℕ → ℕ → ℕ → ℚ) : Prop :=
  (∀ k k' t, 0 ≤ r k k' t) ∧
  (∀ k k' t, 17 < k ∨ 17 < k' ∨ 6 < t ∨ k < t ∨ k' < t → r k k' t = 0) ∧
  (∀ k < 18, ∀ k' < 18, ∑ t ∈ range 7, r k k' t = n k * (n k' - if k = k' then 1 else 0)) ∧
  (∀ k < 18, ∀ t < 7, ∑ k' ∈ range 18, r k k' t = 4 * m k t) ∧
  (∀ k < 18, ∀ t < 7, ∑ k' ∈ range 18, (k' : ℚ) * r k k' t = (x + 4 * t - k) * m k t)

/-- The fixed flag measure at `x = 42` admits no pair counts. -/
theorem not_capPairLaw_flagMeasure :
    ¬ ∃ r : ℕ → ℕ → ℕ → ℚ, capPairLaw 42 flagSolidMeasure flagPairMeasure r := by
  rintro ⟨r, h0, -, ha, hb, hc⟩
  have a13 := ha 7 (by norm_num) 13 (by norm_num)
  have a14 := ha 7 (by norm_num) 14 (by norm_num)
  have a15 := ha 7 (by norm_num) 15 (by norm_num)
  have a16 := ha 7 (by norm_num) 16 (by norm_num)
  have a17 := ha 7 (by norm_num) 17 (by norm_num)
  have b4 := hb 7 (by norm_num) 4 (by norm_num)
  have c4 := hc 7 (by norm_num) 4 (by norm_num)
  have b5 := hb 7 (by norm_num) 5 (by norm_num)
  have c5 := hc 7 (by norm_num) 5 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, flagSolidMeasure, flagPairMeasure]
    at a13 a14 a15 a16 a17 b4 c4 b5 c5
  norm_num at a13 a14 a15 a16 a17 b4 c4 b5 c5
  linarith [h0 7 0 4, h0 7 1 4, h0 7 2 4, h0 7 3 4, h0 7 4 4, h0 7 5 4, h0 7 6 4, h0 7 7 4,
    h0 7 8 4, h0 7 9 4, h0 7 10 4, h0 7 11 4, h0 7 0 5, h0 7 1 5, h0 7 2 5, h0 7 3 5, h0 7 4 5,
    h0 7 5 5, h0 7 6 5, h0 7 7 5, h0 7 8 5, h0 7 9 5, h0 7 10 5, h0 7 11 5, h0 7 16 0, h0 7 16 1,
    h0 7 16 2, h0 7 16 3, h0 7 16 6, h0 7 13 0, h0 7 13 1, h0 7 13 2, h0 7 13 3, h0 7 13 4,
    h0 7 13 5, h0 7 13 6, h0 7 14 0, h0 7 14 1, h0 7 14 2, h0 7 14 3, h0 7 14 4, h0 7 14 5,
    h0 7 14 6, h0 7 15 0, h0 7 15 1, h0 7 15 2, h0 7 15 3, h0 7 15 4, h0 7 15 5, h0 7 15 6,
    h0 7 17 0, h0 7 17 1, h0 7 17 2, h0 7 17 3, h0 7 17 4, h0 7 17 5, h0 7 17 6]

/-- The solid counts of the elliptic quadric of one solid of `PG(4, 4)`. -/
def quadricSolidCount (k : ℕ) : ℚ :=
  if k = 1 then 68 else if k = 5 then 272 else if k = 17 then 1 else 0

/-- The flag counts of the elliptic quadric of one solid of `PG(4, 4)`. -/
def quadricFlagCount (k t : ℕ) : ℚ :=
  if k = 1 then (if t = 0 then 4352 else if t = 1 then 1428 else 0)
  else if k = 5 then
    (if t = 0 then 6528 else if t = 1 then 5440 else if t = 2 then 10880
      else if t = 5 then 272 else 0)
  else if k = 17 then (if t = 1 then 17 else if t = 5 then 68 else 0)
  else 0

/-- The plane counts of the elliptic quadric of one solid of `PG(4, 4)`. -/
def quadricPlaneCount (t : ℕ) : ℚ :=
  if t = 0 then 2176 else if t = 1 then 1377 else if t = 2 then 2176 else if t = 5 then 68 else 0

/-- The pair counts of the elliptic quadric of one solid of `PG(4, 4)`. -/
def quadricPairCount (k k' t : ℕ) : ℚ :=
  if k = 1 then
    (if k' = 1 then (if t = 0 then 4352 else if t = 1 then 204 else 0)
      else if k' = 5 then (if t = 0 then 13056 else if t = 1 then 5440 else 0)
      else if k' = 17 then (if t = 1 then 68 else 0) else 0)
  else if k = 5 then
    (if k' = 1 then (if t = 0 then 13056 else if t = 1 then 5440 else 0)
      else if k' = 5 then
        (if t = 0 then 13056 else if t = 1 then 16320 else if t = 2 then 43520
          else if t = 5 then 816 else 0)
      else if k' = 17 then (if t = 5 then 272 else 0) else 0)
  else if k = 17 then
    (if k' = 1 then (if t = 1 then 68 else 0) else if k' = 5 then (if t = 5 then 272 else 0) else 0)
  else 0

theorem quadricPairCount_eq_zero_left (k k' t : ℕ) (hk : ¬ (k = 1 ∨ k = 5 ∨ k = 17)) :
    quadricPairCount k k' t = 0 := by
  simp only [not_or] at hk
  simp [quadricPairCount, hk.1, hk.2.1, hk.2.2]

theorem quadricPairCount_eq_zero_right (k k' t : ℕ) (hk' : ¬ (k' = 1 ∨ k' = 5 ∨ k' = 17)) :
    quadricPairCount k k' t = 0 := by
  simp only [not_or] at hk'
  simp [quadricPairCount, hk'.1, hk'.2.1, hk'.2.2]

theorem quadricSolidCount_eq_zero (k : ℕ) (hk : ¬ (k = 1 ∨ k = 5 ∨ k = 17)) :
    quadricSolidCount k = 0 := by
  simp only [not_or] at hk
  simp [quadricSolidCount, hk.1, hk.2.1, hk.2.2]

theorem quadricFlagCount_eq_zero (k t : ℕ) (hk : ¬ (k = 1 ∨ k = 5 ∨ k = 17)) :
    quadricFlagCount k t = 0 := by
  simp only [not_or] at hk
  simp [quadricFlagCount, hk.1, hk.2.1, hk.2.2]

/-- The first pair row of the quadric. -/
theorem quadricPairCount_pairs (k k' : ℕ) :
    ∑ t ∈ range 7, quadricPairCount k k' t =
      quadricSolidCount k * (quadricSolidCount k' - if k = k' then 1 else 0) := by
  by_cases hk : k = 1 ∨ k = 5 ∨ k = 17
  · by_cases hk' : k' = 1 ∨ k' = 5 ∨ k' = 17
    · rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, quadricPairCount,
          quadricSolidCount] <;> norm_num
    · have hne : k ≠ k' := by
        rintro rfl
        exact hk' hk
      simp [quadricPairCount_eq_zero_right k k' _ hk', quadricSolidCount_eq_zero k' hk', hne]
  · simp [quadricPairCount_eq_zero_left k k' _ hk, quadricSolidCount_eq_zero k hk]

/-- The second and third pair rows of the quadric. -/
theorem quadricPairCount_pencil (k t : ℕ) (ht : t < 7) :
    ∑ k' ∈ range 18, quadricPairCount k k' t = 4 * quadricFlagCount k t ∧
    ∑ k' ∈ range 18, (k' : ℚ) * quadricPairCount k k' t =
      (17 + 4 * t - k) * quadricFlagCount k t := by
  by_cases hk : k = 1 ∨ k = 5 ∨ k = 17
  · rcases hk with rfl | rfl | rfl <;> interval_cases t <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, quadricPairCount,
        quadricFlagCount] <;> norm_num
  · simp [quadricPairCount_eq_zero_left k _ t hk, quadricFlagCount_eq_zero k t hk]

theorem quadricPairCount_nonneg (k k' t : ℕ) : 0 ≤ quadricPairCount k k' t := by
  unfold quadricPairCount
  split_ifs <;> norm_num

theorem quadricPairCount_eq_zero (k k' t : ℕ)
    (h : 17 < k ∨ 17 < k' ∨ 6 < t ∨ k < t ∨ k' < t) : quadricPairCount k k' t = 0 := by
  unfold quadricPairCount
  split_ifs <;> first | rfl | omega

theorem quadricSolidCount_nonneg (k : ℕ) : 0 ≤ quadricSolidCount k := by
  unfold quadricSolidCount
  split_ifs <;> norm_num

theorem quadricFlagCount_nonneg (k t : ℕ) : 0 ≤ quadricFlagCount k t := by
  unfold quadricFlagCount
  split_ifs <;> norm_num

theorem quadricPlaneCount_nonneg (t : ℕ) : 0 ≤ quadricPlaneCount t := by
  unfold quadricPlaneCount
  split_ifs <;> norm_num

theorem quadricSolidCount_eq_zero_of_lt (k : ℕ) (hk : 17 < k) : quadricSolidCount k = 0 := by
  unfold quadricSolidCount
  split_ifs <;> first | rfl | omega

theorem quadricFlagCount_eq_zero_of_lt (k t : ℕ) (hkt : 17 < k ∨ 6 < t ∨ k < t) :
    quadricFlagCount k t = 0 := by
  unfold quadricFlagCount
  split_ifs <;> first | rfl | omega

theorem quadricPlaneCount_eq_zero_of_lt (t : ℕ) (ht : 6 < t) : quadricPlaneCount t = 0 := by
  unfold quadricPlaneCount
  split_ifs <;> first | rfl | omega

/-- The solid moments of the quadric. -/
theorem quadricSolidCount_moments :
    ∑ k ∈ range 18, quadricSolidCount k = 341 ∧
    ∑ k ∈ range 18, (k : ℚ) * quadricSolidCount k = 85 * 17 ∧
    ∑ k ∈ range 18, (k : ℚ) * ((k : ℚ) - 1) * quadricSolidCount k = 21 * (17 * (17 - 1)) ∧
    ∑ k ∈ range 18, (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * quadricSolidCount k =
      5 * (17 * (17 - 1) * (17 - 2)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, quadricSolidCount]
  norm_num

/-- The plane moments of the quadric. -/
theorem quadricPlaneCount_moments :
    ∑ t ∈ range 7, quadricPlaneCount t = 5797 ∧
    ∑ t ∈ range 7, (t : ℚ) * quadricPlaneCount t = 357 * 17 ∧
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * quadricPlaneCount t = 21 * (17 * (17 - 1)) ∧
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * quadricPlaneCount t =
      17 * (17 - 1) * (17 - 2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, quadricPlaneCount]
  norm_num

/-- Plane moments inside the solids of the quadric. -/
theorem quadricFlagCount_moments (k : ℕ) :
    ∑ t ∈ range 7, quadricFlagCount k t = 85 * quadricSolidCount k ∧
    ∑ t ∈ range 7, (t : ℚ) * quadricFlagCount k t = 21 * (k : ℚ) * quadricSolidCount k ∧
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * quadricFlagCount k t =
      5 * ((k : ℚ) * ((k : ℚ) - 1)) * quadricSolidCount k ∧
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * quadricFlagCount k t =
      (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * quadricSolidCount k := by
  by_cases hk : k = 1 ∨ k = 5 ∨ k = 17
  · rcases hk with rfl | rfl | rfl <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, quadricFlagCount,
        quadricSolidCount] <;> norm_num
  · simp [quadricFlagCount_eq_zero k _ hk, quadricSolidCount_eq_zero k hk]

/-- The pencil law of the quadric. -/
theorem quadricFlagCount_pencil (t : ℕ) (ht : t < 7) :
    ∑ k ∈ range 18, quadricFlagCount k t = 5 * quadricPlaneCount t ∧
    ∑ k ∈ range 18, (k : ℚ) * quadricFlagCount k t = (17 + 4 * t) * quadricPlaneCount t := by
  interval_cases t <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, quadricFlagCount,
      quadricPlaneCount] <;> norm_num

/-- The counts of the elliptic quadric of one solid, a cap of `17` points of `PG(4, 4)`, meet the
flag law and the pair law. -/
theorem exists_capFlagLaw_capPairLaw_seventeen :
    ∃ n : ℕ → ℚ, ∃ m : ℕ → ℕ → ℚ, ∃ p : ℕ → ℚ, ∃ r : ℕ → ℕ → ℕ → ℚ,
      capFlagLaw 17 n m p ∧ capPairLaw 17 n m r := by
  obtain ⟨s0, s1, s2, s3⟩ := quadricSolidCount_moments
  obtain ⟨p0, p1, p2, p3⟩ := quadricPlaneCount_moments
  refine ⟨quadricSolidCount, quadricFlagCount, quadricPlaneCount, quadricPairCount,
    ⟨quadricSolidCount_nonneg, quadricFlagCount_nonneg, quadricPlaneCount_nonneg,
      quadricSolidCount_eq_zero_of_lt, quadricFlagCount_eq_zero_of_lt,
      quadricPlaneCount_eq_zero_of_lt, s0, s1, s2, s3,
      fun k _ => (quadricFlagCount_moments k).1, fun k _ => (quadricFlagCount_moments k).2.1,
      fun k _ => (quadricFlagCount_moments k).2.2.1, fun k _ => (quadricFlagCount_moments k).2.2.2,
      fun t ht => (quadricFlagCount_pencil t ht).1, fun t ht => (quadricFlagCount_pencil t ht).2,
      p0, p1, p2, p3, ?_⟩,
    ⟨quadricPairCount_nonneg, quadricPairCount_eq_zero, fun k _ k' _ => quadricPairCount_pairs k k',
      fun k _ t ht => (quadricPairCount_pencil k t ht).1,
      fun k _ t ht => (quadricPairCount_pencil k t ht).2⟩⟩
  simp [quadricFlagCount]

end HadwigerAndPlane
