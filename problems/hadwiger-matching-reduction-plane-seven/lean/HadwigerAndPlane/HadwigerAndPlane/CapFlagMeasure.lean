import HadwigerAndPlane.CapSectionMomentMeasure

set_option autoImplicit false

/-!
# A flag measure for a cap of 42 points in PG(4, 4)

Let a cap of `x` points in `PG(4, 4)` have `n k` solids with `k` points, `p t` planes with `t`
points and `m k t` flags (a solid with `k` points, a plane in it with `t` points). Double
counting gives the flag law `capFlagLaw`:

* the solid moments `∑ 1 = 341`, `∑ k = 85 x`, `∑ (k)₂ = 21 (x)₂`, `∑ (k)₃ = 5 (x)₃`;
* inside a solid, a cap of `PG(3, 4)`, the plane moments `∑ 1 = 85`, `∑ t = 21 k`,
  `∑ (t)₂ = 5 (k)₂`, `∑ (t)₃ = (k)₃`;
* the pencil law: a plane lies in five solids, which carry `x + 4 t` points together;
* the plane moments of `PG(4, 4)`: `∑ 1 = 5797`, `∑ t = 357 x`, `∑ (t)₂ = 21 (x)₂`,
  `∑ (t)₃ = (x)₃`;
* sections of at most `17` points, plane sections of at most `6` points, and no plane without
  points inside a solid of `17` points.

* `exists_capFlagLaw_forty_two`: at `x = 42` one fixed rational measure meets the flag law, has
  no solid with `0`, `15` or `17` points, and gives its solids of `16` points the plane
  profile `1, 16, 20, 48` at `t = 0, 1, 4, 5` of the elliptic quadric minus a point.

So no nonnegative combination of these equalities, the ovoid plane law, the affine law and the
plane profiles of the large sections excludes a cap of `42` points in `PG(4, 4)`.

The proof evaluates the fixed measure: `norm_num` on the sums and a case split over the
solid sizes `k < 18` and the plane sizes `t < 7` of the law; no search.
-/

namespace HadwigerAndPlane

open Finset

/-- The flag law of a cap of `x` points in `PG(4, 4)` with solid counts `n`, flag counts `m`
and plane counts `p`. -/
def capFlagLaw (x : ℚ) (n : ℕ → ℚ) (m : ℕ → ℕ → ℚ) (p : ℕ → ℚ) : Prop :=
  (∀ k, 0 ≤ n k) ∧ (∀ k t, 0 ≤ m k t) ∧ (∀ t, 0 ≤ p t) ∧
  (∀ k, 17 < k → n k = 0) ∧ (∀ k t, 17 < k ∨ 6 < t ∨ k < t → m k t = 0) ∧
  (∀ t, 6 < t → p t = 0) ∧
  ∑ k ∈ range 18, n k = 341 ∧
  ∑ k ∈ range 18, (k : ℚ) * n k = 85 * x ∧
  ∑ k ∈ range 18, (k : ℚ) * ((k : ℚ) - 1) * n k = 21 * (x * (x - 1)) ∧
  ∑ k ∈ range 18, (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * n k = 5 * (x * (x - 1) * (x - 2)) ∧
  (∀ k < 18, ∑ t ∈ range 7, m k t = 85 * n k) ∧
  (∀ k < 18, ∑ t ∈ range 7, (t : ℚ) * m k t = 21 * (k : ℚ) * n k) ∧
  (∀ k < 18, ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * m k t =
    5 * ((k : ℚ) * ((k : ℚ) - 1)) * n k) ∧
  (∀ k < 18, ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * m k t =
    (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * n k) ∧
  (∀ t < 7, ∑ k ∈ range 18, m k t = 5 * p t) ∧
  (∀ t < 7, ∑ k ∈ range 18, (k : ℚ) * m k t = (x + 4 * t) * p t) ∧
  ∑ t ∈ range 7, p t = 5797 ∧
  ∑ t ∈ range 7, (t : ℚ) * p t = 357 * x ∧
  ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * p t = 21 * (x * (x - 1)) ∧
  ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * p t = x * (x - 1) * (x - 2) ∧
  m 17 0 = 0

/-- The solid counts of the fixed measure at `x = 42`. -/
def flagSolidMeasure (k : ℕ) : ℚ :=
  if k = 1 then 57344 / 6369 else if k = 7 then 13824 / 193 else if k = 10 then 25823 / 579
  else if k = 12 then 445144 / 2123 else if k = 16 then 1176 / 193 else 0

/-- The flag counts of the fixed measure at `x = 42`. -/
def flagPairMeasure (k t : ℕ) : ℚ :=
  if k = 1 then (if t = 0 then 3670016 / 6369 else if t = 1 then 401408 / 2123 else 0)
  else if k = 7 then
    (if t = 0 then 1302912 / 965 else if t = 2 then 822528 / 193
      else if t = 4 then 72576 / 193 else if t = 5 then 96768 / 965 else 0)
  else if k = 10 then
    (if t = 0 then 258230 / 579 else if t = 2 then 387345 / 193
      else if t = 4 then 258230 / 193 else 0)
  else if k = 12 then
    (if t = 0 then 15906128 / 10615 else if t = 1 then 672896 / 2123
      else if t = 2 then 1233792 / 193 else if t = 4 then 1608824 / 193
      else if t = 5 then 1233792 / 965 else 0)
  else if k = 16 then
    (if t = 0 then 1176 / 193 else if t = 1 then 18816 / 193
      else if t = 4 then 23520 / 193 else if t = 5 then 56448 / 193 else 0)
  else 0

/-- The plane counts of the fixed measure at `x = 42`. -/
def flagPlaneMeasure (t : ℕ) : ℚ :=
  if t = 0 then 149650 / 193 else if t = 1 then 23296 / 193 else if t = 2 then 488733 / 193
  else if t = 4 then 392630 / 193 else if t = 5 then 64512 / 193 else 0

theorem flagSolidMeasure_nonneg (k : ℕ) : 0 ≤ flagSolidMeasure k := by
  unfold flagSolidMeasure
  split_ifs <;> norm_num

theorem flagPairMeasure_nonneg (k t : ℕ) : 0 ≤ flagPairMeasure k t := by
  unfold flagPairMeasure
  split_ifs <;> norm_num

theorem flagPlaneMeasure_nonneg (t : ℕ) : 0 ≤ flagPlaneMeasure t := by
  unfold flagPlaneMeasure
  split_ifs <;> norm_num

theorem flagSolidMeasure_eq_zero (k : ℕ) (hk : 17 < k) : flagSolidMeasure k = 0 := by
  unfold flagSolidMeasure
  split_ifs <;> first | rfl | omega

theorem flagPairMeasure_eq_zero (k t : ℕ) (hkt : 17 < k ∨ 6 < t ∨ k < t) :
    flagPairMeasure k t = 0 := by
  unfold flagPairMeasure
  split_ifs <;> first | rfl | omega

theorem flagPlaneMeasure_eq_zero (t : ℕ) (ht : 6 < t) : flagPlaneMeasure t = 0 := by
  unfold flagPlaneMeasure
  split_ifs <;> first | rfl | omega

/-- The solid moments of the fixed measure at `x = 42`. -/
theorem flagSolidMeasure_moments :
    ∑ k ∈ range 18, flagSolidMeasure k = 341 ∧
    ∑ k ∈ range 18, (k : ℚ) * flagSolidMeasure k = 85 * 42 ∧
    ∑ k ∈ range 18, (k : ℚ) * ((k : ℚ) - 1) * flagSolidMeasure k = 21 * (42 * (42 - 1)) ∧
    ∑ k ∈ range 18, (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * flagSolidMeasure k =
      5 * (42 * (42 - 1) * (42 - 2)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, flagSolidMeasure]
  norm_num

/-- The plane moments of the fixed measure at `x = 42`. -/
theorem flagPlaneMeasure_moments :
    ∑ t ∈ range 7, flagPlaneMeasure t = 5797 ∧
    ∑ t ∈ range 7, (t : ℚ) * flagPlaneMeasure t = 357 * 42 ∧
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * flagPlaneMeasure t = 21 * (42 * (42 - 1)) ∧
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * flagPlaneMeasure t =
      42 * (42 - 1) * (42 - 2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, flagPlaneMeasure]
  norm_num

/-- Plane moments inside each solid, count and first moment. -/
theorem flagPairMeasure_count (k : ℕ) (hk : k < 18) :
    ∑ t ∈ range 7, flagPairMeasure k t = 85 * flagSolidMeasure k ∧
    ∑ t ∈ range 7, (t : ℚ) * flagPairMeasure k t = 21 * (k : ℚ) * flagSolidMeasure k := by
  interval_cases k <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, flagPairMeasure, flagSolidMeasure] <;>
    norm_num

/-- Plane moments inside each solid, second and third falling moments. -/
theorem flagPairMeasure_falling (k : ℕ) (hk : k < 18) :
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * flagPairMeasure k t =
      5 * ((k : ℚ) * ((k : ℚ) - 1)) * flagSolidMeasure k ∧
    ∑ t ∈ range 7, (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) * flagPairMeasure k t =
      (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * flagSolidMeasure k := by
  interval_cases k <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, flagPairMeasure, flagSolidMeasure] <;>
    norm_num

/-- The pencil law of the fixed measure at `x = 42`. -/
theorem flagPairMeasure_pencil (t : ℕ) (ht : t < 7) :
    ∑ k ∈ range 18, flagPairMeasure k t = 5 * flagPlaneMeasure t ∧
    ∑ k ∈ range 18, (k : ℚ) * flagPairMeasure k t = (42 + 4 * t) * flagPlaneMeasure t := by
  interval_cases t <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, flagPairMeasure, flagPlaneMeasure] <;>
    norm_num

/-- At `x = 42` the flag law has a rational solution with no solid of `0`, `15` or `17`
points and the plane profile `1, 16, 20, 48` on the solids of `16` points; a check of one
fixed measure. -/
theorem exists_capFlagLaw_forty_two :
    ∃ n : ℕ → ℚ, ∃ m : ℕ → ℕ → ℚ, ∃ p : ℕ → ℚ, capFlagLaw 42 n m p ∧
      n 0 = 0 ∧ n 15 = 0 ∧ n 17 = 0 ∧ m 16 0 = n 16 ∧ m 16 1 = 16 * n 16 ∧
      m 16 2 = 0 ∧ m 16 3 = 0 ∧ m 16 4 = 20 * n 16 ∧ m 16 5 = 48 * n 16 ∧ m 16 6 = 0 := by
  obtain ⟨s0, s1, s2, s3⟩ := flagSolidMeasure_moments
  obtain ⟨p0, p1, p2, p3⟩ := flagPlaneMeasure_moments
  refine ⟨flagSolidMeasure, flagPairMeasure, flagPlaneMeasure,
    ⟨flagSolidMeasure_nonneg, flagPairMeasure_nonneg, flagPlaneMeasure_nonneg,
      flagSolidMeasure_eq_zero, flagPairMeasure_eq_zero, flagPlaneMeasure_eq_zero,
      s0, s1, s2, s3, fun k hk => (flagPairMeasure_count k hk).1,
      fun k hk => (flagPairMeasure_count k hk).2, fun k hk => (flagPairMeasure_falling k hk).1,
      fun k hk => (flagPairMeasure_falling k hk).2, fun t ht => (flagPairMeasure_pencil t ht).1,
      fun t ht => (flagPairMeasure_pencil t ht).2, p0, p1, p2, p3, ?_⟩, ?_⟩
  · simp [flagPairMeasure]
  · simp only [flagSolidMeasure, flagPairMeasure]
    norm_num

end HadwigerAndPlane
