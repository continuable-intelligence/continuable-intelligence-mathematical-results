import ZarembaSeven.SelfFoldBarrier

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! End laws, numerator laws and pair-born cofactors of an odd junction.

* `junctionMat_end_right`, `junctionMat_end_left`: the reversed value of a fold is the forward
  value of its right factor plus `e det Y q_X / (q_Y q_F)`; the forward value of a fold is the
  forward value of its left factor plus `det X q_Y / (q_X q_F)`.
* `junctionMat_a_mod`, `selfFold_a_mod`, `isCoprime_pow_b`, `odd_junction_num_law`: the
  numerator of a fold is `e a_X b_Y` modulo `q_Y`, a self-fold has the numerator `det X` modulo
  `q_X`, and the two halves of an odd junction satisfy `s_u a_u ≡ det u det v s_v a_v` modulo
  `7 ^ a`.
* `pair_cross_fold_den`, `pair_cross_fold_den_swap`: a pair with the relation of the odd
  junction gives the cofactors `7 + (x - 1) s_u s_v` and `(x + 1) s_u s_v - 7` at the level `2 a`.
* `fold_den_even_iff`: the even companion of `fold_den_level_iff`.
* `selfFold_resonance`: two self-fold halves with cofactor leaves feed a junction of a
  pure power of seven only when their cofactors resonate modulo `7 ^ m`.
* `selfFold_gap_level_one`, `exists_word_off_selfFold_residue`: two fixed objects: the level-one gap of `selfFold_junction_barrier` is realized, and a word of `2 · 7 ^ 2`
  carries a numerator that is not `± 1` modulo `49`. -/

/-- The lower left entry (the numerator) of a junction is `e X.a Y.b` modulo `Y.q`. -/
theorem junctionMat_a_mod (X Y : Mat) (x e : ℤ) :
    (junctionMat X x e Y).a ≡ e * X.a * Y.b [ZMOD Y.q] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-(X.a * x + X.s), by simp only [junctionMat, junction, mul, tr]; ring⟩

/-- For a self-fold `X [[z, -1], [1, 0]] Xᵀ` the numerator is `det X` modulo `X.q`. -/
theorem selfFold_a_mod (X : Mat) (z : ℤ) : (junctionMat X z (-1) X).a ≡ det X [ZMOD X.q] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-(X.a * z), by simp only [junctionMat, junction, mul, tr, det]; ring⟩

/-- The entry `U.b` of a matrix of determinant `± 1` with `U.q = s 7 ^ a` is prime to `7 ^ a`. -/
theorem isCoprime_pow_b (U : Mat) (s : ℤ) (a : ℕ) (hq : U.q = s * 7 ^ a)
    (hU : det U = 1 ∨ det U = -1) : IsCoprime ((7 : ℤ) ^ a) U.b := by
  have hd : U.q * U.s - U.a * U.b = det U := rfl
  rw [hq] at hd
  rcases hU with h | h
  · exact ⟨s * U.s, -U.a, by linear_combination hd.trans h⟩
  · exact ⟨-(s * U.s), U.a, by linear_combination -(hd.trans h)⟩

/-- (N-eta) The numerator law of an odd junction: halves `U`, `V` with `U.q = s_u 7 ^ a`,
`V.q = s_v 7 ^ a`, determinants `± 1` and the relation `U.b s_v - s_u V.b = (7 - s_u s_v) 7 ^ a`
of `shaped_odd_junction` have `s_u U.a ≡ det U det V s_v V.a` modulo `7 ^ a`. For a self-fold
half (`selfFold_a_mod`) the left side is `± s_u`; two self-fold halves give
`s_u ≡ ± s_v` (the law behind `selfFold_junction_barrier`). -/
theorem odd_junction_num_law (U V : Mat) (su sv : ℤ) (a : ℕ) (hu : U.q = su * 7 ^ a)
    (hv : V.q = sv * 7 ^ a) (hU : det U = 1 ∨ det U = -1) (hV : det V = 1 ∨ det V = -1)
    (hrel : U.b * sv - su * V.b = (7 - su * sv) * 7 ^ a) :
    su * U.a ≡ det U * det V * sv * V.a [ZMOD 7 ^ a] := by
  rw [Int.modEq_iff_dvd]
  have hcop : IsCoprime ((7 : ℤ) ^ a) (U.b * V.b) :=
    (isCoprime_pow_b U su a hu hU).mul_right (isCoprime_pow_b V sv a hv hV)
  have hdu : U.q * U.s - U.a * U.b = det U := rfl
  have hdv : V.q * V.s - V.a * V.b = det V := rfl
  rw [hu] at hdu
  rw [hv] at hdv
  have e2 : det V * det V = 1 := by rcases hV with h | h <;> rw [h] <;> norm_num
  have key : (det U * det V * sv * V.a - su * U.a) * (U.b * V.b) =
      7 ^ a * (det U * det V * sv ^ 2 * U.b * V.s - su ^ 2 * V.b * U.s -
        det U * (7 - su * sv)) := by
    linear_combination (-(det U * det V * sv * U.b)) * hdv + (su * V.b) * hdu +
      (-(det U * sv * U.b)) * e2 + (-det U) * hrel
  exact hcop.dvd_of_dvd_mul_right ⟨_, key⟩

/-- Pair-born cofactors: if `U.q = s_u R`, `V.q = s_v R` and
`U.b s_v - s_u V.b = (7 - s_u s_v) R`, the fold `U [[x, -1], [1, 0]] Vᵀ` has the denominator
`(7 + (x - 1) s_u s_v) R ^ 2` (for `x = 1` the odd step itself). -/
theorem pair_cross_fold_den (U V : Mat) (su sv R x : ℤ) (hu : U.q = su * R) (hv : V.q = sv * R)
    (hrel : U.b * sv - su * V.b = (7 - su * sv) * R) :
    (junctionMat U x (-1) V).q = (7 + (x - 1) * su * sv) * R ^ 2 := by
  rw [junctionMat_q, hu, hv]
  linear_combination R * hrel

/-- The reversed fold `V [[x, -1], [1, 0]] Uᵀ` has the denominator
`((x + 1) s_u s_v - 7) R ^ 2`. -/
theorem pair_cross_fold_den_swap (U V : Mat) (su sv R x : ℤ) (hu : U.q = su * R)
    (hv : V.q = sv * R) (hrel : U.b * sv - su * V.b = (7 - su * sv) * R) :
    (junctionMat V x (-1) U).q = ((x + 1) * su * sv - 7) * R ^ 2 := by
  rw [junctionMat_q, hu, hv]
  linear_combination (-R) * hrel

/-- Regression guard (one fixed object): the level-one gap of `selfFold_junction_barrier` is
realized. The self-folds `F([3, 2], 2, [3, 2])` (`2 · 7 ^ 2`) and `F([1, 1, 3], 5, [1, 1, 3])`
(`5 · 7 ^ 2`) satisfy the relation with `s_u s_v = 10`, and their junction has `7 ^ 5`. -/
theorem selfFold_gap_level_one :
    (junctionMat (mat [3, 2]) 2 (-1) (mat [3, 2])).q = 2 * 7 ^ 2 ∧
      (junctionMat (mat [1, 1, 3]) 5 (-1) (mat [1, 1, 3])).q = 5 * 7 ^ 2 ∧
      (junctionMat (mat [3, 2]) 2 (-1) (mat [3, 2])).b * 5 -
          2 * (junctionMat (mat [1, 1, 3]) 5 (-1) (mat [1, 1, 3])).b = (7 - 2 * 5) * 7 ^ 2 ∧
      (junctionMat (junctionMat (mat [3, 2]) 2 (-1) (mat [3, 2])) 1 (-1)
        (junctionMat (mat [1, 1, 3]) 5 (-1) (mat [1, 1, 3]))).q = 7 ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [junctionMat, junction, mul, tr, mat]

/-- Regression guard (one fixed object): the law "every word of `s 7 ^ a` carries the residue of a
self-fold modulo `49`" fails at `a = 2`, `s = 2`: `37 / 98 = [0; 2, 1, 1, 1, 5, 2]` has letters
at most five and numerator `37`, not `± 1` modulo `49`. -/
theorem exists_word_off_selfFold_residue :
    ∃ w : List ℕ, Letters w ∧ den w = 2 * 7 ^ 2 ∧ num w = 37 ∧ ¬ num w ≡ 1 [MOD 49] ∧
      ¬ num w ≡ 48 [MOD 49] := by
  refine ⟨[2, 1, 1, 1, 5, 2], ?_, by norm_num [den], by norm_num [num, den], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · norm_num [num, den, Nat.ModEq]
  · norm_num [num, den, Nat.ModEq]

/-- (right end) `b_F q_Y = a_Y q_F + e det Y q_X` for `F = X [[x, e], [1, 0]] Yᵀ`: the reversed
value of a fold is the forward value of its right factor plus `e det Y q_X / (q_Y q_F)`. -/
theorem junctionMat_end_right (X Y : Mat) (x e : ℤ) :
    (junctionMat X x e Y).b * Y.q = Y.a * (junctionMat X x e Y).q + e * det Y * X.q := by
  simp only [junctionMat, junction, mul, tr, det]
  ring

/-- (left end) `a_F q_X = a_X q_F + det X q_Y`: the forward value of a fold is the forward
value of its left factor plus `det X q_Y / (q_X q_F)` (independent of `e`). -/
theorem junctionMat_end_left (X Y : Mat) (x e : ℤ) :
    (junctionMat X x e Y).a * X.q = X.a * (junctionMat X x e Y).q + det X * Y.q := by
  simp only [junctionMat, junction, mul, tr, det]
  ring

/-- For `X.q = s_X R`, `Y.q = s_Y R`, `R ≠ 0`: the fold has the
denominator `s R ^ 2` iff `x s_X s_Y R + b_X s_Y - s_X b_Y = s R` (the even companion of
`fold_den_level_iff`). -/
theorem fold_den_even_iff (X Y : Mat) (sX sY s R x : ℤ) (hX : X.q = sX * R) (hY : Y.q = sY * R)
    (hR : R ≠ 0) :
    (junctionMat X x (-1) Y).q = s * R ^ 2 ↔ x * sX * sY * R + X.b * sY - sX * Y.b = s * R := by
  rw [junctionMat_q, hX, hY]
  constructor
  · intro h
    have h2 : R * (x * sX * sY * R + X.b * sY - sX * Y.b) = R * (s * R) := by
      linear_combination h
    exact mul_left_cancel₀ hR h2
  · intro h
    linear_combination R * h

/-- The resonance law of two self-fold halves with cofactor leaves: `X.q = s_X 7 ^ m`,
`Y.q = s_Y 7 ^ m`, `U = X [[z, -1], [1, 0]] Xᵀ`, `V = Y [[z', -1], [1, 0]] Yᵀ` (levels `2 m`,
cofactors `z s_X ^ 2`, `z' s_Y ^ 2`); if a junction `U [[x, e], [1, 0]] Vᵀ` has the denominator
`7 ^ N` with `N ≥ 3 m`, then `7 ^ m` divides `det X z' s_Y ^ 2 + e det Y z s_X ^ 2`. With pure
leaves (`s_X = s_Y = 1`) and small connectors this is `selfFold_junction_barrier`; with cofactor
leaves it asks `z s_X ^ 2 ≡ ∓ z' s_Y ^ 2` modulo `7 ^ m` (cofactors of size about `7 ^ (m / 2)`). -/
theorem selfFold_resonance (X Y : Mat) (z z' x e sX sY : ℤ) (m N : ℕ) (hXq : X.q = sX * 7 ^ m)
    (hYq : Y.q = sY * 7 ^ m) (hN : 3 * m ≤ N)
    (hJ : (junctionMat (junctionMat X z (-1) X) x e (junctionMat Y z' (-1) Y)).q = 7 ^ N) :
    (7 : ℤ) ^ m ∣ det X * z' * sY ^ 2 + e * det Y * z * sX ^ 2 := by
  obtain ⟨k₁, hk₁⟩ := (Int.modEq_iff_dvd.1 (selfFold_b_mod X z))
  obtain ⟨k₂, hk₂⟩ := (Int.modEq_iff_dvd.1 (selfFold_b_mod Y z'))
  have hUq : (junctionMat X z (-1) X).q = z * X.q ^ 2 := by rw [junctionMat_q]; ring
  have hVq : (junctionMat Y z' (-1) Y).q = z' * Y.q ^ 2 := by rw [junctionMat_q]; ring
  rw [junctionMat_q, hUq, hVq] at hJ
  generalize (junctionMat X z (-1) X).b = Ub at hJ hk₁
  generalize (junctionMat Y z' (-1) Y).b = Vb at hJ hk₂
  have hsplit : (7 : ℤ) ^ N = 7 ^ (2 * m) * 7 ^ m * 7 ^ (N - 3 * m) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h2m : (7 : ℤ) ^ (2 * m) = 7 ^ m * 7 ^ m := by rw [← pow_add]; congr 1; omega
  have key : 7 ^ (2 * m) * (det X * z' * sY ^ 2 + e * det Y * z * sX ^ 2) =
      7 ^ (2 * m) * (7 ^ m * (x * z * z' * sX ^ 2 * sY ^ 2 * 7 ^ m -
        sX * k₁ * z' * sY ^ 2 - e * z * sX ^ 2 * sY * k₂ - 7 ^ (N - 3 * m))) := by
    rw [hXq] at hJ hk₁
    rw [hYq] at hJ hk₂
    rw [hsplit] at hJ
    rw [h2m] at hJ ⊢
    linear_combination (-1 : ℤ) * hJ + (-(z' * sY ^ 2 * 7 ^ m * 7 ^ m)) * hk₁ +
      (-(e * z * sX ^ 2 * 7 ^ m * 7 ^ m)) * hk₂
  have hpos : (7 : ℤ) ^ (2 * m) ≠ 0 := by positivity
  exact ⟨_, mul_left_cancel₀ hpos key⟩

end ZarembaSeven
