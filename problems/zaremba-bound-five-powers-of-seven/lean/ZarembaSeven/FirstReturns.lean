import ZarembaSeven.TwistedLoops

set_option autoImplicit false

namespace ZarembaSeven

open Finset

/-! The count matrix of a walk and the first returns at the configuration `0` of `C*(2)`.

The walk of the maps `σs` of a finite set counts its images by a matrix: with `countMat σs x y`
the number of maps of the list sending `x` to `y`, the images of `x` along all words of length `L`
meet `y` exactly `(countMat σs ^ L) x y` times (`cnt_walkImg`). The rows of the power sum to
`r ^ L` (`count_row_sum`), and the coefficient of `osc_walk_iterate_le` at a pair `(x, x')` is half
the `ℓ¹` distance of the two rows (`count_gap_eq_half_dist`): the least coefficient `κ_L` is
`r ^ L` times the Dobrushin coefficient of the stochastic matrix `(countMat σs / r) ^ L`. A lower
bound `m` of the common part of every two rows of one power is the coefficient `r ^ L - m`
(`count_certificate`), which gives the level law of the loop words (`level_theta_rel_count`,
`cusp_loop_count_count`) from one power of one matrix.

The loop list is fixed by a law: `returnWords E i₀ n i` are the paths of length `n` along `E` from
`i` that end at `i₀` and do not meet it before, and `firstReturns E i₀ ℓ` are those from `i₀` of
length at most `ℓ`. At the configuration `0` of the class of `C*(2)` the first returns of length
at most `5` are the one loop `[1, 5, 4, 3]` (`firstReturns_five`), whose walk keeps a function of
an orbit (`minimal_loop_invariant`); those of length at most `6` are `36` loops with `den ≤ 1703`
(`firstReturnsSix_length`, `firstReturnsSix_den`), and every two rows of their count matrix
share at least `18` (`firstReturnsSix_count`). So at level one the twisted sum over the `36 ^ n`
loop words of every function of sum zero on `P¹(F_7)` is at most `2 · 18 ^ n` times its `ℓ²`
norm (`level_one_first_returns`), a saving `T ^ (-σ)` at the height `T = 3406 ^ n` with
`σ = log 2 / log 3406` (`level_one_first_returns_height`); the loop words are class words with
`den ≤ 3406 ^ n` (`first_returns_classWords`), and at least `36 ^ n / 8 - 18 ^ n` of them have
`7 ∣ den` (`cusp_first_returns`).

Decide sites, each on one fixed object: the first returns of length at most `5`, the length,
paths and denominators of the `36` first returns of length at most `6`, and the common parts of
the rows of their one count matrix. -/

section Count

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The count matrix of the maps `σs`: the number of maps of the list sending `x` to `y`. -/
def countMat (σs : List (X → X)) : Matrix X X ℕ := fun x y => cnt (σs.map fun σ => σ x) y

omit [Fintype X] in
theorem cnt_append (A B : List X) (y : X) : cnt (A ++ B) y = cnt A y + cnt B y := by
  unfold cnt
  rw [List.filter_append, List.length_append]

omit [Fintype X] in
theorem cnt_flatMap {α : Type} (l : List α) (g : α → List X) (y : X) :
    cnt (l.flatMap g) y = (l.map fun a => cnt (g a) y).sum := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih => rw [List.flatMap_cons, cnt_append, ih, List.map_cons, List.sum_cons]

/-- The sum over a list is the sum over the points of the count times the value. -/
theorem list_sum_eq_cnt_nat (A : List X) (g : X → ℕ) : (A.map g).sum = ∑ z, cnt A z * g z := by
  induction A with
  | nil => simp [cnt]
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, cnt_cons, add_mul, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ih]
    ring

/-- The images of `x` along the words of length `L` meet `y` exactly `(countMat σs ^ L) x y`
times. -/
theorem cnt_walkImg (σs : List (X → X)) :
    ∀ L x y, cnt (walkImg σs L x) y = (countMat σs ^ L) x y := by
  intro L
  induction L with
  | zero =>
    intro x y
    rw [pow_zero, Matrix.one_apply]
    by_cases h : x = y
    · subst h
      simp [walkImg, cnt]
    · simp [walkImg, cnt, h]
  | succ L ih =>
    intro x y
    rw [walkImg, cnt_flatMap, pow_succ', Matrix.mul_apply]
    simp only [ih]
    have h := list_sum_eq_cnt_nat (σs.map fun σ => σ x) (fun z => (countMat σs ^ L) z y)
    rw [List.map_map] at h
    exact h

theorem cnt_sum (A : List X) : ∑ y, cnt A y = A.length := by
  have h := list_sum_eq_cnt_nat A (fun _ => 1)
  simp only [mul_one, List.map_const', List.sum_replicate, smul_eq_mul] at h
  exact h.symm

/-- The rows of the `L`-th power sum to `r ^ L`. -/
theorem count_row_sum (σs : List (X → X)) (L : ℕ) (x : X) :
    ∑ y, (countMat σs ^ L) x y = σs.length ^ L := by
  simp only [← cnt_walkImg, cnt_sum, walkImg_length]

theorem min_eq_half (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- The coefficient of `osc_walk_iterate_le` at a pair of points is half the `ℓ¹` distance of the
two rows of the `L`-th power of the count matrix. -/
theorem count_gap_eq_half_dist (σs : List (X → X)) (L : ℕ) (x x' : X) :
    ((σs.length ^ L : ℕ) : ℝ) -
        ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) =
      (∑ y, |((countMat σs ^ L) x y : ℝ) - ((countMat σs ^ L) x' y : ℝ)|) / 2 := by
  have e : ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) =
      (∑ y, ((countMat σs ^ L) x y : ℝ) + ∑ y, ((countMat σs ^ L) x' y : ℝ) -
        ∑ y, |((countMat σs ^ L) x y : ℝ) - ((countMat σs ^ L) x' y : ℝ)|) / 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cnt_walkImg, cnt_walkImg, Nat.cast_min, min_eq_half]
  have ha : ∑ y, ((countMat σs ^ L) x y : ℝ) = ((σs.length ^ L : ℕ) : ℝ) := by
    rw [← count_row_sum σs L x, Nat.cast_sum]
  have hb : ∑ y, ((countMat σs ^ L) x' y : ℝ) = ((σs.length ^ L : ℕ) : ℝ) := by
    rw [← count_row_sum σs L x', Nat.cast_sum]
  rw [e, ha, hb]
  ring

/-- A common part `m` of every two rows of the `L`-th power gives the coefficient `r ^ L - m`. -/
theorem count_certificate (σs : List (X → X)) (L m : ℕ)
    (hm : ∀ x x', m ≤ ∑ y, min ((countMat σs ^ L) x y) ((countMat σs ^ L) x' y)) (x x' : X) :
    ((σs.length ^ L : ℕ) : ℝ) -
        ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) ≤
      ((σs.length ^ L : ℕ) : ℝ) - m := by
  have e : ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) =
      ((∑ y, min ((countMat σs ^ L) x y) ((countMat σs ^ L) x' y) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cnt_walkImg, cnt_walkImg]
  have h : (m : ℝ) ≤ ((∑ y, min ((countMat σs ^ L) x y) ((countMat σs ^ L) x' y) : ℕ) : ℝ) := by
    exact_mod_cast hm x x'
  rw [e]
  linarith

end Count

/-- The level law of the loop words from a common part `m` of every two rows of one power of the
count matrix of the loop maps. -/
theorem level_theta_rel_count (Λ : List (List ℕ)) (L m : ℕ) (hmL : m ≤ Λ.length ^ L)
    (hm : ∀ x x', m ≤ ∑ y, min ((countMat (loopMaps Λ) ^ L) x y)
      ((countMat (loopMaps Λ) ^ L) x' y))
    (n : ℕ) (f : Option (ZMod 7) → ℝ) (hf : ∑ y, f y = 0) :
    |((loopWords Λ n).map fun w => f (line7 (colMod 7 w))).sum| ≤
      2 * (Λ.length : ℝ) ^ (n % L) * ((Λ.length ^ L - m : ℕ) : ℝ) ^ (n / L) *
        Real.sqrt (∑ y, f y ^ 2) := by
  have hlen : (loopMaps Λ).length = Λ.length := by simp [loopMaps]
  refine level_theta_rel_loop Λ L _ (Nat.cast_nonneg _) (fun x x' => ?_) n f hf
  have h := count_certificate (loopMaps Λ) L m hm x x'
  rw [hlen] at h ⊢
  rw [Nat.cast_sub hmL]
  exact h

/-- The count of loop words with `7 ∣ den` from a common part `m` of every two rows of one power
of the count matrix of the loop maps. -/
theorem cusp_loop_count_count (Λ : List (List ℕ)) (L m : ℕ) (hmL : m ≤ Λ.length ^ L)
    (hm : ∀ x x', m ≤ ∑ y, min ((countMat (loopMaps Λ) ^ L) x y)
      ((countMat (loopMaps Λ) ^ L) x' y))
    (n : ℕ) :
    (Λ.length : ℝ) ^ n / 8 - (Λ.length : ℝ) ^ (n % L) * ((Λ.length ^ L - m : ℕ) : ℝ) ^ (n / L) ≤
      (((loopWords Λ n).filter fun w => decide (7 ∣ den w)).length : ℝ) := by
  have hlen : (loopMaps Λ).length = Λ.length := by simp [loopMaps]
  refine cusp_loop_count Λ L _ (Nat.cast_nonneg _) (fun x x' => ?_) n
  have h := count_certificate (loopMaps Λ) L m hm x x'
  rw [hlen] at h ⊢
  rw [Nat.cast_sub hmL]
  exact h

/-! ### The first returns at the configuration `0` of `C*(2)` -/

/-- The paths of length `n` along `E` from `i` that end at `i₀` and do not meet it before. -/
def returnWords (E : List (ℕ × ℕ × ℕ)) (i₀ : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | n + 1, i => (E.filter fun e => e.1 == i).flatMap fun e =>
      if e.2.2 = i₀ then (if n = 0 then [[e.2.1]] else []) else
        (returnWords E i₀ n e.2.2).map (e.2.1 :: ·)

/-- The first returns to `i₀` along `E` of length at most `ℓ`. -/
def firstReturns (E : List (ℕ × ℕ × ℕ)) (i₀ ℓ : ℕ) : List (List ℕ) :=
  (List.range (ℓ + 1)).flatMap fun n => returnWords E i₀ n i₀

/-- The first returns at the configuration `0` of `C*(2)` of length at most `5` are the one loop
`[1, 5, 4, 3]`, checked by `decide` on this one list. -/
theorem firstReturns_five : firstReturns edgesTwo 0 5 = [[1, 5, 4, 3]] := by decide +kernel

/-- The first returns at the configuration `0` of `C*(2)` of length at most `6`. -/
def firstReturnsSix : List (List ℕ) := firstReturns edgesTwo 0 6

/-- There are `36` of them, checked by `decide` on this one list. -/
theorem firstReturnsSix_length : firstReturnsSix.length = 36 := by decide +kernel

/-- They are closed paths at `0`, checked by `decide` on this one list. -/
theorem firstReturnsSix_pathEnd : ∀ l ∈ firstReturnsSix, pathEnd edgesTwo 0 l = some 0 := by
  decide +kernel

/-- Their denominators are at most `1703`, checked by `decide` on this one list. -/
theorem firstReturnsSix_den : ∀ l ∈ firstReturnsSix, den l ≤ 1703 := by decide +kernel

/-- Every two rows of the count matrix of their maps on `P¹(F_7)` share at least `18`, checked by
`decide` on this one matrix. -/
theorem firstReturnsSix_count_one : ∀ x x' : Option (ZMod 7),
    18 ≤ ∑ y, min (countMat (loopMaps firstReturnsSix) x y)
      (countMat (loopMaps firstReturnsSix) x' y) := by
  decide +kernel

theorem firstReturnsSix_count : ∀ x x' : Option (ZMod 7),
    18 ≤ ∑ y, min ((countMat (loopMaps firstReturnsSix) ^ 1) x y)
      ((countMat (loopMaps firstReturnsSix) ^ 1) x' y) := by
  simpa only [pow_one] using firstReturnsSix_count_one

/-- The level bound at level one on the first returns: the twisted sum over the `36 ^ n` loop
words of a function of sum zero on `P¹(F_7)` is at most `2 · 18 ^ n` times its `ℓ²` norm. -/
theorem level_one_first_returns (n : ℕ) (f : Option (ZMod 7) → ℝ) (hf : ∑ y, f y = 0) :
    |((loopWords firstReturnsSix n).map fun w => f (line7 (colMod 7 w))).sum| ≤
      2 * 18 ^ n * Real.sqrt (∑ y, f y ^ 2) := by
  have h := level_theta_rel_count firstReturnsSix 1 18 (by rw [firstReturnsSix_length]; norm_num)
    firstReturnsSix_count n f hf
  rw [firstReturnsSix_length, Nat.mod_one, Nat.div_one] at h
  norm_num at h
  exact h

/-- The first returns give class words with `den ≤ 3406 ^ n`. -/
theorem first_returns_classWords (n : ℕ) :
    ∀ w ∈ loopWords firstReturnsSix n, w ∈ classWords edgesTwo 0 (3406 ^ n) := by
  have h := loopWords_classWords firstReturnsSix firstReturnsSix_pathEnd 1703 firstReturnsSix_den n
  norm_num at h
  exact h

/-- At least `36 ^ n / 8 - 18 ^ n` loop words of the first returns have `7 ∣ den`. -/
theorem cusp_first_returns (n : ℕ) :
    (36 : ℝ) ^ n / 8 - 18 ^ n ≤
      (((loopWords firstReturnsSix n).filter fun w => decide (7 ∣ den w)).length : ℝ) := by
  have h := cusp_loop_count_count firstReturnsSix 1 18 (by rw [firstReturnsSix_length]; norm_num)
    firstReturnsSix_count n
  rw [firstReturnsSix_length, Nat.mod_one, Nat.div_one] at h
  norm_num at h
  linarith

/-- The saving at the height `T = 3406 ^ n`: `2 ^ (-n) = T ^ (-σ)` with `σ = log 2 / log 3406`. -/
theorem half_pow_eq_height (n : ℕ) :
    (1 / 2 : ℝ) ^ n = ((3406 : ℝ) ^ n) ^ (-(Real.log 2 / Real.log 3406)) := by
  have h0 : (0 : ℝ) < 3406 ^ n := by positivity
  have hl : Real.log 3406 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos h0, Real.log_pow]
  have e : (n : ℝ) * Real.log 3406 * -(Real.log 2 / Real.log 3406) = -(n * Real.log 2) := by
    field_simp
  rw [e, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div, inv_pow]

/-- The level bound at level one on the first returns in the relative form: at the height
`T = 3406 ^ n` the twisted sum over the loop words is at most `2 T ^ (-σ)` times their number times
the `ℓ²` norm, with `σ = log 2 / log 3406 > 0`. -/
theorem level_one_first_returns_height (n : ℕ) (f : Option (ZMod 7) → ℝ) (hf : ∑ y, f y = 0) :
    0 < Real.log 2 / Real.log 3406 ∧
    |((loopWords firstReturnsSix n).map fun w => f (line7 (colMod 7 w))).sum| ≤
      2 * ((3406 : ℝ) ^ n) ^ (-(Real.log 2 / Real.log 3406)) *
        ((loopWords firstReturnsSix n).length : ℝ) * Real.sqrt (∑ y, f y ^ 2) := by
  refine ⟨div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)), ?_⟩
  rw [← half_pow_eq_height, loopWords_length, firstReturnsSix_length]
  have h := level_one_first_returns n f hf
  have e : (2 : ℝ) * 18 ^ n = 2 * (1 / 2) ^ n * ((36 ^ n : ℕ) : ℝ) := by
    push_cast
    rw [show (36 : ℝ) = 2 * 18 by norm_num, mul_pow, ← mul_assoc, mul_assoc 2, ← mul_pow]
    norm_num
  rw [e] at h
  exact h

end ZarembaSeven
