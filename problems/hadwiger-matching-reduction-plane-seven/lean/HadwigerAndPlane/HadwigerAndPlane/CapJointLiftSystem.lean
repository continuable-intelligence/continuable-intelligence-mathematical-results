import Mathlib

set_option autoImplicit false

/-!
# A rational point of the joint level-3 lift system at length 38

For a binary code `C` of length `n` and dimension `r` (the code of a cap), let `a w` count the
words of weight `w`, `p s` the 2-dimensional subcodes with support of size `s` and `q t` the
3-dimensional subcodes with support of size `t`. The lift `C ⊗ F_Q`, `Q = 2^m`, has the weights
`a`, `3 a + 6 p`, `7 a + 42 p + 168 q` for `Q = 2, 4, 8` (and one word of weight `0`), and the
MacWilliams identity in generating-function form reads
`∑_j Q^r B_j X^j = (1 + (Q - 1) X)^n + ∑_w A_w (1 + (Q - 1) X)^(n - w) (1 - X)^w`,
`B_j` the weights of the dual lift.

`LiftSystemThree n r a p q` collects the linear rows met by a cap of `n` points and rank `r` that
meets the common kernel of every three functionals: nonnegativity, `a w = 0` for `w > n - 15`,
`p s = 0` for `s > n - 5`, `q t = 0` for `t > n - 1`, the three totals, `B_1 = B_2 = B_3 = 0`
and `B_j ≥ 0` for each `Q`, and the scaled dual subcode counts `6 · 4^r B2_j = P4 - 3 · 2^r P2`,
`168 · 8^r B3_j = P8 - 7 · 2^r P4 + 14 · 4^r P2` (`P_Q` the coefficients above), nonnegative and
zero below the dual generalized weights `6` and `7`.

* `exists_liftSystemThree_thirty_eight`: the system has a rational solution at `n = 38`, `r = 12`.
  Hence no nonnegative combination of these rows excludes `38` points at rank `12`: this linear
  class of certificates gives no lower bound above `38` for caps meeting every codimension-3
  subspace.

The rows of the one fixed point are checked by `decide` through coefficient lists of the
generating polynomials (`macPoly_eq_coeffPoly`).
-/

namespace HadwigerAndPlane

open Polynomial Finset

section JointLiftSystem

/-- The polynomial `(1 + (Q - 1) X)^(n - w) (1 - X)^w`; its `X^j` coefficient is the
Krawtchouk value `K_j(w; n, Q)`. -/
noncomputable def krawGen (Q n w : ℕ) : ℚ[X] :=
  (1 + C ((Q : ℚ) - 1) * X) ^ (n - w) * (1 - X) ^ w

/-- The MacWilliams polynomial of a weight distribution `A` with one word of weight `0`:
its `X^j` coefficient is `Q^r B_j`. -/
noncomputable def macPoly (Q n : ℕ) (A : ℕ → ℚ) : ℚ[X] :=
  krawGen Q n 0 + ∑ w ∈ range (n + 1), C (A w) * krawGen Q n w

/-- Weights of the lift to `F_4`. -/
def liftFour (a p : ℕ → ℚ) (w : ℕ) : ℚ := 3 * a w + 6 * p w

/-- Weights of the lift to `F_8`. -/
def liftEight (a p q : ℕ → ℚ) (w : ℕ) : ℚ := 7 * a w + 42 * p w + 168 * q w

/-- The rows at index `j` for the coefficients `P2, P4, P8` (`P_Q = Q^r B_j`). -/
def liftRows (r : ℕ) (P2 P4 P8 : ℚ) (j : ℕ) : Prop :=
  (j ≤ 3 → P2 = 0 ∧ P4 = 0 ∧ P8 = 0) ∧ (4 ≤ j → 0 ≤ P2 ∧ 0 ≤ P4 ∧ 0 ≤ P8) ∧
    (j ≤ 5 → P4 - 3 * 2 ^ r * P2 = 0) ∧ (6 ≤ j → 0 ≤ P4 - 3 * 2 ^ r * P2) ∧
    (j ≤ 6 → P8 - 7 * 2 ^ r * P4 + 14 * 4 ^ r * P2 = 0) ∧
    (7 ≤ j → 0 ≤ P8 - 7 * 2 ^ r * P4 + 14 * 4 ^ r * P2)

/-- The rows are decidable. -/
instance (r : ℕ) (P2 P4 P8 : ℚ) (j : ℕ) : Decidable (liftRows r P2 P4 P8 j) := by
  unfold liftRows
  infer_instance

/-- The joint level-3 lift system of length `n` and rank `r`. -/
def LiftSystemThree (n r : ℕ) (a p q : ℕ → ℚ) : Prop :=
  (∀ w, 0 ≤ a w) ∧ (∀ s, 0 ≤ p s) ∧ (∀ t, 0 ≤ q t) ∧
    (∀ w, w = 0 ∨ n - 15 < w → a w = 0) ∧ (∀ s, s < 2 ∨ n - 5 < s → p s = 0) ∧
    (∀ t, t < 3 ∨ n - 1 < t → q t = 0) ∧
    ∑ w ∈ range (n + 1), a w = 2 ^ r - 1 ∧
    6 * ∑ s ∈ range (n + 1), p s = (2 ^ r - 1) * (2 ^ r - 2) ∧
    168 * ∑ t ∈ range (n + 1), q t = (2 ^ r - 1) * (2 ^ r - 2) * (2 ^ r - 4) ∧
    ∀ j, 1 ≤ j → j ≤ n →
      liftRows r ((macPoly 2 n a).coeff j) ((macPoly 4 n (liftFour a p)).coeff j)
        ((macPoly 8 n (liftEight a p q)).coeff j) j

/-- The polynomial with coefficient list `l`. -/
noncomputable def coeffPoly : List ℚ → ℚ[X]
  | [] => 0
  | c :: l => C c + X * coeffPoly l

/-- Coefficients of `coeffPoly l`. -/
theorem coeff_coeffPoly (l : List ℚ) (j : ℕ) : (coeffPoly l).coeff j = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [coeffPoly]
  | cons c l ih =>
    cases j with
    | zero => simp [coeffPoly]
    | succ j => simp [coeffPoly, ih]

/-- Add `d` to the constant coefficient. -/
def addHeadList (d : ℚ) : List ℚ → List ℚ
  | [] => [d]
  | b :: l => (d + b) :: l

/-- The constant shift as a polynomial. -/
theorem coeffPoly_addHeadList (d : ℚ) (l : List ℚ) :
    coeffPoly (addHeadList d l) = C d + coeffPoly l := by
  cases l with
  | nil => simp [addHeadList, coeffPoly]
  | cons b l =>
    simp only [addHeadList, coeffPoly, C_add]
    ring

/-- Multiplication by `1 + c X` on coefficient lists. -/
def mulLinList (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | b :: l => b :: addHeadList (c * b) (mulLinList c l)

/-- Multiplication by `1 + c X` as a polynomial. -/
theorem coeffPoly_mulLinList (c : ℚ) (l : List ℚ) :
    coeffPoly (mulLinList c l) = (1 + C c * X) * coeffPoly l := by
  induction l with
  | nil => simp [mulLinList, coeffPoly]
  | cons b l ih =>
    simp only [mulLinList, coeffPoly, coeffPoly_addHeadList, ih, C_mul]
    ring

/-- Coefficientwise sum of two lists. -/
def addList : List ℚ → List ℚ → List ℚ
  | [], m => m
  | b :: l, [] => b :: l
  | b :: l, d :: m => (b + d) :: addList l m

/-- The coefficientwise sum as a polynomial. -/
theorem coeffPoly_addList (l m : List ℚ) :
    coeffPoly (addList l m) = coeffPoly l + coeffPoly m := by
  induction l generalizing m with
  | nil => simp [addList, coeffPoly]
  | cons b l ih =>
    cases m with
    | nil => simp [addList, coeffPoly]
    | cons d m =>
      simp only [addList, coeffPoly, ih, C_add]
      ring

/-- Scalar multiple of a list. -/
def smulList (s : ℚ) : List ℚ → List ℚ
  | [] => []
  | b :: l => (s * b) :: smulList s l

/-- The scalar multiple as a polynomial. -/
theorem coeffPoly_smulList (s : ℚ) (l : List ℚ) :
    coeffPoly (smulList s l) = C s * coeffPoly l := by
  induction l with
  | nil => simp [smulList, coeffPoly]
  | cons b l ih =>
    simp only [smulList, coeffPoly, ih, C_mul]
    ring

/-- `k` multiplications by `1 + c X`. -/
def powLinList (c : ℚ) : ℕ → List ℚ → List ℚ
  | 0, l => l
  | k + 1, l => mulLinList c (powLinList c k l)

/-- `k` multiplications by `1 + c X` as a polynomial. -/
theorem coeffPoly_powLinList (c : ℚ) (k : ℕ) (l : List ℚ) :
    coeffPoly (powLinList c k l) = (1 + C c * X) ^ k * coeffPoly l := by
  induction k with
  | zero => simp [powLinList]
  | succ k ih =>
    simp only [powLinList]
    rw [coeffPoly_mulLinList, ih, pow_succ]
    ring

/-- Coefficient list of `krawGen Q n w`. -/
def krawGenList (Q n w : ℕ) : List ℚ :=
  powLinList ((Q : ℚ) - 1) (n - w) (powLinList (-1) w [1])

/-- The list model of `krawGen`. -/
theorem coeffPoly_krawGenList (Q n w : ℕ) : coeffPoly (krawGenList Q n w) = krawGen Q n w := by
  have h1 : coeffPoly [1] = 1 := by simp [coeffPoly]
  have h2 : (1 : ℚ[X]) + C (-1) * X = 1 - X := by
    rw [C_neg, C_1]
    ring
  rw [krawGenList, coeffPoly_powLinList, coeffPoly_powLinList, h1, h2, mul_one, krawGen]

/-- Coefficient list of `∑_{w < m} A w · krawGen Q n w`. -/
def sumList (Q n : ℕ) (A : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | m + 1 => addList (sumList Q n A m) (smulList (A m) (krawGenList Q n m))

/-- The list model of the weighted sum. -/
theorem coeffPoly_sumList (Q n : ℕ) (A : ℕ → ℚ) (m : ℕ) :
    coeffPoly (sumList Q n A m) = ∑ w ∈ range m, C (A w) * krawGen Q n w := by
  induction m with
  | zero => simp [sumList, coeffPoly]
  | succ m ih =>
    simp only [sumList]
    rw [coeffPoly_addList, ih, coeffPoly_smulList, coeffPoly_krawGenList, sum_range_succ]

/-- Coefficient list of `macPoly Q n A`. -/
def macList (Q n : ℕ) (A : ℕ → ℚ) : List ℚ :=
  addList (krawGenList Q n 0) (sumList Q n A (n + 1))

/-- The list model of the MacWilliams polynomial. -/
theorem macPoly_eq_coeffPoly (Q n : ℕ) (A : ℕ → ℚ) :
    macPoly Q n A = coeffPoly (macList Q n A) := by
  rw [macList, coeffPoly_addList, coeffPoly_krawGenList, coeffPoly_sumList, macPoly]

/-- Binary weights of the point. -/
def liftPointA (w : ℕ) : ℚ :=
  if w = 2 then 67 / 10 else if w = 16 then 3461 / 3 else if w = 17 then 3328 / 3 else
  if w = 18 then 301 / 2 else if w = 22 then 11042 / 15 else if w = 23 then 2816 / 3 else 0

/-- Supports of 2-dimensional subcodes at the point. -/
def liftPointP (s : ℕ) : ℚ :=
  if s = 9 then 538322 / 2185 else if s = 23 then 1787122 / 25 else
  if s = 24 then 5250752 / 15 else if s = 28 then 737404584 / 475 else
  if s = 31 then 374718 else if s = 32 then 3943317 / 23 else
  if s = 33 then 20533226 / 75 else 0

/-- Supports of 3-dimensional subcodes at the point. -/
def liftPointQ (t : ℕ) : ℚ :=
  if t = 11 then 10672959787 / 5469750 else if t = 28 then 929981267 / 1530 else
  if t = 29 then 2790094519 / 72 else if t = 31 then 1346281497 / 50 else
  if t = 33 then 52177592887 / 220 else if t = 36 then 25553025787 / 250 else
  if t = 37 then 2504820451 / 936 else 0

/-- The rows at the point, by `decide` on this one fixed object. -/
theorem liftRows_point : ∀ j < 39, 1 ≤ j →
    liftRows 12 ((macList 2 38 liftPointA).getD j 0)
      ((macList 4 38 (liftFour liftPointA liftPointP)).getD j 0)
      ((macList 8 38 (liftEight liftPointA liftPointP liftPointQ)).getD j 0) j := by
  decide +kernel

/-- The joint level-3 lift system has a rational solution at length `38` and rank `12`. -/
theorem exists_liftSystemThree_thirty_eight :
    ∃ a p q : ℕ → ℚ, LiftSystemThree 38 12 a p q := by
  refine ⟨liftPointA, liftPointP, liftPointQ, ?_⟩
  unfold LiftSystemThree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    unfold liftPointA
    split_ifs <;> norm_num
  · intro s
    unfold liftPointP
    split_ifs <;> norm_num
  · intro t
    unfold liftPointQ
    split_ifs <;> norm_num
  · intro w hw
    unfold liftPointA
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro s hs
    unfold liftPointP
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro t ht
    unfold liftPointQ
    split_ifs <;> first | rfl | (exfalso; omega)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j hj1 hjn
    rw [macPoly_eq_coeffPoly, macPoly_eq_coeffPoly, macPoly_eq_coeffPoly, coeff_coeffPoly,
      coeff_coeffPoly, coeff_coeffPoly]
    exact liftRows_point j (by omega) hj1

end JointLiftSystem

end HadwigerAndPlane
