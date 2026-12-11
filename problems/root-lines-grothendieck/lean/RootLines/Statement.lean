import Mathlib

/-!
# The diagonal modification of the Gram matrix of the `D_k` root lines

The `k (k - 1)` lines of the root system `D_k` are spanned by the unit vectors `(e_i ± e_j) / √2`,
`i < j`. With their Gram matrix `P` the matrix `P - (2/3) I` is considered (the family
`F_{k(k-1)}` of arXiv:2611.22893v1, Section 4.1, ascribed there to Fishburn and Reeds).
-/

set_option autoImplicit false

namespace RootLines

/-- The lines: a pair `i < j` and a sign. -/
abbrev Line (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2} × Bool

/-- The unit vector `(e_i + e_j) / √2` for the sign `true`, `(e_i - e_j) / √2` for `false`. -/
noncomputable def line {k : ℕ} (l : Line k) : EuclideanSpace ℝ (Fin k) :=
  (Real.sqrt 2)⁻¹ • (EuclideanSpace.single l.1.1.1 1 +
    (if l.2 then (1 : ℝ) else -1) • EuclideanSpace.single l.1.1.2 1)

/-- The matrix `P - t I`. -/
noncomputable def F (k : ℕ) (t : ℝ) : Matrix (Line k) (Line k) ℝ :=
  Matrix.of fun l m => inner ℝ (line l) (line m) - if l = m then t else 0

/-- The classical bound `L₁ (M)`: the largest value of `∑ M_{l m} a_l b_m` for signs. -/
noncomputable def classical {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  sSup {v | ∃ a b : ι → ℝ, (∀ l, a l = 1 ∨ a l = -1) ∧ (∀ l, b l = 1 ∨ b l = -1) ∧
    v = ∑ l, ∑ m, M l m * a l * b m}

/-- The value of vector strategies of dimension `d`: the largest value of `∑ M_{l m} ⟨x_l, y_m⟩` for
unit vectors of `ℝ^d`. -/
noncomputable def vectorValue {ι : Type} [Fintype ι] (d : ℕ) (M : Matrix ι ι ℝ) : ℝ :=
  sSup {v | ∃ x y : ι → EuclideanSpace ℝ (Fin d), (∀ l, ‖x l‖ = 1) ∧ (∀ l, ‖y l‖ = 1) ∧
    v = ∑ l, ∑ m, M l m * inner ℝ (x l) (y m)}

/-- For every `k ≥ 3` the classical bound of `P - (2/3) I` is `k (k - 1) (2 k - 3) / 3`, it is
attained by signs, unit vectors of any dimension do not exceed `k (k - 1) (3 k - 5) / 3`, the lines
attain this value in dimension `k`, and the ratio of the two values is `(3 k - 5) / (2 k - 3)`. -/
def Statement : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∀ a b : Line k → ℝ, (∀ l, a l = 1 ∨ a l = -1) → (∀ l, b l = 1 ∨ b l = -1) →
      ∑ l, ∑ m, F k (2 / 3) l m * a l * b m ≤ k * (k - 1) * (2 * k - 3) / 3) ∧
    (∃ a : Line k → ℝ, (∀ l, a l = 1 ∨ a l = -1) ∧
      ∑ l, ∑ m, F k (2 / 3) l m * a l * a m = k * (k - 1) * (2 * k - 3) / 3) ∧
    (∀ (d : ℕ) (x y : Line k → EuclideanSpace ℝ (Fin d)), (∀ l, ‖x l‖ = 1) → (∀ l, ‖y l‖ = 1) →
      ∑ l, ∑ m, F k (2 / 3) l m * inner ℝ (x l) (y m) ≤ k * (k - 1) * (3 * k - 5) / 3) ∧
    (∀ l : Line k, ‖line l‖ = 1) ∧
    ∑ l, ∑ m, F k (2 / 3) l m * inner ℝ (line l) (line m) = k * (k - 1) * (3 * k - 5) / 3 ∧
    vectorValue k (F k (2 / 3)) / classical (F k (2 / 3)) = (3 * k - 5) / (2 * k - 3)

/-- For every `k ≥ 8` the factor `2/3` is not the best one: some `t > 2/3` gives a larger ratio. -/
def StatementParameter : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∃ t : ℝ, 2 / 3 < t ∧
    (3 * k - 5 : ℝ) / (2 * k - 3) < vectorValue k (F k t) / classical (F k t)

end RootLines
