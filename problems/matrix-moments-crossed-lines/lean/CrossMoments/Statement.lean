import Mathlib

/-!
# The matrix truncated moment problem on two crossing lines

Matrix-valued moments of order `q` and degree `2k` on the union `x y = 0` of the two axes: the
total mass `S₀`, the moments `a_j` of `x^j` and `b_j` of `y^j` for `1 ≤ j ≤ 2k`; the moments of
`x^i y^j` with `i, j ≥ 1` are zero.
-/

set_option autoImplicit false

namespace CrossMoments

open Matrix
open scoped ComplexOrder

/-- The monomials `1`, `x, …, x^k`, `y, …, y^k`; the index `i` of the last two kinds stands for the
exponent `i + 1`. -/
abbrev Mon (k : ℕ) := Unit ⊕ (Fin k ⊕ Fin k)

/-- The moment of the product of two monomials. -/
def moment {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Mon k → Mon k → Matrix (Fin q) (Fin q) ℂ
  | Sum.inl _, Sum.inl _ => S₀
  | Sum.inl _, Sum.inr (Sum.inl j) => a (j + 1)
  | Sum.inl _, Sum.inr (Sum.inr j) => b (j + 1)
  | Sum.inr (Sum.inl i), Sum.inl _ => a (i + 1)
  | Sum.inr (Sum.inr i), Sum.inl _ => b (i + 1)
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => a (i + 1 + (j + 1))
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => b (i + 1 + (j + 1))
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0

/-- The moment matrix. -/
def momentMatrix {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : Matrix (Mon k × Fin q) (Mon k × Fin q) ℂ :=
  Matrix.of fun s t => moment k S₀ a b s.1 t.1 s.2 t.2

/-- A finitely atomic representing measure: positive semidefinite masses `A l` at the points
`(t l, 0)` and `B l` at the points `(0, r l)`. -/
def IsRepresented {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∃ (n m : ℕ) (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ) (r : Fin m → ℝ)
    (B : Fin m → Matrix (Fin q) (Fin q) ℂ),
    (∀ l, (A l).PosSemidef) ∧ (∀ l, (B l).PosSemidef) ∧ ∑ l, A l + ∑ l, B l = S₀ ∧
      ∀ j, 1 ≤ j → j ≤ 2 * k →
        ∑ l, ((t l : ℂ) ^ j) • A l = a j ∧ ∑ l, ((r l : ℂ) ^ j) • B l = b j

/-- Multiplication by `x` of a vector polynomial `f` whose coefficient at `x^k` is zero; since
`x y = 0`, the terms with `y` disappear. -/
def mulX {q k : ℕ} (f : Mon k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, _) => 0
  | (Sum.inr (Sum.inl i), p) =>
      if h : 0 < i.1 then f (Sum.inr (Sum.inl ⟨i.1 - 1, by omega⟩), p) else f (Sum.inl (), p)
  | (Sum.inr (Sum.inr _), _) => 0

/-- Multiplication by `y`. -/
def mulY {q k : ℕ} (f : Mon k × Fin q → ℂ) : Mon k × Fin q → ℂ
  | (Sum.inl _, _) => 0
  | (Sum.inr (Sum.inr i), p) =>
      if h : 0 < i.1 then f (Sum.inr (Sum.inr ⟨i.1 - 1, by omega⟩), p) else f (Sum.inl (), p)
  | (Sum.inr (Sum.inl _), _) => 0

/-- Recursiveness along the `x`-axis: a vector polynomial in the kernel of the moment matrix without
a term `x^k` stays in the kernel after multiplication by `x`. Terms `y^k` are allowed. -/
def RecursiveX {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ f : Mon k × Fin q → ℂ, momentMatrix k S₀ a b *ᵥ f = 0 →
    (∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inl i), p) = 0) →
      momentMatrix k S₀ a b *ᵥ mulX f = 0

/-- Recursiveness along the `y`-axis. -/
def RecursiveY {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ f : Mon k × Fin q → ℂ, momentMatrix k S₀ a b *ᵥ f = 0 →
    (∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inr i), p) = 0) →
      momentMatrix k S₀ a b *ᵥ mulY f = 0

/-- The matrix truncated moment problem on `x y = 0` is solvable, by a finitely atomic measure,
exactly if the moment matrix is positive semidefinite and recursive along both axes. -/
def Statement : Prop :=
  ∀ (q k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ),
    IsRepresented k S₀ a b ↔
      (momentMatrix k S₀ a b).PosSemidef ∧ RecursiveX k S₀ a b ∧ RecursiveY k S₀ a b

/-! ### The least total rank -/

/-- There is a finitely atomic representing measure, as in `IsRepresented`, whose masses have ranks
with the sum `N`. Repeated points are allowed. -/
def HasTotalRank {q : ℕ} (k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) (N : ℕ) : Prop :=
  ∃ (n m : ℕ) (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ) (r : Fin m → ℝ)
    (B : Fin m → Matrix (Fin q) (Fin q) ℂ),
    (∀ l, (A l).PosSemidef) ∧ (∀ l, (B l).PosSemidef) ∧ ∑ l, A l + ∑ l, B l = S₀ ∧
      (∀ j, 1 ≤ j → j ≤ 2 * k →
        ∑ l, ((t l : ℂ) ^ j) • A l = a j ∧ ∑ l, ((r l : ℂ) ^ j) • B l = b j) ∧
      ∑ l, (A l).rank + ∑ l, (B l).rank = N

/-- The shifted block Hankel matrix `(a_{i+j+1})`, `0 ≤ i, j < k`, of order `k q`. -/
def shifted {q : ℕ} (k : ℕ) (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ :=
  Matrix.of fun s t => a (s.1.1 + t.1.1 + 1) s.2 t.2

/-- For a positive definite moment matrix the least total rank of the masses of a representing
measure is `(2k+1) q` plus the excess over `q` of the sum of the dimensions of the kernels of the
two shifted block Hankel matrices. -/
def StatementRank : Prop :=
  ∀ (q k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ),
    (momentMatrix k S₀ a b).PosDef →
      IsLeast {N | HasTotalRank k S₀ a b N}
        ((2 * k + 1) * q +
          ((k * q - (shifted k a).rank) + (k * q - (shifted k b).rank) - q))

end CrossMoments
