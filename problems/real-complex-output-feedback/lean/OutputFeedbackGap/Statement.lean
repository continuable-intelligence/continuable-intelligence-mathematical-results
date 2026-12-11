import Mathlib

set_option autoImplicit false

/-!
# Real and complex static output feedback

A linear plant `x' = A x + B u`, `y = C x` with real matrices and the static output feedback
`u = K y` give the closed loop `x' = (A + B K C) x`. The plant is stabilized by `K` when every
eigenvalue of `A + B K C` has negative real part. The data `A`, `B`, `C` are always real; the gain
`K` is real or complex.

For one input and one output the statement asserts that the state dimensions in which some plant is
stabilized by a complex gain and by no real gain are exactly the dimensions `n ≥ 3`, and that the
same holds when only controllable and observable plants are admitted.
-/

namespace OutputFeedbackGap

open Matrix

section Plants

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- A complex square matrix is Hurwitz when all its eigenvalues lie in the open left half plane. -/
def IsHurwitz (M : Matrix n n ℂ) : Prop := ∀ z ∈ spectrum ℂ M, z.re < 0

/-- The entrywise inclusion of real matrices in complex matrices. -/
abbrev toComplex {l r : Type*} (M : Matrix l r ℝ) : Matrix l r ℂ := M.map Complex.ofReal

/-- Some real gain `K` makes `A + B K C` Hurwitz. -/
def RealStabilizable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) : Prop :=
  ∃ K : Matrix m p ℝ, IsHurwitz (toComplex (A + B * K * C))

/-- Some complex gain `K` makes `A + B K C` Hurwitz. -/
def ComplexStabilizable (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) : Prop :=
  ∃ K : Matrix m p ℂ, IsHurwitz (toComplex A + toComplex B * K * toComplex C)

/-- `(A, B)` is controllable: the Kalman matrix `[B, A B, …, A ^ (n - 1) B]` has rank `n`. -/
def Controllable (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  (Matrix.of fun (i : n) (j : Fin (Fintype.card n) × m) => (A ^ (j.1 : ℕ) * B) i j.2).rank =
    Fintype.card n

/-- `(A, C)` is observable: the Kalman matrix with block rows `C, C A, …, C A ^ (n - 1)` has
rank `n`. -/
def Observable (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  (Matrix.of fun (i : Fin (Fintype.card n) × p) (j : n) => (C * A ^ (i.1 : ℕ)) i.2 j).rank =
    Fintype.card n

end Plants

/-- In state dimension `n` some plant with one input and one output is stabilized by a complex gain
and by no real gain. -/
def HasGap (n : ℕ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ),
    ComplexStabilizable A B C ∧ ¬ RealStabilizable A B C

/-- In state dimension `n` some controllable and observable plant with one input and one output is
stabilized by a complex gain and by no real gain. -/
def HasMinimalGap (n : ℕ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ),
    Controllable A B ∧ Observable A C ∧ ComplexStabilizable A B C ∧ ¬ RealStabilizable A B C

/-- The gap between complex and real static output feedback with one input and one output occurs in
the state dimensions `n ≥ 3` and in no others, both among all plants and among controllable and
observable plants. -/
def Statement : Prop := ∀ n : ℕ, (HasGap n ↔ 3 ≤ n) ∧ (HasMinimalGap n ↔ 3 ≤ n)

end OutputFeedbackGap
