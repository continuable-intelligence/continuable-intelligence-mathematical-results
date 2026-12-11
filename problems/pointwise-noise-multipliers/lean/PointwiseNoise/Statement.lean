import Mathlib

set_option autoImplicit false

/-!
# Pointwise bounded noise and multipliers

A system `x(t+1) = A x(t) + B u(t) + w(t)` with scalar state and `m` inputs has produced the data
`x(0), …, x(T)` and `u(0), …, u(T-1)`, and the noise satisfies `w(t)² ≤ ε`. The data are informative
for quadratic stabilization when one pair `(P, K)`, `P > 0`, satisfies
`P - (A + B K) P (A + B K) > 0` for all systems compatible with the data. The S-procedure with one
multiplier for every sample gives a linear matrix inequality which implies informativity.

The first statement asserts that the two properties agree when the columns `(x(t), u(t))` are
linearly independent, and, when some system is compatible with the data, for one sample. The second
statement gives, for every number `m` of inputs, data with two samples, and data with `m + 2`
samples and a data matrix of full row rank `m + 1`, where the properties differ.
-/

namespace PointwiseNoise

variable {m T : ℕ}

/-- The measured states `x(0), …, x(T)` and inputs `u(0), …, u(T-1)`. -/
structure Data (m T : ℕ) where
  /-- the states -/
  x : Fin (T + 1) → ℝ
  /-- the inputs -/
  u : Fin T → Fin m → ℝ

/-- The system `(A, B)` is compatible with the data: `x(t+1) = A x(t) + B u(t) + w(t)` for some
noise with `w(t)² ≤ ε`. -/
def Compatible (D : Data m T) (ε A : ℝ) (B : Fin m → ℝ) : Prop :=
  ∃ w : Fin T → ℝ, (∀ t, w t ^ 2 ≤ ε) ∧
    ∀ t : Fin T, D.x t.succ = A * D.x t.castSucc + B ⬝ᵥ D.u t + w t

/-- The data are informative for quadratic stabilization: one `P > 0` and one feedback gain `K`
satisfy `P - (A + B K) P (A + B K) > 0` for all compatible systems. -/
def Informative (D : Data m T) (ε : ℝ) : Prop :=
  ∃ (P : ℝ) (K : Fin m → ℝ), 0 < P ∧ ∀ A B, Compatible D ε A B →
    0 < P - (A + B ⬝ᵥ K) * P * (A + B ⬝ᵥ K)

/-- The matrix `M(P, K)` of quadratic stabilization, with rows `(P, 0, 0)`, `(0, -P, -P Kᵀ)` and
`(0, -K P, -K P Kᵀ)`. -/
def stabMatrix (P : ℝ) (K : Fin m → ℝ) : Matrix (Fin 1 ⊕ Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin 1 ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => P) 0 0
    (Matrix.fromBlocks (Matrix.of fun _ _ => -P) (Matrix.of fun _ j => -(P * K j))
      (Matrix.of fun i _ => -(K i * P)) (Matrix.of fun i j => -(K i * P * K j)))

/-- The column `(x(t+1), -x(t), -u(t))` of the sample `t`. -/
def sampleColumn (D : Data m T) (t : Fin T) : Fin 1 ⊕ Fin 1 ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => D.x t.succ) (Sum.elim (fun _ => -D.x t.castSucc) fun j => -D.u t j)

/-- The matrix of the sample `t`: `ε e₀ e₀ᵀ - c cᵀ` with `c` the column of the sample. -/
def sampleMatrix (D : Data m T) (ε : ℝ) (t : Fin T) :
    Matrix (Fin 1 ⊕ Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin 1 ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => ε) 0 0 0 -
    Matrix.vecMulVec (sampleColumn D t) (sampleColumn D t)

/-- The linear matrix inequality with one multiplier for every sample. -/
def HasMultipliers (D : Data m T) (ε : ℝ) : Prop :=
  ∃ (P : ℝ) (K : Fin m → ℝ) (α : Fin T → ℝ) (β : ℝ), 0 < P ∧ (∀ t, 0 ≤ α t) ∧ 0 < β ∧
    (stabMatrix P K - ∑ t, α t • sampleMatrix D ε t -
      Matrix.fromBlocks (Matrix.of fun _ _ => β) 0 0 0).PosSemidef

/-- The column `(x(t), u(t))` of the data matrix. -/
def regressor (D : Data m T) (t : Fin T) : Fin 1 ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => D.x t.castSucc) (D.u t)

/-- For scalar states: the multipliers are necessary and sufficient when the columns
`(x(t), u(t))` are linearly independent, and for one sample with a compatible system. -/
def Statement : Prop :=
  (∀ (m T : ℕ) (D : Data m T) (ε : ℝ), 0 ≤ ε → LinearIndependent ℝ (regressor D) →
    (Informative D ε ↔ HasMultipliers D ε)) ∧
  ∀ (m : ℕ) (D : Data m 1) (ε : ℝ), (∃ A B, Compatible D ε A B) →
    (Informative D ε ↔ HasMultipliers D ε)

/-- For every number `m` of inputs there are data without multipliers that are informative: two
samples, and `m + 2` samples whose data matrix has full row rank `m + 1`. In both cases this holds
for all noise bounds `1 ≤ ε < 25/16`. -/
def GapStatement : Prop :=
  ∀ m : ℕ,
    (∃ D : Data m 2, ∀ ε : ℝ, 1 ≤ ε → ε < 25 / 16 →
      (∃ A B, Compatible D ε A B) ∧ Informative D ε ∧ ¬ HasMultipliers D ε) ∧
    ∃ D : Data m (m + 2), Submodule.span ℝ (Set.range (regressor D)) = ⊤ ∧
      ∀ ε : ℝ, 1 ≤ ε → ε < 25 / 16 →
        (∃ A B, Compatible D ε A B) ∧ Informative D ε ∧ ¬ HasMultipliers D ε

end PointwiseNoise
