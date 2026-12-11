import NuclearBiasPairs.Defs

set_option autoImplicit false

/-!
# The number of measurements, independent measurements, and matrix completion

The conjecture is that of Gunasekar, Woodworth, Bhojanapalli, Neyshabur and Srebro
(arXiv:1705.09280): if the limits of the gradient flow started at `α X_init`, `α → 0`, exist and
fit the measurements, they converge to a solution of least nuclear norm.
-/

namespace NuclearBiasPairs

open Filter Topology

/-- The conjecture for the measurements `A` with values `y`. `X α` is the gradient flow started at
`α X_init`, `Xinf α` its limit for small `α > 0`, `Xhat` the limit of `Xinf α` as `α → 0`. If `Xhat`
fits the measurements, it has the least nuclear norm among the positive semidefinite solutions. -/
def ConjectureAt {n m : ℕ} (A : Fin m → Mat n) (y : Fin m → ℝ) : Prop :=
  ∀ Xinit : Mat n, Xinit.PosDef →
    ∀ (X : ℝ → ℝ → Mat n) (Xinf : ℝ → Mat n) (Xhat : Mat n),
      (∀ α : ℝ, 0 < α → IsFlow A y (α • Xinit) (X α)) →
      (∀ᶠ α in 𝓝[>] (0 : ℝ), Tendsto (X α) atTop (𝓝 (Xinf α))) →
      Tendsto Xinf (𝓝[>] (0 : ℝ)) (𝓝 Xhat) →
      observe A Xhat = y →
      Xhat.PosSemidef ∧ ∀ Z : Mat n, Z.PosSemidef → observe A Z = y →
        nuclearNorm Xhat ≤ nuclearNorm Z

/-- The conjecture for `m` measurements of matrices of size `n`. -/
def NuclearConjectureFor (n m : ℕ) : Prop :=
  ∀ (A : Fin m → Mat n) (y : Fin m → ℝ), (∀ i, (A i).IsSymm) → ConjectureAt A y

/-- The conjecture for `m` linearly independent measurements of matrices of size `n`. -/
def NuclearConjectureIndep (n m : ℕ) : Prop :=
  ∀ (A : Fin m → Mat n) (y : Fin m → ℝ), (∀ i, (A i).IsSymm) → LinearIndependent ℝ A →
    ConjectureAt A y

/-- The conjecture for matrices of size `n`, for every number of measurements. -/
def NuclearConjecture (n : ℕ) : Prop := ∀ m, NuclearConjectureFor n m

/-- The symmetric matrix that observes the entry `(a, b)` of a symmetric matrix. -/
noncomputable def entryMatrix {n : ℕ} (a b : Fin n) : Mat n :=
  (1 / 2 : ℝ) • (Matrix.single a b 1 + Matrix.single b a 1)

/-- The conjecture for matrix completion in size `n`: the measurements are the entries of a
symmetric matrix at distinct positions on or above the diagonal. -/
def CompletionConjecture (n : ℕ) : Prop :=
  ∀ (m : ℕ) (pos : Fin m → Fin n × Fin n), Function.Injective pos →
    (∀ i, (pos i).1 ≤ (pos i).2) →
    ∀ y : Fin m → ℝ, ConjectureAt (fun i => entryMatrix (pos i).1 (pos i).2) y

/-- The conjecture for `m` measurements of matrices of size `n` holds exactly when `n ≤ 2` or
`m ≤ 1`. -/
def MeasurementStatement : Prop := ∀ n m : ℕ, NuclearConjectureFor n m ↔ n ≤ 2 ∨ m ≤ 1

/-- The conjecture for matrix completion in size `n` holds exactly when `n ≤ 2`. -/
def CompletionStatement : Prop := ∀ n : ℕ, CompletionConjecture n ↔ n ≤ 2

/-- The conjecture for `m` linearly independent measurements of matrices of size `n` holds exactly
when `n ≤ 2`, `m ≤ 1` or the measurements span all symmetric matrices. -/
def IndependentStatement : Prop :=
  ∀ n m : ℕ, NuclearConjectureIndep n m ↔ n ≤ 2 ∨ m ≤ 1 ∨ n * (n + 1) / 2 ≤ m

end NuclearBiasPairs
