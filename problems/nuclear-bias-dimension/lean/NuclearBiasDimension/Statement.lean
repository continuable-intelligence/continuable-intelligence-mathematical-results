import NuclearBiasDimension.Defs

set_option autoImplicit false

/-!
# The dimensions in which the nuclear norm conjecture holds

The conjecture is that of Gunasekar, Woodworth, Bhojanapalli, Neyshabur and Srebro
(arXiv:1705.09280): if the limits of the gradient flow started at `α X_init`, `α → 0`, exist and
fit the measurements, they converge to a solution of least nuclear norm.
-/

namespace NuclearBiasDimension

open Filter Topology

/-- The conjecture for matrices of size `n`. `X α` is the gradient flow started at `α X_init`,
`Xinf α` its limit for small `α > 0`, `Xhat` the limit of `Xinf α` as `α → 0`. If `Xhat` fits the
measurements, it has the least nuclear norm among the positive semidefinite solutions. -/
def NuclearConjecture (n : ℕ) : Prop :=
  ∀ (m : ℕ) (A : Fin m → Mat n) (y : Fin m → ℝ), (∀ i, (A i).IsSymm) →
    ∀ Xinit : Mat n, Xinit.PosDef →
    ∀ (X : ℝ → ℝ → Mat n) (Xinf : ℝ → Mat n) (Xhat : Mat n),
      (∀ α : ℝ, 0 < α → IsFlow A y (α • Xinit) (X α)) →
      (∀ᶠ α in 𝓝[>] (0 : ℝ), Tendsto (X α) atTop (𝓝 (Xinf α))) →
      Tendsto Xinf (𝓝[>] (0 : ℝ)) (𝓝 Xhat) →
      observe A Xhat = y →
      Xhat.PosSemidef ∧ ∀ Z : Mat n, Z.PosSemidef → observe A Z = y →
        nuclearNorm Xhat ≤ nuclearNorm Z

/-- The conjecture holds for matrices of size `n` exactly when `n ≤ 2`. -/
def Statement : Prop := ∀ n : ℕ, NuclearConjecture n ↔ n ≤ 2

end NuclearBiasDimension
