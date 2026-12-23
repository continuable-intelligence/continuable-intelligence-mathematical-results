import RotaBinary.Statement

/-!
# The bridge: binary matroids and the vector space over the field with two elements

`VectorStatement` is Rota's basis conjecture for the vector space `Fin n → ZMod 2` in every
dimension `n`, in the form of Huang and Rota (repetitions of vectors between rows allowed): `n`
bases, written as the rows of an `n × n` array, can each be permuted so that every column is a
basis. `BridgeStatement` says that the two closed statements are equivalent; it is the first step
on the argument to `Statement`.
-/

set_option autoImplicit false

namespace RotaBinary

universe u

/-- **Rota's basis conjecture for `𝔽₂ⁿ`, every dimension.** For every `n` and every family of `n`
bases `B 0, …, B (n - 1)` of `Fin n → ZMod 2` (row `i` is the linearly independent family
`B i 0, …, B i (n - 1)` of `n` vectors), there are permutations `σ i` of the rows such that for
every `j` the column `B 0 (σ 0 j), …, B (n - 1) (σ (n - 1) j)` is linearly independent, hence a
basis. -/
def VectorStatement : Prop :=
  ∀ (n : ℕ) (B : Fin n → Fin n → Fin n → ZMod 2), (∀ i, LinearIndependent (ZMod 2) (B i)) →
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent (ZMod 2) fun i => B i (σ i j)

/-- **Bridge.** Rota's basis conjecture holds for all binary matroids (with disjoint bases, the
form of Chow's Conjecture 1) exactly when it holds for `𝔽₂ⁿ` in every dimension. -/
def BridgeStatement : Prop :=
  Statement.{u} ↔ VectorStatement

end RotaBinary
