import Mathlib

/-!
# Positive semidefinite matrices described by a graph

The Strong Arnold Property is that of Colin de Verdiere, in the form of H. T. Hall,
arXiv:2601.01211v1, Section 2.
-/

set_option autoImplicit false

namespace GraphNullity

variable {V : Type*} [Fintype V]

/-- `A` is described by `G`: it is symmetric, and off the diagonal its entry is nonzero exactly on
the edges of `G`. The diagonal is free. -/
def Describes (A : Matrix V V ℝ) (G : SimpleGraph V) : Prop :=
  A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)

/-- The Strong Arnold Property: the only symmetric `X` with `A ∘ X = 0`, `I ∘ X = 0` and `A X = 0`
is zero. -/
def StrongArnold (A : Matrix V V ℝ) : Prop :=
  ∀ X : Matrix V V ℝ, X.IsSymm → (∀ i j, A i j * X i j = 0) → (∀ i, X i i = 0) →
    A * X = 0 → X = 0

/-- The dimension of the kernel. -/
noncomputable def nullity (A : Matrix V V ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.ker A.mulVecLin)

end GraphNullity
