import GraphComplementNu.Basic

/-!
# The graph complement conjecture for the parameter `ν`

The parameters follow F. Barioli, S. Fallat, H. Gupta, Z. Li, *The weak version of the graph
complement conjecture and partial results for the delta-conjecture*, arXiv:2505.24577v1. The
conjecture `GCC_ν` (Conjecture 1.3 there) is `ν(G) + ν(Gᶜ) ≥ n - 2` for every graph `G` of order
`n`.

* `StatementClass`: the conjecture for the graphs with `l(G) + l(Gᶜ) ≥ n - 2`, where `l` is the
  degeneracy.
* `StatementTwo`: `ν(G) + ν(Gᶜ) ≥ n - 1 - min (l(G), l(Gᶜ))` for every graph.
* `StatementWeak`: `ν(G) + ν(Gᶜ) ≥ (2/3) (n - 1)` for every graph.

All inequalities are written without subtraction.
-/

set_option autoImplicit false

namespace GraphComplementNu

open GraphNullity

section Parameters

variable {V : Type*} [Fintype V]

/-- The parameter `ν(G)` of Colin de Verdière: the maximum of the nullity over the real positive
semidefinite matrices described by `G` that have the Strong Arnold Property. -/
noncomputable def nu (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧ nullity A = k}

end Parameters

/-- The degeneracy `l(G)`: the largest `k` such that some nonempty set `S` of vertices is such
that every vertex of `S` has at least `k` neighbours in `S`. It is zero on the empty vertex set.
-/
noncomputable def degeneracy {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ S).ncard}

/-- For every graph `G` on `n` vertices with `l(G) + l(Gᶜ) ≥ n - 2`, `ν(G) + ν(Gᶜ) ≥ n - 2`. -/
def StatementClass : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ degeneracy G + degeneracy Gᶜ + 2 → Fintype.card V ≤ nu G + nu Gᶜ + 2

/-- For every graph `G` on `n` vertices, `3 (ν(G) + ν(Gᶜ)) ≥ 2 (n - 1)`. -/
def StatementWeak : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    2 * Fintype.card V ≤ 3 * (nu G + nu Gᶜ) + 2

/-- For every graph `G` on `n` vertices, `ν(G) + ν(Gᶜ) ≥ n - 1 - min (l(G), l(Gᶜ))`. -/
def StatementTwo : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ nu G + nu Gᶜ + 1 + min (degeneracy G) (degeneracy Gᶜ)

end GraphComplementNu
