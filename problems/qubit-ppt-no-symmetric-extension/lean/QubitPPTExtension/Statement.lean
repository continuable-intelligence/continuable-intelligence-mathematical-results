import Mathlib

/-!
# Qubit-qudit PPT states without a symmetric extension on the qudit

Let `A = ℂ²` (a qubit) and `B = ℂⁿ`. An operator on `A ⊗ B` is a complex matrix whose rows and
columns are indexed by pairs `(a, i)` with `a : Fin 2` and `i : Fin n`.

* A *state* `ρ` on `A ⊗ B` is a positive semidefinite (in particular Hermitian) matrix of trace one.
* The *partial transpose on `A`* is `⟨a, i| ρ^{T_A} |b, j⟩ = ⟨b, i| ρ |a, j⟩`; `ρ` is *PPT* if
  `ρ^{T_A}` is positive semidefinite. (Transposing `B` instead gives the full transpose of
  `ρ^{T_A}`, so the condition does not depend on the factor.)
* A *symmetric extension of `ρ` on `B`* (a two-copy `B`-symmetric extension) is a
  positive semidefinite operator `σ` on `A ⊗ B ⊗ B'`, where `B' = ℂⁿ` is a second copy of
  `B`, that is invariant under the swap `F` of `B` and `B'`, `(1 ⊗ F) σ (1 ⊗ F) = σ`, and
  whose partial trace over `B'` is `ρ`. By the swap invariance the partial trace over `B` is
  then `ρ` as well, so `σ` has the same marginal `ρ` on `A ⊗ B` and on `A ⊗ B'`.

The statement: for every `n ≥ 6` there is a PPT state on `ℂ² ⊗ ℂⁿ` that has no symmetric extension
on `ℂⁿ`. With qubit marginal `tr_B ρ = 1/2` such a state is the Choi state of a channel with qubit
input, PPT Choi state and no antidegradability, by the correspondence cited from Myhr and
Lütkenhaus (remark "channels" of the note); `Statement` does not prescribe that marginal.
-/

set_option autoImplicit false

namespace QubitPPTExtension

open Matrix
open scoped ComplexOrder

/-- Operators on `ℂ² ⊗ ℂⁿ`: rows and columns indexed by `(a, i)`, `a : Fin 2` (the qubit `A`),
`i : Fin n` (the qudit `B`). -/
abbrev Op (n : ℕ) := Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ

/-- Operators on `(ℂ² ⊗ ℂⁿ) ⊗ ℂⁿ = A ⊗ B ⊗ B'`: rows and columns indexed by `((a, i), l)`,
`i` in `B` and `l` in the second copy `B'`. -/
abbrev Op3 (n : ℕ) := Matrix ((Fin 2 × Fin n) × Fin n) ((Fin 2 × Fin n) × Fin n) ℂ

/-- A state: positive semidefinite (hence Hermitian) with trace one. -/
def IsState {n : ℕ} (ρ : Op n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose on the qubit `A`: `⟨a, i| ρ^{T_A} |b, j⟩ = ⟨b, i| ρ |a, j⟩`. -/
def partialTransposeA {n : ℕ} (ρ : Op n) : Op n :=
  Matrix.of fun s t => ρ (t.1, s.2) (s.1, t.2)

/-- Conjugation by the swap `F` of `B` and `B'`: `(1 ⊗ F) σ (1 ⊗ F)`, i.e.
`⟨(a, i), l| (1 ⊗ F) σ (1 ⊗ F) |(b, j), k⟩ = ⟨(a, l), i| σ |(b, k), j⟩`. -/
def swapBB' {n : ℕ} (σ : Op3 n) : Op3 n :=
  Matrix.of fun x y => σ ((x.1.1, x.2), x.1.2) ((y.1.1, y.2), y.1.2)

/-- The partial trace over the copy `B'`: `⟨s| tr_{B'} σ |t⟩ = ∑_l ⟨s, l| σ |t, l⟩`. -/
def traceB' {n : ℕ} (σ : Op3 n) : Op n :=
  Matrix.of fun s t => ∑ l, σ (s, l) (t, l)

/-- `ρ` has a symmetric extension on `B`: a positive semidefinite `σ` on `A ⊗ B ⊗ B'`, invariant
under the swap of `B` and `B'`, with partial trace over `B'` equal to `ρ`. -/
def HasSymmetricExtension {n : ℕ} (ρ : Op n) : Prop :=
  ∃ σ : Op3 n, σ.PosSemidef ∧ swapBB' σ = σ ∧ traceB' σ = ρ

/-- For every `n ≥ 6` there is a state `ρ` on `ℂ² ⊗ ℂⁿ` with positive partial transpose that has no
symmetric extension on `ℂⁿ`. -/
def Statement : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∃ ρ : Op n,
    IsState ρ ∧ (partialTransposeA ρ).PosSemidef ∧ ¬ HasSymmetricExtension ρ

end QubitPPTExtension
