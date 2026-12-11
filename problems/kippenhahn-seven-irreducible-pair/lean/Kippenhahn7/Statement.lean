import Mathlib

/-!
# Kippenhahn's conjecture at size `7`: an irreducible Hermitian pair with a repeated factor

M. Stessin and R. Yang, arXiv:2608.14194v2, Section 9 (quoted as `[SY]`):

"Conjecture 9.1. Let A1 and A2 be Hermitian matrices of equal size. If det(z0 I + z1 A1 + z2 A2)
has a repeated factor, then (A1, A2) is reducible."

and, in the same section, "In particular, she showed that it holds if the size of the matrices
k ≤ 5. In 1983, Laffey [30] showed that, in general, Kippenhahn's conjecture is not true by
constructing a counterexample for k = 8. In the same year, the following counterexamples with
3r × 3r matrices were discovered for all r ≥ 2 in Waterhouse [45]."

`[SY]`, Section 5: "We say that the tuple A is reducible if there exists a nonzero vector v that is
not cyclic for tuple A. In this case M := A(A)v is a closed proper subspace of C^k that is invariant
for all Aj." A nonzero non-cyclic vector exists exactly when the matrices have a common invariant
subspace other than `0` and `C^k`; that is the form used here (`IsReducible`). For Hermitian
matrices the orthogonal complement of a common invariant subspace is again invariant, so this is
also the "unitary equivalent to a direct sum" of M. Stessin, arXiv:2603.09915v1, Abstract.

Sizes decided in the sources we read: the conjecture holds for `k ≤ 5` (Shapiro, as reported in
`[SY]`) and fails for `k = 6` and every `k = 3r` (Waterhouse, `[SY]` Example 9.2), for `k = 8`
(Laffey, as reported in `[SY]`) and for every even `k ≥ 8` (B. Lawrence, arXiv:1707.06748v3,
Section 4). The smallest size that no source we read decides is `k = 7`.

`Statement` is the negative answer at `k = 7`: there are Hermitian `A₁, A₂ ∈ M₇(ℂ)` such that
`det(z₀ I + z₁ A₁ + z₂ A₂) ∈ ℂ[z₀, z₁, z₂]` has a repeated factor and `A₁, A₂` have no common
invariant subspace other than `0` and `ℂ⁷`. `KippenhahnAt k` is Conjecture 9.1 at size `k`;
`statement_iff_not_kippenhahnAt` (file `Sanity.lean`) proves `Statement ↔ ¬ KippenhahnAt 7`.
The variables `z₀, z₁, z₂` are `X 0, X 1, X 2` of `MvPolynomial (Fin 3) ℂ`.
-/

set_option autoImplicit false

open Matrix MvPolynomial

namespace Kippenhahn7

/-- The characteristic polynomial of the pair `(A₁, A₂)` (`[SY]`, Definition 2.1):
`Q_A(z₀, z₁, z₂) = det(z₀ I + z₁ A₁ + z₂ A₂)`, a polynomial in `ℂ[z₀, z₁, z₂]`. -/
noncomputable def charPoly {k : ℕ} (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  Matrix.det ((X 0 : MvPolynomial (Fin 3) ℂ) •
      (1 : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 3) ℂ)) +
    (X 1 : MvPolynomial (Fin 3) ℂ) • A₁.map (C : ℂ →+* MvPolynomial (Fin 3) ℂ) +
    (X 2 : MvPolynomial (Fin 3) ℂ) • A₂.map (C : ℂ →+* MvPolynomial (Fin 3) ℂ))

/-- `Q` has a repeated factor in `ℂ[z₀, z₁, z₂]`: some non-unit `p` has `p ^ 2 ∣ Q`. In the
unique factorisation domain `ℂ[z₀, z₁, z₂]` this is "some irreducible factor occurs at least
twice", that is, `Q` is not squarefree. -/
def HasRepeatedFactor (Q : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin 3) ℂ, ¬ IsUnit p ∧ p ^ 2 ∣ Q

/-- `(A₁, A₂)` is reducible (`[SY]`, Section 5): the two matrices have a common invariant
subspace of `ℂᵏ` other than `0` and `ℂᵏ`. -/
def IsReducible {k : ℕ} (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∃ V : Submodule ℂ (Fin k → ℂ), V ≠ ⊥ ∧ V ≠ ⊤ ∧
    (∀ v ∈ V, A₁ *ᵥ v ∈ V) ∧ (∀ v ∈ V, A₂ *ᵥ v ∈ V)

/-- Kippenhahn's conjecture (`[SY]`, Conjecture 9.1) for Hermitian matrices of size `k`. -/
def KippenhahnAt (k : ℕ) : Prop :=
  ∀ A₁ A₂ : Matrix (Fin k) (Fin k) ℂ, A₁.IsHermitian → A₂.IsHermitian →
    HasRepeatedFactor (charPoly A₁ A₂) → IsReducible A₁ A₂

/-- The negative answer to Kippenhahn's conjecture at size `7`: an irreducible pair of Hermitian
`7 × 7` matrices whose characteristic polynomial has a repeated factor. -/
def Statement : Prop :=
  ∃ A₁ A₂ : Matrix (Fin 7) (Fin 7) ℂ, A₁.IsHermitian ∧ A₂.IsHermitian ∧
    HasRepeatedFactor (charPoly A₁ A₂) ∧ ¬ IsReducible A₁ A₂

end Kippenhahn7
