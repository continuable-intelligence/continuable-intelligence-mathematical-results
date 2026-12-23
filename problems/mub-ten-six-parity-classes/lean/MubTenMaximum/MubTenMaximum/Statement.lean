import Mathlib

set_option autoImplicit false

/-!
# The maximum number `N(10)` of mutually unbiased bases in `ℂ^10`

Yang, Liu, Li and Deng (arXiv:2611.21188v2, Sec. 1): "Let N (d) denote the maximal size of a
set of MUBs in Cd . [...] Dimension ten is now the smallest dimension in which N (d) is unknown:
3 ≤ N (10) ≤ 11." McNulty and Weigert (arXiv:2410.23997v2, Sec. 10.3): "For even dimensions such
as d = 2 × p with p an odd prime, Thm. 6.1 yields only three MU bases, even when the dimension d is
arbitrarily large." (Problem 10.7: "Can one improve the lower bound provided in Thm. 6.1, to find
larger sets of MU bases in composite dimensions?")

Conventions, as in the source: an orthonormal basis of `ℂ^d` is a unitary matrix, its columns being
the basis vectors; two bases `U`, `V` are mutually unbiased when every entry of `Uᴴ V` has squared
modulus `1/d` (`Unbiased`), i.e. `|⟨u_i, v_j⟩|² = 1/d`.

`Statement` is `N(10) = 3`: `IsGreatest S 3` with `S` the set of sizes `m` of families
`B : Fin m → Matrix (Fin 10) (Fin 10) ℂ` of unitary matrices that are pairwise mutually unbiased.
* (A) three MUBs exist: `3 ∈ S` (left component of `IsGreatest`).
* (B) no four MUBs exist: `3 ∈ upperBounds S` (right component).
Its negation is a family of four mutually unbiased bases of `ℂ^10`.
-/

namespace MubTenMaximum

open Matrix

/-- Two bases (unitary matrices, columns the basis vectors) of `ℂ^d` are mutually unbiased: every
entry of `Uᴴ V` has squared modulus `1/d`. -/
def Unbiased {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin d, ‖(U.conjTranspose * V) i j‖ ^ 2 = (d : ℝ)⁻¹

/-- The maximum number of mutually unbiased bases in `ℂ^10` is `3`: a family of `m` pairwise
mutually unbiased bases (unitary matrices, columns the basis vectors) of `ℂ^10` exists for `m = 3`,
and for no `m > 3`. -/
def Statement : Prop :=
  IsGreatest {m : ℕ | ∃ B : Fin m → Matrix (Fin 10) (Fin 10) ℂ,
    (∀ i, B i ∈ unitaryGroup (Fin 10) ℂ) ∧ ∀ i j, i ≠ j → Unbiased (B i) (B j)} 3

end MubTenMaximum
