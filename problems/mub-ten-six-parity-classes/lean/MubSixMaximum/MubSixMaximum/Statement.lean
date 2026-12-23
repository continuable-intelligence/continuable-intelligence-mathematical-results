import Mathlib

set_option autoImplicit false

/-!
# The maximum number `N(6)` of mutually unbiased bases in `ℂ^6`

McNulty and Weigert (arXiv:2410.23997v2, Sec. 10.2), Problem 10.2: "Show that no set of four MU
bases exists when d = 6." Yang, Liu, Li and Deng (arXiv:2611.21188v2, Sec. 1): "In the autumn of
[...] 2026 several computer-assisted proofs of N (6) = 3 appeared". Those proofs are credited as
predecessors.

Conventions: an orthonormal basis of `ℂ^d` is a unitary matrix, its columns being the basis
vectors; two bases `U`, `V` are mutually unbiased when every entry of `Uᴴ V` has squared modulus
`1/d` (`Unbiased`).

`Statement` is `N(6) = 3`: `IsGreatest S 3` with `S` the set of sizes `m` of families
`B : Fin m → Matrix (Fin 6) (Fin 6) ℂ` of unitary matrices that are pairwise mutually unbiased.
* (A) three MUBs exist in `ℂ^6`: `3 ∈ S`;
* (B) no four MUBs exist in `ℂ^6`: `3 ∈ upperBounds S` (Problem 10.2).
-/

namespace MubSixMaximum

open Matrix

/-- Two bases (unitary matrices, columns the basis vectors) of `ℂ^d` are mutually unbiased: every
entry of `Uᴴ V` has squared modulus `1/d`. -/
def Unbiased {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ i j : Fin d, ‖(U.conjTranspose * V) i j‖ ^ 2 = (d : ℝ)⁻¹

/-- The maximum number of mutually unbiased bases in `ℂ^6` is `3`: a family of `m` pairwise
mutually unbiased bases (unitary matrices, columns the basis vectors) of `ℂ^6` exists for `m = 3`,
and for no `m > 3`. -/
def Statement : Prop :=
  IsGreatest {m : ℕ | ∃ B : Fin m → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i, B i ∈ unitaryGroup (Fin 6) ℂ) ∧ ∀ i j, i ≠ j → Unbiased (B i) (B j)} 3

end MubSixMaximum
