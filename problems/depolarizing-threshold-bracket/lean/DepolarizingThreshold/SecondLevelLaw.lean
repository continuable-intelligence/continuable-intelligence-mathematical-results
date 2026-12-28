import DepolarizingThreshold.SecondLevelFrame

/-! The second-level law of the Schwarz test of `m` uses of `D_{47/200}`, for every `m`.

Per site, the fourteen labels `l = (j, r, c)` of the commutant `M₂ ⊕ M₃ ⊕ M₁` are pairs of six
states `(j, r)` (`rowState`, `colState`); the basis matrices factor as `12 · basis_l =
Σ_o T_(row l)(o, ·) T_(col l)(o, ·)` with the intertwiners `T = 24 T_(j, r)` (`interP`, `interB`;
`gram_basisP`, `gram_basisB`), and the pair Gram matrix of two states of different spin is zero
(`pairGram_interP_zero`). So a Gram family of weights `Σ_k ω_k v_k(row f) v_k(col f)`, `ω_k ≥ 0`,
has a nonnegative form (`gramWeight_form_nonneg`). Frame B is the transposition of the matrix
indices `(y, w)` between row and column (`form_mixPoint`: the form at `x ⊗ x ⊗ conj L` of the
transposed matrices is the form at `x ⊗ x ⊗ L`), and `8100 · Γ(basisB g) = Σ_f gammaB f g basisP f`
(`gammaB_transpose`, `frameFormB_gamma`). The swap of the two input copies has parity
`stateParity` on the states (`interP_swap`), and `x ⊗ x ⊗ conj L` is swap-invariant, so a string
with an odd row or column has form zero (`frameForm_eq_zero_of_odd`). Hence an identity
`frameWeight f = P f + Σ_g Q g ∏ gammaB (f i) (g i)` on the even-even strings, with `P` and `Q`
Gram families of frames P and B, gives the Schwarz test (`schwarzTest_of_secondLevel`).

Tactic marks: `decide +kernel` 10 uses, each on one fixed site table (at most `36 · 256` entries
of `16` terms); `fin_cases`: none; `omega` 2 uses (`swapIndex`, `mixIndex`, the index bound).
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

section Tables

/-- The row state `(j, r)` of a label `(j, r, c)`; the six states in the order
`(0,0), (0,1), (1,0), (1,1), (1,2), (2,0)`. -/
def rowState : Fin 14 → Fin 6 := ![0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5]

/-- The column state `(j, c)` of a label `(j, r, c)`. -/
def colState : Fin 14 → Fin 6 := ![0, 1, 0, 1, 2, 3, 4, 2, 3, 4, 2, 3, 4, 5]

/-- The parity of a state under the swap of the two input copies: `-1` on their singlet. -/
def stateParity : Fin 6 → ℤ := ![-1, 1, -1, 1, 1, 1]

/-- The intertwiners `24 T_(j, r)` of frame P (fixed table, rows `o`, columns site indices). -/
def interP : Fin 6 → Fin 16 → Fin 16 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, 6, -6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, 6, -6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, -6, 6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, -6, 6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, -18, 0, 0, 9, 0, 0, -9, 9, 0, 0, -9, 0, 0, 18, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, -18, 0, 0, 9, 0, 0, -9, 9, 0, 0, -9, 0, 0, 18, 0],
     ![0, 18, 0, 0, -9, 0, 0, 9, -9, 0, 0, 9, 0, 0, -18, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 18, 0, 0, -9, 0, 0, 9, -9, 0, 0, 9, 0, 0, -18, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, -6, -6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 12, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 12, 0, 0, 0, -12, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, 6, 6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, 6, 6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, -12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 12, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, -6, -6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 9, 0, 0, 9, 9, 0, 0, 9, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 18],
     ![-18, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -9, 0, 0, -9, -9, 0, 0, -9, 0, 0, 0, 0],
     ![0, 0, 0, 0, -9, 0, 0, -9, -9, 0, 0, -9, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, -18],
     ![18, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 9, 0, 0, 9, 9, 0, 0, 9, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, 0],
     ![0, 0, 0, 0, 0, -30, 0, 0, 0, -30, 0, 0, 30, 0, 0, -30],
     ![30, 0, 0, -30, 0, 0, 30, 0, 0, 0, 30, 0, 0, 0, 0, 0],
     ![0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0],
     ![0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0],
     ![0, 0, 0, 0, 0, 30, 0, 0, 0, 30, 0, 0, -30, 0, 0, 30],
     ![-30, 0, 0, 30, 0, 0, -30, 0, 0, 0, -30, 0, 0, 0, 0, 0],
     ![0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![6, 0, 0, -6, 0, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, 0],
     ![0, 4, 0, 0, 4, 0, 0, -4, 4, 0, 0, -4, 0, 0, -4, 0],
     ![0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-6, 0, 0, 6, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0],
     ![0, 4, 0, 0, 4, 0, 0, -4, 4, 0, 0, -4, 0, 0, -4, 0],
     ![0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 6, 0, 0, -6],
     ![-6, 0, 0, 6, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0],
     ![0, -4, 0, 0, -4, 0, 0, 4, -4, 0, 0, 4, 0, 0, 4, 0],
     ![0, 4, 0, 0, 4, 0, 0, -4, 4, 0, 0, -4, 0, 0, -4, 0],
     ![0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 6, 0, 0, -6],
     ![-6, 0, 0, 6, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0],
     ![0, -4, 0, 0, -4, 0, 0, 4, -4, 0, 0, 4, 0, 0, 4, 0],
     ![0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 6, 0, 0, -6],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0],
     ![0, -4, 0, 0, -4, 0, 0, 4, -4, 0, 0, 4, 0, 0, 4, 0],
     ![0, 0, 0, 0, 0, -6, 0, 0, 0, -6, 0, 0, -6, 0, 0, 6]]]

/-- The intertwiners `24 T_(j, r)` of frame B (fixed table). -/
def interB : Fin 6 → Fin 16 → Fin 16 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, 6, -6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, 6, -6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, -6, 6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, -6, 6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 18, 0, -9, 0, 0, 9, -9, 0, 0, 9, 0, -18, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 18, 0, -9, 0, 0, 9, -9, 0, 0, 9, 0, -18, 0, 0],
     ![0, 0, -18, 0, 9, 0, 0, -9, 9, 0, 0, -9, 0, 18, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -18, 0, 9, 0, 0, -9, 9, 0, 0, -9, 0, 18, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, -6, -6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 12, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 12, 0, 0, 0, -12, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, 6, 6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, -6, 0, 0, 6, 6, 0, 0, -6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, -12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 12, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 6, 0, 0, -6, -6, 0, 0, 6, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -9, 0, 0, -9, -9, 0, 0, -9, 0, 0, 0, 0],
     ![18, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, -18],
     ![0, 0, 0, 0, 9, 0, 0, 9, 9, 0, 0, 9, 0, 0, 0, 0],
     ![0, 0, 0, 0, 9, 0, 0, 9, 9, 0, 0, 9, 0, 0, 0, 0],
     ![-18, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 18],
     ![0, 0, 0, 0, -9, 0, 0, -9, -9, 0, 0, -9, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0],
     ![30, 0, 0, -30, 0, 30, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -30, 0, 0, 0, -30, 0, 30, 0, 0, -30],
     ![0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0],
     ![0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0],
     ![-30, 0, 0, 30, 0, -30, 0, 0, 0, -30, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 30, 0, -30, 0, 0, 30],
     ![0, 0, -30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![6, 0, 0, -6, 0, -6, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0],
     ![0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 4, 0, 4, 0, 0, -4, 4, 0, 0, -4, 0, -4, 0, 0],
     ![-6, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
     ![0, 0, 4, 0, 4, 0, 0, -4, 4, 0, 0, -4, 0, -4, 0, 0],
     ![-6, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, -6],
     ![0, 0, -4, 0, -4, 0, 0, 4, -4, 0, 0, 4, 0, 4, 0, 0],
     ![0, 0, 4, 0, 4, 0, 0, -4, 4, 0, 0, -4, 0, -4, 0, 0],
     ![-6, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, -6],
     ![0, 0, -4, 0, -4, 0, 0, 4, -4, 0, 0, 4, 0, 4, 0, 0],
     ![0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, -6],
     ![0, 0, -4, 0, -4, 0, 0, 4, -4, 0, 0, 4, 0, 4, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0],
     ![0, 0, 0, 0, 0, 0, -6, 0, 0, 0, -6, 0, -6, 0, 0, 6]]]

/-- The fourteen basis matrices of frame B, times `48` (fixed table). -/
def basisB : Fin 14 → Fin 16 → Fin 16 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 12, 0, 0, 12, -12, 0, 0, -12, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 12, 0, 0, 12, -12, 0, 0, -12, 0, 0, 0, 0],
     ![0, 0, 0, 0, -12, 0, 0, -12, 12, 0, 0, 12, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -12, 0, 0, -12, 12, 0, 0, 12, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 36, 0, -18, 0, 0, 18, -18, 0, 0, 18, 0, -36, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 36, 0, -18, 0, 0, 18, -18, 0, 0, 18, 0, -36, 0, 0],
     ![0, 0, -36, 0, 18, 0, 0, -18, 18, 0, 0, -18, 0, 36, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -36, 0, 18, 0, 0, -18, 18, 0, 0, -18, 0, 36, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 36, 0, 0, 36, -36, 0, 0, -36, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -18, 0, 0, -18, 18, 0, 0, 18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 18, 0, 0, 18, -18, 0, 0, -18, 0, 0, 0, 0],
     ![0, 0, 0, 0, -18, 0, 0, -18, 18, 0, 0, 18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 18, 0, 0, 18, -18, 0, 0, -18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -36, 0, 0, -36, 36, 0, 0, 36, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 108, 0, -54, 0, 0, 54, -54, 0, 0, 54, 0, -108, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -54, 0, 27, 0, 0, -27, 27, 0, 0, -27, 0, 54, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 54, 0, -27, 0, 0, 27, -27, 0, 0, 27, 0, -54, 0, 0],
     ![0, 0, -54, 0, 27, 0, 0, -27, 27, 0, 0, -27, 0, 54, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 54, 0, -27, 0, 0, 27, -27, 0, 0, 27, 0, -54, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -108, 0, 54, 0, 0, -54, 54, 0, 0, -54, 0, 108, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 12, 0, 0, -12, -12, 0, 0, 12, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 24, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 24, 0, 0, 0, -24, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -12, 0, 0, 12, 12, 0, 0, -12, 0, 0, 0, 0],
     ![0, 0, 0, 0, -12, 0, 0, 12, 12, 0, 0, -12, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, -24, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 24, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 12, 0, 0, -12, -12, 0, 0, 12, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -18, 0, 0, -18, -18, 0, 0, -18, 0, 0, 0, 0],
     ![36, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, -36],
     ![0, 0, 0, 0, 18, 0, 0, 18, 18, 0, 0, 18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 18, 0, 0, 18, 18, 0, 0, 18, 0, 0, 0, 0],
     ![-36, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 36],
     ![0, 0, 0, 0, -18, 0, 0, -18, -18, 0, 0, -18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60, 0, 0],
     ![60, 0, 0, -60, 0, 60, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -60, 0, 0, 0, -60, 0, 60, 0, 0, -60],
     ![0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
     ![0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
     ![-60, 0, 0, 60, 0, -60, 0, 0, 0, -60, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 60, 0, -60, 0, 0, 60],
     ![0, 0, -60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -60, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 36, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 36, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -18, 0, 0, 18, 18, 0, 0, -18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -18, 0, 0, 18, 18, 0, 0, -18, 0, 0, 0, 0],
     ![0, 0, 0, 0, -18, 0, 0, 18, 18, 0, 0, -18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -18, 0, 0, 18, 18, 0, 0, -18, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 36, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 36, 0, 0, 0, 0, 0]],
    ![![54, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![54, 0, 0, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
     ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 27, 0, 0, 27, 27, 0, 0, 27, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 54],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, 0, 0, 54]],
    ![![90, 0, 0, -90, 0, 90, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![90, 0, 0, -90, 0, 90, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0],
     ![0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0],
     ![0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0],
     ![0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 90, 0, -90, 0, 0, 90],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 90, 0, -90, 0, 0, 90]],
    ![![0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -60, 0, 0, 60, 60, 0, 0, -60, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 60, 0, 0, 0, -60, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, -60, 0, 0, 60, 60, 0, 0, -60, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -60, 0, 0, 0, 60, 0, 0, 0, 0, 0]],
    ![![90, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 90, 0, 0, 90, 90, 0, 0, 90, 0, 0, 0, 0],
     ![-90, 0, 0, -90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![90, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 90],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![90, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 90],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -90, 0, 0, -90],
     ![0, 0, 0, 0, 90, 0, 0, 90, 90, 0, 0, 90, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 90]],
    ![![150, 0, 0, -150, 0, 150, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 300, 0, 0],
     ![-150, 0, 0, 150, 0, -150, 0, 0, 0, -150, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![150, 0, 0, -150, 0, 150, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, -150, 0, 0, 150],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![150, 0, 0, -150, 0, 150, 0, 0, 0, 150, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, -150, 0, 0, 150],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -150, 0, 0, 0, -150, 0, 150, 0, 0, -150],
     ![0, 0, 300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 300, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 150, 0, -150, 0, 0, 150]],
    ![![12, 0, 0, -12, 0, -12, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0],
     ![0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 8, 0, 8, 0, 0, -8, 8, 0, 0, -8, 0, -8, 0, 0],
     ![-12, 0, 0, 12, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0],
     ![0, 0, 8, 0, 8, 0, 0, -8, 8, 0, 0, -8, 0, -8, 0, 0],
     ![-12, 0, 0, 12, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 12, 0, 0, -12],
     ![0, 0, -8, 0, -8, 0, 0, 8, -8, 0, 0, 8, 0, 8, 0, 0],
     ![0, 0, 8, 0, 8, 0, 0, -8, 8, 0, 0, -8, 0, -8, 0, 0],
     ![-12, 0, 0, 12, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 12, 0, 0, -12],
     ![0, 0, -8, 0, -8, 0, 0, 8, -8, 0, 0, 8, 0, 8, 0, 0],
     ![0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 12, 0, 0, -12],
     ![0, 0, -8, 0, -8, 0, 0, 8, -8, 0, 0, 8, 0, 8, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0],
     ![0, 0, 0, 0, 0, 0, -12, 0, 0, 0, -12, 0, -12, 0, 0, 12]]]

/-- The transfer of frame B to frame P, times `8100`: `gammaB f g` (fixed table). -/
def gammaB : Fin 14 → Fin 14 → ℤ :=
  ![![8100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -8100, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -8100, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2700, 0, 0, 0, 0, 0, 0, 0, 0, -15000, 2000],
    ![0, 0, 0, 0, 8100, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -8100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, -8100, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -8100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 8100, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8100, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8100, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -8100, 0, 0, 0, 0],
    ![0, 0, 0, -1458, 0, 0, 0, 0, 0, 0, 0, 0, 4050, 540],
    ![0, 0, 0, 18225, 0, 0, 0, 0, 0, 0, 0, 0, 50625, 1350]]

/-- The Gram matrix of two states: `Σ_o T_p(o, s) T_q(o, t)`. -/
def pairGram (inter : Fin 6 → Fin 16 → Fin 16 → ℤ) (p q : Fin 6) (s t : Fin 16) : ℤ :=
  ∑ o, inter p o s * inter q o t

/-- The index of the swap of the two input copies: `8 a + 4 a' + r ↦ 8 a' + 4 a + r`. -/
def swapIndex (s : Fin 16) : Fin 16 :=
  ⟨8 * (s.val / 4 % 2) + 4 * (s.val / 8) + s.val % 4, by omega⟩

/-- The index with the input part of `s` and the matrix part of `t`. -/
def mixIndex (s t : Fin 16) : Fin 16 :=
  ⟨4 * (s.val / 4) + t.val % 4, by omega⟩

/-- The Gram law of frame P (fixed table). -/
theorem gram_basisP :
    ∀ l s t, 12 * basisP l s t = pairGram interP (rowState l) (colState l) s t := by
  decide +kernel

/-- The Gram law of frame B (fixed table). -/
theorem gram_basisB :
    ∀ l s t, 12 * basisB l s t = pairGram interB (rowState l) (colState l) s t := by
  decide +kernel

/-- Two states of frame P that form no label have zero pair Gram matrix (fixed table). -/
theorem pairGram_interP_zero : ∀ p q s t,
    (∃ l, rowState l = p ∧ colState l = q) ∨ pairGram interP p q s t = 0 := by
  decide +kernel

/-- Two states of frame B that form no label have zero pair Gram matrix (fixed table). -/
theorem pairGram_interB_zero : ∀ p q s t,
    (∃ l, rowState l = p ∧ colState l = q) ∨ pairGram interB p q s t = 0 := by
  decide +kernel

/-- The transposition of the matrix indices sends frame B into frame P (fixed table). -/
theorem gammaB_transpose : ∀ g s t,
    8100 * basisB g (mixIndex s t) (mixIndex t s) = ∑ f, gammaB f g * basisP f s t := by
  decide +kernel

/-- The swap of the two input copies acts on each intertwiner of frame P by its parity. -/
theorem interP_swap : ∀ p o s, interP p o (swapIndex s) = stateParity p * interP p o s := by
  decide +kernel

theorem stateParity_mul_self : ∀ p, stateParity p * stateParity p = 1 := by
  decide +kernel

theorem state_pair_injective : Function.Injective fun l => (rowState l, colState l) := by
  decide +kernel

end Tables

section Points

/-- The swap of the two input copies at a site point `(a', a, y, w)`. -/
def swapPoint (σ : Fin 2 × SitePoint) : Fin 2 × SitePoint := (σ.2.1, σ.1, σ.2.2.1, σ.2.2.2)

/-- The point with the input part of `σ` and the matrix part of `τ`. -/
def mixPoint (σ τ : Fin 2 × SitePoint) : Fin 2 × SitePoint := (σ.1, σ.2.1, τ.2.2.1, τ.2.2.2)

theorem pointIndex_swapPoint : ∀ σ, pointIndex (swapPoint σ) = swapIndex (pointIndex σ) := by
  decide +kernel

theorem pointIndex_mixPoint : ∀ σ τ,
    pointIndex (mixPoint σ τ) = mixIndex (pointIndex σ) (pointIndex τ) := by
  decide +kernel

end Points

section Gram

/-- The form of the basis string `f` of a frame with basis table `basis` at `z`. -/
noncomputable def frameForm {m : ℕ} (basis : Fin 14 → Fin 16 → Fin 16 → ℤ) (f : Fin m → Fin 14)
    (z : (Fin m → Fin 2 × SitePoint) → ℂ) : ℂ :=
  star z ⬝ᵥ (sitePow (fun i σ τ => (basis (f i) (pointIndex σ) (pointIndex τ) : ℂ)) *ᵥ z)

theorem stringForm_eq_frameForm {m : ℕ} (f : Fin m → Fin 14)
    (z : (Fin m → Fin 2 × SitePoint) → ℂ) : stringForm f z = frameForm basisP f z :=
  rfl

/-- The vector `(⊗_i T_(ρ i)) z` of a state string. -/
noncomputable def stateVec {m : ℕ} (inter : Fin 6 → Fin 16 → Fin 16 → ℤ) (ρ : Fin m → Fin 6)
    (z : (Fin m → Fin 2 × SitePoint) → ℂ) : (Fin m → Fin 16) → ℂ :=
  sitePow (fun i o σ => (inter (ρ i) o (pointIndex σ) : ℂ)) *ᵥ z

theorem sitePow_eq_zero {m : ℕ} {α β : Type*} (M : Fin m → α → β → ℂ) (i : Fin m)
    (h : ∀ σ τ, M i σ τ = 0) : sitePow M = 0 := by
  ext s t
  simp only [sitePow, of_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h _ _)

theorem sitePow_const_mul {m : ℕ} {α β : Type*} (c : ℂ) (M : Fin m → α → β → ℂ) :
    sitePow (fun i σ τ => c * M i σ τ) = c ^ m • sitePow M := by
  ext s t
  simp only [sitePow, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem stateVec_dot {m : ℕ} (inter : Fin 6 → Fin 16 → Fin 16 → ℤ) (ρ κ : Fin m → Fin 6)
    (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    star (stateVec inter ρ z) ⬝ᵥ stateVec inter κ z =
      star z ⬝ᵥ (sitePow (fun i σ τ =>
        (pairGram inter (ρ i) (κ i) (pointIndex σ) (pointIndex τ) : ℂ)) *ᵥ z) := by
  rw [stateVec, stateVec, star_mulVec_dot_mulVec, sitePow_conjTranspose_mul]
  simp only [pairGram, star_intCast, Int.cast_sum, Int.cast_mul]

/-- A string form of a frame is the pairing of its row and column state vectors. -/
theorem frameForm_eq_dot {m : ℕ} (basis : Fin 14 → Fin 16 → Fin 16 → ℤ)
    (inter : Fin 6 → Fin 16 → Fin 16 → ℤ)
    (hgram : ∀ l s t, 12 * basis l s t = pairGram inter (rowState l) (colState l) s t)
    (f : Fin m → Fin 14) (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    (12 : ℂ) ^ m * frameForm basis f z =
      star (stateVec inter (fun i => rowState (f i)) z) ⬝ᵥ
        stateVec inter (fun i => colState (f i)) z := by
  have h : (fun i σ τ =>
      (pairGram inter (rowState (f i)) (colState (f i)) (pointIndex σ) (pointIndex τ) : ℂ)) =
      fun i σ τ => (12 : ℂ) * (basis (f i) (pointIndex σ) (pointIndex τ) : ℂ) := by
    funext i σ τ
    rw [← hgram]
    push_cast
    ring
  rw [stateVec_dot, h, sitePow_const_mul, smul_mulVec, dotProduct_smul, smul_eq_mul, frameForm]

/-- A sum over strings of pairs as a double sum over the two coordinate strings. -/
theorem sum_arrowProd {m : ℕ} {α β : Type*} [Fintype α] [Fintype β] (h : (Fin m → α × β) → ℂ) :
    ∑ p, h p = ∑ a : Fin m → α, ∑ b : Fin m → β, h fun i => (a i, b i) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

/-- A sum over strings that vanishes off the image of an injective site map is a sum over the
strings of its domain. -/
theorem sum_arrow_injective {m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → κ) (he : Function.Injective e) (G : (Fin m → κ) → ℂ)
    (hG : ∀ p : Fin m → κ, (∃ i, ∀ l, e l ≠ p i) → G p = 0) :
    ∑ p, G p = ∑ f : Fin m → ι, G fun i => e (f i) := by
  classical
  have key : ∑ p ∈ (Finset.univ : Finset (Fin m → ι)).image (fun f i => e (f i)), G p =
      ∑ f : Fin m → ι, G fun i => e (f i) :=
    Finset.sum_image (by
      intro a _ b _ h
      exact funext fun i => he (congrFun h i))
  rw [← key]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hG p ?_).symm
  by_contra hne
  simp only [not_exists, not_forall, ne_eq, not_not] at hne
  choose f hf using hne
  exact hp (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, funext hf⟩)

/-- One square of a frame has a nonnegative form. -/
theorem gram_form_nonneg {m : ℕ} (basis : Fin 14 → Fin 16 → Fin 16 → ℤ)
    (inter : Fin 6 → Fin 16 → Fin 16 → ℤ)
    (hgram : ∀ l s t, 12 * basis l s t = pairGram inter (rowState l) (colState l) s t)
    (hzero : ∀ p q s t, (∃ l, rowState l = p ∧ colState l = q) ∨ pairGram inter p q s t = 0)
    (v : (Fin m → Fin 6) → ℝ) (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    0 ≤ ∑ f : Fin m → Fin 14,
      ((v (fun i => rowState (f i)) * v (fun i => colState (f i)) : ℝ) : ℂ) *
        frameForm basis f z := by
  set W : (Fin m → Fin 16) → ℂ := ∑ ρ, (v ρ : ℂ) • stateVec inter ρ z with hW
  let G : (Fin m → Fin 6 × Fin 6) → ℂ := fun p =>
    ((v (fun i => (p i).1) * v (fun i => (p i).2) : ℝ) : ℂ) *
      (star (stateVec inter (fun i => (p i).1) z) ⬝ᵥ stateVec inter (fun i => (p i).2) z)
  have hG : ∀ p : Fin m → Fin 6 × Fin 6,
      (∃ i, ∀ l, (fun l => (rowState l, colState l)) l ≠ p i) → G p = 0 := by
    rintro p ⟨i, hi⟩
    have hz : ∀ s t, pairGram inter (p i).1 (p i).2 s t = 0 := fun s t =>
      (hzero (p i).1 (p i).2 s t).resolve_left fun ⟨l, h1, h2⟩ => hi l (Prod.ext h1 h2)
    simp only [G, stateVec_dot]
    rw [sitePow_eq_zero _ i fun σ τ => by simp [hz], zero_mulVec, dotProduct_zero, mul_zero]
  have hsq : star W ⬝ᵥ W = ∑ p, G p := by
    rw [sum_arrowProd]
    simp only [hW, G, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun κ _ => ?_
    push_cast
    ring
  have h12 : (12 : ℂ) ^ m * ∑ f : Fin m → Fin 14,
      ((v (fun i => rowState (f i)) * v (fun i => colState (f i)) : ℝ) : ℂ) * frameForm basis f z =
      star W ⬝ᵥ W := by
    rw [hsq, sum_arrow_injective _ state_pair_injective G hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [G]
    rw [← frameForm_eq_dot basis inter hgram]
    ring
  have hc : ∑ f : Fin m → Fin 14,
      ((v (fun i => rowState (f i)) * v (fun i => colState (f i)) : ℝ) : ℂ) * frameForm basis f z =
      (((12 : ℝ) ^ m)⁻¹ : ℝ) * ((12 : ℂ) ^ m * ∑ f : Fin m → Fin 14,
        ((v (fun i => rowState (f i)) * v (fun i => colState (f i)) : ℝ) : ℂ) *
          frameForm basis f z) := by
    push_cast
    field_simp
  rw [hc, h12]
  exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (dotProduct_star_self_nonneg W)

/-- The weights of a Gram family: `Σ_k ω_k v_k(row f) v_k(col f)`. -/
noncomputable def gramWeight {m : ℕ} {K : Type*} [Fintype K] (ω : K → ℝ)
    (v : K → (Fin m → Fin 6) → ℝ) (f : Fin m → Fin 14) : ℝ :=
  ∑ k, ω k * (v k (fun i => rowState (f i)) * v k (fun i => colState (f i)))

/-- A Gram family with nonnegative weights has a nonnegative form. -/
theorem gramWeight_form_nonneg {m : ℕ} {K : Type*} [Fintype K] (ω : K → ℝ)
    (v : K → (Fin m → Fin 6) → ℝ) (hω : ∀ k, 0 ≤ ω k) (basis : Fin 14 → Fin 16 → Fin 16 → ℤ)
    (inter : Fin 6 → Fin 16 → Fin 16 → ℤ)
    (hgram : ∀ l s t, 12 * basis l s t = pairGram inter (rowState l) (colState l) s t)
    (hzero : ∀ p q s t, (∃ l, rowState l = p ∧ colState l = q) ∨ pairGram inter p q s t = 0)
    (z : (Fin m → Fin 2 × SitePoint) → ℂ) :
    0 ≤ ∑ f : Fin m → Fin 14, (gramWeight ω v f : ℂ) * frameForm basis f z := by
  have h : ∑ f : Fin m → Fin 14, (gramWeight ω v f : ℂ) * frameForm basis f z =
      ∑ k, (ω k : ℂ) * ∑ f : Fin m → Fin 14,
        ((v k (fun i => rowState (f i)) * v k (fun i => colState (f i)) : ℝ) : ℂ) *
          frameForm basis f z := by
    simp only [gramWeight, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => ?_
    push_cast
    ring
  rw [h]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (Complex.zero_le_real.mpr (hω k)) (gram_form_nonneg basis inter hgram hzero (v k) z)

end Gram

section Transpose

/-- The vector `x ⊗ (x ⊗ L)` of frame B on `m` sites. -/
noncomputable def secondLevelVecB {m : ℕ} (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) : (Fin m → Fin 2 × SitePoint) → ℂ :=
  fun s => x (fun i => (s i).1) *
    (x (fun i => (s i).2.1) * L (fun i => (s i).2.2.1) (fun i => (s i).2.2.2))

/-- The exchange of the matrix parts of two strings. -/
def mixEquiv (m : ℕ) : Equiv.Perm ((Fin m → Fin 2 × SitePoint) × (Fin m → Fin 2 × SitePoint)) :=
  Function.Involutive.toPerm
    (fun p => (fun i => mixPoint (p.1 i) (p.2 i), fun i => mixPoint (p.2 i) (p.1 i))) fun _ => rfl

/-- The form at `x ⊗ x ⊗ conj L` of the matrices transposed in their matrix indices is the form at
`x ⊗ x ⊗ L`. -/
theorem form_mixPoint {m : ℕ} (M : Fin m → (Fin 2 × SitePoint) → (Fin 2 × SitePoint) → ℂ)
    (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    star (secondLevelVec x L) ⬝ᵥ
        (sitePow (fun i σ τ => M i (mixPoint σ τ) (mixPoint τ σ)) *ᵥ secondLevelVec x L) =
      star (secondLevelVecB x L) ⬝ᵥ (sitePow M *ᵥ secondLevelVecB x L) := by
  simp only [dotProduct, mulVec, sitePow, of_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (mixEquiv m) _ _ fun p => ?_
  simp only [mixEquiv, Function.Involutive.coe_toPerm, mixPoint, secondLevelVec, secondLevelVecB,
    pairVec, liftConjPow, Pi.star_apply, star_mul', star_star]
  ring

/-- The forms of frame B at `x ⊗ x ⊗ L` in the forms of frame P at `x ⊗ x ⊗ conj L`. -/
theorem frameFormB_gamma {m : ℕ} (g : Fin m → Fin 14) (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    (8100 : ℂ) ^ m * frameForm basisB g (secondLevelVecB x L) =
      ∑ f : Fin m → Fin 14,
        (∏ i, (gammaB (f i) (g i) : ℂ)) * frameForm basisP f (secondLevelVec x L) := by
  have hM : ∀ (i : Fin m) (σ τ : Fin 2 × SitePoint),
      (8100 : ℂ) * (basisB (g i) (pointIndex (mixPoint σ τ)) (pointIndex (mixPoint τ σ)) : ℂ) =
        ∑ f, (gammaB f (g i) : ℂ) * (basisP f (pointIndex σ) (pointIndex τ) : ℂ) := by
    intro i σ τ
    rw [pointIndex_mixPoint, pointIndex_mixPoint]
    exact_mod_cast gammaB_transpose (g i) (pointIndex σ) (pointIndex τ)
  have e := formPow_expand (8100 : ℂ)
    (fun i σ τ => (basisB (g i) (pointIndex (mixPoint σ τ)) (pointIndex (mixPoint τ σ)) : ℂ))
    (fun i f => (gammaB f (g i) : ℂ)) (fun f σ τ => (basisP f (pointIndex σ) (pointIndex τ) : ℂ))
    hM (secondLevelVec x L)
  rw [form_mixPoint (fun i σ τ => (basisB (g i) (pointIndex σ) (pointIndex τ) : ℂ))] at e
  exact e

end Transpose

section Parity

/-- The swap of the two input copies on strings. -/
def swapEquiv (m : ℕ) : Equiv.Perm (Fin m → Fin 2 × SitePoint) :=
  Function.Involutive.toPerm (fun s i => swapPoint (s i)) fun _ => rfl

theorem secondLevelVec_swap {m : ℕ} (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (s : Fin m → Fin 2 × SitePoint) :
    secondLevelVec x L (fun i => swapPoint (s i)) = secondLevelVec x L s := by
  simp only [secondLevelVec, pairVec, liftConjPow, swapPoint]
  ring

/-- A state string of odd parity annihilates `x ⊗ x ⊗ conj L`. -/
theorem stateVec_eq_zero_of_odd {m : ℕ} (ρ : Fin m → Fin 6) (hρ : ∏ i, stateParity (ρ i) = -1)
    (x : (Fin m → Fin 2) → ℂ) (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    stateVec interP ρ (secondLevelVec x L) = 0 := by
  have hp : (∏ i, (stateParity (ρ i) : ℂ)) = -1 := by exact_mod_cast hρ
  funext o
  have key : ∀ s : Fin m → Fin 2 × SitePoint,
      (∏ i, (interP (ρ i) (o i) (pointIndex (s i)) : ℂ)) * secondLevelVec x L s =
        -((∏ i, (interP (ρ i) (o i) (pointIndex (swapPoint (s i))) : ℂ)) *
          secondLevelVec x L (fun i => swapPoint (s i))) := by
    intro s
    simp only [pointIndex_swapPoint, interP_swap, Int.cast_mul, Finset.prod_mul_distrib, hp,
      secondLevelVec_swap]
    ring
  have h := Fintype.sum_equiv (swapEquiv m)
    (fun s => (∏ i, (interP (ρ i) (o i) (pointIndex (s i)) : ℂ)) * secondLevelVec x L s)
    (fun s => -((∏ i, (interP (ρ i) (o i) (pointIndex (s i)) : ℂ)) * secondLevelVec x L s)) key
  rw [Finset.sum_neg_distrib] at h
  simp only [stateVec, mulVec, dotProduct, sitePow, of_apply, Pi.zero_apply]
  linear_combination h / 2

theorem prod_stateParity {m : ℕ} (ρ : Fin m → Fin 6) :
    ∏ i, stateParity (ρ i) = 1 ∨ ∏ i, stateParity (ρ i) = -1 := by
  apply mul_self_eq_one_iff.mp
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => stateParity_mul_self (ρ i)

/-- A label string with an odd row or column has form zero at `x ⊗ x ⊗ conj L`. -/
theorem frameForm_eq_zero_of_odd {m : ℕ} (f : Fin m → Fin 14) (x : (Fin m → Fin 2) → ℂ)
    (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (h : ∏ i, stateParity (rowState (f i)) = -1 ∨ ∏ i, stateParity (colState (f i)) = -1) :
    frameForm basisP f (secondLevelVec x L) = 0 := by
  have e := frameForm_eq_dot basisP interP gram_basisP f (secondLevelVec x L)
  have h12 : (12 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases h with h | h
  · rw [stateVec_eq_zero_of_odd (fun i => rowState (f i)) h, star_zero, zero_dotProduct] at e
    exact (mul_eq_zero.mp e).resolve_left h12
  · rw [stateVec_eq_zero_of_odd (fun i => colState (f i)) h, dotProduct_zero] at e
    exact (mul_eq_zero.mp e).resolve_left h12

end Parity

section Law

/-- The second-level law: an identity `frameWeight f = P f + Σ_g Q g ∏_i gammaB (f i) (g i)` on
the even-even label strings, with `P` a Gram family of frame P and `Q` a Gram family of frame B,
gives the Schwarz test of `m` uses of `D_{47/200}`. -/
theorem schwarzTest_of_secondLevel {m : ℕ} {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂]
    (ω₁ : K₁ → ℝ) (v₁ : K₁ → (Fin m → Fin 6) → ℝ) (ω₂ : K₂ → ℝ) (v₂ : K₂ → (Fin m → Fin 6) → ℝ)
    (hω₁ : ∀ k, 0 ≤ ω₁ k) (hω₂ : ∀ k, 0 ≤ ω₂ k)
    (hid : ∀ f : Fin m → Fin 14, ∏ i, stateParity (rowState (f i)) = 1 →
      ∏ i, stateParity (colState (f i)) = 1 →
      (frameWeight f : ℝ) = gramWeight ω₁ v₁ f +
        ∑ g : Fin m → Fin 14, gramWeight ω₂ v₂ g * ∏ i, (gammaB (f i) (g i) : ℝ)) :
    SchwarzTest (krausPow (depolarizing (47 / 200)) m) := by
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · have hterm : ∀ f : Fin m → Fin 14,
        (frameWeight f : ℂ) * frameForm basisP f (secondLevelVec x L) =
          ((gramWeight ω₁ v₁ f : ℂ) + ∑ g : Fin m → Fin 14,
            (gramWeight ω₂ v₂ g : ℂ) * ∏ i, (gammaB (f i) (g i) : ℂ)) *
              frameForm basisP f (secondLevelVec x L) := by
      intro f
      rcases prod_stateParity (fun i => rowState (f i)) with h1 | h1
      · rcases prod_stateParity (fun i => colState (f i)) with h2 | h2
        · have e := congrArg (fun r : ℝ => (r : ℂ)) (hid f h1 h2)
          push_cast at e
          rw [e]
        · rw [frameForm_eq_zero_of_odd f x L (Or.inr h2), mul_zero, mul_zero]
      · rw [frameForm_eq_zero_of_odd f x L (Or.inl h1), mul_zero, mul_zero]
    have hsplit : ∑ f : Fin m → Fin 14, (frameWeight f : ℂ) * stringForm f (secondLevelVec x L) =
        ∑ f : Fin m → Fin 14, (gramWeight ω₁ v₁ f : ℂ) * frameForm basisP f (secondLevelVec x L) +
          (8100 : ℂ) ^ m * ∑ g : Fin m → Fin 14,
            (gramWeight ω₂ v₂ g : ℂ) * frameForm basisB g (secondLevelVecB x L) := by
      calc ∑ f : Fin m → Fin 14, (frameWeight f : ℂ) * stringForm f (secondLevelVec x L)
          = ∑ f : Fin m → Fin 14,
              ((gramWeight ω₁ v₁ f : ℂ) * frameForm basisP f (secondLevelVec x L) +
              ∑ g : Fin m → Fin 14, (gramWeight ω₂ v₂ g : ℂ) *
                ((∏ i, (gammaB (f i) (g i) : ℂ)) * frameForm basisP f (secondLevelVec x L))) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [stringForm_eq_frameForm, hterm f, add_mul, Finset.sum_mul]
            exact congrArg _ (Finset.sum_congr rfl fun g _ => by ring)
        _ = ∑ f : Fin m → Fin 14,
              (gramWeight ω₁ v₁ f : ℂ) * frameForm basisP f (secondLevelVec x L) +
              ∑ g : Fin m → Fin 14, ∑ f : Fin m → Fin 14, (gramWeight ω₂ v₂ g : ℂ) *
                ((∏ i, (gammaB (f i) (g i) : ℂ)) * frameForm basisP f (secondLevelVec x L)) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
        _ = _ := by
            rw [Finset.mul_sum]
            refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
            rw [← Finset.mul_sum, ← frameFormB_gamma]
            ring
    have h8 : (0 : ℂ) ≤ (8100 : ℂ) ^ m := by simp
    have hnn : 0 ≤ (48 * 10125000 : ℂ) ^ m * ((star x ⬝ᵥ x) *
        (star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (47 / 200)) m) (L * Lᴴ + Lᴴ * L) -
          (2 : ℂ) • (adjointMap (krausPow (depolarizing (47 / 200)) m) L *
            (adjointMap (krausPow (depolarizing (47 / 200)) m) L)ᴴ)) *ᵥ x))) := by
      rw [secondLevel_frame, hsplit]
      exact add_nonneg
        (gramWeight_form_nonneg ω₁ v₁ hω₁ basisP interP gram_basisP pairGram_interP_zero _)
        (mul_nonneg h8
          (gramWeight_form_nonneg ω₂ v₂ hω₂ basisB interB gram_basisB pairGram_interB_zero _))
    set F := star x ⬝ᵥ ((adjointMap (krausPow (depolarizing (47 / 200)) m) (L * Lᴴ + Lᴴ * L) -
      (2 : ℂ) • (adjointMap (krausPow (depolarizing (47 / 200)) m) L *
        (adjointMap (krausPow (depolarizing (47 / 200)) m) L)ᴴ)) *ᵥ x) with hF
    by_cases hx : x = 0
    · simp [hF, hx]
    · obtain ⟨r, hr⟩ : ∃ r : ℝ, star x ⬝ᵥ x = (r : ℂ) :=
        ⟨(star x ⬝ᵥ x).re, Complex.ext (by simp)
          (by simp [← (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).2])⟩
      have hr0 : 0 < r := by
        have h := dotProduct_star_self_pos_iff.mpr hx
        rw [hr] at h
        exact_mod_cast h
      rw [hr] at hnn
      have hc : F = (((48 * 10125000 : ℝ) ^ m * r)⁻¹ : ℝ) *
          ((48 * 10125000 : ℂ) ^ m * ((r : ℂ) * F)) := by
        have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        push_cast
        field_simp
      rw [hc]
      exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) hnn

end Law

end DepolarizingThreshold
