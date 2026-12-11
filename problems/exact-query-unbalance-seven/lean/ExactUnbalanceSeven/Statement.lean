import Mathlib

/-!
# The exact quantum query complexity of `EXACT^n_{k,k+7}`

The query model of arXiv:1608.02374v2: the query register has the basis `0, 1, …, n` (here
`Option (Fin n)`, with `none` for `0`), the workspace is any finite set, the oracle multiplies the
basis state `i` by `(-1)^{x_i}` and fixes `0`.
-/

set_option autoImplicit false

namespace ExactUnbalanceSeven

open Matrix

/-- Inputs: bit strings of length `n`. -/
abbrev Input (n : ℕ) := Fin n → Bool

/-- The phase of the oracle on a basis state of the query register. -/
def phase {n : ℕ} (x : Input n) : Option (Fin n) → ℂ
  | none => 1
  | some i => if x i then -1 else 1

/-- The state after `T` queries: `U_T O_x U_{T-1} ⋯ O_x U_0` applied to the basis state `start`. -/
noncomputable def finalState {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (U : ℕ → Matrix (Option (Fin n) × W) (Option (Fin n) × W) ℂ) (start : Option (Fin n) × W)
    (x : Input n) : ℕ → (Option (Fin n) × W → ℂ)
  | 0 => U 0 *ᵥ Pi.single start 1
  | T + 1 => U (T + 1) *ᵥ fun p => phase x p.1 * finalState U start x T p

/-- `f` is computed exactly with `T` queries: for a suitable finite workspace, unitaries that do not
depend on the input, a starting basis state and a labelling of the basis states by outputs, every
basis state with a nonzero final amplitude carries the correct output. -/
def ComputesExactly {n : ℕ} (f : Input n → Bool) (T : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (U : ℕ → Matrix (Option (Fin n) × W) (Option (Fin n) × W) ℂ) (start : Option (Fin n) × W)
    (output : Option (Fin n) × W → Bool),
    (∀ t, U t ∈ unitaryGroup (Option (Fin n) × W) ℂ) ∧
      ∀ (x : Input n) (p : Option (Fin n) × W), finalState U start x T p ≠ 0 → output p = f x

/-- The number of ones of an input. -/
def weight {n : ℕ} (x : Input n) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- `EXACT^n_{k,l}`: the input contains exactly `k` or exactly `l` ones. -/
def exactFn (n k l : ℕ) (x : Input n) : Bool := decide (weight x = k ∨ weight x = l)

/-- For `l - k = 7` the exact quantum query complexity of `EXACT^n_{k,l}` is
`max {n - k, l} - 1`. -/
def Statement : Prop :=
  ∀ n k : ℕ, k + 7 ≤ n →
    IsLeast {T | ComputesExactly (exactFn n k (k + 7)) T} (max (n - k) (k + 7) - 1)

end ExactUnbalanceSeven
