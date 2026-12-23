import Mathlib

/-!
# The exact quantum query complexity of `EXACT^n_{2,n-2}`

The query model of arXiv:1608.02374v2: the query register has the basis `0, 1, …, n` (here
`Option (Fin n)`, with `none` for `0`), the workspace is any finite set, the oracle multiplies the
basis state `i` by `(-1)^{x_i}` and fixes `0`.

Source (arXiv:1608.02374v2, Sec. 1): "Definition 1. Let EXACT^n_{k,l} for 0 ≤ k ≤ l ≤ n, be an
n-argument symmetric boolean function that returns 1 if and only if the input contains exactly k
ones or exactly l ones. [...] Let us denote by d the separation between l and k: d = l−k. [...]
Conjecture 1. If d ≥ 2, then Q_E(EXACT^n_{k,l}) = max {n − k, l} − 1."

This file states the instances `k = 2`, `l = n - 2` of Conjecture 1 for every `n ≥ 6`, that is,
one instance in every gap `d = l - k = n - 4 ≥ 2`; there `max {n - k, l} - 1 = n - 3`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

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

/-- For `k = 2` and `l = n - 2` (gap `d = n - 4 ≥ 2`) the exact quantum query complexity of
`EXACT^n_{k,l}` is `max {n - k, l} - 1 = n - 3`. -/
def Statement : Prop :=
  ∀ n : ℕ, 6 ≤ n → IsLeast {T | ComputesExactly (exactFn n 2 (n - 2)) T} (n - 3)

end ExactGapFamilyTwo
