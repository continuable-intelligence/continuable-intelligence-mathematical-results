import Mathlib

/-!
# The exact quantum query complexity of `EXACT^n_{k,l}` for every gap `d = l - k ≥ 2`

Source (Ambainis, Iraids, Nagaj, arXiv:1608.02374v2, Sec. 1): "Definition 1. Let EXACT^n_{k,l} for
0 ≤ k ≤ l ≤ n, be an n-argument symmetric boolean function that returns 1 if and only if the input
contains exactly k ones or exactly l ones. [...] Let us denote by d the separation between l and k:
d = l−k. [...] Conjecture 1. If d ≥ 2, then Q_E(EXACT^n_{k,l}) = max {n − k, l} − 1."

The query model of the source: the query register has the basis `0, 1, …, n` (here
`Option (Fin n)`, with `none` for `0`), the workspace is any finite set, the oracle multiplies the
basis state `i` by `(-1)^{x_i}` and fixes `0`. `ComputesExactly f T`: some algorithm with `T`
queries outputs `f x` with probability one on every input `x`. `Q_E(f)` is the least such `T`.

Demands of the conjecture and their place here:
* "0 ≤ k ≤ l ≤ n" and "d ≥ 2": `∀ n k l : ℕ, k < l → l ≤ n → 2 ≤ l - k → …` (naturals give `0 ≤ k`;
  with `k < l` the subtraction `l - k` is exact).
* "EXACT^n_{k,l}": `exactFn n k l`, true iff the weight of the input is `k` or `l`.
* "Q_E(EXACT^n_{k,l}) = max{n − k, l} − 1": `IsLeast {T | ComputesExactly (exactFn n k l) T}
  (max (n - k) l - 1)`, that is, (A) every exact algorithm makes at least `max (n - k) l - 1`
  queries (`lowerBounds`), and (B) some exact algorithm makes exactly that many (membership).

The definitions `Input`, `phase`, `finalState`, `ComputesExactly`, `weight`, `exactFn` coincide,
up to the namespace, with those of the namespace `ExactGapFamilyTwo`.
-/

set_option autoImplicit false

namespace ExactQueryAllGaps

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

/-- Conjecture 1 of Ambainis, Iraids and Nagaj, for every gap `d = l - k ≥ 2`: the exact
quantum query complexity of `EXACT^n_{k,l}` is `max {n - k, l} - 1`. -/
def Statement : Prop :=
  ∀ n k l : ℕ, k < l → l ≤ n → 2 ≤ l - k →
    IsLeast {T | ComputesExactly (exactFn n k l) T} (max (n - k) l - 1)

end ExactQueryAllGaps
