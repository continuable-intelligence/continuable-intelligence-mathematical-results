import Mathlib

set_option autoImplicit false

/-!
# The cycle rank-parity identity for abstract patterns

Abstract patterns and condition (K) of Filković (arXiv:2612.01414v1, Definitions 2.1 and 2.4,
condition (K)), written for the cycle `Cₙ`.

The cycle `Cₙ` has vertices `v₀, …, v_{n-1}` (the elements of `Fin n`) and edges `aₖ = vₖ v_{k+1}`
(indices mod `n`), the edge `aₖ` being the element `k` of `Fin n`, directed from its tail `vₖ` to
its head `v_{k+1}` (a consistently oriented cycle). Every vertex has exactly two edges, so the
rotation system of `Cₙ` is unique and condition (K1), which speaks of three edges at a vertex, is
empty; condition (K) is (K2).

An abstract pattern on `Cₙ` is a sign `sgn(e, f) = -sgn(f, e) ∈ {+1, -1}` for any two independent
edges and a linear order `<ₑ` on the set `I(e)` of edges independent of `e`, for every edge `e`. The
rank of `f ∈ I(e)` along `e` is its position `#{g ∈ I(e) : g <ₑ f}` in `<ₑ`.

`RankParityStatement`: for every `n ≥ 5`, every abstract pattern on `Cₙ` that satisfies (K), and
independent edges `aᵢ, aⱼ` with `i < j` at cyclic distance `d = j - i`, `rank_{aᵢ}(aⱼ) +
rank_{aⱼ}(aᵢ) = (d - 1)(n - d - 1) + n` in `ZMod 2`.
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-- The cyclic successor `k ↦ k + 1 (mod n)` on `Fin n`. -/
def nxt (k : Fin n) : Fin n := ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- The tail `vₖ` of the edge `aₖ`. -/
def tl (k : Fin n) : Fin n := k

/-- The head `v_{k+1}` of the edge `aₖ`. -/
def hd (k : Fin n) : Fin n := nxt k

/-- The edge `e` has the vertex `z` as an end. -/
def Incident (e z : Fin n) : Prop := z = tl e ∨ z = hd e

instance (e z : Fin n) : Decidable (Incident e z) := by unfold Incident; infer_instance

/-- Two edges are independent: they are different and have no common end. -/
def Indep (e f : Fin n) : Prop :=
  e ≠ f ∧ tl e ≠ tl f ∧ tl e ≠ hd f ∧ hd e ≠ tl f ∧ hd e ≠ hd f

instance (e f : Fin n) : Decidable (Indep e f) := by unfold Indep; infer_instance

/-- An abstract pattern on `Cₙ` (Filković, Definition 2.1; the rotation system of `Cₙ` is unique).
`sgn e f` is the sign of the pair, `lt e f g` says `f <ₑ g`. -/
structure Pattern (n : ℕ) where
  /-- The sign `sgn(e, f)` of two independent edges -/
  sgn : Fin n → Fin n → ℤ
  /-- `lt e f g`: `f <ₑ g` in the linear order of `I(e)` -/
  lt : Fin n → Fin n → Fin n → Bool
  sgn_unit : ∀ e f, Indep e f → sgn e f = 1 ∨ sgn e f = -1
  sgn_anti : ∀ e f, Indep e f → sgn f e = -sgn e f
  lt_dom : ∀ e f g, lt e f g = true → Indep e f ∧ Indep e g
  lt_irrefl : ∀ e f, lt e f f = false
  lt_trans : ∀ e f g h, lt e f g = true → lt e g h = true → lt e f h = true
  lt_total : ∀ e f g, Indep e f → Indep e g → f ≠ g → lt e f g = true ∨ lt e g f = true

/-- The rank of `f` along `e`: the number of edges `g ∈ I(e)` with `g <ₑ f`. -/
def rank (P : Pattern n) (e f : Fin n) : ℕ :=
  (Finset.univ.filter (fun g => Indep e g ∧ P.lt e g f = true)).card

/-- The end of a leg after cutting along an edge `r` (Filković, Definition 2.4): on the left side
of `r`, at the corner `y` (the head of `r`), on the right side of `r`, or at the corner `x` (the
tail of `r`), labelled by the edge of the leg. -/
inductive LegEnd (n : ℕ)
  | left (e : Fin n)
  | cornerY (e : Fin n)
  | right (e : Fin n)
  | cornerX (e : Fin n)
  deriving DecidableEq

/-- `E(e, z)`: the end of the leg of `e` attached to the vertex `z`, after cutting along `r`
(Definition 2.4). An edge adjacent to `r` has one leg, which ends at the corner that is the common
end of `e` and `r`. An edge independent of `r` has two legs; if `sgn(e, r) = +1` the leg attached to
the tail of `e` ends on the left side of `r` and the leg attached to the head on the right side, and
if `sgn(e, r) = -1` the other way round. -/
def legEnd (P : Pattern n) (r e z : Fin n) : LegEnd n :=
  if Indep e r then
    (if decide (z = tl e) = decide (P.sgn e r = 1) then .left e else .right e)
  else if Incident e (hd r) then .cornerY e else .cornerX e

/-- The place of a leg end in the list of Definition 2.4: left side, corner `y`, right side,
corner `x`. -/
def block : LegEnd n → ℕ
  | .left _ => 0
  | .cornerY _ => 1
  | .right _ => 2
  | .cornerX _ => 3

/-- The linear reading of the cyclic order of leg ends of Definition 2.4, starting on the left
side: the ends on the left side in the order `<ᵣ`, the end at the corner `y`, the ends on the right
side in the order opposite to `<ᵣ`, the end at the corner `x` (on `Cₙ` each corner carries one
end). -/
def prec (P : Pattern n) (r : Fin n) : LegEnd n → LegEnd n → Bool
  | .left e, .left f => P.lt r e f
  | .right e, .right f => P.lt r f e
  | X, Y => decide (block X < block Y)

/-- `X ∈ (P₁, P₂)`: `X` comes strictly between `P₁` and `P₂` on the way from `P₁` to `P₂` in the
cyclic order of leg ends. -/
def between (P : Pattern n) (r : Fin n) (X P₁ P₂ : LegEnd n) : Bool :=
  if prec P r P₁ P₂ then prec P r P₁ X && prec P r X P₂
  else prec P r P₁ X || prec P r X P₂

/-- An edge `f ∈ I(e)` meets the leg of `e` attached to `z` (cut along `r`): `e` is adjacent to `r`,
or `z` is the tail of `e` and `f <ₑ r`, or `z` is the head of `e` and `r <ₑ f`. -/
def MeetsLeg (P : Pattern n) (r e z f : Fin n) : Prop :=
  ¬ Indep e r ∨ (z = tl e ∧ P.lt e f r = true) ∨ (z = hd e ∧ P.lt e r f = true)

instance (P : Pattern n) (r e z f : Fin n) : Decidable (MeetsLeg P r e z f) := by
  unfold MeetsLeg; infer_instance

/-- `ε = +1` if the edge `e` is directed towards `z`, `-1` otherwise. -/
def epsIn (e z : Fin n) : ℤ := if hd e = z then 1 else -1

/-- `ε = +1` if the edge `e` is directed away from `z`, `-1` otherwise. -/
def epsOut (e z : Fin n) : ℤ := if tl e = z then 1 else -1

/-- One term of the left-hand side of (1): the pair `(e, f)` contributes `εₑ ε_f sgn(e, f)` if `e`
and `f` are independent, `f` meets the leg of `e` attached to `z` and `e` meets the leg of `f`
attached to `w`, and `0` otherwise. -/
def term (P : Pattern n) (r z w e f : Fin n) (εe εf : ℤ) : ℤ :=
  if Indep e f ∧ MeetsLeg P r e z f ∧ MeetsLeg P r f w e then εe * εf * P.sgn e f else 0

/-- Condition (K) on `Cₙ` (Filković, condition (K2); (K1) is empty on `Cₙ`): for every edge `r`
with tail `x` and head `y`, vertices `z ≠ w` not in `{x, y}`, edges `e₁ ≠ e₂` at `z` and `f₁ ≠ f₂`
at `w`, with `P₁ = E(e₁, z)`, `P₂ = E(e₂, z)`, `Q₁ = E(f₁, w)`, `Q₂ = E(f₂, w)`:
`Σ_{(e,f)} ε_z(e) ε_w(f) sgn(e, f) = [Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]`, where `ε_z(e₁) = +1`
iff `e₁` is directed towards `z`, `ε_z(e₂) = +1` iff `e₂` is directed away from `z`, and likewise
at `w`. -/
def CondK (P : Pattern n) : Prop :=
  ∀ r z w : Fin n, z ≠ w → z ≠ tl r → z ≠ hd r → w ≠ tl r → w ≠ hd r →
    ∀ e₁ e₂ f₁ f₂ : Fin n, e₁ ≠ e₂ → Incident e₁ z → Incident e₂ z →
      f₁ ≠ f₂ → Incident f₁ w → Incident f₂ w →
      term P r z w e₁ f₁ (epsIn e₁ z) (epsIn f₁ w)
        + term P r z w e₁ f₂ (epsIn e₁ z) (epsOut f₂ w)
        + term P r z w e₂ f₁ (epsOut e₂ z) (epsIn f₁ w)
        + term P r z w e₂ f₂ (epsOut e₂ z) (epsOut f₂ w)
      = (if between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
        - (if between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)

/-- For independent `aᵢ, aⱼ` with `i < j` and `d = j - i`: `rank_{aᵢ}(aⱼ) + rank_{aⱼ}(aᵢ) = (d - 1)(n -
 d - 1) + n` in `ZMod 2`. -/
def RankParityStatement : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ P : Pattern n, CondK P →
    ∀ i j : Fin n, i < j → Indep i j →
      ((rank P i j + rank P j i : ℕ) : ZMod 2) =
        (((j.val - i.val - 1) * (n - (j.val - i.val) - 1) + n : ℕ) : ZMod 2)

end ConwayThrackle.RankParity
