import BCMPK1.Games

/-!
# The binary game `H_1` needs exactly two memory states

`H_1` is a prioritized Borel game in the sense of Definition 18 of arXiv:2611.10136v1 (p. 14),
on the binary tree `2^*`, with two states and three priorities. It is the case `s = 1` of a
variant of the game `G_s` of Section 5.3.2 (pp. 29–30): the Adam states `q̂` and `q_1` of `G_1`
are merged into one state `q`, and the direction `c_{2i−1}` that Adam emits at the start of a
round is the direction `c1`.

Encoding: the directions `c1, c2` are `false, true`; the priorities `1, 2, 3` are the labels
`0, 1, 2 : Fin 3` (priority `= label + 1`).
-/

set_option autoImplicit false

namespace BCMPK1

open BCMP

/-- The two states: `p` (Eve) and `q` (Adam). -/
inductive H1State
  /-- Eve's state. -/
  | p
  /-- Adam's state. -/
  | q
  deriving DecidableEq

/-- Ownership: `p` is Eve's, `q` is Adam's. -/
def H1Owner : Pos Bool H1State → Player
  | (_, .p) => .eve
  | (_, .q) => .adam

/-- The edges of `H_1`, at every node `w`.
* At `(w, q)` Adam emits priority 1 and either moves to any child staying in `q` (filler), or
  moves to the child `c1` and enters `p` (request).
* At `(w, p)` Eve either emits priority 2, moves to `c2` and enters `q`, or emits priority 3,
  moves to `c1` and enters `q`.

Edges are given at every node, as the totality clause of the arena requires ("every position has
at least one outgoing edge", p. 9). A position `(w, p)` is reached only through a request, so `w`
ends in `c1` there. -/
def H1Edge : Pos Bool H1State → Fin 3 → Bool → H1State → Prop
  | (_, .q), l, d, t => l = 0 ∧ (t = .q ∨ (d = false ∧ t = .p))
  | (_, .p), l, d, t => t = .q ∧ ((l = 1 ∧ d = true) ∨ (l = 2 ∧ d = false))

/-- The game `H_1`: start `(ε, q)`, `W1 = 2^ω`, `W2 = ∅`, `W3` = the branches in which `c2` occurs
infinitely often (for two directions, "the highest child direction that occurs infinitely often
is even", p. 30). -/
def H1 : PrioritizedGame Bool H1State 3 where
  arena :=
    { edge := H1Edge
      owner := H1Owner
      init := ([], .q)
      total := by
        rintro ⟨w, _ | _⟩
        · exact ⟨2, false, .q, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨0, false, .q, rfl, Or.inl rfl⟩ }
  W := ![Set.univ, ∅, {b | InfOften b true}]

/-- `m(H_1) = 2`: the three sets `W` are Borel, Eve wins `H_1` with two memory states, and with no
memory set of at most one element (no memoryless winning strategy). -/
def Statement : Prop :=
  H1.IsBorel ∧
  WinsWithMemory H1.toGame .eve (Fin 2) ∧
  ∀ (M : Type) [Fintype M], Fintype.card M ≤ 1 → ¬ WinsWithMemory H1.toGame .eve M

end BCMPK1
