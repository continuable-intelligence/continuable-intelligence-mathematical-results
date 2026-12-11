import BCMPK14.Games

/-!
# Games with a public filler bound: two memory states suffice

Source: M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over Infinite Trees with
Quantification over Borel Sets of Branches*, arXiv:2611.10136v1. Page numbers are those of that
PDF.

The class and the game `H_s^pub` below are ours; the paper does not contain them. They are built
from the game `G_s` of Proposition 41 of the paper (pp. 29–30): "When in state `q̂`, Adam picks a
number `i ∈ {1, …, s}`, emits priority 1, descends in direction `c_{2i−1}`, and enters state
`p_i`. When in a state `p_i`, Eve can choose to either emit priority 2 and descend in direction
`c_{2i}`, or to produce priority 3 and descend in direction `c1`; in both cases, she enters the
state `q_i`. When in a state `q_i`, Adam emits priority 1, descends in any direction from
`{c1, …, c2i}`, and enters either the state `q_i` or the state `q̂`" (pp. 29–30). "The set `W1`
is full … The set `W2` is empty … If 3 is produced infinitely often, Eve wins if and only if the
highest child direction that occurs infinitely often is even" (p. 30). Lemma 42 of the paper
(p. 30): "Eve cannot win the game `G_s` using `s` memory states."

In `G_s` the bound `c_{2i}` on Adam's directions is the index of Adam's state `q_i`, which Adam
chooses and Eve cannot see. In the class below the bound is a function `λ` of the node, so Eve
sees it: we call it a public filler bound.

**The class** (`IsPublicBound`, Definition 3 of the note). A prioritized game with three
priorities on the tree with directions `c_1, …, c_{2s}`, a state `p`, any type of states, and a
function `λ` from nodes to levels `{1, …, s}`, such that:
* a position belongs to Eve if and only if its state is `p` (one Eve state; the other states are
  Adam's);
* `W1` is full, `W2` is empty and `W3` is "the highest direction occurring infinitely often is
  even";
* at every reached position of Adam with node `w`, every edge has priority 1, and an edge to an
  Adam state (a filler) has a direction at most `c_{2λ(w)}` and does not raise the bound:
  `λ(w d) ≤ λ(w)`;
* at every reached position of Eve, the node is `u c_{2j−1}` (the level `j` of the request is
  read from the last letter of Eve's node); Eve has an edge with priority 2 and direction `c_{2j}`
  and an edge with priority 3 and direction `c_1`, both to Adam states, and both answers set the
  bound to `j`.
Together the last two clauses say that, along a play in which Eve takes only these answers, the
bound read at the source of each Adam step and at the node before the request letter at each Eve
step (`BCMPK14.mu`) rises only at an answer of Eve to a request whose level exceeds it; the bound
of the current node itself may rise at a request of Adam. Theorem `PublicBoundTwo`: Eve wins
every game of the class with two memory states.

The clauses are read at positions reached from the initial position only, because the bound of
`H_s^pub` (below) is not monotone at positions that no play visits
(`unreached_filler_raises`, Lemma 10 of the note).

**The game `H_s^pub`** (`HsPub`). States `p` (Eve) and `q` (Adam). At `(w, q)` every edge has
priority 1: fillers `(w, q) → (w c, q)` for every `c ≤ c_{2λ(w)}`, and requests
`(w, q) → (w c_{2j−1}, p)` for every `j ∈ {1, …, s}`. At `(u c_{2j−1}, p)` Eve has the
priority-2 edge with direction `c_{2j}` and the priority-3 edge with direction `c_1`, both to
`q`. A *pair of level `k`* in a word `w` is an index `i` with `w_i = c_{2k−1}` and
`w_{i+1} ∈ {c_{2k}, c_1}`; `λ(w)` is the level of the pair with the largest index, and `s` if `w`
has no pair. The start is `(ε, q)`; `W1` is full, `W2` is empty, `W3` is that of `G_s`. Theorem
`HsPubMemory`: `H_s^pub` has two states and Borel sets, belongs to the class with this `λ`, Eve
wins it with two memory states and with no memory of at most one state.

The edge relation is any relation that moves to children (Definition 1, Item 1, p. 3 of
arXiv:2611.10136v1: "if there is an edge from `(v, q)` to `(w, p)`, then `w` is a child of `v`.
Not all edges that move to children need to be available"), so reading the bound and the level
from the node is allowed by the model.

Encoding, as in the module `BCMPK14.Games`.
* Directions `c_1, …, c_{2s}` are `Fin (2 * s)`; `c_j` is the index `j - 1`.
* Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3` (priority `= label + 1`).
* Levels `j ∈ {1, …, s}` are `j : Fin s`; the level `j` of the text is `j.val + 1`. Hence
  `c_{2j−1}` is the index `2 * j.val` (`reqDir j`), `c_{2j}` is the index `2 * j.val + 1`
  (`ansDir j`), `c_1` is the index `0` (`firstDir j`), and "`c ≤ c_{2λ(w)}`" is
  `c.val < 2 * ((λ w).val + 1)`.
-/

set_option autoImplicit false

namespace BCMPK14

open BCMP

/-- Eve's set for priority 3, the set `W3` of `G_s` (p. 30 of arXiv:2611.10136v1): "If 3 is
produced infinitely often, Eve wins if and only if the highest child direction that occurs
infinitely often is even." The index `j` is the direction `c_{j+1}`, which is even iff
`j.val + 1` is even. -/
def GsW3 (s : ℕ) : Set (Branch (Fin (2 * s))) :=
  {b | ∃ j : Fin (2 * s), IsMaxInfOften b j ∧ Even (j.val + 1)}

/-- The direction `c_{2j−1}` of a request of level `j` (index `2 * j.val`). -/
def reqDir {s : ℕ} (j : Fin s) : Fin (2 * s) := ⟨2 * j.val, by have := j.isLt; omega⟩

/-- The direction `c_{2j}` of Eve's priority-2 answer to a request of level `j`. -/
def ansDir {s : ℕ} (j : Fin s) : Fin (2 * s) := ⟨2 * j.val + 1, by have := j.isLt; omega⟩

/-- The direction `c_1` of Eve's priority-3 answer (the level `j` only shows that `s ≥ 1`). -/
def firstDir {s : ℕ} (j : Fin s) : Fin (2 * s) := ⟨0, by have := j.isLt; omega⟩

/-- The class of Definition 3 of the note (ours): a prioritized game with three priorities on the
tree with directions `c_1, …, c_{2s}`, one Eve state `pE`, any type of Adam states, and a public
filler bound `lam` (a function of the node, valued in the levels), subject to all four clauses
below (`IsPublicBound.owner`, `IsPublicBound.winning`, `IsPublicBound.adam`,
`IsPublicBound.eve`). Every clause about positions is read at the end position
`G.arena.endPos h` of a history `h`, that is at a position reached from the initial position. -/
structure IsPublicBound {s : ℕ} {Q : Type} (G : PrioritizedGame (Fin (2 * s)) Q 3) (pE : Q)
    (lam : Node (Fin (2 * s)) → Fin s) : Prop where
  /-- One Eve state: Eve owns exactly the positions with state `pE`. -/
  owner : ∀ x : Pos (Fin (2 * s)) Q, G.arena.owner x = .eve ↔ x.2 = pE
  /-- Winning sets: `W1` is full, `W2` is empty, `W3` is "the highest direction occurring
  infinitely often is even". -/
  winning : G.W = ![Set.univ, ∅, GsW3 s]
  /-- Adam's edges, at a reached position of Adam with node `w`: every edge has priority 1; an
  edge to an Adam state has a direction at most `c_{2λ(w)}` and gives `λ(w d) ≤ λ(w)`. -/
  adam : ∀ h : List G.arena.Edge, G.arena.IsHistory h → (G.arena.endPos h).2 ≠ pE →
    ∀ (l : Fin 3) (d : Fin (2 * s)) (t : Q), G.arena.edge (G.arena.endPos h) l d t →
      l = 0 ∧ (t ≠ pE → d.val < 2 * ((lam (G.arena.endPos h).1).val + 1) ∧
        lam ((G.arena.endPos h).1 ++ [d]) ≤ lam (G.arena.endPos h).1)
  /-- Eve's positions, at a reached position of Eve: its node is `u c_{2j−1}` for a level `j`;
  Eve has an edge with priority 2 and direction `c_{2j}` and an edge with priority 3 and
  direction `c_1`, both to Adam states; both answers set the bound to `j`. -/
  eve : ∀ h : List G.arena.Edge, G.arena.IsHistory h → (G.arena.endPos h).2 = pE →
    ∃ (u : Node (Fin (2 * s))) (j : Fin s), (G.arena.endPos h).1 = u ++ [reqDir j] ∧
      (∃ t : Q, t ≠ pE ∧ G.arena.edge (G.arena.endPos h) 1 (ansDir j) t) ∧
      (∃ t : Q, t ≠ pE ∧ G.arena.edge (G.arena.endPos h) 2 (firstDir j) t) ∧
      lam (u ++ [reqDir j, ansDir j]) = j ∧ lam (u ++ [reqDir j, firstDir j]) = j

/-- **Theorem 5 (1) of the note** (ours): every game of the class is won by Eve with two memory
states. -/
def PublicBoundTwo : Prop :=
  ∀ (s : ℕ) (Q : Type) (G : PrioritizedGame (Fin (2 * s)) Q 3) (pE : Q)
    (lam : Node (Fin (2 * s)) → Fin s),
    IsPublicBound G pE lam → WinsWithMemory G.toGame .eve (Fin 2)

/-- The states of `H_s^pub`: the Eve state `p` and the Adam state `q`. -/
inductive PState
  /-- The Eve state `p`. -/
  | p
  /-- The Adam state `q`. -/
  | q
  deriving DecidableEq

/-- The two states, listed. -/
instance : Fintype PState where
  elems := {.p, .q}
  complete x := by cases x <;> simp

/-- Ownership: `p` is Eve's, `q` is Adam's. -/
def POwner (s : ℕ) : Pos (Fin (2 * s)) PState → Player
  | (_, .p) => .eve
  | (_, .q) => .adam

/-- The level of the pair formed by the letters `a b`: the level `k` when `a = c_{2k−1}` and
`b ∈ {c_{2k}, c_1}`, and none otherwise. -/
def pairLevel {s : ℕ} (a b : Fin (2 * s)) : Option (Fin s) :=
  if a.val % 2 = 0 ∧ (b.val = a.val + 1 ∨ b.val = 0) then
    some ⟨a.val / 2, by have := a.isLt; omega⟩
  else none

/-- The level of the last pair of a word, read on the reversed word: the first pair met from the
end, or none if the word has no pair. -/
def lastPairRev {s : ℕ} : List (Fin (2 * s)) → Option (Fin s)
  | b :: a :: r =>
    match pairLevel a b with
    | some k => some k
    | none => lastPairRev (a :: r)
  | _ => none

/-- The public filler bound `λ(w)` of `H_s^pub`: the level of the pair of `w` with the largest
index, and the level `s` if `w` has no pair. -/
def pubBound (s : ℕ) (hs : 0 < s) (w : Node (Fin (2 * s))) : Fin s :=
  (lastPairRev w.reverse).getD ⟨s - 1, by omega⟩

/-- The edges of `H_s^pub` at a node `w`.
* At `q`, every edge has label 0 (priority 1), and is a filler (a direction at most `c_{2λ(w)}`,
  target `q`) or a request (the direction `c_{2j−1}` for a level `j`, target `p`).
* At `p`, when the last letter of `w` is `c_{2j−1}` (the index `2 * j.val`): label 1 (priority 2)
  with direction `c_{2j}`, or label 2 (priority 3) with direction `c_1`, target `q`.
* At `p`, when no level is written in the last letter of `w`: one edge, label 0, direction `c_1`,
  target `q`, so that every position has an outgoing edge (p. 9 of arXiv:2611.10136v1). These
  positions are not reached from `(ε, q)`: `p` is entered only by a request, whose direction is
  some `c_{2j−1}`. -/
def PEdge (s : ℕ) (hs : 0 < s) :
    Pos (Fin (2 * s)) PState → Fin 3 → Fin (2 * s) → PState → Prop
  | (w, .q), l, d, t =>
    l = 0 ∧
      ((d.val < 2 * ((pubBound s hs w).val + 1) ∧ t = .q) ∨
        ∃ j : Fin s, d.val = 2 * j.val ∧ t = .p)
  | (w, .p), l, d, t =>
    (∃ j : Fin s, w.getLast?.map Fin.val = some (2 * j.val) ∧ t = .q ∧
        ((l = 1 ∧ d.val = 2 * j.val + 1) ∨ (l = 2 ∧ d.val = 0))) ∨
      ((∀ j : Fin s, w.getLast?.map Fin.val ≠ some (2 * j.val)) ∧ l = 0 ∧ d.val = 0 ∧ t = .q)

/-- The prioritized game `H_s^pub` with three priorities on the tree of branching `2s`: start
`(ε, q)`, `W1` full, `W2` empty, `W3 = GsW3 s`, as in `G_s` (p. 30 of arXiv:2611.10136v1).
Every outgoing edge needs a direction, hence the argument `0 < s`. -/
def HsPub (s : ℕ) (hs : 0 < s) : PrioritizedGame (Fin (2 * s)) PState 3 where
  arena :=
    { edge := PEdge s hs
      owner := POwner s
      init := ([], .q)
      total := by
        rintro ⟨w, _ | _⟩
        · by_cases h : ∃ j : Fin s, w.getLast?.map Fin.val = some (2 * j.val)
          · obtain ⟨j, hj⟩ := h
            exact ⟨2, ⟨0, by omega⟩, .q, Or.inl ⟨j, hj, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
          · exact ⟨0, ⟨0, by omega⟩, .q, Or.inr ⟨fun j hj => h ⟨j, hj⟩, rfl, rfl, rfl⟩⟩
        · exact ⟨0, ⟨0, by omega⟩, .q, rfl, Or.inl ⟨by simp, rfl⟩⟩ }
  W := ![Set.univ, ∅, GsW3 s]

/-- **Theorem 5 (2) of the note** (ours): for every `s ≥ 1`, `H_s^pub` has two states, its three
sets `W` are Borel, it belongs to the class with the bound `λ = pubBound s hs`, Eve wins it with
two memory states, and with no memory set of at most one element (no memoryless strategy wins). -/
def HsPubMemory : Prop :=
  ∀ (s : ℕ) (hs : 0 < s),
    Fintype.card PState = 2 ∧
    (HsPub s hs).IsBorel ∧
    IsPublicBound (HsPub s hs) .p (pubBound s hs) ∧
    WinsWithMemory (HsPub s hs).toGame .eve (Fin 2) ∧
    ∀ (M : Type) [Fintype M], Fintype.card M ≤ 1 → ¬ WinsWithMemory (HsPub s hs).toGame .eve M

/-- The statement: Theorem 5 of the note, item (1) for the class and item (2) for `H_s^pub`. -/
def Statement : Prop := PublicBoundTwo ∧ HsPubMemory

end BCMPK14
