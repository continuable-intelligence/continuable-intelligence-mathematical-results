import BCMPK12.K8.Statement
import BCMPK12.K10.Consequences

/-!
# Memory as coherence of segment strategies

The statement is ours. The game notions are those of M. Bojańczyk, A. Casares, S. Manthe,
P. Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*,
arXiv:2611.10136v1, in the module `BCMPK12.Games`: games and strategies (Definition 10 and
Section 4.1, pp. 9-10), strategies with memory (Section 4.1, pp. 9-10) and prioritized games
(Definition 18, p. 14).

Definition 10 of arXiv:2611.10136v1 (p. 9): "A game is given by: 1. a directed graph (V, Λ, E),
called the arena; 2. an ownership function of type V → {Adam, Eve}; 3. an initial position
v0 ∈ V; 4. a winning condition W, which assigns a winner in {Adam, Eve} to every infinite path
starting in v0." and "We assume that in the arena, every position has at least one outgoing
edge."
Section 4.1 of arXiv:2611.10136v1 (p. 9): "A strategy for player i is a function that inputs a
finite path in the arena from the initial position to some position owned by i, and outputs an
edge that extends this path. In the following, we refer to such finite paths as histories."
Section 4.1 of arXiv:2611.10136v1 (pp. 9-10): "a strategy for Eve (for Adam, the concept is
defined symmetrically) with memory M consists of some initial memory state m0 and two functions
δ : M × E → M and σ : M × V_Eve → E, where σ(m, v) is required to have source v."
Definition 18 of arXiv:2611.10136v1 (p. 14): "The labels 1, . . . , k are called priorities. For
an infinite play, let i be the maximal priority that occurs infinitely often on its edges. Then
Eve wins if the branch of the play belongs to W_i, and Adam wins otherwise."

Class: prioritized games with three priorities on a tree `D^*` with finite `D` and finite `Q`,
`W_1 = 2^ω` and `W_2 = ∅`; `W_3` is arbitrary (Borelness is not used). The initial position is
arbitrary. Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3`; the label of priority 3 is
written `Fin.last 2`. So `W_1 = 2^ω` is `G.W 0 = Set.univ` and `W_2 = ∅` is `G.W 1 = ∅`.

Objects, for a strategy `σ` of Eve.
* A *landing* is the target of an edge of label `Fin.last 2` (priority 3); the initial position is
  the landing of the empty history. `Hland σ y` is the set of σ-histories that end at `y` and are
  empty or end with an edge of label `Fin.last 2`; `Dom σ` is the set of positions `y` where it
  is nonempty. Since every history ends at the node of the initial position or below, these sets
  only see positions reached by histories; `Hland σ A.init = {[]}`.
* `rep σ y`: an element of `Hland σ y` whose profile of label `Fin.last 2` (the sequence of bits
  marking the edges of that label) is lexicographically greatest. The statement holds for every
  such choice `rep` (`IsRepChoice`), so it does not depend on how ties are broken.
* `T rep σ y`: the landings that `σ` can produce next after `rep σ y`: targets of edges `e` of
  label `Fin.last 2` such that `rep σ y ++ g ++ [e]` is a σ-history for some `g` with no edge of
  that label.
* A *segment strategy* `τ` (`SegStrategy`) gives, for every position `y` and every finite list of
  edges `g` read from `y`, an edge `τ.move y g` from the end of `g`: Eve's move after the segment
  `g` started at `y`. All segment strategies live on the original arena.
* `WinsSeg rep σ τ y`: every infinite path from `y` consistent with `τ` at `y` either has a first
  edge of label `Fin.last 2` and its target is in `T rep σ y`, or has no edge of label
  `Fin.last 2` and finitely many edges of label `1` (priority 2).
* `sigmaStar τ`: after a history `h`, play `τ.move (lnd h) (suf h)`, where `lnd h` is the target
  of the last edge of `h` of label `Fin.last 2` (the initial position if there is none) and
  `suf h` the part of `h` after that edge.
* `segResidual τ y g`: the residual of `τ` at `y` after `g`, a function of the continuations `c`
  from the end of `g` that end at a position of Eve; `coh τ u` is the number of distinct
  `segResidual τ (lnd h) (suf h)` over the `sigmaStar τ`-histories `h` that end at `u`.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

section Defs

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- The σ-histories that end at `y` and are empty or end with an edge of label `Fin.last 2`
(priority 3). For `y = A.init` this is `{[]}`; for another `y` it is the set of σ-histories ending
at `y` with a last edge of priority 3. -/
def Hland (σ : Strategy A .eve) (y : Pos D Q) : Set (List A.Edge) :=
  {h | BCMPK8.IsSigmaHistory A σ h ∧ A.endPos h = y ∧
    (h = [] ∨ ∃ e, h.getLast? = some e ∧ e.label = Fin.last 2)}

/-- The landings of `σ`: the positions `y` with `Hland σ y` nonempty. It contains `A.init`. -/
def Dom (σ : Strategy A .eve) : Set (Pos D Q) := {y | (Hland σ y).Nonempty}

/-- `rep` chooses, for every strategy `σ` of Eve and every landing `y` of `σ`, an element of
`Hland σ y` whose profile of label `Fin.last 2` is lexicographically greatest
(`BCMPK10.IsLexGreatest`, with the profile `BCMPK10.topProf`, both of the module
`BCMPK12.K10.Reset`). -/
def IsRepChoice (rep : Strategy A .eve → Pos D Q → List A.Edge) : Prop :=
  ∀ (σ : Strategy A .eve) (y : Pos D Q), (Hland σ y).Nonempty →
    BCMPK10.IsLexGreatest (Hland σ y) (rep σ y)

/-- The landings that `σ` can produce next after `rep σ y`: the targets of the edges `e` of label
`Fin.last 2` such that `rep σ y ++ g ++ [e]` is a σ-history for a list `g` with no edge of label
`Fin.last 2`. -/
def T (rep : Strategy A .eve → Pos D Q → List A.Edge) (σ : Strategy A .eve) (y : Pos D Q) :
    Set (Pos D Q) :=
  {z | ∃ (g : List A.Edge) (e : A.Edge), (∀ x ∈ g, x.label ≠ Fin.last 2) ∧
    e.label = Fin.last 2 ∧ BCMPK8.IsSigmaHistory A σ (rep σ y ++ g ++ [e]) ∧ e.target = z}

/-- A segment strategy of Eve on the arena `A`: after a finite list of edges `g` read from the
position `y`, the edge `move y g`, which leaves the end `endFrom A y g` of `g`. It is defined at
every end position; its values at positions of Adam are never consulted
(`SegStrategy.Consistent`). -/
structure SegStrategy (A : Arena D Q (Fin 3)) where
  /-- The edge chosen after the segment `g` started at `y`. -/
  move : Pos D Q → List A.Edge → A.Edge
  /-- The chosen edge leaves the end of the segment. -/
  move_src : ∀ (y : Pos D Q) (g : List A.Edge), (move y g).src = endFrom A y g

/-- An infinite path from the position `y`: edge `0` leaves `y` and edge `n + 1` leaves the
target of edge `n`. -/
def IsPathInf (A : Arena D Q (Fin 3)) (y : Pos D Q) (ξ : ℕ → A.Edge) : Prop :=
  (ξ 0).src = y ∧ ∀ n, (ξ (n + 1)).src = (ξ n).target

/-- The infinite path `ξ` from `y` is consistent with the segment strategy `τ` at `y`: at every
step that leaves a position of Eve it takes the edge `τ.move y` of the edges before it. -/
def SegStrategy.Consistent (τ : SegStrategy A) (y : Pos D Q) (ξ : ℕ → A.Edge) : Prop :=
  ∀ n, A.owner (ξ n).src = .eve → ξ n = τ.move y (A.hist ξ n)

/-- `τ` wins the segment game from `y`: every infinite path from `y` consistent with `τ` at `y`
either has a first edge of label `Fin.last 2` (priority 3) whose target is in `T rep σ y`, or has
no edge of label `Fin.last 2` and finitely many edges of label `1` (priority 2). -/
def WinsSeg (rep : Strategy A .eve → Pos D Q → List A.Edge) (σ : Strategy A .eve)
    (τ : SegStrategy A) (y : Pos D Q) : Prop :=
  ∀ ξ : ℕ → A.Edge, IsPathInf A y ξ → τ.Consistent y ξ →
    (∃ t, (∀ i < t, (ξ i).label ≠ Fin.last 2) ∧ (ξ t).label = Fin.last 2 ∧
        (ξ t).target ∈ T rep σ y) ∨
      ((∀ n, (ξ n).label ≠ Fin.last 2) ∧ {n | (ξ n).label = 1}.Finite)

/-- The last landing of a finite list of edges read from the initial position: the target of its
last edge of label `Fin.last 2` (`BCMPK10.landing` of the module `BCMPK12.K10.Consequences`), and
`A.init` if it has none. -/
def lnd (h : List A.Edge) : Pos D Q := (BCMPK10.landing h).getD A.init

/-- The end of `h` is the end of its part after the last landing, read from the last landing. -/
theorem endFrom_lnd_suf (h : List A.Edge) : endFrom A (lnd h) (BCMPK10.suf h) = A.endPos h := by
  rcases hs : (BCMPK10.topSplit h).1 with _ | e
  · have hsuf : BCMPK10.suf h = h := (BCMPK10.topSplit_none hs).1
    have hl : lnd h = A.init := by simp [lnd, BCMPK10.landing, hs]
    rw [hsuf, hl]
    rfl
  · obtain ⟨-, ⟨a, ha⟩, -⟩ := BCMPK10.topSplit_some hs
    have hl : lnd h = e.target := by simp [lnd, BCMPK10.landing, hs]
    have ha' : h = (a ++ [e]) ++ BCMPK10.suf h := by
      rw [List.append_assoc, List.singleton_append]
      exact ha
    rw [hl]
    conv_rhs => rw [ha', BCMPK8.endPos_append, BCMPK10.endPos_snoc]

/-- The strategy of Eve composed of the segment strategy `τ`: after a history `h` it plays
`τ.move (lnd h) (suf h)`, the move of `τ` at the last landing after the part of `h` that follows
it. -/
def sigmaStar (τ : SegStrategy A) : Strategy A .eve where
  move h _ := τ.move (lnd h) (BCMPK10.suf h)
  move_src h _ := (τ.move_src _ _).trans (endFrom_lnd_suf h)

/-- The residual of the segment strategy `τ` at `y` after `g`: on a continuation `c` (a path from
the end of `g` that ends at a position of Eve) it is `some (τ.move y (g ++ c))`; on every other
list it is `none`. -/
noncomputable def segResidual (τ : SegStrategy A) (y : Pos D Q) (g : List A.Edge) :
    List A.Edge → Option A.Edge := by
  classical
  exact fun c =>
    if IsPathFrom A (endFrom A y g) c ∧ A.owner (endFrom A (endFrom A y g) c) = .eve then
      some (τ.move y (g ++ c))
    else none

/-- The coherence of `τ` at `u`: the number of distinct residuals
`segResidual τ (lnd h) (suf h)` over the `sigmaStar τ`-histories `h` that end at `u`, in `ℕ∞`. -/
noncomputable def coh (τ : SegStrategy A) (u : Pos D Q) : ℕ∞ :=
  {r | ∃ h : List A.Edge, BCMPK8.IsSigmaHistory A (sigmaStar τ) h ∧ A.endPos h = u ∧
    segResidual τ (lnd h) (BCMPK10.suf h) = r}.encard

end Defs

/-- **Memory as coherence of segment strategies.** For finite types of directions `D` and states
`Q` and every prioritized game `G` with three priorities (Definition 18 of arXiv:2611.10136v1)
with `W_1 = 2^ω` and `W_2 = ∅` (`G.W 0 = Set.univ`, `G.W 1 = ∅`), every choice `rep` of
lexicographically greatest landing histories and every `c : ℕ`: Eve wins `G` with at most `c`
memory states (Section 4.1 of arXiv:2611.10136v1) iff there are a winning strategy `σ` of Eve and
a segment strategy `τ` that wins the segment game from every landing of `σ` and has coherence at
most `c` at every position. -/
def Statement : Prop :=
  ∀ (D Q : Type) [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    (G : PrioritizedGame D Q 3), G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ rep : Strategy G.toGame.arena .eve → Pos D Q → List G.toGame.arena.Edge,
      IsRepChoice rep →
    ∀ c : ℕ, WinsWithMemoryBound G.toGame .eve c ↔
      ∃ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ ∧
        ∃ τ : SegStrategy G.toGame.arena,
          (∀ y ∈ Dom σ, WinsSeg rep σ τ y) ∧ ∀ u : Pos D Q, coh τ u ≤ c

end BCMPK12
