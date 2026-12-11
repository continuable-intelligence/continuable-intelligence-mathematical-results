import BCMPK6.Games

/-!
# The profile tower (Theorem 6 of the note) lies in `W3` and is a Boolean combination of
`2|Q| + 2` Fσ sets

Source: M. Bojańczyk, A. Casares, S. Manthe, P. Parys, *Automata for MSO over infinite trees with
quantification over Borel sets of branches*, arXiv:2611.10136v1 (page numbers of that PDF):
* Section 4.3 (p. 13): "Fσ sets are countable unions of closed sets"; in `2^ω` they are "the sets
  that can be described using a co-Büchi condition on the visited nodes, that is, as
  `X = {b ∈ 2^ω | b visits nodes from F finitely often}`"; "If we take a Boolean combination of
  such sets, we arrive at a Muller condition, that is, we have a finite family of sets `F ⊆ 2^*`,
  and whether a branch belongs to `X` depends on which sets `F` are visited infinitely often."
* Proof of Proposition 23 (pp. 16-17): "Let `Wσ ⊆ 2^ω` be the subset of branches that can be
  produced when Eve follows the strategy σ."
* Proof of Proposition 24 (pp. 17-18): "we identify some nodes (i.e., elements of `2^*`, not
  positions) as witnesses. They are defined inductively as follows. The root is a witness. A
  non-root node `v ∈ 2^*` is a witness if all plays consistent with σ necessarily use priority 2
  between the previous witness node and `v`."
* Remark 25 (p. 19): "At every node reachable by a history consistent with σ, consider the
  lexicographically maximal profile of such a history. We view each finite profile as an infinite
  sequence by padding it with ones. Along a branch, we say that the maximal profile increases or
  decreases whenever these padded profiles increase or decrease lexicographically from a node to
  its child. Let `W2'` consist of those branches in `Wσ` for which either (i) there are infinitely
  many witnesses, or (ii) the maximal profile decreases only finitely often and increases
  infinitely often." Remark 25 treats two priorities and a single state.
* Section 5.2.1 (p. 17): "If all winning sets `W1, …, Wk` are Boolean combinations of at most `m`
  Fσ sets, then the winner has a strategy that uses memory bounded by a constant that only
  depends on `k` and `m`".

The statement is ours (kind `corrected`): it carries the construction of Remark 25 to three
priorities with `W1 = 2^ω`, `W2 = ∅` and to several states. Priority 3 takes the role of
priority 2 of Proposition 24, and the maximal profile is taken separately for each state `q`.

Encoding.
* Priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3` (priority `= label + 1`). So `W1 = 2^ω` is
  `G.W 0 = Set.univ`, `W2 = ∅` is `G.W 1 = ∅`, and `W3` is `G.W 2`, arbitrary (Borelness is not
  used).
* Directions `D` and states `Q` are finite; the initial position `(w0, q0)` is arbitrary, so the
  root of the tree of Proposition 24 is the initial node `w0`.
* A profile is `prof 2 h ∈ {0,1}^ω`: bit `i` is `true` iff edge `i` of `h` has priority 3. Padding
  is by `false`, the "ones" (lowest priority) of Remark 25. The lexicographic order is Mathlib's
  order on `Lex (ℕ → Bool)` with `false < true`.
* Finite edge lists are read from the initial position `A.init`.
-/

set_option autoImplicit false

namespace BCMPK6

open BCMP Topology

section Defs

variable {D Q Λ : Type}

/-- A σ-history: a finite history from the initial position consistent with σ ("a history
consistent with σ", Remark 25). It is a history (`IsHistory`: a path from the initial position),
and every edge of it that leaves a position of Eve is the edge chosen by `σ` on the prefix before
it (the finite form of `Strategy.Consistent`). -/
def IsSigmaHistory (A : Arena D Q Λ) (σ : Strategy A .eve) (h : List A.Edge) : Prop :=
  A.IsHistory h ∧
    ∀ (i : ℕ) (hi : i < h.length) (ho : A.owner (A.endPos (h.take i)) = .eve),
      h[i]'hi = σ.move (h.take i) ho

/-- The profile `prof r h ∈ {0,1}^ω` of a finite edge list: bit `i` is `true` iff `i < |h|` and
edge `i` of `h` has label `r`; it is `false` for `i ≥ |h|` (the padding of Remark 25). The profile
of Remark 25 for priority 3 is `prof 2`. -/
def prof [DecidableEq Λ] {A : Arena D Q Λ} (r : Λ) (h : List A.Edge) : ℕ → Bool := fun i =>
  if hi : i < h.length then decide ((h[i]'hi).label = r) else false

/-- The node of depth `n` on the branch `x`: its first `n` directions. -/
def prefixNode (x : Branch D) (n : ℕ) : Node D := (List.range n).map x

/-- The branches that visit nodes of `N` infinitely often: infinitely many prefixes of `x` lie in
`N`. Prefixes of different depths are different nodes, so "infinitely many depths" is "infinitely
many nodes". -/
def InfNodes (N : Set (Node D)) : Set (Branch D) := {x | {n | prefixNode x n ∈ N}.Infinite}

/-- The co-Büchi condition of Section 4.3: the branches that visit nodes of `N` finitely often,
"`{b ∈ 2^ω | b visits nodes from F finitely often}`". It is the complement of `InfNodes N`. -/
def FinNodes (N : Set (Node D)) : Set (Branch D) := {x | {n | prefixNode x n ∈ N}.Finite}

/-- An Fσ set of branches, "countable unions of closed sets" (Section 4.3), for the product of
discrete topologies `branchTopology D` on `D^ω`. Mathlib has `IsGδ` and no Fσ predicate; an empty
union is allowed through `C n = ∅`. -/
def IsFsigma (X : Set (Branch D)) : Prop :=
  ∃ C : ℕ → Set (Branch D), (∀ n, IsClosed[branchTopology D] (C n)) ∧ X = ⋃ n, C n

/-- `X` is a Boolean combination of `m` Fσ sets (Section 5.2.1): there are Fσ sets
`F 0, …, F (m-1)` and a set `S` of membership patterns such that a branch lies in `X` iff the set
of indices `j` with `x ∈ F j` belongs to `S`.

Every Boolean combination of the sets `F j` has this form (its truth value at `x` depends only on
the pattern `{j | x ∈ F j}`), and every such `X` is a Boolean combination of them (a finite union
over `S` of intersections of the `F j` and their complements). This is the form of Section 4.3,
"whether a branch belongs to `X` depends on which sets `F` are visited infinitely often". "At most
`m`" sets is the same notion: a pattern over fewer sets is padded by `∅`, which is Fσ
(`boolFsigma_mono` in the sanity file). -/
def BoolFsigma (m : ℕ) (X : Set (Branch D)) : Prop :=
  ∃ F : Fin m → Set (Branch D), (∀ j, IsFsigma (F j)) ∧
    ∃ S : Set (Set (Fin m)), X = {x | {j | x ∈ F j} ∈ S}

end Defs

/-- The strict lexicographic order on `{0,1}^ω`, with `false < true`: Mathlib's order on
`Lex (ℕ → Bool)`. Unfolded: at the first index where `f` and `g` differ, `f` has `false` and `g`
has `true` (`lexLt_iff` in the sanity file). -/
def LexLt (f g : ℕ → Bool) : Prop := toLex f < toLex g

section Tower

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-- `Wσ`, "the subset of branches that can be produced when Eve follows the strategy σ" (proof of
Proposition 23): the branches of the plays consistent with `σ`. -/
def Wsigma (σ : Strategy A .eve) : Set (Branch D) :=
  {x | ∃ π : ℕ → A.Edge, A.IsPlay π ∧ σ.Consistent π ∧ A.branch π = x}

/-- One edge of label `2` (priority 3) between depth `d` and the node `v`, on every σ-history that
reaches `v`: every σ-history whose end position has node `v` contains an edge of label `2` leaving
a node of depth at least `d`. With `d` the depth of the previous witness this is "all plays
consistent with σ necessarily use priority 2 between the previous witness node and `v`"
(Proposition 24, priority 3 in place of 2). Histories stand for plays: a play reaching `v` has a
σ-history ending at `v` as a prefix, and the edges between the two nodes are edges of that
prefix. -/
def SeesTopFrom (σ : Strategy A .eve) (v : Node D) (d : ℕ) : Prop :=
  ∀ h : List A.Edge, IsSigmaHistory A σ h → (A.endPos h).1 = v →
    ∃ (i : ℕ) (hi : i < h.length), d ≤ (h[i]'hi).src.1.length ∧ (h[i]'hi).label = 2

open Classical in
/-- The inductive definition of witnesses (Proposition 24), read along the node `v`. With
`w0 = A.init.1` the root, `lastWit σ v k` is the depth of the last witness among the prefixes of `v`
of depths `|w0|, |w0| + 1, …, |w0| + k`:
* at `k = 0` it is `|w0|`: "The root is a witness";
* the prefix `u` of `v` of depth `|w0| + k + 1` is a witness iff `SeesTopFrom σ u (lastWit σ v k)`,
  i.e. every σ-history reaching `u` has priority 3 between the previous witness and `u`; then the
  last witness is at depth `|w0| + k + 1`, otherwise it stays at `lastWit σ v k`.
Meaningful for nodes `v` that extend `w0` and `k ≤ |v| - |w0|`. -/
noncomputable def lastWit (σ : Strategy A .eve) (v : Node D) : ℕ → ℕ
  | 0 => A.init.1.length
  | k + 1 =>
    if SeesTopFrom σ (v.take (A.init.1.length + (k + 1))) (lastWit σ v k)
    then A.init.1.length + (k + 1) else lastWit σ v k

/-- `v` is a witness node (Proposition 24, priority 3 in place of priority 2): `v` extends the
root `w0`, and the last witness among the prefixes of `v` is `v` itself. The root is a witness;
a node strictly below the root is a witness iff every σ-history reaching it has priority 3 between
the previous witness and it. -/
def IsWitness (σ : Strategy A .eve) (v : Node D) : Prop :=
  A.init.1 <+: v ∧ lastWit σ v (v.length - A.init.1.length) = v.length

/-- The set of witness nodes. -/
def witSet (σ : Strategy A .eve) : Set (Node D) := {v | IsWitness σ v}

/-- The σ-histories that end at the position `(w, q)`. With finite `D` and `Q` this set is finite
(its histories have length `|w| - |w0|`). -/
def Hq (σ : Strategy A .eve) (w : Node D) (q : Q) : Set (List A.Edge) :=
  {h | IsSigmaHistory A σ h ∧ A.endPos h = (w, q)}

/-- `(w, q)` is σ-reachable: some σ-history ends at `(w, q)`. -/
def Reach (σ : Strategy A .eve) (q : Q) (w : Node D) : Prop := (Hq σ w q).Nonempty

/-- `f` is the lexicographic maximum of `S ⊆ {0,1}^ω`. -/
def IsLexGreatest (S : Set (ℕ → Bool)) (f : ℕ → Bool) : Prop :=
  f ∈ S ∧ ∀ g ∈ S, toLex g ≤ toLex f

/-- `λ q w`, the lexicographically maximal profile `prof 2 h` of the σ-histories `h` ending at
`(w, q)` (Remark 25, taken per state `q`). A lexicographic maximum is unique, so the value does
not depend on the choice made by `Classical.choose`. When the set of profiles has no maximum the
value is the constant `false`; with finite `D`, `Q` that happens exactly when `(w, q)` is not
σ-reachable, and `incrSet`, `decrSet` read `λ` only at σ-reachable `(w, q)`. -/
noncomputable def lam (σ : Strategy A .eve) (q : Q) (w : Node D) : ℕ → Bool := by
  classical
  exact if h : ∃ f, IsLexGreatest (prof 2 '' Hq σ w q) f then Classical.choose h else fun _ => false

/-- `k` is the depth of the previous `q`-reachable node on the path to `w`: the prefix of `w` of
depth `k` is the longest proper prefix `w'` of `w` with `(w', q)` σ-reachable. -/
def IsPrevReach (σ : Strategy A .eve) (q : Q) (w : Node D) (k : ℕ) : Prop :=
  k < w.length ∧ Reach σ q (w.take k) ∧ ∀ j, k < j → j < w.length → ¬ Reach σ q (w.take j)

/-- The nodes where the maximal profile for state `q` increases: `(w, q)` is σ-reachable, it has
a previous `q`-reachable node `w'` on its path, and `λ q w' <lex λ q w`. "From a node to its
child" of Remark 25 (one state) becomes "from a `q`-reachable node to the next `q`-reachable node
below it". -/
def incrSet (σ : Strategy A .eve) (q : Q) : Set (Node D) :=
  {w | Reach σ q w ∧ ∃ k, IsPrevReach σ q w k ∧ LexLt (lam σ q (w.take k)) (lam σ q w)}

/-- The nodes where the maximal profile for state `q` decreases: as `incrSet`, with
`λ q w <lex λ q w'`. -/
def decrSet (σ : Strategy A .eve) (q : Q) : Set (Node D) :=
  {w | Reach σ q w ∧ ∃ k, IsPrevReach σ q w k ∧ LexLt (lam σ q w) (lam σ q (w.take k))}

/-- The profile tower `W3' σ`: the branches of `Wσ` that (i) visit infinitely many witnesses, or
(ii) for some state `q`, visit finitely many decreases and infinitely many increases of the
maximal profile for `q` (Remark 25, `W2'`, with priority 3 and one maximal profile per state). -/
def W3' (σ : Strategy A .eve) : Set (Branch D) :=
  Wsigma σ ∩ (InfNodes (witSet σ) ∪ ⋃ q : Q, (FinNodes (decrSet σ q) ∩ InfNodes (incrSet σ q)))

end Tower

/-- **Theorem 6 of the note (profile tower).** For every prioritized game with three priorities
on a tree with finitely many directions and finitely many states, with `W1 = 2^ω` and `W2 = ∅` (`W3`
arbitrary, any initial position), and every winning strategy `σ` of Eve: the profile tower `W3' σ`
is contained in `W3` and is a Boolean combination of `2 |Q| + 2` Fσ sets.

Quantifier prefix: `∀ D Q` finite, `∀ G` with `G.W 0 = 2^ω`, `G.W 1 = ∅`, `∀ σ` winning;
conclusion `W3' σ ⊆ G.W 2 ∧ BoolFsigma (2 * |Q| + 2) (W3' σ)`. -/
def Statement : Prop :=
  ∀ (D Q : Type) [Fintype D] [Fintype Q] (G : PrioritizedGame D Q 3),
    G.W 0 = Set.univ → G.W 1 = ∅ →
    ∀ σ : Strategy G.toGame.arena .eve, G.toGame.IsWinning σ →
      W3' σ ⊆ G.W 2 ∧ BoolFsigma (2 * Fintype.card Q + 2) (W3' σ)

end BCMPK6
