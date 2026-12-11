import Mathlib

set_option autoImplicit false

/-!
# Witte's theorem: Cayley graphs of finite `p`-groups are Hamiltonian

This project is a Lean formalization of a published theorem. The theorem is D. Witte's; the
proof formalized here follows the cyclic-layer lemma of Maghsoudi, Marušič and Miraftab.

Sources (quoted word for word from the saved texts):

* E. Ghaderpour, D. W. Morris, *Cayley graphs on nilpotent groups with cyclic commutator
  subgroup are hamiltonian*, arXiv:1111.6216v1, Sec. 3: "(3.1) Proposition (Witte [14]). If |G|
  is a power of some prime p, then every connected Cayley graph on G has a hamiltonian cycle."
  Reference [14] there: "D. Witte: Cayley digraphs of prime-power order are Hamiltonian,
  J. Combin. Theory Ser. B 40 (1986), no. 1, 107–112."
* F. Maghsoudi, D. Marušič, B. Miraftab, *Hamilton cycles in vertex-transitive graphs of
  prime-power order*, arXiv:2611.13415v1, Corollary 2.6: "[14] Every strongly connected Cayley
  digraph of a non-trivial finite p-group has a directed hamiltonian cycle." (their [14] is the
  same paper of Witte); Sec. 1: "it is a folklore conjecture that every connected Cayley graph
  on at least three vertices has a hamiltonian cycle."
* K. Kutnar, D. Marušič, D. W. Morris, J. Morris, P. Šparl, arXiv:1009.5795v3, Definition 1.1:
  "Let S be a subset of a finite group G. The Cayley graph Cay(G; S) is the graph whose
  vertices are the elements of G, with an edge joining g and gs, for every g ∈ G and s ∈ S."
  The same definition in the paper of Proposition 3.1 (Ghaderpour-Morris, Notation 2.1): "Its
  vertices are the elements of G, and there is an edge joining g to gs for every g ∈ G and
  s ∈ S."

The text of Witte's paper itself was not read; its statement is quoted as the two papers above
state it.

`Statement` is Proposition 3.1 of Ghaderpour-Morris (the undirected form of Witte's theorem)
with the convention "on at least three vertices" of the folklore conjecture: for every prime
`p` and every finite `p`-group `P` with `|P| ≥ 3`, every connected Cayley graph on `P` has a
Hamiltonian cycle. On one or two vertices no simple graph has a Hamiltonian cycle (a cycle has
length at least three), so the hypothesis `3 ≤ |P|` excludes exactly these two degenerate cases,
the range of Maghsoudi-Marušič-Miraftab, Theorem 1.1 (`p^n ≥ 3`, which excludes only `K_2`); for
a `p`-group it says that `P` is nontrivial and not of order two.

Formal reading:

* `SimpleGraph.mulCayley S` (mathlib) is the Cayley graph: vertices the elements of the group,
  `g` adjacent to `h ≠ g` iff `h = g s` or `g = h s` for some `s ∈ S`. This is the source's
  undirected graph with an edge joining `g` and `gs` for `s ∈ S`; an element `s = 1` gives no
  edge (no loops in a simple graph) and `s`, `s⁻¹` give the same edges.
* "connected Cayley graph" is `(SimpleGraph.mulCayley S).Connected`.
* `HasHamiltonianCycle G`: some closed walk of `G` is a Hamiltonian cycle (mathlib's
  `Walk.IsHamiltonianCycle`: a cycle, hence of length at least three, through every vertex
  exactly once).
* "|G| is a power of some prime p" is `IsPGroup p P` with `P` finite and `p` prime.

The bodies of `HasHamiltonianCycle` and `AllCayleyHamiltonian` are the bodies used for the
same notions in a companion formalization on `P × ℤ₂`, so that the theorem proved there for
`p`-groups is this `Statement` by definition.
-/

namespace WittePGroupHamiltonian

open SimpleGraph

/-- The graph `G` has a Hamiltonian cycle. -/
def HasHamiltonianCycle {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ a : V, ∃ c : G.Walk a a, c.IsHamiltonianCycle

/-- Every connected Cayley graph on the group `M` has a Hamiltonian cycle. -/
def AllCayleyHamiltonian (M : Type) [Group M] [DecidableEq M] : Prop :=
  ∀ S : Set M, (mulCayley S).Connected → HasHamiltonianCycle (mulCayley S)

/-- **Witte's theorem (1986), undirected form (Ghaderpour-Morris, Proposition 3.1).** For every
prime `p` and every finite `p`-group `P` with at least three elements, every connected Cayley
graph on `P` has a Hamiltonian cycle. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      3 ≤ Fintype.card P → AllCayleyHamiltonian P

end WittePGroupHamiltonian
