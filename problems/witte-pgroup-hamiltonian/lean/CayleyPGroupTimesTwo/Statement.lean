import Mathlib

set_option autoImplicit false

/-!
# Hamiltonian cycles in Cayley graphs on `P × ℤ₂`, `P` a group of odd prime-power order

Sources:

* F. Maghsoudi, D. Marušič, B. Miraftab, *Hamilton cycles in vertex-transitive graphs of
  prime-power order*, arXiv:2611.13415v1, Sec. 1: "it is a folklore conjecture that every
  connected Cayley graph on at least three vertices has a hamiltonian cycle."
* K. Kutnar, D. Marušič, D. W. Morris, J. Morris, P. Šparl, *Hamiltonian cycles in Cayley graphs
  whose order has few prime factors*, arXiv:1009.5795v3, Definition 1.1: "Let S be a subset of a
  finite group G. The Cayley graph Cay(G; S) is the graph whose vertices are the elements of G,
  with an edge joining g and gs, for every g ∈ G and s ∈ S."
* D. W. Morris, *Hamiltonian cycles in some easy Cayley graphs*, talk slides, UCLA, February 2015,
  slide 6:
  "Question: What is the next best thing to abelian? Group theorist's answer: nilpotent.
  G = P1 × · · · × Pr, |Pi| = prime power pi^ki. ∃ ham cycle when r = 1 [Witte, 1986].
  (|G| = p^k) Open Problem. Find ham cycle when r = 2 (and |P2| = Z2)."
* E. Ghaderpour, D. W. Morris, *Cayley graphs on nilpotent groups with cyclic commutator subgroup
  are hamiltonian*, arXiv:1111.6216v1, Remark 1.3(3): "Every nilpotent group is a direct product
  of p-groups. For p-groups, it is known that every Cayley graph has a hamiltonian cycle [...].
  Unfortunately, we do not know how to extend this to direct products."
* D. Witte, *Cayley digraphs of prime-power order are hamiltonian*, J. Combin. Theory Ser. B 40
  (1986) 107-112 (through KMMMS Remark 1.3 and arXiv:2611.13415v1, Corollary 2.6).

`Statement` is Morris's open problem of 2015 (the case `r = 2` with `P₂ ≅ ℤ₂` of the folklore
conjecture for nilpotent groups): for every odd prime `p` and every finite `p`-group `P`, every
connected Cayley graph on `P × ℤ₂` with at least three vertices has a Hamiltonian cycle. The two
Sylow subgroups of `P × ℤ₂` are `P` and `ℤ₂`, so `r = 2` forces `p ≠ 2` and `P ≠ 1`; the second
condition is the source's "at least three vertices" (`3 ≤ |P × ℤ₂|`).

`AbelianStatement` (abelian groups) and `PGroupStatement` (Witte's theorem, `r = 1`) are
additional statements, checks credited in the note: the classical abelian
case and the base of the argument (the quotient of `P × ℤ₂` by its central subgroup of order two is
the `p`-group `P`).

Formal reading:

* `SimpleGraph.mulCayley S` (mathlib) is the Cayley graph: vertices the elements of the group,
  `g` adjacent to `h ≠ g` iff `h = g s` or `g = h s` for some `s ∈ S`. This is the source's
  undirected graph with an edge joining `g` and `gs` for `s ∈ S`; an element `s = 1` gives no edge
  (no loops in a simple graph) and `s`, `s⁻¹` give the same edges.
* "connected Cayley graph" is `(SimpleGraph.mulCayley S).Connected`.
* `HasHamiltonianCycle G`: some closed walk of `G` is a Hamiltonian cycle (mathlib's
  `Walk.IsHamiltonianCycle`: a cycle, hence of length at least three, through every vertex
  exactly once).
* `ℤ₂` is `C2 = Multiplicative (ZMod 2)`; a `p`-group is `IsPGroup p P` with `P` finite.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The cyclic group of order two, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The graph `G` has a Hamiltonian cycle. -/
def HasHamiltonianCycle {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ a : V, ∃ c : G.Walk a a, c.IsHamiltonianCycle

/-- Every connected Cayley graph on the group `M` has a Hamiltonian cycle. -/
def AllCayleyHamiltonian (M : Type) [Group M] [DecidableEq M] : Prop :=
  ∀ S : Set M, (mulCayley S).Connected → HasHamiltonianCycle (mulCayley S)

/-- **Morris's open problem (2015): `r = 2`, `P₂ ≅ ℤ₂`.** For every odd prime `p` and every
finite `p`-group `P`, every connected Cayley graph on `P × ℤ₂` with at least three vertices has
a Hamiltonian cycle. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      3 ≤ Fintype.card (P × C2) → AllCayleyHamiltonian (P × C2)

/-- **Additional statement: abelian groups (classical).** Every connected Cayley graph on a
finite abelian group with at least three vertices has a Hamiltonian cycle. -/
def AbelianStatement : Prop :=
  ∀ (A : Type) [CommGroup A] [Fintype A] [DecidableEq A],
    3 ≤ Fintype.card A → AllCayleyHamiltonian A

/-- **Additional statement: groups of prime-power order (Witte 1986).** Every connected Cayley
graph on a finite `p`-group with at least three vertices has a Hamiltonian cycle. -/
def PGroupStatement : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      3 ≤ Fintype.card P → AllCayleyHamiltonian P

end CayleyPGroupTimesTwo
