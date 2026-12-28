# Cayley graphs of finite p-groups are Hamiltonian: a Lean formalization of Witte's theorem

Lean formalization of a published theorem. The theorem is D. Witte's (J. Combin. Theory Ser. B 40
(1986) 107-112), taken in the undirected form of Ghaderpour and Morris ([arXiv:1111.6216v1](https://arxiv.org/abs/1111.6216v1),
Proposition 3.1). The proof follows the cyclic-layer lemma of Maghsoudi, Marušič and Miraftab
([arXiv:2611.13415v1](https://arxiv.org/abs/2611.13415v1), Lemma 2.4 and Corollary 2.6). This is not a new result and not a solution of an
open question.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. Three
libraries are built:

- `WittePGroupHamiltonian`: `Statement.lean` (the definitions and the statement), `Sanity.lean`
  (satisfiability and boundaries), `Main.lean` (`main : Statement`).
- `CayleyPGroupTimesTwo`: six modules for the problem of Morris on `P × ℤ₂` (label words, the cyclic-layer lemma, `main_pgroup`). All six are in the
  import closure of `Witte.lean`, which proves `main_pgroup`: it imports `Parity` and `Sanity`;
  `Parity` imports `FactorGroup`; `FactorGroup` imports `Words`; `Words` and `Sanity` import
  `Statement`. `CayleyPGroupTimesTwo.Statement` (the open problem of Morris on `P × ℤ₂`) and
  `CayleyPGroupTimesTwo.AbelianStatement` are definitions of that work that come with the copied
  `Statement.lean`; nothing in this project proves them, and neither is the statement formalized here.
- `BurnsideBasis`: maximal subgroups and the Frattini quotient of a finite `p`-group.

## Formal scope

`WittePGroupHamiltonian.Statement`: for every prime `p`, every finite group `P` with `IsPGroup p P` (every element has
order a power of `p`) and `3 ≤ |P|`, and every `S ⊆ P` such that the Cayley graph
`SimpleGraph.mulCayley S` is connected, the graph has a Hamiltonian cycle (a closed walk
`c` with `c.IsHamiltonianCycle`). `WittePGroupHamiltonian.main` proves it. The intended axiom bound allows only
`propext`, `Classical.choice` and `Quot.sound`.

The sentence formalized is Proposition 3.1 of Ghaderpour and Morris, "(3.1)
Proposition (Witte [14]). If |G| is a power of some prime p, then every connected Cayley graph on G
has a hamiltonian cycle.", with the Cayley graph of their Notation 2.1 ("Its vertices are the
elements of G, and there is an edge joining g to gs for every g ∈ G and s ∈ S"). `Statement` adds
the bound `3 ≤ |P|`: on one or two vertices no simple graph has a Hamiltonian cycle
(`not_hasHamiltonianCycle_of_card_lt_three`, `two_vertices_fails`, `one_vertex_fails`). The bound
is the condition `p^n ≥ 3` of Theorem 1.1 of Maghsoudi, Marušič and Miraftab. Witte's own paper was
not read; its theorem is taken as these two papers state it.

**Shared Lean code.** The [product-group study](../../hamiltonian-cayley-p-times-two/) supplies all six `CayleyPGroupTimesTwo` modules. `Words` and `Sanity` match byte for byte, as do `BurnsideBasis/Maximal` and `BurnsideBasis/Frattini`. The files `Statement`, `FactorGroup`, `Parity` and `Witte` differ only in comments. Both trees contain `CayleyPGroupTimesTwo.layer_hamiltonian`. Here `WittePGroupHamiltonian.main` directly invokes `CayleyPGroupTimesTwo.main_pgroup` for the undirected p-group theorem. Its type `PGroupStatement` is `Statement` after unfolding definitions.

The step that the source paper takes from the literature
(the Burnside basis theorem, Lemma 2.3 there) is replaced by `BurnsideBasis.exists_hom_ker_eq`,
proved here.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `WittePGroupHamiltonian.main`, `WittePGroupHamiltonian.Statement`, `WittePGroupHamiltonian.AllCayleyHamiltonian`, `WittePGroupHamiltonian.HasHamiltonianCycle`, `CayleyPGroupTimesTwo.main_pgroup`, `CayleyPGroupTimesTwo.PGroupStatement` |
| `prop:range` | `WittePGroupHamiltonian.connected_iff_closure_eq_top`, `CayleyPGroupTimesTwo.reachable_mul_left`, `WittePGroupHamiltonian.not_hasHamiltonianCycle_of_card_lt_three`, `WittePGroupHamiltonian.two_vertices_fails`, `WittePGroupHamiltonian.one_vertex_fails`, `WittePGroupHamiltonian.empty_generators_fails`, `WittePGroupHamiltonian.connected_univ`, `WittePGroupHamiltonian.witness_main`, `WittePGroupHamiltonian.witness_two` |
| `lem:burnside` | `BurnsideBasis.isCoatom_normal_index`, `BurnsideBasis.card_quotient_isCoatom`, `BurnsideBasis.exists_hom_ker_eq`, `BurnsideBasis.frattini_quotient_elementary`, `BurnsideBasis.mem_frattini_iff_forall_hom` |
| `lem:words` | `CayleyPGroupTimesTwo.walkProd`, `CayleyPGroupTimesTwo.IsHamWord`, `CayleyPGroupTimesTwo.hasHamiltonianCycle_of_cyclic`, `CayleyPGroupTimesTwo.hasHamiltonianCycle_iff_exists_isHamWord` |
| `lem:reach` | `CayleyPGroupTimesTwo.LayerReach`, `CayleyPGroupTimesTwo.reachSubgroup`, `CayleyPGroupTimesTwo.eq_one_of_layer_const`, `CayleyPGroupTimesTwo.map_walkProd_update` |
| `lem:choice` | `CayleyPGroupTimesTwo.exists_hom_ne_one`, `CayleyPGroupTimesTwo.scaleHom`, `CayleyPGroupTimesTwo.exists_layer_hom` |
| `lem:layer` | `CayleyPGroupTimesTwo.IsLayerHamWord`, `CayleyPGroupTimesTwo.layer_hamiltonian_aux`, `CayleyPGroupTimesTwo.layer_hamiltonian`, `CayleyPGroupTimesTwo.walkProd_conj`, `CayleyPGroupTimesTwo.walkProd_conj_inv`, `CayleyPGroupTimesTwo.coe_walkProd` |

The directed form of Witte's theorem, stated for a Cayley digraph as a graph object, is not a
theorem of this project; `layer_hamiltonian` with one layer is its label-word form.

## Cited from the literature

These are cited in the note in unnumbered remarks and are not checked in Lean.

- D. Witte, *Cayley digraphs of prime-power order are hamiltonian*, J. Combin. Theory Ser. B 40
  (1986) 107-112: the theorem (Witte's paper cited, not read, as quoted by Ghaderpour and Morris,
  Proposition 3.1, and by Maghsoudi, Marušič and Miraftab, Corollary 2.6; ScienceDirect refused
  access to the text with HTTP 403 on 11 December 2026; missing: Witte's own statement and
  hypotheses).
- E. Ghaderpour, D. W. Morris, [arXiv:1111.6216v1](https://arxiv.org/abs/1111.6216v1): Proposition 3.1 (the sentence formalized),
  Notation 2.1 (the Cayley graph), Theorems 1.1 and 1.2 ("nontrivial"), Remark 1.3(3), and the
  mention in Section 3A of D. Witte, [Discrete Math. 38 (1982)](https://doi.org/10.1016/0012-365X%2882%2990174-1), Thm. 6.1 (Witte's 1982 paper cited,
  not read, as named there; ScienceDirect refused access with HTTP 403 on 11 December 2026).
- F. Maghsoudi, D. Marušič, B. Miraftab, [arXiv:2611.13415v1](https://arxiv.org/abs/2611.13415v1): Theorem 1.1 (every connected
  vertex-transitive graph of order `p^n ≥ 3` has a Hamiltonian cycle; "The condition p^n ≥ 3
  excludes only K2"), Section 1 (the folklore conjecture), Definition 2.1, Lemma 2.3 (the Burnside
  basis theorem, stated without proof), Lemma 2.4 and its proof (the route of the Lean proof),
  Claim 2.5 (not used), Corollary 2.6.
- K. Kutnar, D. Marušič, D. W. Morris, J. Morris, P. Šparl, [arXiv:1009.5795v3](https://arxiv.org/abs/1009.5795v3), Definition 1.1 (the
  same Cayley graph; quoted in `Statement.lean`).
- D. W. Morris, *Hamiltonian cycles in some easy Cayley graphs*, slides, UCLA, February 2015, slide
  6: "∃ ham cycle when r = 1 [Witte, 1986]" and the open problem "Find ham cycle when r = 2 (and
  |P₂| = ℤ₂)".
- Mathlib: `SimpleGraph.mulCayley`, `SimpleGraph.Walk.IsHamiltonianCycle`, `IsPGroup`,
  `IsPGroup.iff_card`, `frattini`.

## Reading of the source

These are our readings of the sources and the record of our search, stated in the note outside Lean.

- Proposition 3.1 of Ghaderpour and Morris, read literally, also covers `|G| = 1` and `|G| = 2`;
  the bound `3 ≤ |P|` of `thm:main` is the condition `p^n ≥ 3` of Theorem 1.1 of Maghsoudi,
  Marušič and Miraftab (remark of Section 1).
- `lem:layer` is Lemma 2.4 of Maghsoudi, Marušič and Miraftab with strong connectivity replaced by
  the reachability of every vertex of layer 0 from `(1, 0)`, and with the cycle given by its labels;
  Steps 2-4 of its proof follow their blocks `B_{z,i}`, representatives `r_j`, sets `T_j` and
  isomorphism `Ψ`, in label form, and the extremal homomorphism of `lem:choice` takes the place of
  their minimal generating set of `A/Φ(A)` (abstract, remarks of Sections 2 and 3).
- A search of 11 December 2026 (UTC): mathlib, GitHub repository search, formal-conjectures at
  commit a565539f, the titles of the 75 works citing Witte (1986) in the Semantic Scholar list; no
  Lean formalization of Witte's theorem by others was found by it. OpenAlex was not read (HTTP 429).

## Argued in the note

This is our own derivation, stated in the note outside Lean.

- Theorem 1.1 of Maghsoudi, Marušič and Miraftab implies `thm:main`: a connected Cayley graph of a
  finite `p`-group `P` with `|P| ≥ 3` is a connected vertex-transitive simple graph of order
  `|P| = p^n ≥ 3` (remark of Section 1, "stronger than Theorem 1").
