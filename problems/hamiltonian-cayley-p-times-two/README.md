# Hamiltonian cycles in Cayley graphs on P × Z₂ for odd p-groups with |P′| ≤ p² and exp(P′) dividing p

In his talk *Hamiltonian cycles in some easy Cayley graphs* (UCLA, February 2015, slide 6), D. W. Morris writes a finite
nilpotent group as G = P₁ × ⋯ × P_r with |P_i| a prime power, recalls that a Hamiltonian cycle exists when r = 1 (Witte,
1986), and states: "Open Problem. Find ham cycle when r = 2 (and |P₂| = Z₂)." So the question is: for every odd prime p,
every finite p-group P and every generating set S of P × Z₂, does the Cayley graph Cay(P × Z₂; S) have a Hamiltonian cycle?
When the commutator subgroup P' is cyclic, the answer is yes by Ghaderpour and Morris ([arXiv:1111.6216](https://arxiv.org/abs/1111.6216), Theorem 1.2). This
package answers a case of the authors' question: the answer is yes when P' has exponent dividing p and order at most p², which beyond
the cyclic case is the case P' ≅ C_p × C_p. For all other P it proves that the full assertion is equivalent to its
restriction to irredundant generating sets without a *central lift* (a Hamiltonian cycle of a quotient by a central subgroup
of prime order that lifts through the Factor Group Lemma), and it proves structure theorems for that remainder: switches
along translate cycles of any length that produce central lifts, and a theorem that the commutator form of the square switch
has no input on the wreath product C₃ ≀ C₃. Everything is checked in Lean 4 with mathlib.

## Our contribution

The theorems proved here, numbered as in the note (`hamiltonian-cayley-p-times-two.pdf`):

* **Theorem 5** (`allCayleyHamiltonian_of_small_commutator`): for every odd prime p and every finite p-group P whose commutator subgroup P' has order at most p² and exponent dividing p, every connected Cayley graph on P × Z₂ with at least three vertices has a Hamiltonian cycle; beyond P' cyclic this is the case P' ≅ C_p × C_p.
* **Theorems 4 and 7** (`statement_iff_residual`, `statement_iff_noLiftRemainderMin`, `pow_three_le_card_commutator`): the full assertion is equivalent to its restriction to irredundant generating sets that admit no central lift, outside the class of Theorem 5; in that remainder P' is cyclic or |P'| ≥ p³.
* **Theorem 9** (`forall_eq_inv_of_sameFibre`): for K ≤ Φ(P) normal and S an irredundant generating set, two distinct labels of S ∪ S⁻¹ in one coset of K × 1 are an odd label and its inverse.
* **Propositions 10 to 13** (`ec2_flat_of_invariant_stratum`, `centralLift_of_pairing`, `not_faithful_of_fibrePotential_level`, `exists_factorVolt_ne_of_label`): labellings invariant under a stratum translation carry voltage 1; a one-cycle labelling pairing nonzero with the voltage cochain gives a central lift; the voltage cochain is never a potential; labellings with bijective successor map and voltage ≠ c exist.
* **Theorem 14** (`exchange_eq_one_of_not_centralLift`): without a central lift every one-cycle labelling has voltage 1 and every switch along a T-closed set that stays one cycle has exchange product 1; a switch is one cycle when its return map is.
* **Theorems 15 and 16** (`centralLift_of_square_relator`, `centralLift_of_translateRungs`): a switch along a cycle C of the exchange permutation and its translate zC, of any length, with relator R_C ≠ 1 at a central level of order p carries the holonomy R_C² ≠ 1 and gives a central lift; the return law makes such a switch one cycle for every rotation σ(j) = j + k mod M with gcd(k + 1, M) = 1; the square switch is the case M = 4.
* **Proposition 17** (`wreathC3_no_commutator_relator`, `wreathC3_allCayleyHamiltonian`): on the wreath product C₃ ≀ C₃ with S = {(a, ζ), (b, 1)} no commutator [s, t⁻¹] of two labels lies in a central kernel minus 1, so the commutator form of the square switch has no input there; every connected Cayley graph on (C₃ ≀ C₃) × Z₂ is Hamiltonian (an instance of Theorem 5).
* **Propositions 18 to 20** (`jointCoverAt_iff`, `eq_or_inv_of_fibre_step`, `not_coboundary_of_connected`): joint covers by one-cycle switches exist exactly when one labelling of voltage ≠ 1 exists; steps of a switch inside one fibre are trivial or inversions; three certificate forms (coboundaries on all arcs, switch elements in a subgroup, Hamiltonian words that open with a closed walk of a central quotient) are excluded.

Proved again on the way, with credit: the Factor Group Lemma (Lemma 1; Kutnar, Marušič, Morris, Morris and Šparl,
[arXiv:1009.5795](https://arxiv.org/abs/1009.5795), Corollary 2.8; Ghaderpour and Morris, [arXiv:1111.6216](https://arxiv.org/abs/1111.6216), (2.4)), Witte's theorem for p-groups (Theorem 2;
D. Witte, [J. Combin. Theory Ser. B 40 (1986)](https://doi.org/10.1016/0095-8956%2886%2990068-7), with the proof of Maghsoudi, Marušič and Miraftab, [arXiv:2611.13415](https://arxiv.org/abs/2611.13415)), the
standard closed cases (Lemma 3), the Factor Group Lemma in voltage form (Proposition 6) and the classical lemma that a
noncyclic normal subgroup of a p-group, p odd, contains a normal subgroup C_p × C_p (Theorem 8; D. Gorenstein, *Finite
Groups*, Theorem 5.4.10).

## Result

Throughout, p is an odd prime, P a finite p-group, G = P × C₂ with C₂ = {1, ζ}, π : G → P the projection, z = (1, ζ), and a
label x ∈ S is odd when x₂ = ζ.

1. **Lemma 1 (Factor Group Lemma).** If φ : G → Q is onto, t is a |Q|-periodic word in S ∪ S⁻¹ whose prefixes are distinct
   modulo φ before |Q| and close modulo φ, and the period product has order |ker φ|, then t is a Hamiltonian cycle of
   Cay(G; S) when |G| ≥ 3.
2. **Theorem 2 (Witte).** For every prime p, every connected Cayley graph on a finite p-group with at least three elements
   has a Hamiltonian cycle.
3. **Lemma 3.** Cay(G; S) is Hamiltonian if z ∈ S, or if the odd labels generate P, or if a label (t, ζ) has t ∈ Z(P), or
   (with the assertion for smaller p-groups) if a label (t, 1) has 1 ≠ t ∈ Z(P).
4. **Theorem 4.** The assertion holds iff it holds in the residual case: induction hypothesis on smaller p-groups, z ∉ S,
   the odd labels not generating P, and no label x ≠ 1 with π(x) central.
5. **Theorem 5.** If |P'| ≤ p² and e^p = 1 for every e ∈ P', every connected Cayley graph on P × Z₂ with at least three
   vertices has a Hamiltonian cycle.
6. **Proposition 6.** A lift word at a surjection with kernel of prime order gives a Hamiltonian cycle; a one-cycle labelling
   with voltage ≠ 1 gives a lift word; having a central lift is monotone in S.
7. **Theorem 7.** The assertion is equivalent to its restriction to the triples of Theorem 4 with P outside the class of
   Theorem 5, no central lift, and S irredundant (every S \ {x} disconnects); in every such triple P' is cyclic or
   |P'| ≥ p³.
8. **Theorem 8.** Every noncyclic normal subgroup M of P contains N ≤ K with N ≤ Z(P), |N| = p, |K| = p², [K, P] ≤ N and K of
   exponent p; if P' is noncyclic the pair lies in P' ≤ Φ(P).
9. **Theorem 9.** If K ≤ Φ(P) is normal and S is an irredundant generating set, two distinct elements x, y of S ∪ S⁻¹ with
   x⁻¹y ∈ K × 1 satisfy y = x⁻¹, x₁ ∈ K and x₂ = ζ.
10. **Proposition 10.** For a stratum (N, K) and k ∈ K \ N, a section equivariant under c = (k, 1)N exists, and every
    c-invariant labelling of (P/N) × C₂ has voltage 1.
11. **Proposition 11.** A one-cycle labelling with labels in S ∪ S⁻¹ whose voltage cochain sums to a nonzero value gives a
    central lift.
12. **Proposition 12.** The voltage cochain is never a potential: a potential form forces a character to vanish on a
    nontrivial central element of the kernel.
13. **Proposition 13.** For a central kernel of odd order > 1, a symmetric generating set T and c central, some labelling in T
    with bijective successor map has voltage ≠ c.
14. **Theorem 14.** Without a central lift, every one-cycle labelling ℓ has voltage 1 and every switch of ℓ along a T-closed
    set U that stays one cycle has exchange product 1; conversely a nontrivial product gives a central lift; a switch is one
    cycle when its return map is.
15. **Theorem 15.** Four points x₀, zx₀, x₂, zx₂ in cyclic order on a one-cycle ℓ invariant under z, with labels σ, τ closing
    squares, and R = σ(ℓx₂)⁻¹τ(ℓx₀)⁻¹ ≠ 1 give a central lift; for σ = s, τ = s⁻¹, ℓx₂ = t, ℓx₀ = t⁻¹ the relator is
    [s, t⁻¹].
16. **Theorem 16.** Let C = (w₀, …, w_{m−1}) be a cycle of the exchange permutation T with zw₀ ∉ C, along which T, κ, ℓ
    commute with the translation by z, and R_C = ∏ κ(w_i) ℓ(w_{i+1})⁻¹. The exchange product over C ∪ zC is R_C²; if the
    switch along C ∪ zC is one cycle and R_C ≠ 1, there is a central lift; the switch is one cycle when the return map
    j ↦ σ(j) + 1 mod M on the M points reaches every index, in particular for σ(j) = j + k mod M with gcd(k + 1, M) = 1.
17. **Proposition 17.** On W = C₃ ≀ C₃ (order 81, generated by a and b, W' noncyclic) with S = {(a, ζ), (b, 1)}, no
    s, t ∈ S ∪ S⁻¹ have [s, t⁻¹] ∈ ker φ_N \ {1} for any central N; |W'| ≤ 9 with exponent 3, and every connected Cayley
    graph on W × Z₂ is Hamiltonian.
18. **Proposition 18.** At a central kernel of prime order, a joint cover of a target of voltage ≠ 1 by one-cycle switches
    exists iff some one-cycle labelling has voltage ≠ 1.
19. **Proposition 19.** For K ≤ Φ(P) normal, a step of a switch inside one coset of K × 1 is trivial or an inversion of an
    odd label in K × ζ; the rotation through two fibres has an explicit value.
20. **Proposition 20.** Three certificate forms are excluded: coboundaries on all arcs, switches with all switch elements in
    H, and Hamiltonian words that begin with a closed Hamiltonian walk of a central quotient when no central lift exists.

## How the proof works

* **Lifting through a central quotient.** For φ : G → Q with central kernel and a section s, a labelling ℓ of Q with one
  cycle has voltage V(ℓ) = ∏_q s(q) ℓ(q) s(q φ(ℓ q))⁻¹; its orbit word has period product V(ℓ), so V(ℓ) ≠ 1 at a kernel of
  prime order is a Hamiltonian cycle of Cay(G; S) by the Factor Group Lemma.
* **The class of Theorem 5.** It is closed under subquotients, so a strong induction on |P| runs inside it. After the closed
  cases of Lemma 3 a prism over a cycle of a subgroup of P^{ab} × C₂ has rotations whose voltages are commutators
  [c, t]^{±1}; not all vanish unless c is central. For |P'| = p² the commutator snake on a 2k × (r + 2) grid has voltage
  d^{1 - k(r+2)}, and Burnside's basis theorem chooses minimal generating subsets.
* **Exchange identity.** Switching ℓ to κ on a T-closed set U multiplies the voltage by ∏_{w∈U} v(w, κw) v(Tw, ℓ(Tw))⁻¹, the
  product over the T-cycles in U of their relators. A switch is one cycle when its return map on U is one cycle.
* **Translate holonomy.** Under a translation z preserving T, κ and ℓ along a T-cycle C, the relators of C and zC are equal, so
  the exchange product is R_C², which is ≠ 1 because p is odd.

## Formal verification

**Shared Lean code.** The [formalization of Witte’s theorem](../witte-pgroup-hamiltonian/) reuses the cyclic-layer lemma `CayleyPGroupTimesTwo.layer_hamiltonian` and the proof `main_pgroup` for finite p-groups. Here the product with the group of order two requires additional arguments, including the small-commutator theorem and the reduction of the remaining cases.

| Statement | What it says | Lean declaration |
|---|---|---|
| Lemma 1 | Factor Group Lemma: a periodic word that is a Hamiltonian cycle of a quotient and whose period product generates the kernel gives a Hamiltonian cycle | [`factor_group_lemma`](lean/CayleyPGroupTimesTwo/FactorGroup.lean#L70), [`factor_group_lemma_hasHamiltonianCycle`](lean/CayleyPGroupTimesTwo/FactorGroup.lean#L112) |
| Theorem 2 | Witte's theorem: every connected Cayley graph on a p-group with at least three elements is Hamiltonian | [`main_pgroup`](lean/CayleyPGroupTimesTwo/Witte.lean#L475), [`layer_hamiltonian`](lean/CayleyPGroupTimesTwo/Witte.lean#L465) |
| Lemma 3 | Closed cases: spanning subgraphs, z = (1, ζ) ∈ S, odd labels generating P, central labels | [`hasHamiltonianCycle_mono`](lean/CayleyPGroupTimesTwo/Reduction.lean#L26), [`hasHamiltonianCycle_of_mem_z`](lean/CayleyPGroupTimesTwo/Parity.lean#L266), [`hasHamiltonianCycle_of_odd_part`](lean/CayleyPGroupTimesTwo/Reduction.lean#L33), [`hasHamiltonianCycle_of_central_odd`](lean/CayleyPGroupTimesTwo/Central.lean#L218), [`hasHamiltonianCycle_of_central_even`](lean/CayleyPGroupTimesTwo/CentralEven.lean#L236) |
| Theorem 4 | The assertion is equivalent to its residual form | [`statement_iff_residual`](lean/CayleyPGroupTimesTwo/Residual.lean#L99), [`statement_of_residual`](lean/CayleyPGroupTimesTwo/Residual.lean#L57) |
| Theorem 5 | P' of order at most p² and exponent p: every connected Cayley graph on P × Z₂ is Hamiltonian | [`allCayleyHamiltonian_of_small_commutator`](lean/CayleyPGroupTimesTwo/SmallCommutator.lean#L32), [`hasHamiltonianCycle_of_card_commutator`](lean/CayleyPGroupTimesTwo/PrimeCommutator.lean#L99), [`hasHamiltonianCycle_of_commutator_snake`](lean/CayleyPGroupTimesTwo/CommutatorSnake.lean#L495) |
| Proposition 6 | Lift words and central lifts give Hamiltonian cycles; one-cycle labellings of voltage ≠ 1 give lift words; monotonicity in S | [`hasHamiltonianCycle_of_liftWordAt`](lean/CayleyPGroupTimesTwo/RemainderLift.lean#L42), [`liftWordAt_of_oneCycle`](lean/CayleyPGroupTimesTwo/RemainderLift.lean#L50), [`hasHamiltonianCycle_of_centralLift`](lean/CayleyPGroupTimesTwo/RemainderLift.lean#L157), [`centralLift_mono`](lean/CayleyPGroupTimesTwo/IrredundantLabels.lean#L29) |
| Theorem 7 | Exact reduction to irredundant label sets without a central lift, outside the class of Theorem 5; there P' is cyclic or has order at least p³ | [`statement_iff_noLiftRemainder`](lean/CayleyPGroupTimesTwo/RemainderLiftConfig.lean#L374), [`statement_iff_noLiftRemainderMin`](lean/CayleyPGroupTimesTwo/IrredundantLabels.lean#L83), [`pow_three_le_card_commutator`](lean/CayleyPGroupTimesTwo/CommutatorLocus.lean#L19) |
| Theorem 8 | Every noncyclic normal subgroup contains a central C_p × C_p stratum (classical) | [`forall_exists_stratum`](lean/CayleyPGroupTimesTwo/ElementaryNormal.lean#L472), [`stratumCp2_of_not_isCyclic`](lean/CayleyPGroupTimesTwo/ElementaryNormal.lean#L480), [`exists_stratum_le_commutator`](lean/CayleyPGroupTimesTwo/ElementaryNormal.lean#L491) |
| Theorem 9 | Same-fibre law for irredundant generating sets and K ≤ Φ(P) | [`forall_eq_inv_of_sameFibre`](lean/CayleyPGroupTimesTwo/SameFibre.lean#L161), [`closure_irredundant_of_connected`](lean/CayleyPGroupTimesTwo/SameFibre.lean#L170) |
| Proposition 10 | Labellings invariant under a stratum translation carry voltage 1 | [`ec2_flat_of_invariant_stratum`](lean/CayleyPGroupTimesTwo/EmptyCp2.lean#L217) |
| Proposition 11 | A one-cycle labelling pairing nonzero with the voltage cochain gives a central lift | [`centralLift_of_pairing`](lean/CayleyPGroupTimesTwo/VoltagePotential.lean#L123) |
| Proposition 12 | The voltage cochain is never a potential | [`not_faithful_of_fibrePotential_level`](lean/CayleyPGroupTimesTwo/VoltagePotential.lean#L138) |
| Proposition 13 | Labellings with bijective successor map and voltage ≠ c exist | [`exists_factorVolt_ne_of_label`](lean/CayleyPGroupTimesTwo/ExchangeBaseRef.lean#L138) |
| Theorem 14 | Exchange alternative at a central level, with the return-map law | [`exchange_eq_one_of_not_centralLift`](lean/CayleyPGroupTimesTwo/CrossFibre.lean#L64), [`centralLift_of_exchange_ne_one`](lean/CayleyPGroupTimesTwo/CrossFibre.lean#L40), [`isOneCycle_switchLabel_of_return`](lean/CayleyPGroupTimesTwo/ExchangeReturn.lean#L124) |
| Theorem 15 | Square switch: a nontrivial relator R gives holonomy R² and a central lift | [`centralLift_of_square_relator`](lean/CayleyPGroupTimesTwo/DoubleSwap.lean#L215), [`centralLift_of_commutator_relator`](lean/CayleyPGroupTimesTwo/DoubleSwap.lean#L315), [`isOneCycle_doubleSwap`](lean/CayleyPGroupTimesTwo/DoubleSwap.lean#L50), [`prod_exchangeFactor_doubleSwap`](lean/CayleyPGroupTimesTwo/DoubleSwap.lean#L171) |
| Theorem 16 | Translate cycles of any length: holonomy R_C², a central lift, and the return law for rotations | [`centralLift_of_translateRungs`](lean/CayleyPGroupTimesTwo/TranslateCycle.lean#L272), [`centralLift_of_translateCycle`](lean/CayleyPGroupTimesTwo/TranslateCycle.lean#L227), [`prod_exchangeFactor_translate`](lean/CayleyPGroupTimesTwo/TranslateCycle.lean#L181), [`isOneCycle_switchLabel_of_rungOrder`](lean/CayleyPGroupTimesTwo/TranslateCycle.lean#L57), [`backReturn_reach`](lean/CayleyPGroupTimesTwo/TranslateCycle.lean#L173) |
| Proposition 17 | On C₃ ≀ C₃ with S = {(a, ζ), (b, 1)} the commutator form of Theorem 15 has no input at any central level; all Cayley graphs on (C₃ ≀ C₃) × Z₂ are Hamiltonian | [`wreathC3_no_commutator_relator`](lean/CayleyPGroupTimesTwo/WreathC3.lean#L247), [`commutatorElement_eq_one_of_letters`](lean/CayleyPGroupTimesTwo/WreathC3.lean#L193), [`wreathC3_not_isCyclic_commutator`](lean/CayleyPGroupTimesTwo/WreathC3.lean#L161), [`wreathC3_smallCommutator`](lean/CayleyPGroupTimesTwo/TranslateCycle.lean#L327), [`wreathC3_allCayleyHamiltonian`](lean/CayleyPGroupTimesTwo/TranslateCycle.lean#L340) |
| Proposition 18 | Joint covers exist exactly when some one-cycle labelling has voltage ≠ 1 | [`jointCoverAt_iff`](lean/CayleyPGroupTimesTwo/ExchangeJoint.lean#L160) |
| Proposition 19 | Steps inside one fibre are trivial or inversions; the rotation through two fibres | [`eq_or_inv_of_fibre_step`](lean/CayleyPGroupTimesTwo/CrossFibre.lean#L89), [`exchangeValue_of_two_fibres`](lean/CayleyPGroupTimesTwo/CrossFibre.lean#L123) |
| Proposition 20 | Three certificate forms excluded | [`not_coboundary_of_connected`](lean/CayleyPGroupTimesTwo/SchreierCoboundary.lean#L96), [`not_dist_of_switch_mem`](lean/CayleyPGroupTimesTwo/SchreierSwitch.lean#L116), [`lf_passes_void`](lean/CayleyPGroupTimesTwo/SchreierLoopFreeWindow.lean#L149) |

The intended axiom bound for all declarations allows only `propext`, `Classical.choice` and `Quot.sound`. Argued outside Lean: the identification
of the quoted question with `Statement` (the reading in `Statement.lean`), the worked example's hand computation, and the
next statements of the note's last section. Credits (read sources, no third-party code is copied or adapted): D. W. Morris,
talk slides, UCLA, February 2015 (the question); E. Ghaderpour and D. W. Morris, [arXiv:1111.6216](https://arxiv.org/abs/1111.6216) (Theorem 1.2, (2.4), Lemma
3.3, Definition 5.1 and Lemma 5.2, the commutator snake and connected sums); K. Kutnar, D. Marušič, D. W. Morris, J. Morris
and P. Šparl, [arXiv:1009.5795](https://arxiv.org/abs/1009.5795) (Definition 1.1, Corollary 2.8, the Factor Group Lemma; Theorem 1.2 for the orders 2p, 2p²,
2p³); F. Lehner, F. Maghsoudi and B. Miraftab, [arXiv:2607.14440](https://arxiv.org/abs/2607.14440) (Theorem 1.1, the same orders); F. Maghsoudi, D. Marušič
and B. Miraftab, [arXiv:2611.13415](https://arxiv.org/abs/2611.13415) (Lemma 2.4, Corollary 2.6, the proof of Witte's theorem); D. Gorenstein, *Finite Groups*,
Theorem 5.4.10. Witte's theorem (D. Witte, [J. Combin. Theory Ser. B 40 (1986) 107–112](https://doi.org/10.1016/0095-8956%2886%2990068-7)) is cited through Maghsoudi, Marušič
and Miraftab.

[Guide](GUIDE.pdf) · [Research note](hamiltonian-cayley-p-times-two.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

```sh
cd lean
lake exe cache get
lake build
```
