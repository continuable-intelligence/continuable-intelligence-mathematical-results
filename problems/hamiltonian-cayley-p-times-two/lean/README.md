# Hamiltonian cycles in Cayley graphs on P × Z₂ for odd p-groups with |P′| ≤ p² and exp(P′) dividing p

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The toolchain is Lean `leanprover/lean4:v4.33.1` with mathlib at the commit fixed in `lake-manifest.json`. The entry point
is `CayleyPGroupTimesTwo.lean`, which imports every module. All names below lie in the namespace `CayleyPGroupTimesTwo`; the
library `BurnsideBasis` holds Burnside's basis theorem for finite p-groups (the Frattini subgroup and maximal subgroups).
The main theorem is `allCayleyHamiltonian_of_small_commutator` (`CayleyPGroupTimesTwo/SmallCommutator.lean`); the exact
reduction of the general case is `statement_iff_noLiftRemainderMin : Statement ↔ NoLiftRemainderMin`
(`CayleyPGroupTimesTwo/IrredundantLabels.lean`). The numbering below is that of the note.

## Formal scope

* `C2` is `Multiplicative (ZMod 2)`, the group of order two written multiplicatively, with generator `zeta` (ζ).
* The Cayley graph of `S` is mathlib's `SimpleGraph.mulCayley S`: vertices the group elements, `g` adjacent to `h ≠ g` when
  `h = g s` or `g = h s` for some `s ∈ S`; connectedness is mathlib's `Connected`.
* `HasHamiltonianCycle G`: some closed walk of `G` is a Hamiltonian cycle in mathlib's sense. `AllCayleyHamiltonian M`:
  every connected Cayley graph on `M` has one.
* `Statement`: for every odd prime `p` and every finite `p`-group `P` with `|P × C2| ≥ 3`, `AllCayleyHamiltonian (P × C2)`.
  This is the question as Morris posed it (the case r = 2 with P₂ of order two). `PGroupStatement`: the same for every
  finite `p`-group with at least three elements (Witte's theorem).
* `walkProd s i` is the prefix product `s 0 ⋯ s (i - 1)` of a word `s : ℕ → M`; `IsHamWord S s` says that the word has
  letters in `S ∪ S⁻¹`, closes after `|M|` letters and has distinct prefixes before.
* `ResidualStatement`: `Statement` for the triples with the induction hypothesis on smaller `p`-groups, `(1, ζ) ∉ S`, the
  odd labels not generating `P`, and no label `x ≠ 1` with `x.1` central.
* `LiftWordAt φ S`: a `|Q|`-periodic word in `S ∪ S⁻¹` whose prefixes are distinct modulo `φ` before `|Q|`, closing
  modulo `φ` with a nontrivial period product. `CentralLift P S`: such a word at some surjection with central kernel of
  prime order.
* `NoLiftRemainder`: `ResidualStatement` restricted to `P` outside the class of Theorem 5 and to `S` without a central
  lift. `NoLiftRemainderMin`: moreover every label is needed for connectedness.
* `ec2_StratumCp2 p P`: central `N` of order `p` inside `K` of order `p²` with `[K, P] ≤ N` and `K` of exponent `p`.
* `quotMap N` is the quotient map `P × C2 → (P ⧸ N) × C2`. For a section `s` of a surjection `φ` with central kernel,
  `cVolt φ s q x = s q · x · (s (q φ x))⁻¹` is the edge voltage, `succMap φ ℓ q = q φ(ℓ q)` the successor map of a
  labelling `ℓ`, `IsOneCycle f` says that the orbit of `1` under `f` runs through all of `Q` and closes, and
  `factorVolt φ s ℓ` is the product of the edge voltages of `ℓ` over all vertices.
* `switchLabel U κ ℓ` is `κ` on `U` and `ℓ` off `U`; `exchangeFactor ℓ κ T w = cVolt w (κ w) · cVolt (T w) (ℓ (T w))⁻¹`.
* `voltCochain θ q x` is the voltage read through a character `θ` of the centre into `ZMod n`.
* `exchangeValue T κ ℓ w = ∏_{i < m} κ (T^i w) · (ℓ (T^{i+1} w))⁻¹`, `m` the length of the `T`-cycle of `w`, is the
  relator of that cycle.
* `JointCoverAt`: a target labelling of voltage `≠ 1` with a family of one-cycle switched labellings whose edge counts
  cover it a number `M` of times, `p ∤ M`.
* `WreathC3` is the wreath product `C3 ≀ C3` in coordinates `(v₀, v₁, v₂, k)` over `ZMod 3`.

**Shared Lean code.** The [Witte project](../../witte-pgroup-hamiltonian/) reuses `CayleyPGroupTimesTwo.layer_hamiltonian` and `main_pgroup` from `Witte.lean`. The files `Words`, `Sanity`, `BurnsideBasis/Maximal` and `BurnsideBasis/Frattini` match exactly. The modules `Statement`, `FactorGroup`, `Parity` and `Witte` differ only in comments. The product theorem `allCayleyHamiltonian_of_small_commutator` and the reduction `statement_iff_noLiftRemainderMin` are specific to this project.

## Numbered statements and declarations

| In the note | Lean declarations |
|---|---|
| Lemma 1 | `factor_group_lemma`, `factor_group_lemma_hasHamiltonianCycle`, `IsHamWord`, `walkProd` |
| Theorem 2 | `main_pgroup`, `layer_hamiltonian`, `PGroupStatement` |
| Lemma 3 | `hasHamiltonianCycle_mono`, `hasHamiltonianCycle_of_mem_z`, `hasHamiltonianCycle_of_odd_part`, `hasHamiltonianCycle_of_central_odd`, `hasHamiltonianCycle_of_central_even` |
| Theorem 4 | `statement_iff_residual`, `statement_of_residual`, `ResidualStatement`, `Statement` |
| Theorem 5 | `allCayleyHamiltonian_of_small_commutator`, `hasHamiltonianCycle_of_card_commutator`, `hasHamiltonianCycle_of_commutator_snake`, `commutator_of_isSubquotient` |
| Proposition 6 | `hasHamiltonianCycle_of_liftWordAt`, `liftWordAt_of_oneCycle`, `hasHamiltonianCycle_of_centralLift`, `centralLift_mono`, `LiftWordAt`, `CentralLift` |
| Theorem 7 | `statement_iff_noLiftRemainder`, `statement_iff_noLiftRemainderMin`, `noLiftRemainder_of_noLiftRemainderMin`, `pow_three_le_card_commutator`, `NoLiftRemainder`, `NoLiftRemainderMin` |
| Theorem 8 | `forall_exists_stratum`, `stratumCp2_of_not_isCyclic`, `exists_stratum_le_commutator`, `ec2_stratumCp2_witness`, `ec2_StratumCp2` |
| Theorem 9 | `forall_eq_inv_of_sameFibre`, `closure_irredundant_of_connected` |
| Proposition 10 | `ec2_flat_of_invariant_stratum`, `quotMap`, `cVolt`, `factorVolt` |
| Proposition 11 | `centralLift_of_pairing`, `voltCochain` |
| Proposition 12 | `not_faithful_of_fibrePotential_level` |
| Proposition 13 | `exists_factorVolt_ne_of_label`, `succMap` |
| Theorem 14 | `exchange_eq_one_of_not_centralLift`, `centralLift_of_exchange_ne_one`, `isOneCycle_switchLabel_of_return`, `switchLabel`, `exchangeFactor`, `IsOneCycle` |
| Theorem 15 | `centralLift_of_square_relator`, `centralLift_of_commutator_relator`, `isOneCycle_doubleSwap`, `prod_exchangeFactor_doubleSwap`, `mul_self_ne_one_of_card_eq_prime` |
| Theorem 16 | `centralLift_of_translateRungs`, `centralLift_of_translateCycle`, `prod_exchangeFactor_translate`, `isOneCycle_switchLabel_of_rungOrder`, `rotReturn_reach`, `backReturn_reach`, `exchangeValue` |
| Proposition 17 | `wreathC3_no_commutator_relator`, `commutatorElement_eq_one_of_letters`, `wreathC3_card`, `wreathC3_isPGroup`, `wreathC3_closure`, `wreathC3_not_isCyclic_commutator`, `wreathC3_commutator_not_mem_center`, `wreathC3_smallCommutator`, `wreathC3_allCayleyHamiltonian`, `WreathC3` |
| Proposition 18 | `jointCoverAt_iff`, `JointCoverAt` |
| Proposition 19 | `eq_or_inv_of_fibre_step`, `exchangeValue_of_two_fibres` |
| Proposition 20 | `not_coboundary_of_connected`, `not_dist_of_switch_mem`, `lf_passes_void` |
| Example (Section 4) | `hasHamiltonianCycle_of_two_generators`, `snake_prod` |

Every declaration is intended to use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
