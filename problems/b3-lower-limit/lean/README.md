# The lower limit of the counting function of a B3 set

This Lean project accompanies the note "The lower limit of the counting function of a B3 set" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `BThreeLowerLimit.lean`; the definitions and the statements are in
`BThreeLowerLimit/Statement.lean`.

## Formal scope

`IsBThree A` says that the sum of a multiset of three elements of `A` determines the multiset.
`lowerLimit A` is the lower limit of `|A ∩ [1, N]| / N ^ (1/3)`. The set need not be infinite.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BThreeLowerLimit.main`, `BThreeLowerLimit.Statement` |
| `thm:numeric` | `BThreeLowerLimit.main_numeric`, `BThreeLowerLimit.StatementNumeric` |
| `lem:upper` | `BThreeLowerLimit.moments_upper`, `BThreeLowerLimit.win_mul_le`, `BThreeLowerLimit.card_quads`, `BThreeLowerLimit.card_quads_le`, `BThreeLowerLimit.IsBThree.unique` |
| `lem:lower` | `BThreeLowerLimit.near_lower`, `BThreeLowerLimit.pairs_lower`, `BThreeLowerLimit.sum_blocks_le`, `BThreeLowerLimit.abel_le` |
| `lem:far` | `BThreeLowerLimit.far_lower`, `BThreeLowerLimit.far_mass`, `BThreeLowerLimit.far_energy`, `BThreeLowerLimit.abel_far`, `BThreeLowerLimit.weight_sum`, `BThreeLowerLimit.weight_energy` |
| `lem:area` | `BThreeLowerLimit.area_le`, `BThreeLowerLimit.area_lower`, `BThreeLowerLimit.poly_le` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Finiteness of the lower limit | `BThreeLowerLimit.card_pow_le`, `BThreeLowerLimit.isBoundedUnder` |
| Forms without the lower limit | `BThreeLowerLimit.eventual_bound`, `BThreeLowerLimit.frequently_lt` |
| The weaker bound from the near pairs alone | `BThreeLowerLimit.area_bound` |
| The limits | `BThreeLowerLimit.one_scale`, `BThreeLowerLimit.fixed_blocks`, `BThreeLowerLimit.at_limit`, `BThreeLowerLimit.in_blocks`, `BThreeLowerLimit.core` |

`profileSum m` is the number `σ_m` of the note and `area` is `T`.

## Outside the Lean project

### Cited from the literature
* The statements quoted in the remark of Section 1: Problem 41 of erdosproblems.com and its record there, the bounds
  `ℓ(A) ≤ 3^(1/3)` and `ℓ(A) ≤ 1.199856` of Parobek, the sentence of O'Bryant on odd `h`, and the constants of White
  (Corollary 2) and of Rechnitzer.

* Aleksei Voskresenskii, “Upper Bounds, Coupling Laws, and First-Moment Barriers for Lower Densities of Infinite $`B_{2k+1}`$ Sets and Sidon Sequences (Erdős Problems 41 and 1191)”, Zenodo, DOI [10.5281/zenodo.25465347](https://doi.org/10.5281/zenodo.25465347), 21 December 2026,
  after this note's 4 December 2026 release. Theorem 2 reports `liminf A(N)/N^(1/3) < 53/46 ≈ 1.152174`
  for every infinite `B₃` set. Finite sets have lower limit zero. Theorem 1 gives a quantitative relation
  between the lower and upper limits of `A(N)/N^(1/h)` for infinite `B_h` sets at every odd `h ≥ 3`.
  This unrefereed preprint is outside this Lean project. We have not independently verified the proofs
  or rebuilt the reported Lean 4 development (mathlib v4.37.0). The author lists the exclusion
  of a positive limit in Theorem 1(b) among the formal results. That list does not include the full
  quantitative inequality in Theorem 1(a) or the bound in Theorem 2.

### Argued in the note
* The bound `ℓ(A) ≤ 1.5155` in the remark of Section 1: an upper bound for the size of finite `B_3` sets bounds `ℓ(A)`, and
  the number `1.5155` is our computation from the constants of White (Corollary 2) and of Rechnitzer; not checked in Lean.

### Reading of the source
* That O'Bryant announces a bound of the lower limit in terms of the upper limit in a third part
  (remark of Section 1).
* That the definition of a `B_3` set and of the lower limit are those of the formal statement of the problem in the collection
  formal-conjectures (Section 5).
