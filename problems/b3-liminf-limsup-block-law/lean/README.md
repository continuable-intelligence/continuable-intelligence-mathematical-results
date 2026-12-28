# A block law between the lower and upper limits of the counting function of a B3 set

This Lean project accompanies the note by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The entry
point is `BThreeBlockLaw.lean`; the definitions and the statements are in `BThreeBlockLaw/Statement.lean`.

## Formal scope

`IsBThree A`: equal sums of two 3-element multisets of elements of `A` force equal multisets (the
condition `NtupleCondition A 3` of `erdos_41` in formal-conjectures). `lowerLimit A` and `upperLimit A`
are the lower and upper limits of `|A ∩ [1, N]| / N ^ (1/3)`; `blockProfile r i` is
`h_r(i) = max(0, (i + 1) ^ (1/3) - r i ^ (1/3))` and `blockSum r I` is
`S_I(r) = ∑_{1 ≤ i, j ≤ I} h_r(i) h_r(j) h_r(i + j)`.

- `Statement`: for every infinite `B₃` set `A` and every `I`, `l ^ 3 S_I(L / l) ≤ 6` with `l = lowerLimit A`,
  `L = upperLimit A` (`BThreeBlockLaw.main`).
- `DivergenceStatement`: for every `M` there is `I` with `M < S_I(1)` (`BThreeBlockLaw.main_divergence`).

The intended axiom bound for both declarations allows only `propext`, `Classical.choice` and `Quot.sound`.

The question in the sources is Erdős Problem 41 (is `l = 0` for every infinite `B₃` set?).
O'Bryant ([arXiv:2607.23795v2](https://arxiv.org/abs/2607.23795v2), Section 5.2) announces for a Part III a bound of the lower limit in terms of the
upper limit for odd `h`, without a formula there. We formulate the block sum and the two statements.
In a [later preprint](https://doi.org/10.5281/zenodo.25465347) (21 December 2026, after this note's
11 December 2026 release), Voskresenskii reports a different quantitative relation for odd `h ≥ 3`
and the sharper `l < 53/46` for infinite `B₃` sets. See the external literature below.
The law is empty at `l = 0` (`law_of_lowerLimit_eq_zero`):
it constrains only sets with `l > 0` and says nothing about whether `l = 0`.

`HelmStatement` (`l = 0 ∨ l < L`) and `not_tendsto_ratio` are Helm's theorem (1996): a Lean formalization of a
published theorem, credited to Helm, not a result of this work. `Extras.lean` adds statements around
`Statement` without changing it; `Sanity.lean` holds the satisfiability witness and the examples.

| Note | Lean declarations |
| --- | --- |
| `thm:law` | `BThreeBlockLaw.Statement`, `BThreeBlockLaw.main`, `BThreeBlockLaw.IsBThree`, `BThreeBlockLaw.ratio`, `BThreeBlockLaw.lowerLimit`, `BThreeBlockLaw.upperLimit`, `BThreeBlockLaw.blockProfile`, `BThreeBlockLaw.blockSum`, `BThreeBlockLaw.lowerLimit_mem` |
| `thm:div` | `BThreeBlockLaw.DivergenceStatement`, `BThreeBlockLaw.main_divergence`, `BThreeBlockLaw.harmonic_le_blockSum`, `BThreeBlockLaw.log_le_harmonic` |
| `cor:helm` (Lean formalization of a published theorem, Helm 1996) | `BThreeBlockLaw.HelmStatement`, `BThreeBlockLaw.helm`, `BThreeBlockLaw.helm_of_statements`, `BThreeBlockLaw.lt_of_statements`, `BThreeBlockLaw.not_tendsto_ratio` |
| `lem:bounded` | `BThreeBlockLaw.card_pow_le`, `BThreeBlockLaw.ncard_eq`, `BThreeBlockLaw.ratio_le_five`, `BThreeBlockLaw.isBoundedUnder_le`, `BThreeBlockLaw.isBoundedUnder_ge`, `BThreeBlockLaw.lowerLimit_nonneg`, `BThreeBlockLaw.lowerLimit_le_upperLimit`, `BThreeBlockLaw.upperLimit_le_five` |
| `lem:triples` | `BThreeBlockLaw.IsBThree.triple`, `BThreeBlockLaw.IsBThree.unique`, `BThreeBlockLaw.blk`, `BThreeBlockLaw.blk_disjoint`, `BThreeBlockLaw.triples`, `BThreeBlockLaw.card_triples`, `BThreeBlockLaw.triple_facts`, `BThreeBlockLaw.card_triples_le`, `BThreeBlockLaw.block_triples` |
| `lem:blocks` | `BThreeBlockLaw.eventual_bounds`, `BThreeBlockLaw.count_split`, `BThreeBlockLaw.block_lower`, `BThreeBlockLaw.lowProfile` |
| `lem:slack` | `BThreeBlockLaw.lowSum`, `BThreeBlockLaw.lowSum_le`, `BThreeBlockLaw.continuous_lowSum`, `BThreeBlockLaw.lowProfile_zero`, `BThreeBlockLaw.lowSum_zero` |
| `lem:strip` | `BThreeBlockLaw.blockProfile_one`, `BThreeBlockLaw.one_le_profile_one`, `BThreeBlockLaw.one_le_term` |
| `prop:sanity` | (a) `BThreeBlockLaw.isBThree_powers`, `BThreeBlockLaw.infinite_powers`, `BThreeBlockLaw.witness`; (b) `BThreeBlockLaw.cubes`, `BThreeBlockLaw.infinite_cubes`, `BThreeBlockLaw.not_isBThree_cubes`, `BThreeBlockLaw.limits_cubes`, `BThreeBlockLaw.cubes_fail`; (c) `BThreeBlockLaw.blocks10`, `BThreeBlockLaw.infinite_blocks10`, `BThreeBlockLaw.not_isBThree_blocks10`, `BThreeBlockLaw.ncard_blocks10_bounds`, `BThreeBlockLaw.limits_blocks10`, `BThreeBlockLaw.blockSum_one_one`, `BThreeBlockLaw.not_law_blocks10`; (d) `BThreeBlockLaw.blockProfile_two`, `BThreeBlockLaw.blockSum_two`; (e) `BThreeBlockLaw.law_of_lowerLimit_eq_zero` |

## Cited from the literature

The following comparisons are outside this Lean project.

- Aleksei Voskresenskii, “Upper Bounds, Coupling Laws, and First-Moment Barriers for Lower Densities of Infinite $`B_{2k+1}`$ Sets and Sidon Sequences (Erdős Problems 41 and 1191)”, Zenodo, DOI [10.5281/zenodo.25465347](https://doi.org/10.5281/zenodo.25465347), 21 December 2026,
  after this note's 11 December 2026 release. Theorem 2 reports `liminf A(N)/N^(1/3) < 53/46 ≈ 1.152174`
  for every infinite `B₃` set. Finite sets have lower limit zero. Theorem 1 gives a quantitative relation
  between the lower and upper limits of `A(N)/N^(1/h)` for infinite `B_h` sets at every odd `h ≥ 3`.
  This unrefereed preprint is outside this Lean project. We have not independently verified the proofs
  or rebuilt the reported Lean 4 development (mathlib v4.37.0). The author lists the exclusion
  of a positive limit in Theorem 1(b) among the formal results. That list does not include the full
  quantitative inequality in Theorem 1(a) or the bound in Theorem 2.
- T. F. Bloom, erdosproblems.com/41 (page last edited 6 April 2026): the question.
- formal-conjectures, `FormalConjectures/ErdosProblems/41.lean` at 8f228f29: `erdos_41`, `NtupleCondition`.
- K. O'Bryant, [arXiv:2607.23795v2](https://arxiv.org/abs/2607.23795v2), Section 5.2, p. 24: the announced Part III bound of the lower limit in terms
  of the upper limit for odd `h` and `d = 1`.
- M. Helm, [J. Number Theory 58 (1996) 124-129](https://doi.org/10.1006/jnth.1996.0069) (no `B₃` sequence has `A(x) ~ α x^(1/3)` with `α > 0`, and one
  with positive lower limit oscillates between dense stretches and long runs of nearly empty intervals; Lemma 1
  counts triples in windows by the distinct values `a + b - c`), and Progr. Math. 139 (1996) 465-469 (the
  two-sided count `S^(N)`) (as cited by Parobek, Introduction and Section 5).
  Helm's abstract of the J. Number Theory paper, as quoted in K. O'Bryant, A complete
  annotated bibliography of work related to Sidon sequences, [arXiv:math/0407117v1](https://arxiv.org/abs/math/0407117v1), entry [80]: no sequence
  with `A(n) ~ α n^(1/3)` is a `B₃` sequence.
- L. Parobek, github.com/doublegate/Erdos_41 at 7dc0a52ffe: `b3_liminf` paper (liminf ≤ 3^(1/3) in Lean,
  ≤ 1.199856; Lemma 1, the distinct values a_i + a_j - a_k; Section 5, Helm's two-sided count `S^(N)` and the
  bound `S^(N) ≤ 2N + 1` for `B₃` sequences) and the README, which retains Theorem 2.4 of the withdrawn
  manuscript (if `A(x)/x^(1/3)` tends to `c`, then `c = 0`).
- dhhjejjd, github.com/dhhjejjd/erdos-b3-density at 27912604fa: README (section "Consequence for counting
  functions": no `B₃` set has `A(t) = t^(1/3) p(log_q t) + o(t^(1/3))` with `p` positive, continuously
  differentiable and of period one) and 18 notes.
- jeanfelixM, github.com/jeanfelixM/open-math-agents: `typical-scales.md` at 33b59ac9 (concentration under
  positive lower limit; "each integer occurs at most twice") and `packed-sidon-blocks.md` at
  e8aabf84 (sets with positive upper limit and lower limit 0).
- laughingbear, github.com/laughingbear/erdos-sidon-liminf-lean at d5263990e0: Lean proof of the Sidon case
  `erdos_41.variants.pairwise`.
- G. Wang, W. Yang, [arXiv:2611.01871v2](https://arxiv.org/abs/2611.01871v2): infinite `B₃` sets with positive upper limit and lower limit 0 (Wang and
  Yang, as cited by Parobek and jeanfelixM).
- Our earlier note on the lower limit of a `B₃` set (`l ≤ 59/50`).

## Argued in the note

The attributions and comparisons in Sections 1, 3 and 5 lie outside Lean.

- That the corollary `l = 0 ∨ l < L` (`HelmStatement`) is Helm's theorem; it gives his form
  (`not_tendsto_ratio`), since a ratio `A(N)/N^(1/3)` tending to `α > 0` has `l = L = α`.
- That Helm's theorem is a case of three later results: the consequence for counting functions in the README
  of dhhjejjd (with `p` constant), Theorem 2.4 of Parobek's withdrawn manuscript, and the concentration
  theorem of `typical-scales.md` under positive lower limit.
- That the block law improves neither `l ≤ 3^(1/3)` and `l ≤ 1.199856` (Parobek) nor `l ≤ 59/50` (our earlier
  note).
- The formula for `φ_h` follows from Voskresenskii's logarithmic estimate. It bounds the lower limit
  for actual sets. The admissible region `Λ(L)` obtained from the block inequalities alone and the specific
  higher-order block sums in Section 5 are separate questions.
