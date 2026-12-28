# Harmonic intervals completed to two and the convergents of coth 1

This Lean project accompanies the note "Harmonic intervals completed to two and the convergents of coth 1" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `HarmonicTwoCount.lean`; the definitions and the statements are in
`HarmonicTwoCount/Statement.lean`.

**Shared Lean code.** All nine Lean files of [HarmonicIntervalTwo](../../harmonic-interval-value-two/) are included unchanged, namely `HarmonicIntervalTwo.lean` and the eight files `HarmonicIntervalTwo/*.lean`. That library proves finiteness for each fixed gcd bound. In `HarmonicTwoCount`, `Window` reuses `gcd_eq` and `length_eq` from [HarmonicSecondFloor](../../harmonic-interval-second-floor/) and `Conv` adapts its continued-fraction argument to coth(1). The theorem `main_explicit` bounds the count for each endpoint cutoff without a gcd restriction.

## Formal scope

`solutions` is the set of pairs `(a, b)` with `1 ≤ a ≤ b` and `1/a + ... + 1/b + 1/k = 2` for some `k ≥ 1`, with no
condition on `gcd (2 a - 1) (2 b + 1)`.
`Statement`: the number of solutions with `b ≤ X` is at most `C log log X` for all `X ≥ 3`, with one constant `C`.
`main_explicit` gives the explicit bound `nearBound + 3 log log X + 6`, and `main` the constant
`C = 50 (nearBound + 6) + 3`.
`ConvergentStatement`: for every `ε > 0` and all but finitely many solutions, with `d = gcd (2 a - 1) (2 b + 1)`, there
is an index `n` such that `(a + b) / (b - a + 1)` is the convergent of index `n` of `cosh 1 / sinh 1` and
`|(2 n + 3)³ (d² - (sinh 2 / 6) (2 n + 3 + 2 / (2 n + 3))) - sinh 2| ≤ ε`.
`solutions_finite_of_rung2`: if the set `rung2Set` of indices `n` for which `(sinh 2 / 6) (2 n + 3 + fpart n)` lies
within `21636 (2 n + 5) / Q (n + 1)` of the square of a natural number is finite, then `solutions` is finite.

| Note | Lean declarations |
| --- | --- |
| `thm:count` | `HarmonicTwoCount.main`, `HarmonicTwoCount.Statement`, `HarmonicTwoCount.main_explicit`, `HarmonicTwoCount.nearBound`, `HarmonicTwoCount.nearSide` |
| `thm:convergent` | `HarmonicTwoCount.main_convergent`, `HarmonicTwoCount.ConvergentStatement` |
| `thm:reduction` | `HarmonicTwoCount.solutions_finite_of_rung2`, `HarmonicTwoCount.far_square_window`, `HarmonicTwoCount.rung2Set` |
| `lem:cf` | `HarmonicIntervalTwo.seqK2_rec`, `HarmonicIntervalTwo.seqK2_pos`, `HarmonicIntervalTwo.cothOne_eq`, `HarmonicIntervalTwo.cothOne_eq_div`, `HarmonicIntervalTwo.delta_eq`, `HarmonicIntervalTwo.K1_eq`, `HarmonicTwoCount.get_cothOne`, `HarmonicTwoCount.convergent_eq`, `HarmonicTwoCount.Q_ge_pow` |
| `lem:exact` | `HarmonicTwoCount.quality_exact`, `HarmonicTwoCount.qual_eq`, `HarmonicTwoCount.qual_pos`, `HarmonicTwoCount.fpart_nonneg`, `HarmonicTwoCount.fpart_le_two` |
| `lem:second` | `HarmonicTwoCount.second_order`, `HarmonicTwoCount.Q_ratio_bounds`, `HarmonicTwoCount.K_ratio_bounds`, `HarmonicTwoCount.second_order_alg` |
| `lem:lattice` | `HarmonicTwoCount.exists_conv_of_quality`, `HarmonicTwoCount.cothOne_bounds`, `HarmonicIntervalTwo.decomp`, `HarmonicIntervalTwo.core`, `HarmonicIntervalTwo.exists_bracket` |
| `lem:error` | `HarmonicIntervalTwo.le_nine_mul`, `HarmonicIntervalTwo.large_facts`, `HarmonicIntervalTwo.err_bounds`, `HarmonicTwoCount.err_sharp`, `HarmonicTwoCount.limitErr_eq`, `HarmonicTwoCount.limitErr_bounds` |
| `lem:window` | `HarmonicTwoCount.window`, `HarmonicTwoCount.window_alg`, `HarmonicTwoCount.window_le_one`, `HarmonicTwoCount.tail_pow` |
| `lem:near` | `HarmonicTwoCount.nearSet_subset`, `HarmonicTwoCount.nearSet_ncard_le`, `HarmonicTwoCount.nearSet_finite`, `HarmonicTwoCount.nearSet` |
| `lem:gap` | `HarmonicTwoCount.far_gap`, `HarmonicTwoCount.far_eq`, `HarmonicTwoCount.gap_alg`, `HarmonicTwoCount.eq_alg`, `HarmonicTwoCount.window_one` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the pairs `(1, 1)`, `(1, 2)`, `(1, 3)` and not `(2, 2)` | `HarmonicTwoCount.one_one_mem`, `HarmonicTwoCount.one_two_mem`, `HarmonicTwoCount.one_three_mem`, `HarmonicTwoCount.two_two_not_mem` |
| `Statement`: the counted set is finite and every admissible `C` is positive | `HarmonicTwoCount.counted_finite`, `HarmonicTwoCount.constant_pos`, `HarmonicTwoCount.log_log_pos`, `HarmonicTwoCount.range_witness` |
| `ConvergentStatement`: its set lies in `solutions`, `ε = 1` is admissible, `2 n + 3 > 0` | `HarmonicTwoCount.convergent_subset`, `HarmonicTwoCount.convergent_witness`, `HarmonicTwoCount.window_den_pos` |
| Section 1, the constant `A` | `HarmonicIntervalTwo.bigA`, `HarmonicIntervalTwo.threshold`, `HarmonicIntervalTwo.bigA_le` |
| Section 2, `P`, `Q` and the complete quotients | `HarmonicIntervalTwo.P`, `HarmonicIntervalTwo.Q`, `HarmonicIntervalTwo.Q_step`, `HarmonicTwoCount.quot2_eq`, `HarmonicTwoCount.floor_quot2`, `HarmonicTwoCount.contsAux_eq`, `HarmonicTwoCount.convs_eq` |
| Section 3, equation (2) | `HarmonicIntervalTwo.err`, `HarmonicIntervalTwo.err_mul` |
| Section 3, proof of Lemma 7 | `HarmonicTwoCount.eta_sharp`, `HarmonicTwoCount.exp_quad`, `HarmonicTwoCount.inv_sq_close`, `HarmonicTwoCount.main_term`, `HarmonicTwoCount.product_close`, `HarmonicTwoCount.sharp_core`, `HarmonicIntervalTwo.exp_two_gt`, `HarmonicIntervalTwo.exp_two_lt` |
| Section 4, equation (3) and the index | `HarmonicTwoCount.divisor`, `HarmonicTwoCount.gcd_eq`, `HarmonicTwoCount.length_eq`, `HarmonicTwoCount.divisor_pos`, `HarmonicTwoCount.sq_divisor`, `HarmonicTwoCount.far_conv`, `HarmonicTwoCount.IsConvAt` |
| Section 4, equation (4) | `HarmonicTwoCount.err_eq_qual`, `HarmonicTwoCount.quality_of_conv` |
| Section 5, proof of Theorem 2 | `HarmonicTwoCount.exists_tail`, `HarmonicTwoCount.ratio_eq_conv`, `HarmonicTwoCount.ratio_eq_cast` |
| Section 5, proof of Theorem 1 | `HarmonicTwoCount.index_le_log`, `HarmonicTwoCount.log_seven_fifths`, `HarmonicTwoCount.log_five_lt`, `HarmonicTwoCount.log_bound` |

## Outside the Lean project

### Cited from the literature
* The sentence of Erdős and Graham (p. 34 of "Old and new problems and results in combinatorial number theory"), quoted
  in Section 1.
* The formal variant `erdos_288.variants.i2_card_eq_1` of formal-conjectures (`FormalConjectures/ErdosProblems/288.lean`,
  commit 9dcbeca), discussed in Sections 1 and 6.
* Ao Yuan and Qikai Gao study the [singleton case](https://github.com/AOZHIER/erdos-288-log-bounds), allowing the two intervals to overlap. In [v0.2.0-preprint](https://doi.org/10.5281/zenodo.25405572) (19 December 2026) they give a finiteness argument. Their Lean 4 theorem `singleton_finite_harmonic` in [v0.3.0](https://doi.org/10.5281/zenodo.25532621) (22 December 2026) proves finiteness of all triples $`0\le x\lt b`$, $`c\ge1`$ with $`H_b-H_x+1/c\in\mathbb Z`$, where $`H_j=\sum_{i=1}^{j}1/i`$. Putting $`x=a-1`$ and $`c=k`$ gives the closed-interval statement `erdos_288.variants.i2_card_eq_1`, proved explicitly in [v0.3.1](https://doi.org/10.5281/zenodo.25552148) (23 December 2026, 04:39 UTC). This covers all integer totals at once, including $`2`$.
* The separate paper and exact computation of 25 December 2026 give $`b\lt29{,}050{,}000`$ in [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and $`b\lt10{,}000{,}000`$ in [v0.5.0](https://doi.org/10.5281/zenodo.25630013). They classify the six triples $`(x,b,c)`$ for the plus sign. The triples $`(0,1,1),(0,2,2),(0,3,6)`$ have total $`2`$ and $`(1,2,2),(1,3,6),(2,6,20)`$ have total $`1`$. For total $`2`$ the triples $`(a,b,k)`$ are $`(1,1,1),(1,2,2),(1,3,6)`$, giving exactly $`[1,1]`$, $`[1,2]`$ and $`[1,3]`$. The classification has no end-to-end Lean proof in these releases. This Lean project checks neither external result.
* The bounds of J. He with OpenAI Codex agents (github.com/jasonjche/erdos-288, commit 9d532440, 17 December 2026;
  unrefereed private drafts): Theorem A and Section 9 of `results/logarithmic-count/note.tex`, and Section 1 of
  `results/logarithmic-count/companions/interpolation.pdf` (the bound `O(log B log log B)`, the bound
  `O_ε((log log B)³)` for the pairs with `n ≥ b^ε`, and the sentence on the scope `c = d`), quoted in the remark after
  Theorem 2. These are claims; they are not checked in Lean.
* The claim of OpenAI Codex and C. Davis (github.com/1337isnot1337/solved-conjectures, results/erdos-288-harmonic-intervals,
  12-13 December 2026, commits ef499451 and 2cb64226; no independent review, no Lean): for fixed `6/7 < θ < 1`, finiteness
  of the disjoint pairs `[a, b], [c, d]` in increasing order with positive integer total
  `m ≤ (log b) exp(-(log log b)^θ)`, `b ≥ 3`, which "includes each fixed total and allows both lengths to vary", quoted
  in the remark after Theorem 2. It is a claim; it is not checked in Lean. Its audit (`audit.md`) credits an earlier
  argument of the same project for fixed totals to c1-06: cited, not read, as reported there.
* Our earlier notes "Intervals whose harmonic sum and a unit fraction add up to two" (finiteness for every bound `G` on
  the greatest common divisor; Lemmas 4, 5, 6, 8 and 9 there, whose Lean proofs are the copied library
  `HarmonicIntervalTwo` of this project) and "Harmonic intervals and the continued fraction of sinh(1)/6" (the value 1),
  quoted in Sections 1 to 3.
* The expansion `coth 1 = [1; 3, 5, 7, ...]`, attributed to Lambert, in the remark after Lemma 3: cited, not read; its
  years and pages as listed in reference [2] of M. Waldschmidt's outline
  (swc-math.github.io/aws/2008/08WaldschmidtOutline.pdf: "17 (1761), 1768, p. 265-322").
* Fatou's theorem as quoted by A. Dujella ("Continued fractions and RSA with small secret exponent", [arXiv:cs/0402052v1](https://arxiv.org/abs/cs/0402052v1),
  p. 4), and Legendre's criterion in Mathlib (`Real.exists_rat_eq_convergent`), in the remark after Lemma 6. Fatou's
  paper: cited, not read, as cited by Dujella.

### Reading of the source
* That the texts of J. He with OpenAI Codex agents that we read mention neither `coth 1` nor continued fractions, in the
  remark after Theorem 2.
* That the separation theorem of the claim of OpenAI Codex and C. Davis is stated for all sufficiently large b, without
  an explicit threshold, in the remark after Theorem 2.

### Argued in the note
* The comparison in the remark after Theorem 2: by `HarmonicIntervalTwo.le_nine_mul` and
  `HarmonicIntervalTwo.large_facts` (`b ≤ 9 a`, `b³ < 512 k`), a solution with `a ≥ A` is a pair of the cited drafts with
  the singleton `[k, k]`, `k > b`, and start `a - 1 ≥ b / 9 - 1`, so the claimed bound `O_ε((log log B)³)` concerns it.
* The comparison in the remark after Theorem 2 with the claim of OpenAI Codex and C. Davis: by
  `HarmonicIntervalTwo.large_facts` (`b³ < 512 k`) a solution with `a ≥ A` is a disjoint pair with the singleton
  `[k, k]`, `k > b`, and total 2, and by `HarmonicTwoCount.nearSet_ncard_le` the solutions with `a < A` are finitely
  many; so the claim, if correct, gives the finiteness of `solutions`.

### Scope
* Is `rung2Set` finite? By `solutions_finite_of_rung2` a positive answer gives finiteness of `solutions`. The implication gives no converse.
* The [external Lean proof](https://doi.org/10.5281/zenodo.25552148) of `erdos_288.variants.i2_card_eq_1` settles singleton finiteness for every integer total. It leaves the index question above separate.
