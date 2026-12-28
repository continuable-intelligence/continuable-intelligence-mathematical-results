# Zaremba's conjecture with the constant five for the integers 2^(5K-n) 7^n

This Lean project accompanies the note "Zaremba's conjecture with the constant five for the integers 2^(5K-n) 7^n"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ZarembaTwoSeven.lean`. The main theorem is `ZarembaTwoSeven.main`, of type
`ZarembaTwoSeven.Statement`; the definitions and the statement are in `ZarembaTwoSeven/Statement.lean`.

## Formal scope

`quotients a q`: the partial quotients of `a / q` for `0 ≤ a < q`, by the Euclidean algorithm (the last one is at
least two when `0 < a`). `IsZaremba A q`: some `a < q`, coprime to `q`, has all partial quotients at most `A`.
`Statement`: for all `k` and all `n < 2 ^ k`, `IsZaremba 5 (2 ^ (5 * 2 ^ k - n) * 7 ^ n)`. The proofs are intended to use no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`.

Zaremba's conjecture with the constant five asks for `IsZaremba 5 d` for every `d ≥ 2`; Hughes
(Edition 5, Conjecture 5, item 3) asks for it for every `7 ^ n`, `n ≥ 1`. We choose the mixed family.
The theorem gives multiples of each positive power of seven. For `n = 0` the members are powers of two, covered by Niederreiter's theorem (cited below).

The base pair `pair_32` is one fixed certificate (two words of lengths four and six), checked by the multiplication of
continuant matrices with `norm_num`; `mat_base_32` displays the two matrices.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ZarembaTwoSeven.main`, `ZarembaTwoSeven.Statement`, `ZarembaTwoSeven.IsZaremba`, `ZarembaTwoSeven.quotients` |
| `cor:multiple` | `ZarembaTwoSeven.multiple_seven_pow`, `ZarembaTwoSeven.exponent_bounds` |
| `prop:sanity` | `ZarembaTwoSeven.thirty_two_le`, `ZarembaTwoSeven.member_zero_zero`, `ZarembaTwoSeven.quotients_seven_thirty_two`, `ZarembaTwoSeven.quotients_first_seven`, `ZarembaTwoSeven.isZaremba_first_seven`, `ZarembaTwoSeven.not_isZaremba_four_six`, `ZarembaTwoSeven.isZaremba_zero_one` |
| `lem:words` | `ZarembaTwoSeven.mat`, `ZarembaTwoSeven.mat_append`, `ZarembaTwoSeven.mat_reverse`, `ZarembaTwoSeven.mat_den`, `ZarembaTwoSeven.coprime_word`, `ZarembaTwoSeven.quotients_word`, `ZarembaTwoSeven.isZaremba_word`, `ZarembaTwoSeven.Letters` |
| `lem:entries` | `ZarembaTwoSeven.fold`, `ZarembaTwoSeven.fold_entries` |
| `lem:fold` | `ZarembaTwoSeven.fold_word`, `ZarembaTwoSeven.fold_one`, `ZarembaTwoSeven.StartA`, `ZarembaTwoSeven.StartB`, `ZarembaTwoSeven.EndA`, `ZarembaTwoSeven.EndB` |
| `lem:pair` | `ZarembaTwoSeven.Pair`, `ZarembaTwoSeven.Pair.one`, `ZarembaTwoSeven.Pair.seven`, `ZarembaTwoSeven.pair_straight`, `ZarembaTwoSeven.pair_cross`, `ZarembaTwoSeven.sandwich_A`, `ZarembaTwoSeven.sandwich_B` |
| `lem:base` | `ZarembaTwoSeven.pair_32`, `ZarembaTwoSeven.mat_base_32` |
| `lem:pairs` | `ZarembaTwoSeven.pairs` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 3, the denominator of a pair is 5-Zaremba | `ZarembaTwoSeven.Pair.isZaremba` |
| Section 2, the matrix product, transpose, determinant and connector | `ZarembaTwoSeven.Mat.mul`, `ZarembaTwoSeven.Mat.tr`, `ZarembaTwoSeven.Mat.det`, `ZarembaTwoSeven.Mat.conn` |

Not used in the note: `ZarembaTwoSeven.Pair.int` and `ZarembaTwoSeven.Pair.half` (folds with the factors `2, …, 5`
and `5/2`, kept from the copied module), `ZarembaTwoSeven.witness_main` (the hypothesis of `Statement` is
inhabited).

## Outside the Lean project

### Cited from the literature
* Zhang, [arXiv:2605.02518v2](https://arxiv.org/abs/2605.02518v2), Section 1: Conjecture 1.1 (quoted in the note), "In fact, Zaremba conjectured that
  M = 5", Theorem 1.2 and Remark 1.3 (the conjecture announced with a large absolute constant, not with 5; preprint, v2 of
  8 May 2026).
* Dubno, [arXiv:2310.11279v1](https://arxiv.org/abs/2310.11279v1) (Amer. Math. Monthly 2024), Section 1: Definition 1 (A-Zaremba), the strong conjecture
  "every integer d ≥ 2 is 5-Zaremba", stated as a conjecture ("To this day, the conjecture remains unproven"); refereed
  (Amer. Math. Monthly 131 (2024), 530-535); Section 2: Niederreiter's powers of 2, 3, 5, Corollary 4, Algorithm 5,
  Corollary 7.
* Shulga, [arXiv:2310.09801](https://arxiv.org/abs/2310.09801) (Bull. LMS 2024): Theorem 1.2 (rad(q) - 1 for q ≠ 2^n, 3^n), Corollary 1.4 (2^n 3^m at
  5), Komatsu's 7^(c 2^n), odd c ≤ 11, at 3 (p. 2).
* Hughes, Edition 5 (2026-12-06), mathdiscoveries.org: Section 1 (Niederreiter, Komatsu), Theorem 1 (7^n with odd
  part ≤ 41 or n ∈ {43, 86} at 5), Section 6 (Mendès France's folding identity; Dubno's bound 6 for d = 7;
  Conjecture 5, item 3 and the sentence on Lemma 3(2), quoted in the note). Lean repository
  mathdiscoveries/zaremba-powers-of-7 at commit 8223da89fd: README read, not built.
* Correia, Zenodo [doi:10.5281/zenodo.24867026](https://doi.org/10.5281/zenodo.24867026), Version 2.0 (5 December 2026): Section 1 (Niederreiter, Mendès France),
  Theorem 1 (7^(c 2^j), c ∈ {43, 45}), Corollary 2 (odd part ≤ 45).
* Ziheng Wang, [Bounded continued fractions for powers of seven](https://hexagonmath.org/2612.03262v1),
  Hexagon 2612.03262v1 (17 December 2026), Theorem 1. For `n = c · 2^j`, positive odd `c` and `j ≥ 0`,
  the preprint reports at least `4 · 2^j` distinct reduced fractions of denominator `7^n` in `(0,1)`
  with canonical partial quotients at most five, four and three for `c ≤ 73`, `c ≤ 53`, `c ≤ 39` respectively.
  This unrefereed preprint reports Lean proofs (`Seven.many_5`, `Seven.many_4`, `Seven.many_3`).
* [SU-sakana, inazuma-7](https://github.com/SU-sakana/inazuma-7) (first commit 20 December 2026).
  The [multiplicity note](https://github.com/SU-sakana/inazuma-7/blob/330b49e69beae5956c8b8f1d455d4625b7de1f97/multiplicity.en.md) cites Wang's Lemma 3 and reports the same count for
  `c ≤ 99`, `c ≤ 59`, `c ≤ 41` at bounds five, four and three respectively. The
  [authors' statement](https://github.com/SU-sakana/inazuma-7/blob/330b49e69beae5956c8b8f1d455d4625b7de1f97/README.en.md) describes an unrefereed computational result without
  formal verification or a priority claim. Both sources postdate our 11 December 2026 release.
  We have not independently checked either report, rebuilt Wang's Lean project or run the repository checks.
* Moshchevitin and Shkredov, [arXiv:1911.07487](https://arxiv.org/abs/1911.07487), abstract: multiples q = O(p^C) of every prime p with partial quotients
  at most two.
* Niederreiter: bound 3 for the powers of 2 and of 3, bound 4 for the powers of 5 (cited, not read; as reported by
  Hughes and Correia, Section 1).
* Komatsu: bound 3 for 7^(c 2^j), odd c ≤ 11 (cited, not read; as reported by Hughes, Section 1, and Shulga, p. 2).
* Mendès France: the folding identity (cited, not read; as reported by Hughes, Section 6, and Correia, Section 1).
* Bourgain-Kontorovich (A = 50, density one) and Huang (A = 5, density one) (cited, not read; as reported by Dubno and
  Zhang, Section 1).
* Our note "Zaremba's conjecture for the powers of ten" (SOTA PROJECT, 2026): the fold of two fractions that differ
  by one half and the Lean modules `Words`, `Fold`, `Pairs` (copied; `pair_cross` generalized from the factor 5/2 to
  z/2, `Pair.seven` added).

### Reading of the sources
* Zhang, [arXiv:2605.02518](https://arxiv.org/abs/2605.02518): the abstract page of 2026-12-11 shows v1 of 4 May 2026, v2 of 8 May 2026 and no journal
  reference; neither that page nor the text of v2 mentions Lean.

### Scope
* `IsZaremba 5 (7 ^ n)` for every `n ≥ 1`; a constant `c < 4` with `IsZaremba 5 (2 ^ m * 7 ^ n)` for some `m ≤ c n`;
  `IsZaremba 4 (2 ^ (6 K - 1 - 2 n) * 7 ^ n)` for `K = 2 ^ k`, `n < K`; `IsZaremba 5 (2 ^ m * 11 ^ n)` with `m ≤ C n`;
  and `IsZaremba 5 d` for every `d ≥ 2` are the questions of the note's section "Further questions".
