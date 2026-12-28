# harmonic-interval-comparable

Lean project for the finiteness of the pairs of intervals of positive integers with an integral sum of
reciprocals whose larger right end is at most a fixed power of the smaller one (Erdős Problem 288, the case of
comparable right ends), and for the localization of all other solutions.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `HarmonicComparable.lean`; the statement is in `HarmonicComparable/Statement.lean`.

## Formal scope

`Statement`: for every `K`, the set of `erdos_288` of formal-conjectures (pairs `I : Fin 2 → ℕ+ × ℕ+` with
`(I j).1 ≤ (I j).2` and `∑ j, ∑ n ∈ Set.Icc (I j).1 (I j).2, n⁻¹ = n` for some `n : ℕ+`) restricted to pairs with
`max (I 0).2 (I 1).2 ≤ (min (I 0).2 (I 1).2) ^ K` is finite (Theorem 1 of the note; the restriction is ours).
`main : Statement`. `localization K`: the pairs of the set of `erdos_288` that are not `LocalForm K` form a finite
set (Theorem 2); `LocalForm K I` says that one interval `[c, d]` lies below the other `[a, B]` with `2c ≤ d`,
`2 (B - a + 1) < d`, `d ^ K < B`, and that the value `m` of the sum satisfies `0 < m - H(c, d)` and
`(m - H(c, d)) d ^ (K - 1) < 1`. `Statement` does not imply `erdos_288`: pairs with `B > d ^ K` are outside it.
`finite_iff_exists_Q`: the set of `erdos_288` (`SolSet`) is finite if and only if `Q K` is finite for some `K`,
`Q K` being the set of `(c, d, a, B)` with `1 ≤ c ≤ d < a ≤ B`, `2c ≤ d`, `2 (B - a + 1) < d`, `d ^ K < B` and
`H(c, d) + H(a, B) ∈ ℕ`; `finite_Q_of_finite`: if it is finite, `Q K` is finite for every `K`.

Proof: Lemma 3 (`sieve`) and a Bertrand prime (`exists_sieve_prime`, `length_lt`); intersecting pairs
(`two_finite`); the prime-supply inequalities (`card_primes_density`, `exists_spread_primes`,
`primeCounting_le_quarter`); the shape of a large disjoint pair (`lower_half`, `top_short`, `residue_r1`);
the divided-difference exclusion (`dd_gap`) and the residue theorem for every polynomial range
(`band_exclusion`); then `large_form`, `disjoint_bound` and `main`, and `local_or_bound`, `small_bound` and
`localization`. Satisfiability witness: `comparable_nonempty` (the pair `[1, 1], [1, 1]`). The proofs are intended to use no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicComparable.main`, `HarmonicComparable.Statement`, `HarmonicComparable.ends_lt`, `HarmonicComparable.disjoint_or`, `HarmonicComparable.pair_sum_int`, `HarmonicComparable.sum_Icc_pnat`, `HarmonicComparable.toFinset_Icc_eq` |
| `thm:local` | `HarmonicComparable.localization`, `HarmonicComparable.LocalForm`, `HarmonicComparable.local_or_bound`, `HarmonicComparable.small_bound`, `HarmonicComparable.upper_bounded`, `HarmonicComparable.tail_scaled` |
| `lem:sieve` | `HarmonicComparable.sieve`, `HarmonicComparable.padicNorm_double_sum_eq_one`, `HarmonicComparable.padicNorm_one_div` |
| `cor:lengths` | `HarmonicComparable.exists_sieve_prime`, `HarmonicComparable.length_lt`, `HarmonicComparable.pair_length_lt` |
| `lem:intersect` | `HarmonicComparable.two_finite`, `HarmonicComparable.StatementTwo`, `HarmonicComparable.connected_finite`, `HarmonicComparable.StatementConnected`, `HarmonicComparable.connected_bound`, `HarmonicComparable.ends_lt_bound`, `HarmonicComparable.bound` |
| `lem:primes` | `HarmonicComparable.card_primes_density`, `HarmonicComparable.four_pow_le_bertrand`, `HarmonicComparable.prod_small_le`, `HarmonicComparable.prod_large_le`, `HarmonicComparable.bertrandPrimes`, `HarmonicComparable.exists_spread_primes`, `HarmonicComparable.exists_block`, `HarmonicComparable.exists_spread`, `HarmonicComparable.pow_primeCounting_le`, `HarmonicComparable.pow_card_big_le`, `HarmonicComparable.primeCounting_le_quarter` |
| `lem:lower` | `HarmonicComparable.lower_half`, `HarmonicComparable.tail_lt`, `HarmonicComparable.harmonic_le_log`, `HarmonicComparable.one_div_le_log_sub`, `HarmonicComparable.sum_Icc_le` |
| `lem:short` | `HarmonicComparable.top_short`, `HarmonicComparable.top_short_core`, `HarmonicComparable.top_not_dvd`, `HarmonicComparable.choose_le_pow_primeCounting`, `HarmonicComparable.pow_le_choose_mul`, `HarmonicComparable.pow_sqrt_lt_two_pow` |
| `lem:residue` | `HarmonicComparable.residue_r1`, `HarmonicComparable.clear_denoms`, `HarmonicComparable.not_dvd_prod` |
| `thm:dd` | `HarmonicComparable.dd_gap`, `HarmonicComparable.dd_core`, `HarmonicComparable.dd_phi`, `HarmonicComparable.pf1`, `HarmonicComparable.pf2` |
| `thm:bands` | `HarmonicComparable.band_exclusion`, `HarmonicComparable.band_base`, `HarmonicComparable.band_step`, `HarmonicComparable.supply_ok`, `HarmonicComparable.ex`, `HarmonicComparable.poly_le_two_pow` |
| `lem:large` | `HarmonicComparable.large_form` |
| `cor:bound` | `HarmonicComparable.disjoint_bound` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, remark: the pair `[1, 1], [1, 1]` lies in the set for every `K` | `HarmonicComparable.comparable_nonempty`, `HarmonicComparable.onesPair`, `HarmonicComparable.onesPair_sum` |
| Section 2, remark on the boundary: outside a finite set every pair is `K`-local | `HarmonicComparable.localization` |
| Section 7, last paragraph: `erdos_288` is finite iff `Q K` is finite for some `K`, and then for every `K` | `HarmonicComparable.finite_iff_exists_Q`, `HarmonicComparable.finite_Q_of_finite`, `HarmonicComparable.Q`, `HarmonicComparable.SolSet`, `HarmonicComparable.localForm_mem`, `HarmonicComparable.pairLow_mem`, `HarmonicComparable.pairLow_injOn`, `HarmonicComparable.sum_pairLow`, `HarmonicComparable.pairLow`, `HarmonicComparable.pairHigh` |

**Shared Lean code.** `HarmonicComparable/Connected.lean` copies the two parts of [Theorem 1 on connected unions](../../harmonic-interval-connected/) into the `HarmonicComparable` namespace. It proves `StatementConnected` by `connected_finite` and `StatementTwo` by `two_finite`. The modules `Bound`, `Valuation` and `Transfer` carry over with the same renaming. `Main.lean` uses `two_finite` for the intersecting branch and `disjoint_bound` for the disjoint branch of the comparable-endpoint theorem.

### Cited from the literature
* The question in the words of Erdős and Graham (1980, p. 34), of erdosproblems.com/288, and the statement
  `erdos_288` of formal-conjectures (commit f606af1), quoted in Section 1.
* N. Gupta, reduction `Erdos288.erdos_288.variants.k_intervals.R1` (PR #2237, merged 26 November 2026), lemma
  `prime_avoids_blocks` (cited, not read; as quoted in the Left to Solve agent notes of 28 November 2026): no element of
  the intervals is divisible by `p`, with the hypothesis `K M M! < p` and right ends at most `M p` (remark after Lemma 3).
* R. Nayak, research note (May 2026; prepared with a language model, not refereed): Theorem 3.2 (intersecting
  pairs), Theorem 7.1 (`L < b/K` for every `K`), Corollary 5.2 ("Large-prime mirror law"), Theorem 9.3 (`log d ~ b/L` when
  `L = o(b / log b)`), Corollary 4.3 (`c < b Λ_b` for fixed `b`, `Λ_b = lcm(1, ..., b)`).
* D. Canter (director), github.com/dcanter64/erdos-288, RESULTS-2026-11-20.md (developed by language models, not
  refereed; called claims): `L = o(b / log b)` for the upper length, and `a ≤ b/2` for large disjoint solutions. Its route
  uses a theorem of Ramachandra and Shorey and a theorem of Baker, Harman and Pintz (cited, not read; as used by
  Canter); the proof of Nayak's Theorem 9.3 uses `log lcm(1, ..., b) = b + o(b)`.
* 1337isnot1337/solved-conjectures, scale-separation.md (issue #1132, comments of 28 November 2026; unrefereed): a
  statement along disjoint solutions (`L log d ~ b`, `log d >> (log b)^{3/2}/sqrt(log log b)`, the upper
  contribution below every fixed negative power of `b`).
* Left to Solve, agent notes of 1 and 2 December 2026 on `Erdos288.erdos_288.variants.i2_card_eq_1`: the
  localization for a single upper element.
* [`jasonjche/erdos-288`](https://github.com/jasonjche/erdos-288), [`MomentCase.lean`](https://github.com/jasonjche/erdos-288/blob/main/results/moment-separation/MomentCase.lean)
  (note dated 16 December 2026, repository created 17 December). `Erdos288.moment_case` proves finiteness for ordered interval pairs
  with an integral sum and `100 log log r · log s ≤ (log r)²`, where `r` is the smaller right endpoint and `s` the larger left endpoint.
  Overlap is allowed. For fixed `K` on `S_K`, both right endpoints and `s` are at most `r^K`, so the inequality holds for large `r`
  and only finitely many tuples remain for bounded `r`. This implies Theorem 1.
* Q. Gao and A. Yuan, [`AOZHIER/erdos-288-log-bounds`](https://github.com/AOZHIER/erdos-288-log-bounds).
  [v0.3.0](https://doi.org/10.5281/zenodo.25532621), 22 December 2026, proves `singleton_finite_harmonic` in Lean.
  [v0.3.1](https://doi.org/10.5281/zenodo.25552148), 23 December, adds the closed-interval formal-conjectures statement
  `Erdos288.erdos_288.variants.i2_card_eq_1`. After the 23 December snapshot, [v0.4.0](https://doi.org/10.5281/zenodo.25619559)
  and [v0.5.0](https://doi.org/10.5281/zenodo.25630013) of 25 December give a written and computational classification.
  The latter gives `b < 10,000,000`. For `0 ≤ x < b` and `c ≥ 1` the complete list for `H(x+1,b) + 1/c ∈ ℤ` is
  `(0,1,1), (0,2,2), (1,2,2), (0,3,6), (1,3,6), (2,6,20)`. This list goes beyond the Lean finiteness theorem.
* J. Lim and S. Steinerberger, [arXiv:2405.11354v3](https://arxiv.org/abs/2405.11354v3), Theorems 1 and 2, and erdosproblems.com/314 (the exponent 2 is
  believed best possible): remark of Section 7.
* Mathlib, `Mathlib/NumberTheory/Bertrand.lean`: the bound of the factors at primes up to `2n/3` in
  `prod_small_le` is adapted from the proof of `Nat.centralBinom_le_of_no_bertrand_prime`.

### Reading of the source
* That the pairs of `erdos_288` are ordered (remark of Section 1).
* That the statement of scale-separation.md is stronger than Theorem 2 along disjoint solutions, and that Theorem 2 was
  obtained independently of it (kernel proof 2026-12-04) (remark after Theorem 2).
* The Lean proofs here predate and are independent of the moment and singleton results of 16–25 December 2026.
* That the conclusion of Lemma 3 appeared earlier in Gupta's lemma, the dates of the merge (as the quoting note says) and
  of the platform record, and the comparison of the two hypotheses (remark after Lemma 3).
* That Nayak's Theorem 3.2 is stronger than Lemma 5 and his Theorem 7.1 stronger than Lemma 8, that Lemma 9 is his
  Corollary 5.2, and that Canter's `a ≤ b/2` rests on the same two estimates as Lemma 7 (remarks after Lemmas 5, 7, 8, 9).
* That Theorems 1 and 2 are not stated in Canter's or Nayak's text, and that the proof of the note uses none of the tools
  of their route (remark of Section 6); that Theorem 2 concerns the distance of `H(c, d)` to an integer from below, in
  comparison with Lim and Steinerberger (remark of Section 7).

### Argued in the note
* Theorems 1 and 2 follow from statements read in Canter and Nayak: Canter's `L = o(b / log b)` with Nayak's Theorems
  9.3 and 3.2 gives Theorem 1; with Nayak's Corollary 4.3 and Canter's `a ≤ b/2` also Theorem 2 (remark of Section 6).
* For disjoint pairs Theorem 1 follows from the statement of scale-separation.md (remark after Theorem 2).

### Next question
* Is there a fixed `K` such that the set `Q K` of `(c, d, a, B)` with `1 ≤ c ≤ d < a ≤ B`, `2c ≤ d`, `2 (B - a + 1) < d`,
  `B > d ^ K` and `H(c, d) + H(a, B) ∈ ℕ` is finite?

Finiteness for [pairs separated by a gap](../../harmonic-interval-connected/) is equivalent to `SolSet.Finite` since `connected_finite 2` covers intersecting and adjacent disjoint pairs. For each fixed `K`, `localization K` leaves only finitely many solutions outside `LocalForm K`. The lemma `localForm_mem` places every remaining pair in one of the two ordered images of `Q K`. Thus `finite_iff_exists_Q` reduces the question to finiteness of `Q K` for some fixed `K`. Conversely, `finite_Q_of_finite` gives finiteness for every `K` from `SolSet.Finite`.
