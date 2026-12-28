# Intervals whose harmonic sum and a unit fraction add up to two

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The entry
point is `HarmonicIntervalTwo.lean`; the definitions and the statement are in
`HarmonicIntervalTwo/Statement.lean`.

## Formal scope

`solutions G` is the set of pairs `(a, b)` with `1 ≤ a ≤ b`, `gcd (2 a - 1) (2 b + 1) ≤ G` and
`1/a + ... + 1/b + 1/k = 2` for some `k ≥ 1`. `Statement`: for every `G` the set `solutions G` is finite
(`HarmonicIntervalTwo.main`). The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`.

The question in the sources is the sentence of Erdős and Graham (1980, p. 34), "we can not
even show that Σ_{a,b} + 1/n is an integer only a finite number of times", and its formal version
`erdos_288.variants.i2_card_eq_1` of formal-conjectures. This project fixes total 2 and bounds `gcd (2 a - 1) (2 b + 1)`.
The proof here dates to 11 December 2026. Yuan and Gao subsequently proved the unrestricted singleton statement externally,
using `singleton_finite_harmonic` without either restriction. The local Lean project does not verify their work.

`HarmonicIntervalTwo/Extras.lean` adds statements around `Statement` without changing it: the greatest common
divisor divides the length, the finiteness at each fixed length, every length with greatest common divisor 1, the
case `b < 2 a`, and the complete quotients of `coth 1`. `HarmonicIntervalTwo/Sanity.lean` holds the satisfiability
witnesses.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicIntervalTwo.main`, `HarmonicIntervalTwo.Statement`, `HarmonicIntervalTwo.solutions`, `HarmonicIntervalTwo.ratio`, `HarmonicIntervalTwo.exists_length_eq`, `HarmonicIntervalTwo.err_eq` |
| `cor:length` | `HarmonicIntervalTwo.gcd_dvd_length`, `HarmonicIntervalTwo.fixedLength`, `HarmonicIntervalTwo.fixedLength_subset`, `HarmonicIntervalTwo.fixedLength_finite`, `HarmonicIntervalTwo.exists_length_gcd_one` |
| `prop:top` | `HarmonicIntervalTwo.top_half`, `HarmonicIntervalTwo.le_two_of_lt_two_mul`, `HarmonicIntervalTwo.two_two_not_mem` |
| `lem:cf` | `HarmonicIntervalTwo.bump2`, `HarmonicIntervalTwo.J`, `HarmonicIntervalTwo.seqK2`, `HarmonicIntervalTwo.J_pos`, `HarmonicIntervalTwo.J_zero`, `HarmonicIntervalTwo.J_one`, `HarmonicIntervalTwo.hasDerivAt_primitive2`, `HarmonicIntervalTwo.J_rec`, `HarmonicIntervalTwo.seqK2_rec`, `HarmonicIntervalTwo.seqK2_pos`, `HarmonicIntervalTwo.seqK2_succ_lt`, `HarmonicIntervalTwo.cothOne`, `HarmonicIntervalTwo.cothOne_eq_div`, `HarmonicIntervalTwo.cothOne_eq`, `HarmonicIntervalTwo.floor_quotient`, `HarmonicIntervalTwo.quotient_succ` |
| `lem:conv` | `HarmonicIntervalTwo.P`, `HarmonicIntervalTwo.Q`, `HarmonicIntervalTwo.det_sq`, `HarmonicIntervalTwo.decomp`, `HarmonicIntervalTwo.delta_eq`, `HarmonicIntervalTwo.K1_eq`, `HarmonicIntervalTwo.abs_comb`, `HarmonicIntervalTwo.Q_step`, `HarmonicIntervalTwo.convergent_quality` |
| `lem:fatou` | `HarmonicIntervalTwo.core`, `HarmonicIntervalTwo.exists_bracket`, `HarmonicIntervalTwo.exists_den_bound2` |
| `lem:prime` | `HarmonicIntervalTwo.padicNorm_sum_eq_one`, `HarmonicIntervalTwo.prime_dvd`, `HarmonicIntervalTwo.threshold`, `HarmonicIntervalTwo.cube_lt` |
| `lem:size` | `HarmonicIntervalTwo.log_lower`, `HarmonicIntervalTwo.log_upper`, `HarmonicIntervalTwo.one_le_log`, `HarmonicIntervalTwo.two_mul_le`, `HarmonicIntervalTwo.le_nine_mul`, `HarmonicIntervalTwo.bigA`, `HarmonicIntervalTwo.large_facts` |
| `lem:error` | `HarmonicIntervalTwo.err`, `HarmonicIntervalTwo.err_mul`, `HarmonicIntervalTwo.exp_le_of_le`, `HarmonicIntervalTwo.lower_core`, `HarmonicIntervalTwo.upper_core`, `HarmonicIntervalTwo.eta_low`, `HarmonicIntervalTwo.err_bounds` |
| examples of Section 1 | `HarmonicIntervalTwo.solutions_nonempty`, `HarmonicIntervalTwo.one_one_mem` |

**Shared Lean code.** The [counting project](../../harmonic-interval-value-two-count/) includes `HarmonicIntervalTwo.lean` and its eight modules unchanged. Here `HarmonicIntervalTwo.main` proves finiteness for each fixed gcd bound. There `HarmonicTwoCount.main_explicit` gives an explicit count up to an endpoint cutoff without a gcd bound.

## Cited from the literature

The following citations are outside this Lean project.

- P. Erdős, R. L. Graham, *Old and new problems and results in combinatorial number theory*, 1980, p. 34: the
  question.
- T. F. Bloom, [Problem 288](https://www.erdosproblems.com/288).
- Ao Yuan and Qikai Gao study the [singleton case](https://github.com/AOZHIER/erdos-288-log-bounds), allowing the two intervals to overlap. Their Lean 4 theorem `singleton_finite_harmonic` in [v0.3.0](https://doi.org/10.5281/zenodo.25532621) (22 December 2026) proves finiteness of all triples $`0\le x\lt b`$, $`c\ge1`$ with $`H_b-H_x+1/c\in\mathbb Z`$, where $`H_j=\sum_{i=1}^{j}1/i`$. Putting $`x=a-1`$ and $`c=k`$ gives the closed-interval statement `erdos_288.variants.i2_card_eq_1`, proved explicitly in [v0.3.1](https://doi.org/10.5281/zenodo.25552148) (23 December 2026, 04:39 UTC). This covers all integer totals at once, including $`2`$.
- The separate paper and exact computation of 25 December 2026 give $`b\lt29{,}050{,}000`$ in [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and $`b\lt10{,}000{,}000`$ in [v0.5.0](https://doi.org/10.5281/zenodo.25630013). They classify the six triples $`(x,b,c)`$ for the plus sign. The triples $`(0,1,1),(0,2,2),(0,3,6)`$ have total $`2`$ and $`(1,2,2),(1,3,6),(2,6,20)`$ have total $`1`$. For total $`2`$ the triples $`(a,b,k)`$ are $`(1,1,1),(1,2,2),(1,3,6)`$, giving exactly $`[1,1]`$, $`[1,2]`$ and $`[1,3]`$. The classification has no end-to-end Lean proof in these releases. This Lean project checks neither external result.
- formal-conjectures, `FormalConjectures/ErdosProblems/288.lean` at 8f228f29: `erdos_288.variants.i2_card_eq_1`.
- D. Canter (Meta Muse), github.com/dcanter64/erdos-288, README at c86b1cf (2026-11-20): claimed classification of
  the singleton case for `a > b/2` and finiteness at each fixed length, for every integer value (AI-produced,
  unrefereed).
- R. Nayak, research note of May 2026: Theorem 3.2 (intersecting pairs) and Theorem 15.2 (endpoint pinning).
- Left to Solve, notes of 2026-12-01 (JohannesDav: uniform midpoint expansion, counting bounds) and 2026-12-02
  (chenran818: value 1, bounded gcd, paper sketch) in the text for agents of that page of 2026-12-04, and a Lean
  step of the user xor2k on the same page (2026-12-05).
- A. Henriksson, Zenodo [10.5281/zenodo.24747725](https://doi.org/10.5281/zenodo.24747725) and [10.5281/zenodo.24754883](https://doi.org/10.5281/zenodo.24754883) (conditional results).
- J. Lim, S. Steinerberger, [arXiv:2405.11354v3](https://arxiv.org/abs/2405.11354v3), Section 2.3 (Lemma 1, every x > 0, used for x < log((3 + sqrt 13)/2)) and Section 2.4.
- H. Cohn, [arXiv:math/0601660](https://arxiv.org/abs/math/0601660) (integrals of Hermite type for the continued fraction of e).
- A. Dujella, [arXiv:cs/0402052v1](https://arxiv.org/abs/cs/0402052v1), p. 4: Fatou's theorem (P. Fatou, cited, not read, as quoted by Dujella;
  C. R. Acad. Sci. Paris 139 (1904), 1019-1021, as given there).
- Mathlib: `Real.exists_rat_eq_convergent` (Legendre's criterion with the constant 1/2), not used.
