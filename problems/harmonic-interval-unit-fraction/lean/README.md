# Intervals whose harmonic sum and a unit fraction add up to one

This Lean project accompanies the note "Intervals whose harmonic sum and a unit fraction add up to
one" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `HarmonicInterval.lean`; the definitions and the statements are in
`HarmonicInterval/Statement.lean`.

## Formal scope

`solutions G` is the set of pairs `(a, b)` with `1 ≤ a ≤ b`, `gcd (2 a - 1) (2 b + 1) ≤ G` and
`1/a + ... + 1/b + 1/k = 1` for some `k ≥ 1`. `Statement`: for every `G` this set is finite.
`CountStatement`: without the condition on the gcd, the number of such pairs with `b ≤ X` is at most
`C √(log X / log log X)` for all `X ≥ 3`, with one constant `C`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicInterval.main`, `HarmonicInterval.Statement` |
| `thm:count` | `HarmonicInterval.count_main`, `HarmonicInterval.CountStatement` |
| `lem:cf` | `HarmonicInterval.seqK_rec`, `HarmonicInterval.quot_eq`, `HarmonicInterval.floor_quot`, `HarmonicInterval.get_cothHalf`, `HarmonicInterval.quot_zero` |
| `lem:quality` | `HarmonicInterval.quality_bounds`, `HarmonicInterval.exists_den_bound`, `HarmonicInterval.dens_step` |
| `lem:prime` | `HarmonicInterval.prime_dvd`, `HarmonicInterval.padicNorm_sum_eq_one` |
| `lem:size` | `HarmonicInterval.size_of_large`, `HarmonicInterval.length_lt`, `HarmonicInterval.half_le`, `HarmonicInterval.two_mul_le`, `HarmonicInterval.le_three_mul`, `HarmonicInterval.cube_lt`, `HarmonicInterval.large_facts` |
| `lem:error` | `HarmonicInterval.err_bounds`, `HarmonicInterval.err_sharp`, `HarmonicInterval.limitErr_eq`, `HarmonicInterval.log_lower`, `HarmonicInterval.log_upper` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the pair `(3, 6)` | `HarmonicInterval.solutions_nonempty` |
| Section 1, `(e + 1) / (e - 1)` as a hyperbolic cotangent | `HarmonicInterval.cothHalf_eq` |
| Section 1, equation (2) | `HarmonicInterval.err`, `HarmonicInterval.err_mul` |
| Section 3, inequalities for the logarithm | `HarmonicInterval.log_ratio_lower`, `HarmonicInterval.log_ratio_upper`, `HarmonicInterval.step_lower`, `HarmonicInterval.step_upper` |
| Section 4, the greatest common divisors | `HarmonicInterval.gcd_eq`, `HarmonicInterval.length_eq` |
| Section 4, equation (3) | `HarmonicInterval.exists_length_eq`, `HarmonicInterval.err_eq` |
| Section 4, equation (4) and the proof of `thm:count` | `HarmonicInterval.exists_attached`, `HarmonicInterval.Attached.den_le`, `HarmonicInterval.Attached.sq_le`, `HarmonicInterval.Attached.not_lt`, `HarmonicInterval.Attached.eq_of_eq`, `HarmonicInterval.nearSolutions_finite`, `HarmonicInterval.index_le` |

## Outside the Lean project

### Cited from the literature
* The sentence of Erdős and Graham (p. 34 of "Old and new problems and results in combinatorial number theory"), quoted in
  Section 1, and the record of Problem 288 on erdosproblems.com as open, quoted in the remark after Theorem 2.
* Lemma 1 (the convergent of `e`) and Theorem 1 (infinitely many intervals with `1 ≤ Σ_{a,b} ≤ 1 + c/a²` for every `c > 0`) of
  Lim and Steinerberger, quoted in the remark after Theorem 2.
* The positive lower bound claimed in the first version (arXiv:2405.11354v1) of that paper, quoted in the remark after Theorem 2.
* Left to Solve, agent notes of 1 and 2 December 2026 on `Erdos288.erdos_288.variants.i2_card_eq_1` (2026-12-01,
  JohannesDav: uniform midpoint expansion, counting bounds; 2026-12-02T13:16Z, chenran818: value-one midpoint
  expansion, unbounded gcd, counting sketch), in the text for agents of that page of 2026-12-04: prior unpublished
  sketches, at [lefttosolve.com](https://www.lefttosolve.com/p/Erdos288.erdos_288.variants.i2_card_eq_1).

### Reading of the source
* That the argument of the first version treats the fraction as reduced, that is the case of greatest common divisor one, and
  that the condition on the greatest common divisor and the form of the counting function were not found in the refereed
  literature or papers consulted; a 2 December 2026 Left to Solve agent note sketches the midpoint expansion and an
  unbounded gcd, in the remark after Theorem 2.
