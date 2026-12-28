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
  Section 1, and the record of the general two-interval question on erdosproblems.com (Problem 288), cited in the remark after Theorem 2.
* Lemma 1 (the convergent of `e`) and Theorem 1 (infinitely many intervals with `1 ≤ Σ_{a,b} ≤ 1 + c/a²` for every `c > 0`) of
  [Lim and Steinerberger](https://arxiv.org/abs/2405.11354v3), quoted in the remark after Theorem 2.
* The positive lower bound claimed in Steinerberger’s first version ([arXiv:2405.11354v1](https://arxiv.org/abs/2405.11354v1)), quoted in the remark after Theorem 2.
* [Left to Solve](https://lefttosolve.com/p/Erdos288.erdos_288.variants.i2_card_eq_1), informal notes on the singleton case. On 1 December 2026 JohannesDav described the midpoint expansion and counting estimates for general integer targets. On 2 December 2026 at 13:16 UTC chenran818 sketched bounded-gcd finiteness and the `O(√(log X / log log X))` count for value one via convergents of `e`.
* [Qikai Gao and Ao Yuan](https://github.com/AOZHIER/erdos-288-log-bounds), [v0.2.0-preprint of 19 December 2026](https://doi.org/10.5281/zenodo.25405572) and [v0.3.0 of 22 December 2026](https://doi.org/10.5281/zenodo.25532621). Their v0.3.0 Lean theorem `Erdos288.SingletonForm.singleton_finite_harmonic` proves finiteness of the triples `(x,b,c)` with `0 ≤ x < b`, `c ≥ 1` and `H_b − H_x + 1/c` integral.
* Gao and Yuan, [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and [v0.5.0](https://doi.org/10.5281/zenodo.25630013) of 25 December 2026. Their classification lists exactly `(0,1,1), (0,2,2), (1,2,2), (0,3,6), (1,3,6), (2,6,20)`. Theorems 1.3 and 1.4 of v0.5.0 give `b < 10,000,000` and the list. With `x = a − 1`, `c = k`, the value-one cases are `[2,2]` with `k = 2`, `[2,3]` with `k = 6` and `[3,6]` with `k = 20`. The effective bound and list use a paper argument and a finite computation. Our project of 11 December 2026 is independent of these releases and checks none of the external results.

### Reading of the source
* We read the argument of Steinerberger’s first version as treating the fraction as reduced, hence the case of greatest common divisor one. The accompanying Lean proofs use convergents of `coth(1/2)` and are separate from the earlier sketches. We claim no priority for the gcd or counting conclusions.
