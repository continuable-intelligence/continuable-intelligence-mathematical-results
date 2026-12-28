# Harmonic intervals and the continued fraction of sinh(1)/6

This Lean project accompanies the note "Harmonic intervals and the continued fraction of sinh(1)/6" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `HarmonicSecondFloor.lean`; the definitions and the statements are in
`HarmonicSecondFloor/Statement.lean`.

## Formal scope

`solutions` is the set of pairs `(a, b)` with `1 ≤ a ≤ b` and `1/a + ... + 1/b + 1/k = 1` for some `k ≥ 1`.
`Statement`: the number of solutions with `b ≤ X` is at most `C log log X` for all `X ≥ 3`, with one constant `C`.
`ConvergentStatement`: for all but finitely many solutions, with `d = gcd (2 a - 1) (2 b + 1)`, there are `n` and `m`
such that `(a + b) / (b - a + 1)` is the convergent of index `n` of `coth (1/2)` and `d² / (4 n + 6)` is the convergent of
index `m` of `sinh 1 / 6`.

| Note | Lean declarations |
| --- | --- |
| `thm:convergent` | `HarmonicSecondFloor.main_convergent`, `HarmonicSecondFloor.ConvergentStatement` |
| `thm:count` | `HarmonicSecondFloor.main`, `HarmonicSecondFloor.Statement` |
| `lem:cf` | `HarmonicSecondFloor.seqK_rec`, `HarmonicSecondFloor.quot_eq`, `HarmonicSecondFloor.floor_quot`, `HarmonicSecondFloor.get_cothHalf`, `HarmonicSecondFloor.quot_zero` |
| `lem:quality` | `HarmonicSecondFloor.quality_bounds`, `HarmonicSecondFloor.exists_den_bound`, `HarmonicSecondFloor.dens_step` |
| `lem:prime` | `HarmonicSecondFloor.prime_dvd`, `HarmonicSecondFloor.padicNorm_sum_eq_one` |
| `lem:size` | `HarmonicSecondFloor.size_of_large`, `HarmonicSecondFloor.length_lt`, `HarmonicSecondFloor.half_le`, `HarmonicSecondFloor.two_mul_le`, `HarmonicSecondFloor.le_three_mul`, `HarmonicSecondFloor.cube_lt`, `HarmonicSecondFloor.large_facts` |
| `lem:error` | `HarmonicSecondFloor.err_bounds`, `HarmonicSecondFloor.err_sharp`, `HarmonicSecondFloor.limitErr_eq`, `HarmonicSecondFloor.log_lower`, `HarmonicSecondFloor.log_upper` |
| `lem:second` | `HarmonicSecondFloor.quality_exact`, `HarmonicSecondFloor.quot_second` |
| `lem:delta` | `HarmonicSecondFloor.delta_bounds`, `HarmonicSecondFloor.delta_core` |
| `lem:fib` | `HarmonicSecondFloor.fib_le_of_close` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the pair `(3, 6)` | `HarmonicSecondFloor.solutions_nonempty` |
| Section 1, `(e + 1) / (e - 1)` as a hyperbolic cotangent | `HarmonicSecondFloor.cothHalf_eq` |
| Section 1, equation (2) | `HarmonicSecondFloor.err`, `HarmonicSecondFloor.err_mul` |
| Section 3, inequalities for the logarithm | `HarmonicSecondFloor.log_ratio_lower`, `HarmonicSecondFloor.log_ratio_upper`, `HarmonicSecondFloor.step_lower`, `HarmonicSecondFloor.step_upper` |
| Section 4, the greatest common divisors | `HarmonicSecondFloor.gcd_eq`, `HarmonicSecondFloor.length_eq` |
| Section 4, equation (3), the index and the size of `N` | `HarmonicSecondFloor.sq_divisor`, `HarmonicSecondFloor.exists_conv`, `HarmonicSecondFloor.pow_le_length`, `HarmonicSecondFloor.exists_length_eq`, `HarmonicSecondFloor.err_eq` |
| Section 4, bounded `n` or bounded `a` | `HarmonicSecondFloor.nearSolutions_finite`, `HarmonicSecondFloor.exists_index` |
| Section 4, bounds for `s` | `HarmonicSecondFloor.limitErr_bounds` |
| Section 4, proof of `thm:convergent` | `HarmonicSecondFloor.exists_second` |
| Section 4, proof of `thm:count` | `HarmonicSecondFloor.delta_ne`, `HarmonicSecondFloor.index_not_lt`, `HarmonicSecondFloor.eq_of_second`, `HarmonicSecondFloor.fib_le`, `HarmonicSecondFloor.two_pow_le_fib`, `HarmonicSecondFloor.index_bound` |

## Outside the Lean project

### Cited from the literature
* The sentence of Erdős and Graham (p. 34 of "Old and new problems and results in combinatorial number theory") and the record
  of the general two-interval question on erdosproblems.com (Problem 288), cited in the remark after Theorem 2.
* The finiteness of the pairs with `gcd (2 a - 1) (2 b + 1) ≤ G` for every `G` and the bound `O(√(log X / log log X))`: our note
  [so] ("Intervals whose harmonic sum and a unit fraction add up to one"), proved in its own Lean project
  (`HarmonicInterval.main`, `HarmonicInterval.count_main`), quoted in the remark after Theorem 2.
* Lemmas 1, 4 and 8 of Lim and Steinerberger (the convergent of `e`, the first order `2k + 3 + O(1/k)` of the quality of every
  third convergent of `e`, and `d² / (2k + 3)` close to `sinh 1 / 3` for infinitely many pairs), quoted in the remark after
  Theorem 2.
* [Qikai Gao and Ao Yuan](https://github.com/AOZHIER/erdos-288-log-bounds), [v0.2.0-preprint of 19 December 2026](https://doi.org/10.5281/zenodo.25405572) and [v0.3.0 of 22 December 2026](https://doi.org/10.5281/zenodo.25532621). Their v0.3.0 Lean theorem `Erdos288.SingletonForm.singleton_finite_harmonic` proves finiteness of the triples `(x,b,c)` with `0 ≤ x < b`, `c ≥ 1` and `H_b − H_x + 1/c` integral.
* Gao and Yuan, [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and [v0.5.0](https://doi.org/10.5281/zenodo.25630013) of 25 December 2026. Their classification lists exactly `(0,1,1), (0,2,2), (1,2,2), (0,3,6), (1,3,6), (2,6,20)`. Theorems 1.3 and 1.4 of v0.5.0 give `b < 10,000,000` and the list. With `x = a − 1`, `c = k`, the value-one cases are `[2,2]` with `k = 2`, `[2,3]` with `k = 6` and `[3,6]` with `k = 20`. The effective bound and list use a paper argument and a finite computation. Our project of 11 December 2026 is independent of these releases and checks none of the external results.

### Reading of the source
* That Lemmas 3 to 7 are taken from [so], and that Lim and Steinerberger use their Lemma 8 to construct intervals with sum close
  to `1`, in the remark after Theorem 2.

### Scope
* Gao and Yuan prove finiteness externally in v0.3.0 and classify the three value-one intervals in v0.4.0 and v0.5.0. This project proves its convergent and counting theorems without either fact.
* The proof of `Statement` in [Main.lean](HarmonicSecondFloor/Main.lean#L103) takes `C = 50 (N + 21) + 4`, where `N` counts the exceptional set `nearSolutions n₀`. Extracting a numerical value directly from this argument is a further question. Externally, the three-interval classification gives `C = 3 / log(log 3)` because `log(log X) ≥ log(log 3) > 0` for `X ≥ 3`.
