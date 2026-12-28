# Harmonic intervals with a unit fraction in a large range

This Lean project accompanies the note "Harmonic intervals with a unit fraction in a large range" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `HarmonicRegion.lean`; the definitions and the statements are in
`HarmonicRegion/Statement.lean`.

## Formal scope

`solutions` is the set of pairs `(a, b)` with `1 ≤ a ≤ b` and `1/a + ... + 1/b + 1/k = 1` for some `k ≥ 1`.
`Statement`: every solution is `(2,2)`, `(2,3)` or `(3,6)`, or `log b > 10 ^ 1000`. `Converse`: the three pairs are solutions.
Two certificates are evaluated by the kernel (`decide +kernel`): the values for `a = 3, ..., 37` (`lastBelow_certificate`)
and the continued fraction of `sinh 1 / 6` (`cert_holds`). The proofs are intended to use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicRegion.main`, `HarmonicRegion.Statement` |
| `thm:converse` | `HarmonicRegion.converse`, `HarmonicRegion.Converse` |
| `lem:size` | `HarmonicRegion.length_lt`, `HarmonicRegion.half_le`, `HarmonicRegion.two_mul_le`, `HarmonicRegion.le_three_mul`, `HarmonicRegion.sq_lt`, `HarmonicRegion.cube_lt`, `HarmonicRegion.pow_dvd`, `HarmonicRegion.prime_dvd`, `HarmonicRegion.exists_two_pow` |
| `lem:small` | `HarmonicRegion.small_case`, `HarmonicRegion.no_short`, `HarmonicRegion.k_le_of_short`, `HarmonicRegion.total_half_anti`, `HarmonicRegion.total_three_five`, `HarmonicRegion.total_five_nine`, `HarmonicRegion.prime_self_dvd`, `HarmonicRegion.long_case`, `HarmonicRegion.last_end_bounds`, `HarmonicRegion.lastBelow`, `HarmonicRegion.lastBelow_sound`, `HarmonicRegion.lastBelow_certificate`, `HarmonicRegion.bad_sound` |
| `lem:error` | `HarmonicRegion.err_bounds`, `HarmonicRegion.err_sharp`, `HarmonicRegion.limitErr_eq`, `HarmonicRegion.log_lower`, `HarmonicRegion.log_upper`, `HarmonicRegion.large_facts` |
| `lem:first` | `HarmonicRegion.exists_conv`, `HarmonicRegion.three_le`, `HarmonicRegion.index_large` |
| `lem:second` | `HarmonicRegion.quality_exact`, `HarmonicRegion.quot_second` |
| `lem:window` | `HarmonicRegion.delta_core`, `HarmonicRegion.window_pos`, `HarmonicRegion.window_of_solution`, `HarmonicRegion.index_huge` |
| `lem:certificate` | `HarmonicRegion.cert_sound`, `HarmonicRegion.cert_holds`, `HarmonicRegion.chk_sound`, `HarmonicRegion.win_sound`, `HarmonicRegion.State`, `HarmonicRegion.State.next`, `HarmonicRegion.sinh_bounds` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the greatest common divisors, `N` and the error | `HarmonicRegion.divisor`, `HarmonicRegion.divisor_odd`, `HarmonicRegion.gcd_eq`, `HarmonicRegion.length_eq`, `HarmonicRegion.abs_err_eq`, `HarmonicRegion.cothHalf_eq`, `HarmonicRegion.err_mul` |
| Section 4, the continued fraction of `coth (1/2)`, parity of the index | `HarmonicRegion.quot_eq`, `HarmonicRegion.get_cothHalf`, `HarmonicRegion.quality_bounds`, `HarmonicRegion.dens_step`, `HarmonicRegion.lt_of_odd`, `HarmonicRegion.conts_three`, `HarmonicRegion.dens_one`, `HarmonicRegion.limitErr_close` |
| Section 5, bounds for `s`, size of `4 ^ n` | `HarmonicRegion.limitErr_bounds`, `HarmonicRegion.pow_large`, `HarmonicRegion.dens_le_of_window` |
| Section 5, the checker | `HarmonicRegion.chk`, `HarmonicRegion.win`, `HarmonicRegion.winAt`, `HarmonicRegion.cert`, `HarmonicRegion.serL`, `HarmonicRegion.serD` |

**Shared Lean code.** `HarmonicRegion` and [HarmonicSecondFloor](../../harmonic-interval-second-floor/) share `Coth`, `Quality` and `Integrals` up to namespace renaming. `Delta` and `Identities` also contain parts of their namesakes in `HarmonicSecondFloor`. `Sharp` changes the hypothesis of `err_sharp` to `8192 ≤ a`. `Asymptotic`, `Ratio` and `Valuation` also share proof blocks.

## Outside the Lean project

### Cited from the literature
* Erdős and Graham, *Old and new problems and results in combinatorial number theory*, p. 34, and [Problem 288](https://www.erdosproblems.com/288), discussed in the remark after Theorem 2.
* Ao Yuan and Qikai Gao study the [singleton case](https://github.com/AOZHIER/erdos-288-log-bounds), allowing the two intervals to overlap. Their Lean 4 theorem `singleton_finite_harmonic` in [v0.3.0](https://doi.org/10.5281/zenodo.25532621) (22 December 2026) proves finiteness of all triples $`0\le x\lt b`$, $`c\ge1`$ with $`H_b-H_x+1/c\in\mathbb Z`$, where $`H_j=\sum_{i=1}^{j}1/i`$. Putting $`x=a-1`$ and $`c=k`$ gives the closed-interval statement `erdos_288.variants.i2_card_eq_1`, proved explicitly in [v0.3.1](https://doi.org/10.5281/zenodo.25552148) (23 December 2026, 04:39 UTC). This covers all integer totals at once, including $`2`$.
* The separate paper and exact computation of 25 December 2026 give $`b\lt29{,}050{,}000`$ in [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and $`b\lt10{,}000{,}000`$ in [v0.5.0](https://doi.org/10.5281/zenodo.25630013). They classify the six triples $`(x,b,c)`$ for the plus sign. The triples $`(0,1,1),(0,2,2),(0,3,6)`$ have total $`2`$ and $`(1,2,2),(1,3,6),(2,6,20)`$ have total $`1`$. For total $`1`$ this gives exactly $`[2,2]`$, $`[2,3]`$ and $`[3,6]`$ without a range restriction. The classification has no end-to-end Lean proof in these releases. This Lean project checks neither external result.
* The bound `O(log log X)` for the number of pairs with `b ≤ X` and the convergents of `sinh 1 / 6` for all but finitely many
  pairs: our note [so2] ("Harmonic intervals and the continued fraction of sinh(1)/6"), proved in its own Lean project
  (`HarmonicSecondFloor.main`, `HarmonicSecondFloor.main_convergent`), quoted in the remark after Theorem 2; the relation to the
  work of Lim and Steinerberger is referred to [so2].
* The lists of solutions with `b ≤ 20000` and with `a > b/2` for every integer value in the repository of D. Canter, with the
  value `1` for the three pairs of Theorem 2, quoted in the remark after Theorem 2.

### Reading of the source
* That Lemmas 5 to 8 are those of [so2] with explicit constants, and that the inequality `3a ≤ 2b + 2` of Lemma 3 and the case
  `b < 2a` of Lemma 4 are also in the repository of D. Canter, in the remark after Theorem 2.
