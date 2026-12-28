# Coprime mappings between long intervals on lines in quadratic rings

This Lean project accompanies the note "Coprime mappings between long intervals on lines in quadratic rings" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `QuadraticLine.lean`; the definitions and the statement are in
`QuadraticLine/Statement.lean`.

## Formal scope

The ring is `QuadraticAlgebra ℤ a b`, that is `ℤ[ω]` with `ω ^ 2 = a + b ω`; its discriminant `b ^ 2 + 4 a` is not a
square. `pt α₀ δ k` is `α₀ + δ k`, `segment α₀ δ k n` is the interval of the `n` elements with indices `k, ..., k + n - 1`, and
`lineDet α₀ δ` is the determinant of the line. A coprime mapping is a bijection of two segments with
`IsCoprime α (f α)`; in the rings of class number one this is the absence of a common prime divisor. The conditions are
`IsCoprime δ.re δ.im`, `IsCoprime α₀ δ` (the line is primitive) and `lineDet α₀ δ ≠ 0`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `QuadraticLine.main`, `QuadraticLine.Statement` |
| `cor:iff` | `QuadraticLine.bound_iff`, `QuadraticLine.class_number_one`, `QuadraticLine.nine_discriminants`, `QuadraticLine.nonprimitive_fails`, `QuadraticLine.axis_fails`, `QuadraticLine.det_zero` |
| `lem:reduce` | `QuadraticLine.coprime_of_diff`, `QuadraticLine.not_dvd_Q`, `QuadraticLine.exists_classes` |
| `lem:class` | `QuadraticLine.exists_class`, `QuadraticLine.exists_nonresidue_prime` |
| `lem:base` | `QuadraticLine.good_of_base`, `QuadraticLine.Good.descent`, `QuadraticLine.exists_pow_mul_pow` |
| `lem:degree` | `QuadraticLine.degree_bound`, `QuadraticLine.sieve` |
| `lem:moments` | `QuadraticLine.moment_weight`, `QuadraticLine.prod_two`, `QuadraticLine.prod_twelve`, `QuadraticLine.moment_omega`, `QuadraticLine.moment_recip` |
| `lem:patterns` | `QuadraticLine.pattern_count` |
| `lem:few` | `QuadraticLine.few_small_degrees` |
| `lem:windows` | `QuadraticLine.good_of_windows`, `QuadraticLine.hall_of_degrees` |
| `lem:scale` | `QuadraticLine.exists_scale` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, all elements of the line, primitive lines, change of the base point, lines with `Δ = 0` | `QuadraticLine.line_points`, `QuadraticLine.primitive_iff`, `QuadraticLine.segment_shift`, `QuadraticLine.lineDet_axis`, `QuadraticLine.not_isSquare_of_neg` |
| Section 2, the norm as a polynomial, the steps of `lem:reduce` | `QuadraticLine.Q_eq`, `QuadraticLine.dvd_coords`, `QuadraticLine.not_all_dvd` |
| Section 2, inert numbers | `QuadraticLine.IsInert`, `QuadraticLine.IsInert.odd`, `QuadraticLine.IsInert.shift`, `QuadraticLine.exists_inert_prime` |
| Section 2, good lengths, injectivity of the indexing | `QuadraticLine.Good`, `QuadraticLine.pt_injective`, `QuadraticLine.Good.mapping` |
| Section 3, proof of `lem:moments` | `QuadraticLine.card_marked`, `QuadraticLine.moment_prod`, `QuadraticLine.prod_from`, `QuadraticLine.fac_two_le`, `QuadraticLine.fac_twelve_le`, `QuadraticLine.prod_gain_le`, `QuadraticLine.gain_two_le`, `QuadraticLine.gain_twelve_le`, `QuadraticLine.sum_inv_sq_le` |
| Section 3, proof of `lem:patterns` | `QuadraticLine.card_marked_three`, `QuadraticLine.card_marked_both`, `QuadraticLine.rho_split` |
| Section 3, proof of `lem:few` | `QuadraticLine.rho_count`, `QuadraticLine.second_moment_count` |
| Section 4, proof of `lem:windows` | `QuadraticLine.exists_marked`, `QuadraticLine.one_side`, `QuadraticLine.match_prog`, `QuadraticLine.glue` |
| Section 4, proof of the theorem | `QuadraticLine.numeric`, `QuadraticLine.exists_base` |

**Shared Lean code.** Changing `GaussianLine` to `QuadraticLine` in the [Gaussian-line project](../../gaussian-line-coprime-mappings/) gives the files `Sieve`, `MulDense` and `Hall` here. `Base`, `Degrees`, `Descent`, `Extras`, `Main`, `Moments`, `Reduce` and `Scales` share parts of their proofs with the corresponding modules. `Few` also adapts part of `Degrees`.

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark after `cor:iff`: Theorem 11 and Sections 4 and 5 of Carlos, Iwanojko, Keller
  and Robertson, with their prediction of a bound `B_L` and their sentence on the nine fields; the fact that in
  the rings of integers of these fields two elements are coprime exactly when they have no common prime divisor.
* The case `D = -4`: our earlier work [so], proved in its own Lean project (`GaussianLine.main`).
* The method credited after the remark: Pomerance, Bohman and Peng, and the descent of Carlos et al.

### Reading of the source
* That the nine rings of integers are those with `(a, b) = (-1,1), (-1,0), (-2,1), (-2,0), (-3,1), (-5,1),
  (-11,1), (-17,1), (-41,1)`; that the lines of the source are primitive and that its Section 4 excludes the
  lines with `Δ = 0` (for `D = -4` the real and the imaginary line, for `D = -3` three lines); and that other
  quadratic rings are not considered there.

### Scope
* Explicit values of `B_L` are the next question.
