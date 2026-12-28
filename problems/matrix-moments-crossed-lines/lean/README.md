# The matrix truncated moment problem on two crossing lines

This Lean project accompanies the note "The matrix truncated moment problem on two crossing lines" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CrossMoments.lean`. The main theorems are `CrossMoments.main`, of type
`CrossMoments.Statement`, and `CrossMoments.main_rank`, of type `CrossMoments.StatementRank`; the
definitions and the statements are in `CrossMoments/Statement.lean`.

## Formal scope

The data are `q × q` complex matrices: the mass `S₀` and the moments `a j`, `b j`, `1 ≤ j ≤ 2k`, of
`x^j` and `y^j` on the union of the two axes; all sizes `q` and all degrees `2k` are covered,
including zero. The moments of `x^i y^j` with `i, j ≥ 1` are zero, as `x y = 0` on the axes.
Representing measures are finitely atomic with positive semidefinite masses at real points of the
axes; the points need not be distinct.

1. `Statement`: a representing measure exists exactly if the moment matrix is positive semidefinite
   and recursive along both axes (`RecursiveX`, `RecursiveY`).
2. `StatementRank`: if the moment matrix is positive definite, the least sum of the ranks of the
   masses is `(2k+1) q + (n_x + n_y - q)` with truncated subtraction, where `n_x = k q - rank` of the
   block Hankel matrix `(a_{i+j+1})`, `0 ≤ i, j < k`, and `n_y` is the same number for `b`. The least
   value is attained.

`CrossMoments/Sanity.lean` has two scalar instances with `k = 1`: a positive definite one of rank
three with the least total rank four (`least_four`), and a positive semidefinite one without a
representing measure (`not_represented`).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CrossMoments.main`, `CrossMoments.sufficiency` |
| `thm:rank` | `CrossMoments.main_rank` |
| `lem:ext` | `CrossMoments.exists_symmetric_extension` |
| `prop:line` | `CrossMoments.exists_atoms_rank`, `CrossMoments.exists_atoms` |
| `prop:nec` | `CrossMoments.necessity`, `CrossMoments.moment_decomposition`, `CrossMoments.eval_mulX`, `CrossMoments.eval_mulX_zero` |
| `prop:suf` | `CrossMoments.exists_axis` |
| `lem:split` | `CrossMoments.exists_split`, `CrossMoments.exists_orthogonal_pair`, `CrossMoments.exists_common_compl` |
| `prop:upper` | `CrossMoments.exists_small_rank`, `CrossMoments.exists_axis_rank` |
| `prop:lower` | `CrossMoments.axis_rank_ge`, `CrossMoments.totalRank_ge`, `CrossMoments.rank_sum_sandwich_le` |
| Section 1, the definitions | `CrossMoments.Mon`, `CrossMoments.moment`, `CrossMoments.momentMatrix`, `CrossMoments.IsRepresented`, `CrossMoments.HasTotalRank`, `CrossMoments.mulX`, `CrossMoments.mulY`, `CrossMoments.RecursiveX`, `CrossMoments.RecursiveY`, `CrossMoments.shifted`, `CrossMoments.Statement`, `CrossMoments.StatementRank` |
| Section 1, the examples | `CrossMoments.least_four`, `CrossMoments.not_represented` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the first remark of Section 1: the solution for `q = 1`, `k ≥ 2` by Curto and Fialkow (Theorems 1.1
  and 3.1), the second proof of Bhardwaj and Zalar (Section 6), whose splitting of the Schur complement the proof of Theorem 1
  follows, and the matrix problem on one line (Bakonyi and Woerdeman, Theorem 2.7.6, cited, not read; as quoted by Zalar and Zobovič,
  Theorem 2.12).

### Reading of the source
* The first remark of Section 1: the quoted aim of Zalar and Zobovič (Section 1, version 1); no sentence read by us asks for
  the case `xy = 0`; no criterion for general `q` on `xy = 0` was found by the search of 24 November 2026, and the paper of
  Kimsey and Trachana was not accessible.
* The second remark of Section 1: the case `q = 1` of Theorem 2 is Remark 6.3 of Bhardwaj and Zalar, by Cramer's rule applied to
  the last column of their `Z_1`.

### Scope
* The rank formula [`CrossMoments.main_rank`](CrossMoments/RankMain.lean#L10) here assumes positive definite `M`.
  Theorem 1 of the [companion paper](../../matrix-moments-least-rank/) in the same release on 11 December 2026
  gives the attained minimum `rank M + e` for every positive semidefinite `M` recursive along both axes,
  including singular `M`. See [`CrossRank.Statement`](../../matrix-moments-least-rank/lean/CrossRank/Statement.lean#L237)
  and [`CrossRank.main`](../../matrix-moments-least-rank/lean/CrossRank/Main.lean#L10).
  Its [Proposition 4](../../matrix-moments-least-rank/lean/CrossRank/Sanity.lean#L279) gives a singular example of rank four with `e = 0`.
* Both projects use finite lists of complex Hermitian masses. Theorem 2 for real symmetric masses and real data,
  and the case of measures with infinite support, are separate questions.

### Argued in the note
* The second remark of Section 1: for `q = 1` and `k ≥ 2` the least number of atoms of a representation of a positive definite
  moment matrix is `2k + 1` or `2k + 2`, and `2k + 2` exactly if both Hankel matrices are singular.
