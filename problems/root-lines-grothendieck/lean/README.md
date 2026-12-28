# The classical bound of the Fishburn-Reeds matrices

This Lean project accompanies the note "The classical bound of the Fishburn-Reeds matrices" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `RootLines.lean`. The main theorems are `RootLines.main`, of type
`RootLines.Statement`, and `RootLines.main_parameter`, of type `RootLines.StatementParameter`; the
definitions and the statements are in `RootLines/Statement.lean`.

## Formal scope

This is an independent proof of the ratio in [Section 4.1](https://arxiv.org/abs/2611.22893v1) for the family
`F_{k(k-1)}`. `Statement` says for every `k ≥ 3`: signs give at most `k(k-1)(2k-3)/3` on `P - (2/3) I`,
equal signs attain it, unit vectors of any `ℝ^d` give at most `k(k-1)(3k-5)/3`, the lines attain it in
dimension `k`, and the ratio of the two suprema is `(3k-5)/(2k-3)`. `StatementParameter` says that for
every `k ≥ 8` some `t > 2/3` gives a larger ratio for `P - t I`.

Sebastian Pokutta’s [Lemmata note](https://lemmata.iol.berlin/fishburn-reeds-classical-bound) (22 November 2026, revised 29 November)
predates this record of 11 December. His [`Lemmata.FishburnReedsClassicalBound.fixed_shift`](https://github.com/ZIB-IOL/lemmata/blob/7ef78a67b09046bc2adc6dd978eeb8e3f29efe0a/lean/Lemmata/FishburnReedsClassicalBound/Main.lean)
gives the same exact values up to a factor of six, for all `k ≥ 2`.
The [companion analysis](https://lemmata.iol.berlin/fishburn-reeds-classical-bound/shifts) shows that `t = 1` improves the ratio for every `k ≥ 7`,
already contradicting [Section III.B](https://arxiv.org/abs/2409.03739v4) for seven and eight.
It finds optimal shifts `4/3, 6/5, 4/3, 14/11` for `k = 7, 8, 9, 10` respectively.
Those optimizers are outside the scope of `RootLines.main_parameter`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `RootLines.main`, `RootLines.classical_le`, `RootLines.value_ones` |
| `thm:param` | `RootLines.main_parameter`, `RootLines.classical_le'` |
| `lem:value` | `RootLines.value_tour`, `RootLines.comb_tour`, `RootLines.dot_tour`, `RootLines.bilin`, `RootLines.isTour` |
| `lem:triple` | `RootLines.triple`, `RootLines.triple_null`, `RootLines.states` |
| `lem:vertex` | `RootLines.vertex`, `RootLines.vertex_eq`, `RootLines.V_parity`, `RootLines.V_four`, `RootLines.slack`, `RootLines.slack_nonneg`, `RootLines.G_nonneg`, `RootLines.p_nonneg`, `RootLines.p_le`, `RootLines.four_mul_le` |
| `prop:gap` | `RootLines.gap`, `RootLines.bound`, `RootLines.slack₃_nonneg`, `RootLines.sum_slack₃`, `RootLines.sum_term`, `RootLines.sum_tt`, `RootLines.sum_xy`, `RootLines.sum_N` |
| `prop:tight` | `RootLines.tight` |
| `lem:frame` | `RootLines.frame`, `RootLines.comb_sq_le` |
| `prop:vector` | `RootLines.vector_le`, `RootLines.vector_lines`, `RootLines.bilin_le` |
| Section 1, the definitions | `RootLines.Line`, `RootLines.line`, `RootLines.F`, `RootLines.classical`, `RootLines.vectorValue`, `RootLines.Statement`, `RootLines.StatementParameter` |
| Section 2, the definitions | `RootLines.IsTour`, `RootLines.tour`, `RootLines.X`, `RootLines.tt`, `RootLines.dr`, `RootLines.nl`, `RootLines.G`, `RootLines.N`, `RootLines.p`, `RootLines.V`, `RootLines.T`, `RootLines.phi`, `RootLines.slack`, `RootLines.slack₃` |

Not claimed in Lean: the remarks of the note, the best diagonal modification for any `k`, bounds for
Grothendieck constants.
