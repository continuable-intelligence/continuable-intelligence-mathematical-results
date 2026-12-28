# Cones between the sums of squares and the nonnegative ternary forms along a monomial order

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is
pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is
`TernaryCones.lean`; the definitions and the two statements are in `TernaryCones/Statement.lean`.

## Formal scope

Forms are real forms in three variables. For a set `M` of exponents of degree `d`, `realPoints M` is
the set of the real points of the Zariski closure (over the complex numbers) of the points whose
coordinates in `M` are the values of the monomials of `M` at a point of `ℂ³`, the other coordinates
being free; `cone M` is the set of the forms of degree `2 d` with a Gram matrix whose quadratic form is
nonnegative on `realPoints M`. These are the definitions of [arXiv:2411.06468v1](https://arxiv.org/abs/2411.06468v1), Section 1.

`Statement`: for every monomial order with `x₂ < x₁ < x₀`, every `d ≥ 3` and every exponent `α` of
degree `d`, with `v = x₀ ^ (d - 2) * x₂ ^ 2`:

1. if `α > v`, the cone of the monomials `≥ α` is the set of the sums of squares;
2. if `α < v`, the cone of the monomials `> α` is strictly contained in the cone of the monomials `≥ α`;
3. if `α = v` and `x₁ ^ 3 > x₀ * x₂ ^ 2`, the inclusion is strict too.

For `α = v` and `x₁ ^ 3 < x₀ * x₂ ^ 2` nothing is stated (there the cone of the monomials `≥ v` is the set
of the sums of squares by Lemma `lem:elim` and Hilbert's theorem on ternary quartics (cited, not read); this is an
argument of the note, not formalized). More than three variables
are not considered. The number of strict inclusions is not part of the statement. Membership tests and extension criteria for single quadratic forms are not considered.

`ExampleStatement`: for `d = 5`, the order that compares `α₀ + α₁` and then `α₀`, and the varieties
`V_0, ..., V_18` of Example 3.2 of [arXiv:2411.06468v1](https://arxiv.org/abs/2411.06468v1) (filtration (8)), the cones `C_0, ..., C_8` are the sums of
squares and `C_i ⊂ C_{i+1}` is strict for `i = 8, ..., 17`.

The exact filtration was previously determined by Keito Takeyama, “Exact Cone Filtration of Example 3.2 (Ternary Decics) in Toric Separating Cones ([arXiv:2411.06468](https://arxiv.org/abs/2411.06468))”, Zenodo v1.0.0, 11 December 2026, DOI [10.5281/zenodo.25076097](https://doi.org/10.5281/zenodo.25076097). The [sntntHb/toric-example32-separations-lean4](https://github.com/sntntHb/toric-example32-separations-lean4/commit/0adeccda00df31e318766c46daa9b14c96a65a0d) repository contains the result in its initial commit `0adeccd` dated 9 December 2026. Our [first commit for this result](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/13e636ec9a7e695b98db112f79be6d94654793c5) is dated 11 December 2026. Takeyama's `all_ten_strict_separations` covers the ten strict steps, and `C8_decomposition_theorem` gives a reduction for the endpoint equality, completed over the reals in the accompanying report. We have not independently checked that build. Here `TernaryCones.example_main` independently proves `TernaryCones.ExampleStatement`, including the equalities through `C_8`. The general theorem covers other degrees and orders as stated above.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `TernaryCones.Statement`, `TernaryCones.main`, `TernaryCones.part_one`, `TernaryCones.part_two`, `TernaryCones.part_three` |
| `cor:example` | `TernaryCones.ExampleStatement`, `TernaryCones.example_main`, `TernaryCones.exampleOrder`, `TernaryCones.above_eq`, `TernaryCones.strictlyAbove_eq` |
| `lem:elim` | `TernaryCones.exists_decomposition`, `TernaryCones.notMem_cone` |
| `lem:sos` | `TernaryCones.isSOS_of_forall_nonneg`, `TernaryCones.cone_eq_sumsOfSquares` |
| `lem:tri` | `TernaryCones.laurent_zero`, `TernaryCones.triangle_mem`, `TernaryCones.triangle_notMem` |
| `lem:rowone` | `TernaryCones.rowForm_mem`, `TernaryCones.rowForm_notMem` |
| `lem:rowzero` | `TernaryCones.base_nonneg`, `TernaryCones.zeroForm_mem`, `TernaryCones.zeroForm_notMem` |

Checks of the definitions: `TernaryCones.cone_nonneg`, `TernaryCones.cone_empty`, `TernaryCones.realPoints_univ`,
`TernaryCones.cone_isHomogeneous`, `TernaryCones.statement_witness`, `TernaryCones.example_witness`. Remarks of the note
that quote the literature are not checked in Lean.
