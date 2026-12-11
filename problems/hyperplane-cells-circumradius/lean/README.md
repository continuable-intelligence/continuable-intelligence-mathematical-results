# Reconstruction in the ball from n one-bit measurements

This Lean project accompanies the note "Reconstruction in the ball from n one-bit measurements" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `HyperplaneCells.lean`. The main theorem is `HyperplaneCells.main`, of type `HyperplaneCells.Statement`; the definitions
and the statement are in `HyperplaneCells/Statement.lean`.

## Formal scope

`bits a τ x` is the vector of the bits `0 ≤ ⟪a i, x⟫ + τ i`. `Recovers a τ ρ` says that some decoder reconstructs every point of the closed
unit ball from its bits with error at most `ρ`. `errors n m` is the set of all `ρ` that occur for some `m` vectors of `ℝⁿ` and thresholds;
`R(n, m)` of the note is its infimum, for `m ≤ n` its least element.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HyperplaneCells.main`, `HyperplaneCells.lower_bound`, `HyperplaneCells.upper_bound`, `HyperplaneCells.one_le_of_lt` |
| `lem:cells` (a) | `HyperplaneCells.cellsBounded_of_recovers` |
| `lem:cells` (b) | `HyperplaneCells.one_le_of_orthogonal`, `HyperplaneCells.one_le_of_antipodal` |
| `lem:radius` | `HyperplaneCells.radius_bound` |
| `lem:choice` | `HyperplaneCells.exists_choice` |
| `lem:level` (a) | `HyperplaneCells.exists_level` |
| `lem:level` (b) | `HyperplaneCells.exists_ends` |

The value `1 / 2` in dimension one is `HyperplaneCells.half_mem_errors_one` (the upper bound only).

## Outside the Lean project

### Cited from the literature
* The setting of Knudson, Saab and Ward (Section 1.2: given vectors without thresholds, `k`-sparse vectors, decoders with
  values in the cell), their sentence on the radius of the largest cell, and the lower bound of order `k/m` quoted there, in
  the remark on the literature.
* Theorems 1 and 2 of Massimino and Davenport (random hyperplanes, and a lower bound for every arrangement), and the divisions
  of a convex body by successive hyperplane cuts of Cañete, Fernández and Márquez, in the remark on the literature.

### Reading of the source
* That this question with exact constants was not found in the literature (search of 24 November 2026), in the remark on the
  literature.

### Argued in the note
* The remark on the literature describes the proof of Lemma 4 (one index at a time, the average of the two choices) as the
  usual argument with independent random signs; no source is cited for this description.

### Scope
* The values `R(n, m)` for `m > n ≥ 2`, the first of them `R(2, 3)`, are the next question.
