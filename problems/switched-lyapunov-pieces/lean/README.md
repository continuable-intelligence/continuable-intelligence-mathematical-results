# Quadratic pieces against fewer quadratic pieces for switched linear systems

This Lean project accompanies the note "Quadratic pieces against fewer quadratic pieces for switched linear
systems" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SwitchedLyapunovPieces.lean`. The main theorems are `SwitchedLyapunovPieces.pieces_main` and
`SwitchedLyapunovPieces.pieces_span_main`; the statements are in `SwitchedLyapunovPieces/Statement.lean`, the
definitions of the systems in `SwitchedLyapunovPieces/Base.lean`.

## Formal scope

`Transition`, `maxQuad`, `HasMaxQuad` (certificates with `m` positive definite pieces), `HasMaxQuadFactor` (with a
factor) and `HasSpanMaxQuad` are defined there. `Dwell` in the names of `Base.lean` refers to the length of a time
span under arbitrary switching, not to a dwell time of switching signals.

| Note | Lean declarations |
| --- | --- |
| `thm:pieces` | `SwitchedLyapunovPieces.pieces_main` |
| `thm:span` | `SwitchedLyapunovPieces.pieces_span_main` |
| `thm:bounds` | `SwitchedLyapunovPieces.pieces_bounds` |
| `cor:three` | `SwitchedLyapunovPieces.pieces_three_two` |
| `lem:group` | `SwitchedLyapunovPieces.HasMaxQuad.hasMaxQuadFactor` |
| `lem:system` | `SwitchedLyapunovPieces.exists_system_sign` |
| `lem:key` | `SwitchedLyapunovPieces.exists_system_max` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, special values of the factor and of the number of pieces | `SwitchedLyapunovPieces.hasMaxQuadFactor_one_iff`, `SwitchedLyapunovPieces.hasMaxQuadFactor_single_iff` |
| Section 2, the estimate with the sum of the diagonal, signs, rounding | `SwitchedLyapunovPieces.sum_diag_le`, `SwitchedLyapunovPieces.exists_signs`, `SwitchedLyapunovPieces.mul_ceil_sub_one_lt`, `SwitchedLyapunovPieces.le_ceil_mul` |
| Section 2, the factor `n` of a single form | `SwitchedLyapunovPieces.ExpBounded.hasQuad`, `SwitchedLyapunovPieces.HasQuad.hasMaxQuadFactor` |

Not claimed in Lean:

* the remark of the note, and any statement about the literature;
* measurable switching signals.
