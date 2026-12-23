# ExactUnbalanceEight

The exact quantum query complexity of `EXACT^n_{k,k+8}`: `ExactUnbalanceEight.main : ExactUnbalanceEight.Statement`.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `ExactUnbalanceEight.lean`. The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.
The correspondence with the numbered statements of the note is in `../README.md`.
