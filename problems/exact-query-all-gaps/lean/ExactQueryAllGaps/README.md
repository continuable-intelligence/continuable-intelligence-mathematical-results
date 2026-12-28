# ExactQueryAllGaps

The query model and Conjecture 1 of Ambainis, Iraids and Nagaj ([arXiv:1608.02374v2](https://arxiv.org/abs/1608.02374v2)) for every gap `d = l - k ≥ 2`, `ExactQueryAllGaps.Statement`, with checks of the definitions.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `ExactQueryAllGaps.lean`. The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.
The correspondence with the numbered statements of the note is in `../README.md`.
