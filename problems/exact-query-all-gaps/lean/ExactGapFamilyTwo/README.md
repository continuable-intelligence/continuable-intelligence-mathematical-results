# ExactGapFamilyTwo

The lower bound for every gap, the kernel calculus of exact query algorithms, the columns of the gaps two and three, the laws of the recursion of Ambainis, Iraids and Nagaj, and the family `k = 2`, `l = n - 2`.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `ExactGapFamilyTwo.lean`. The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.
The correspondence with the numbered statements of the note is in `../README.md`.
