# G1Odd

A Lake project (Lean `v4.33.1`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) for the odd Zames–Falb multiplier, the exact time-domain stability proof and the comparison with the linear class. The project includes the common plant and loop definitions (`G1AbsStability`).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The root module `G1OddZamesFalb.lean` imports every module. The main theorem is `G1OddZamesFalb.main` (Theorem 19); the numbered statements of the note and their declarations are listed in [`../README.md`](../README.md).
