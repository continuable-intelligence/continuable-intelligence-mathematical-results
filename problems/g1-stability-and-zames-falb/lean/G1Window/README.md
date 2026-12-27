# G1Window

A Lake project (Lean `v4.33.1`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) for the absolute-stability margin (`G1AbsExact`) and the window tests (`G1Window`). The project includes the common plant and loop definitions (`G1AbsStability`).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The root modules `G1AbsExact.lean` and `G1Window.lean` import every module of their respective libraries. The main theorems are `G1AbsExact.main` (Theorem 1) and `G1Window.main` (Theorem 11); the numbered statements of the note and their declarations are listed in [`../README.md`](../README.md).
