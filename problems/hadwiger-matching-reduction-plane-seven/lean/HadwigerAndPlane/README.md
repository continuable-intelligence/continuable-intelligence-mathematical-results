# HadwigerAndPlane

A Lake project (Lean `v4.33.1`, mathlib `0df444a360eaa60ab8c11dca51a86af692955474`).

```sh
lake exe cache get
lake build
```

The root module `HadwigerAndPlane.lean` imports every module. `Statement.lean` states the two
questions as `Statement : Prop`, the conjunction `¬ HadwigerFromSeven ∧ PlaneChromaticSeven`. The
numbered statements of the note and their declarations are listed in the README of the parent folder.
