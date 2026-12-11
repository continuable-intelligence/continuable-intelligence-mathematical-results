# An explicit number of functions for the family of composition tasks

This Lean project accompanies the note "An explicit number of functions for the family of composition tasks" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SsmOneFamilyExplicit.lean`. The main theorems are `SsmOneFamilyExplicit.main` and
`SsmOneFamilyExplicit.main_bound`; the model, `chunkLength`, `depthLength`, `Kexp` and the statements are in
`SsmOneFamilyExplicit/Statement.lean`.

## Formal scope

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SsmOneFamilyExplicit.main` |
| `thm:bound` | `SsmOneFamilyExplicit.main_bound` |
| `lem:moves` | `SsmOneFamilyExplicit.Moves.exists_length`, `SsmOneFamilyExplicit.Moves.genLe_swap`, `SsmOneFamilyExplicit.Moves.genLe_perm`, `SsmOneFamilyExplicit.Moves.genLe` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, the elimination with explicit numbers | `SsmOneFamilyExplicit.confused_step`, `SsmOneFamilyExplicit.confused`, `SsmOneFamilyExplicit.kexp_strong`, `SsmOneFamilyExplicit.strong_form` |
| Section 2, the closed bound | `SsmOneFamilyExplicit.chunkLength_lt`, `SsmOneFamilyExplicit.depthLength_le` |

Not claimed in Lean:

* the remark of the note, and any statement about the literature;
* optimality of `Kexp`.
