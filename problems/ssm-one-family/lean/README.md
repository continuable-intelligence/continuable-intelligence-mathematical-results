# One family of composition tasks for state space models of every depth

This Lean project accompanies the note "One family of composition tasks for state space models of every depth" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SsmOneFamily.lean`. The main theorem is `SsmOneFamily.main`; the model, the tasks and the
statement are in `SsmOneFamily/Statement.lean`.

## Formal scope

`SSM` (models for one input length), `Solves`, `HasPrecision`, `HasFullPrecision` and `composition` are defined
there. A cascade is `IsCascade`; `Confused` is the conclusion of `lem:confused`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SsmOneFamily.main` |
| `thm:strong` | `SsmOneFamily.strong_form` |
| `lem:bridge` | `SsmOneFamily.ssm_cascade`, `SsmOneFamily.ssm_prod`, `SsmOneFamily.not_solves` |
| `lem:confused` | `SsmOneFamily.confused` |
| `lem:chunks` | `SsmOneFamily.exists_chunks`, `SsmOneFamily.Chunks.exists_frame` |
| `lem:segment` | `SsmOneFamily.Frame.exists_segment` |
| `lem:moves` | `SsmOneFamily.Moves.gen`, `SsmOneFamily.Moves.exists_length` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, one number for all parameters | `SsmOneFamily.exists_length_strong` |
| Section 3, blocks and the step of the induction | `SsmOneFamily.Frame.real_move`, `SsmOneFamily.Frame.real_list`, `SsmOneFamily.injOn_of_rk`, `SsmOneFamily.Moves.card_image_mv`, `SsmOneFamily.confused_step`, `SsmOneFamily.confused_zero` |
| Section 4, the construction | `SsmOneFamily.upper`, `SsmOneFamily.Upper.lin_path`, `SsmOneFamily.Machine.exists_ssm` |

Not claimed in Lean:

* the remark of the note, and any statement about the literature;
* randomised models; explicit values of `K`.
