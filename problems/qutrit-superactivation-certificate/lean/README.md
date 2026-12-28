# An exact superactivation certificate for a qutrit channel

This Lean project accompanies the note "An exact superactivation certificate for a qutrit channel"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `QutritSuperactivation.lean`. The main theorem is `QutritSuperactivation.main`, of
type `QutritSuperactivation.Statement`; the definitions and the statement are in
`QutritSuperactivation/Statement.lean`.

## Formal scope

Channels are finite Kraus families, logarithms are natural, the entropy is the sum of `-λ log λ` over
the eigenvalues. `Statement` has no hypotheses and says:

1. The four Kraus operators `qutrit` on `ℂ^3` form a channel; its Choi matrix is positive, equals its
   partial transpose and has rank four.
2. The Kraus operators `erasure` on `ℂ^4` form a channel with output `ρ/2 ⊕ tr ρ/2` in `ℂ^4 ⊕ ℂ`; the
   complementary map of this family is the same map.
3. `input` is a unit vector of `ℂ^2 ⊗ (ℂ^3 ⊗ ℂ^4)`. The coherent information of `qutrit ⊗ erasure` at it
   is half the difference of the Shannon mutual informations of two integer tables, and is at
   least `3/2000`.
4. The private information of `qutrit` at an ensemble of two diagonal states is that difference, and
   is at least `3/1000`.

The quantum capacity is not defined here. That channels with a Choi matrix of positive partial
transpose and symmetric channels (such as the 50% erasure channel) have zero quantum capacity is in the literature
(Smith and Yard, [arXiv:0807.4935v2](https://arxiv.org/abs/0807.4935v2), and the references there) and is not checked
in Lean. The dimension is not claimed to be minimal and the number is not claimed to be optimal.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `QutritSuperactivation.main`, `QutritSuperactivation.coherentInfo_eq`, `QutritSuperactivation.privateInfo_eq`, `QutritSuperactivation.mutualInfo_sub_ge`, `QutritSuperactivation.mutualInfo_sub_eq`, `QutritSuperactivation.input_norm` |
| `lem:choi` | `QutritSuperactivation.partialTranspose_choi_labelled`, `QutritSuperactivation.rank_choi_labelled`, `QutritSuperactivation.choi_posSemidef` |
| `lem:entropy` | `QutritSuperactivation.entropy_mul_conjTranspose` |
| `prop:coherent` | `QutritSuperactivation.coherentInfo_labelled`, `QutritSuperactivation.entropy_outXBF`, `QutritSuperactivation.entropy_outBF` |
| `prop:private` | `QutritSuperactivation.holevo_diagonal`, `QutritSuperactivation.krausMap_labelled_diagonal`, `QutritSuperactivation.complement_labelled_diagonal` |
| Section 2, the maps \(K_e\) are trace preserving | `QutritSuperactivation.labelled_tracePreserving` |
| `lem:number` | `QutritSuperactivation.int_ineq`, `QutritSuperactivation.log_ineq` |
| Section 1, channels | `QutritSuperactivation.krausMap`, `QutritSuperactivation.IsTracePreserving`, `QutritSuperactivation.complement`, `QutritSuperactivation.tensor`, `QutritSuperactivation.choi`, `QutritSuperactivation.partialTranspose`, `QutritSuperactivation.entropy`, `QutritSuperactivation.coherentInfo`, `QutritSuperactivation.holevo`, `QutritSuperactivation.privateInfo`, `QutritSuperactivation.mutualInfo`, `QutritSuperactivation.Statement` |
| Section 1, the data | `QutritSuperactivation.table`, `QutritSuperactivation.symbol`, `QutritSuperactivation.cond`, `QutritSuperactivation.qutrit`, `QutritSuperactivation.erasure`, `QutritSuperactivation.weight`, `QutritSuperactivation.input`, `QutritSuperactivation.tableXB`, `QutritSuperactivation.tableXE`, `QutritSuperactivation.ensembleProb`, `QutritSuperactivation.ensembleState` |
| Section 2, the tables and the erasure channel | `QutritSuperactivation.probXB_eq`, `QutritSuperactivation.probXE_eq`, `QutritSuperactivation.table_cross`, `QutritSuperactivation.krausMap_erasure`, `QutritSuperactivation.complement_erasure` |
