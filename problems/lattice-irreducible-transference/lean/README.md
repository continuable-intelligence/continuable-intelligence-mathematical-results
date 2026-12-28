# Transference for lattices with a large group of isometries

This Lean project accompanies the note "Transference for lattices with a large group of isometries" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `LatticeTransference.lean`. The main theorems are `LatticeTransference.main`,
`LatticeTransference.hermite_main`, `LatticeTransference.ideal_main`, `LatticeTransference.twoBlock_main`
and `LatticeTransference.ntru_main`; the definitions and the statements are in
`LatticeTransference/Statement.lean`.

## Formal scope

A full lattice is a discrete `ℤ`-submodule that spans the Euclidean space (`IsZLattice`).
`successiveMinimum`, `dualLattice`, `ActsIrreducibly`, `hermiteConstant` (a supremum, shown to be a least
upper bound), the ring `TwoPowRing k = ℤ[x]/(x^(2^k) + 1)`, the coefficient embedding, `idealLattice` and
`ntruLattice` are defined in `Statement.lean`.

| Note | Lean declarations |
| --- | --- |
| `thm:hermite` | `LatticeTransference.hermite_main` |
| `thm:main` | `LatticeTransference.main` |
| `thm:ideal` | `LatticeTransference.ideal_main`, `LatticeTransference.ideal_linear_bound` |
| `thm:block` | `LatticeTransference.twoBlock_main` |
| `thm:ntru` | `LatticeTransference.ntru_main`, `LatticeTransference.ntru_linear_bound`, `LatticeTransference.hermiteConstant_even_le` |
| `lem:ranks` | `LatticeTransference.successiveMinimum_eq`, `LatticeTransference.shortSpan_preserves`, `LatticeTransference.successiveMinimum_congr`, `LatticeTransference.finrank_span_coe` |
| `lem:dual` | `LatticeTransference.dualLattice_dualLattice`, `LatticeTransference.covolume_mul_covolume_dualLattice`, `LatticeTransference.successiveMinimum_mul_le`, `LatticeTransference.ActsIrreducibly.dualLattice` |
| `lem:stretch` | `LatticeTransference.two_block_le`, `LatticeTransference.exists_stretch`, `LatticeTransference.covolume_of_linearEquiv` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the defining inequality of the Hermite constant | `LatticeTransference.sq_successiveMinimum_le_hermite` |
| Section 2, Minkowski's first theorem for balls | `LatticeTransference.exists_norm_le_of_pow` |
| Section 2, multiplication by `x`, ranks of ideals | `LatticeTransference.exists_shift`, `LatticeTransference.finrank_ideal`, `LatticeTransference.actsIrreducibly_idealLattice` |
| Section 2, similar lattices | `LatticeTransference.successiveMinimum_of_similarity` |
| Section 2, modules of pairs, conjugation, the dual of the NTRU lattice | `LatticeTransference.finrank_invariant`, `LatticeTransference.conj`, `LatticeTransference.inner_mul_left`, `LatticeTransference.exists_isodual`, `LatticeTransference.dvd_symplectic`, `LatticeTransference.mem_dual_ntruLattice` |
| Section 2, the factorial | `LatticeTransference.two_pow_mul_factorial_le` |

## Outside the Lean project

### Cited from the literature
* The facts quoted in the remark of Section 1: well rounded ideal lattices of cyclotomic fields (Fukshansky and Petersen,
  Corollary 1.3), duals of ideal lattices (Peikert and Rosen, Sections 5-6), the inequality `γ'_N ≤ γ_N` for the constant of
  Bergé and Martinet (Oggier, Liu and Liu), and the blocks of successive minima of module lattices (de Boer, Page, Toma and
  Wesolowski, Lemmas 2.12(ii), 2.13, 2.14).
* The isoduality of NTRU lattices for `x^n - 1` with `n` prime (Gama, Howgrave-Graham and Nguyen) and Banaszczyk's bound
  `λ_1(L) λ_N(L^*) ≤ N` (Banaszczyk 1993, cited, not read, as quoted by Bost, [arXiv:1909.04992v1](https://arxiv.org/abs/1909.04992v1), Theorem 3.2.1), quoted
  in the same remark.

### Reading of the source
* The record in the remark of Section 1: no source asking for these statements is known to us; Theorems 2 and 3 combine the
  known facts quoted there; the inequality of Theorem 5 was not found stated by the search of 24 November 2026, and several
  related papers were not accessible.

### Scope
* Modules of rank at least three over `R`, `x^n - 1` in place of `x^n + 1`, and NTRU lattices over other cyclotomic fields are
  the next questions, stated in "Further questions".
* The theorems use the coefficient embedding. For `n = 2^k` the canonical embedding of `R` is `√n` times an isometry of
  the coefficient embedding, and `λ_1(L) λ_N(L^*)` does not change under a similarity, so Theorems 3 and 5 hold in the
  canonical embedding as well (our argument by hand, outside the note and the Lean project).
