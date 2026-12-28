# The similarity constant of CAR-valued Foguel-Hankel operators

This Lean project accompanies the note "The similarity constant of CAR-valued Foguel-Hankel operators"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `FoguelHankel.lean`. The main theorem is `FoguelHankel.main`, of type
`FoguelHankel.Statement`; the definitions and the statement are in `FoguelHankel/Statement.lean`.

## Formal scope

Pisier’s question about the sharpness of Bourgain’s estimate concerns all polynomially bounded matrices.
This project gives quantitative estimates for one class. For the infinite CAR family the similarity
criterion is known. [Badea and Beckermann, §107.5, Example 6](https://arxiv.org/abs/1302.0546v1)
give finiteness of `B` as the criterion. C. Badea (Zbl 1014.47006) credits
[É. Ricard, *On a Question of Davidson and Paulsen*, J. Funct. Anal. 192 (2002), 283–294](https://doi.org/10.1006/jfan.2001.3899) with the full answer to the similarity question.
[Chalmoukis and Stylogiannis, Theorem 4.1](https://arxiv.org/abs/2005.01660v2) state Ricard’s related scalar
Hankel multiplier theorem. See also Clouâtre, [arXiv:1302.6170](https://arxiv.org/abs/1302.6170), Theorem 6.1,
and Badea, [arXiv:math/0501154](https://arxiv.org/abs/math/0501154), Section 6. Earlier sufficient conditions appear in Badea and Paulsen,
[arXiv:math/0501150](https://arxiv.org/abs/math/0501150), and Badea, [arXiv:math/0102160](https://arxiv.org/abs/math/0102160), Corollary 5.6.

Davidson and Paulsen (pp. 160–161) and Pisier (p. 10) give the factor `1/2` in the lower bound.
The later display on p. 161 and Remark 3.6 of Davidson and Paulsen omit this factor. The proof here
uses `1/2`. The square-root logarithmic growth is already in Remark 3.6 and Pisier’s Theorem 4.5.
The operator `[j α_{i+j−1} C_{i+j−1}]` and similarity argument appear in Davidson and Paulsen,
p. 163, and Badea and Paulsen, Theorem 2.2. We cite Bourgain’s scalar factorization lemma through
Davidson and Paulsen, p. 163. Their Remark 4.12 asks about operator space structures on `ℓ²`.

The search of 24 November 2026 did not locate an explicit upper constant in the texts consulted.
We claim no priority for the formulation, the weighted Hankel bound, the similarity estimates or
the dyadic bounds. The formal argument uses `IsRow`, the scalar coefficient inequality below.
For `B₂ = ∑_{k≥0} (k+1)² |α_k|²` we have `√B₂ = B`. The sum denoted by `B` in Davidson and
Paulsen’s Theorem 3.1 starts at `k = 1` and equals `B² − |α₀|²`.

`gamma_le` bounds the squared norm of a finite section of `W[i,j] = (j+1) α_{i+j} C_{i+j}`
by four times the truncated energy. In `exists_gamma`, `G[i,0] = 0` and `G[i,j+1] = W[i,j]`
for indices in range. The norm bound `2B` on `G` yields the similarity bound in `upper`
under `Fits L α`. The weighted operator norm and the cost of similarity are different quantities.

On 28 December 2026 we checked [Ricard’s thesis, §3.1.2, pp. 70–72](https://www.imj-prg.fr/theses/pdf/eric_ricard.pdf#page=70).
Proposition 3.1.3 gives `√(2B₂)` with the CAR anticommutator `2δᵢⱼI`. Dividing those generators
by `√2` gives the normalization in `IsCAR` on the active indices and the bound `√B₂ = B`.
The remark on p. 72 mentions `max(ℓ²)` but its scalar inequality lacks the square inside the sum.
The [comparison in the record](../README.md#formal-verification) derives `‖W‖ ≤ B` under `IsRow`
from Ricard’s proof. In particular it also covers families extended by zero outside a finite set.
With `Fits L α` this gives `B + √(1 + B²)` by the argument of `similar_of_gamma`.
These stronger estimates are outside the Lean project.

`Idx L` are the indices below `L : ℕ∞`, `Seq L H` is `ℓ²` of them with values in `H`, `Pair L H` the
Hilbert sum of two copies. `IsFoguelHankel C α R` says that `R = [[S^*, Y], [0, S]]` with
`Y = [α_{i+j} C_{i+j}]` and the (compressed) shift `S`. `IsRow C` (Pisier's condition (1.5)): `‖∑ b_k C_k‖ ≤ ‖b‖₂`. `IsCAR K c`:
the matrices `c_k`, `k ∈ K`, satisfy the canonical anticommutation relations, the others vanish.
`IsSimilar T κ`: `‖V⁻¹ T V‖ ≤ 1` for an invertible `V` with `‖V‖ ‖V⁻¹‖ ≤ κ`. `energy α` is
`B² = ∑ (k+1)² |α_k|²`, `TailLe α` is `A ≤ 1`, `Fits L α` is `α_k = 0` unless `k + 1 < L`. `Statement`
says:

1. for an `ℓ²`-contractive family (`IsRow`) on a complete space, `Fits L α` and finite `B`: there is exactly one `R`, and it is
   similar to a contraction with the constant `2B + √(1 + 4B²)`;
2. for CAR matrices on `K` and coefficients supported on `K` with `Fits L α`: every `κ` with
   `IsSimilar R κ` is at least `B / 2` (and `IsRow` holds);
3. CAR matrices of order `2^|K|` exist for every finite `K`;
4. for CAR matrices on `K ⊆ {0, …, 2^m - 1}` and `L > 2^m`: if `A ≤ 1`, the constant `1 + 8 √(m+1)`
   suffices; if `K` contains all `2^j - 1`, `j ≤ m`, there are coefficients with `A ≤ 1` for which every
   constant is at least `(√3/4) √(m+1)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `FoguelHankel.main`, `FoguelHankel.Statement`, `FoguelHankel.upper`, `FoguelHankel.lower`, `FoguelHankel.exists_car` |
| `thm:gamma` | `FoguelHankel.gamma_le`, `FoguelHankel.exists_gamma`, `FoguelHankel.sum_block_le` |
| `prop:dim` | `FoguelHankel.finrank_pair`, `FoguelHankel.finrank_dyadic`, `FoguelHankel.IsSimilar.one_le` |
| `lem:hankel` | `FoguelHankel.hankel_le`, `FoguelHankel.hankel_form`, `FoguelHankel.sum_root`, `FoguelHankel.sum_norm_hat`, `FoguelHankel.sum_norm_hat_conj` |
| `lem:kernel` | `FoguelHankel.exists_of_kernel_nat`, `FoguelHankel.exists_of_kernel` |
| `lem:G` | `FoguelHankel.exists_hankel`, `FoguelHankel.intertwine` |
| `lem:sim` | `FoguelHankel.similar_of_gamma`, `FoguelHankel.norm_V_le`, `FoguelHankel.norm_W_le` |
| `lem:toep` | `FoguelHankel.toeplitz_form_le`, `FoguelHankel.matrix_form_le` |
| `lem:vn` | `FoguelHankel.matrix_polynomial_le`, `FoguelHankel.von_neumann`, `FoguelHankel.exists_defect`, `FoguelHankel.telescope`, `FoguelHankel.inner_dil`, `FoguelHankel.norm_dil` |
| `lem:car` | `FoguelHankel.IsCAR.isRow`, `FoguelHankel.IsCAR.conj`, `FoguelHankel.IsCAR.sum_sq`, `FoguelHankel.IsCAR.extend`, `FoguelHankel.exists_car` |
| `lem:pow` | `FoguelHankel.inner_pow`, `FoguelHankel.fst_pow`, `FoguelHankel.gamma_single` |
| `lem:order` | `FoguelHankel.energy_le_of_tail`, `FoguelHankel.constant_le`, `FoguelHankel.tailLe_dyadic`, `FoguelHankel.energy_dyadic` |
| the paragraph after `prop:dim` (not numbered) | `FoguelHankel.lower_via_one_le`, `FoguelHankel.dyadic_lower_via_one_le`, `FoguelHankel.half_le_one`, `FoguelHankel.sqrt_three_mul_le_one`, `FoguelHankel.nontrivial_pair`, `FoguelHankel.nontrivial_euclidean` |
| shifts, the block form of `R` (not numbered) | `FoguelHankel.exists_fwd`, `FoguelHankel.exists_bwd`, `FoguelHankel.isFoguelHankel_iff` |
| checks (not in the note) | `FoguelHankel.isCAR_example`, `FoguelHankel.isRow_zero`, `FoguelHankel.IsRow.norm_le`, `FoguelHankel.fits_top`, `FoguelHankel.fits_coe`, `FoguelHankel.isSimilar_of_norm_le`, `FoguelHankel.energy_single`, `FoguelHankel.statement_witness` |

## Outside the Lean project

### Cited from the literature
* The sources of Section 1 (remark "the sources"): Pisier's sentence of 1996 and his Theorem 4.5,
  Theorem 3.1 of Davidson and Paulsen, the lower bound with the factor `1/2` in their proof (p. 160-161) and
  in Pisier's proof of his Corollary 1.2 (p. 10), their Remarks 3.2, 3.6 and 4.12 and the similarity of
  p. 163, Bourgain's factorization lemma (via Davidson and Paulsen, p. 163), Badea's
  Corollary 5.6, Theorems 2.2 and 2.3 of Badea and Paulsen,
  the criterion for finite `B` in Badea and Beckermann, in Clouâtre's Theorem 6.1 and in Badea (2005),
  Ricard's scalar multiplier theorem as stated by Chalmoukis and Stylogiannis, and the review Zbl 1014.47006.
* That the infinite CAR family is `ℓ²`-contractive (called well known by Pisier, p. 9, and by Davidson and
  Paulsen, p. 157); `FoguelHankel.IsCAR.isRow` covers CAR matrices on a finite set.
* The attribution of the bound `B/2`, the growth `log(m+1)^{1/2}`, the choice `α_{2^k-1} = 2^{-k}` and the
  similarity by means of `ΓD` to Davidson and Paulsen, Pisier, and Badea and Paulsen (remark "relation to
  the sources").

### Comparing the arguments
* The lower-bound proof in Davidson and Paulsen includes the zeroth coefficient through the
  terms `k² |α_{k−1}|²` for `k ≥ 1`. Lemma 12(c) of the note scales their dyadic coefficients by `√3/2`.
* The relationship to the operators of Remark 4.12 is explained in Section 5 of the note.

### Scope
* Polynomial boundedness of `R` for finite `A`, and the relation of `A` to the polynomial bound, are the next
  question.
* Polynomially bounded matrices outside this class (Pisier's sentence) are the next question.
* Are the lower factors `1/2` and `√3/4` in Theorem 1(b) and (d) sharp?
* Finite length with `α_{L-1} ≠ 0` is the next case.
* The lower bound of Davidson and Paulsen without the factor `1/2` (the next display on p. 161 and their Remark 3.6):
  the argument of the note uses only the constant `1/2`, and the stronger form is the next question (Section 1).
* The proof uses `ℓ²`-contractive families. Each contraction `T` on `ℓ²` with values in the bounded
  operators on `H` gives such a family by `C_k = T(e_k)`. Conversely the coefficient inequality gives
  a contraction on finitely supported sequences which extends by density. This comparison is outside Lean.
