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

The read sentence kept open (Pisier 1996, Section 4: "It is unclear how sharp this
estimate is asymptotically") concerns all polynomially bounded `T` in `M_N`; the theorem covers one class, the general sentence is
the next question, and the formulation for this class is ours. Known, for the infinite CAR family: for infinite `B` the
operator is not similar to a contraction, with the lower constant `1/2` (Davidson and Paulsen 1997,
p. 160-161; Pisier, p. 10; the next display of p. 161 and Remark 3.6 print the bound without `1/2`,
the displays before it give `1/2`; the argument uses only the constant `1/2`, and the stronger form is the next question), and the growth `sqrt(log)` of a lower bound (Davidson and Paulsen, Remark
3.6; Pisier, Theorem 4.5); for finite `B` it is similar to a contraction (Badea and Beckermann,
arXiv:1302.0546, after Ricard 2002, not read; also Clouâtre, arXiv:1302.6170, Theorem 6.1, and Badea,
arXiv:math/0501154, Section 6; the review Zbl 1014.47006 of Ricard 2002 says "A full solution is given
in the present paper"; before that under stronger conditions: Badea and Paulsen,
arXiv:math/0501150, Badea, arXiv:math/0102160, Corollary 5.6). The similarity and the operator
`[j α_{i+j-1} C_{i+j-1}]` are from Davidson and Paulsen, p. 163, and Badea and Paulsen, Theorem 2.2. In
the scalar case they rest on Bourgain's factorization lemma (1986; cited, not read; as stated by Davidson and Paulsen, p. 163). No
explicit constant for the sufficiency was found in the sources read. Davidson and Paulsen, p. 168-169,
also ask for which operator space structures on `ℓ²` finite `B` gives a bounded
`[(j+1) α_{i+j} T(e_{i+j})]`, in particular for `MAX(ℓ²)`; for the row, column and OH structures
Davidson and Paulsen state it. `gamma_le` and `exists_gamma` are stated for the families with
`‖∑ b_k C_k‖ ≤ ‖b‖₂`, not for maps `T`; whether Ricard 2002 has this is undetermined (unread).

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
  p. 163, Bourgain's factorization lemma (cited, not read; as stated by Davidson and Paulsen, p. 163), Badea's
  Corollary 5.6, Theorems 2.2 and 2.3 of Badea and Paulsen,
  the criterion for finite `B` in Badea and Beckermann, in Clouâtre's Theorem 6.1 and in Badea (2005),
  Ricard's theorem (cited, not read; as stated by Chalmoukis and Stylogiannis), and the review Zbl 1014.47006.
* That the infinite CAR family is `ℓ²`-contractive (called well known by Pisier, p. 9, and by Davidson and
  Paulsen, p. 157); `FoguelHankel.IsCAR.isRow` covers CAR matrices on a finite set.
* The attribution of the bound `B/2`, the growth `log(m+1)^{1/2}`, the choice `α_{2^k-1} = 2^{-k}` and the
  similarity by means of `ΓD` to Davidson and Paulsen, Pisier, and Badea and Paulsen (remark "relation to
  the sources").

### Reading of the source
* That the `B` of Davidson and Paulsen is the square of ours, summed from `k = 1`; that the displays before
  the next display of p. 161 give the factor `1/2`; that the choice of `lem:order` (c) differs from theirs by
  the factor `√3/2`; that for the infinite CAR family the criterion is known; that the formulation of the
  question for this class is ours and was not read as a question in the sources.
* The record of the search (remarks "the sources" and "relation to the sources"): no explicit constant for
  the sufficiency, and after Pisier's sentence of 1996 neither a theorem that settles it nor a bound of an
  order strictly between `√(ln N)` and `ln N`, in the sources read; Ricard 2002 was not read.

### Scope
* Polynomial boundedness of `R` for finite `A`, and the relation of `A` to the polynomial bound, are the next
  question.
* Polynomially bounded matrices outside this class (Pisier's sentence) are the next question.
* The sharpness of the constants `2`, `1/2`, `8`, `√3/4` is a further question.
* Finite length with `α_{L-1} ≠ 0` is the next case.
* The lower bound of Davidson and Paulsen without the factor `1/2` (the next display on p. 161 and their Remark 3.6):
  the argument of the note uses only the constant `1/2`, and the stronger form is the next question (Section 1).
* The theorems concern `ℓ²`-contractive families; operator space structures, and the maps `T` of Remark 4.12 of
  Davidson and Paulsen, are the next question (remark "relation to the sources").
