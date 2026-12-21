# No Casas-Alvero polynomial with support {2, q, 2q - 1} in degree 2q for q >= 15

This Lean project accompanies the note "No Casas-Alvero polynomial with support {2, q, 2q - 1} in degree 2q for
q >= 15" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The initial build needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CasasAlveroSupportF1.lean`. The main theorem is `CasasAlveroSupportF1.main`, of type
`CasasAlveroSupportF1.Statement`; the statement is in `CasasAlveroSupportF1/Statement.lean` and the proof in
`CasasAlveroSupportF1/Main.lean`. The library `CasasAlveroThreeTerm` consists of byte-identical copies of the 21
modules of a companion project on three-term centred supports that the proof needs (the closure of
`CasasAlveroThreeTerm.ArchE`); the property `CasasAlveroThreeTerm.HasCasasAlveroProperty` is defined in
`CasasAlveroThreeTerm/Statement.lean`.

## Formal scope

`HasCasasAlveroProperty f` says: for every `j` with `1 <= j <= natDegree f - 1` some `a` is a common root of `f` and
of its `j`-th derivative. This is the hypothesis of the Casas-Alvero conjecture as stated by Castryck, Laterveer and
Ounaies (arXiv:1208.5404v1, (1.1), Conjecture 1).

* `Statement`: for every algebraically closed field `K` of characteristic zero, every natural number `q >= 15` and all
  nonzero `a, b, c` in `K`, the polynomial `X^(2q) + a X^(2q-2) + b X^q + c X` does not have the Casas-Alvero
  property. In the indexing of Marashdeh (arXiv:2608.14726v1, Definition 2.3) this polynomial is in centred normal
  form with support `{2, q, 2q - 1}`. No source we read asks the conjecture on this support as a question; the exact
  statement with the range `q >= 15` is ours. The impossibility of the support `{2, m, 2m - 1}` is stated with an
  argument in an unrefereed AI-generated manuscript of 13 December 2026 (Cuixjnoob/AI4Maths, folder CasasAlvero,
  commit f2385656; for odd `3 <= m < 100000` the argument rests on a script we have not run);
  see "Cited from the literature". The threshold `15` is the range in which the
  inequalities of the proof hold (`8 q^3 <= 2^q` holds from `q = 15` on); the values `q <= 14` are outside the
  statement.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CasasAlveroSupportF1.main`, `CasasAlveroSupportF1.Statement`, `CasasAlveroThreeTerm.HasCasasAlveroProperty`, `CasasAlveroSupportF1.normalForm_of_poly`, `CasasAlveroSupportF1.support_conditions` |
| `prop:shape` | `CasasAlveroSupportF1.poly_eq_threeTerm`, `CasasAlveroSupportF1.natDegree_poly`, `CasasAlveroSupportF1.coeff_poly_pred`, `CasasAlveroSupportF1.coeff_poly_two`, `CasasAlveroSupportF1.isRoot_poly_zero`, `CasasAlveroSupportF1.statement_of_conjecture`, `CasasAlveroThreeTerm.CasasAlveroConjecture`, `CasasAlveroSupportF1.hasCasasAlveroProperty_X_sub_C_pow`, `CasasAlveroSupportF1.hasCasasAlveroProperty_poly_zero` |
| `lem:support` | `CasasAlveroThreeTerm.threeTerm`, `CasasAlveroThreeTerm.hasCasasAlveroProperty_threeTerm_iff`, `CasasAlveroThreeTerm.hasCasasAlveroProperty_threeTerm_iff_lin`, `CasasAlveroThreeTerm.iterate_derivative_eval_zero`, `CasasAlveroThreeTerm.pow_mul_eval_iterate_derivative_threeTerm` |
| `lem:normal` | `CasasAlveroThreeTerm.NormalForm`, `CasasAlveroThreeTerm.normalForm_of_hasCA` |
| `lem:transfer` | `CasasAlveroThreeTerm.normalForm_complex`, `CasasAlveroThreeTerm.isAlgebraic_l₂` |
| `lem:system` | `CasasAlveroThreeTerm.archSystem_F₁`, `CasasAlveroThreeTerm.choose_mul_F₁'` |
| `lem:exp` | `CasasAlveroThreeTerm.eight_mul_cube_le_two_pow`, `CasasAlveroThreeTerm.sq_le_three_pow`, `CasasAlveroThreeTerm.archE_centralBinom` |
| `lem:cert` | `CasasAlveroThreeTerm.archE_cI1`, `CasasAlveroThreeTerm.archE_cI2`, `CasasAlveroThreeTerm.archE_cI3`, `CasasAlveroThreeTerm.archE_cI5`, `CasasAlveroThreeTerm.archE_cI6a`, `CasasAlveroThreeTerm.archE_cI6`, `CasasAlveroThreeTerm.archE_cI7`, `CasasAlveroThreeTerm.archE_cI8a`, `CasasAlveroThreeTerm.archE_cI8b`, `CasasAlveroThreeTerm.archE_cI9a`, `CasasAlveroThreeTerm.archE_cI9`, `CasasAlveroThreeTerm.archE_cI10`, `CasasAlveroThreeTerm.archE_cI11` |
| `prop:xside` | `CasasAlveroThreeTerm.archE_xside`, `CasasAlveroThreeTerm.archE_small_pow`, `CasasAlveroThreeTerm.archE_small_W`, `CasasAlveroThreeTerm.archE_xgap`, `CasasAlveroThreeTerm.archE_xtop`, `CasasAlveroThreeTerm.archE_xmid` |
| `prop:ymid` | `CasasAlveroThreeTerm.archE_ymid` |
| `prop:ysmall` | `CasasAlveroThreeTerm.archE_ysmall` |
| `thm:complex` | `CasasAlveroThreeTerm.not_normalForm_F₁_complex`, `CasasAlveroThreeTerm.archE_norm_real`, `CasasAlveroThreeTerm.archE_norm_real_mul`, `CasasAlveroThreeTerm.archE_pows` |

Satisfiability of the hypotheses of the main theorem and non-vacuity of the refuted predicate:

| Note | Lean declarations |
| --- | --- |
| Section 1, hypotheses of Theorem 1 at `K = ℂ`, `q = 15`, `a = b = c = 1` | `CasasAlveroSupportF1.witness` |
| Section 4, the statement on the whole three-element stratum implies Theorem 1 | `CasasAlveroSupportF1.statement_of_threeTerm` |

The copied library also contains declarations that the main theorem does not use (reductions of the whole
three-term stratum, the mirror support `{q, 2q - 2, 2q - 1}`); none is cited in the note.

## Outside the Lean project

### Cited from the literature
* The Casas-Alvero conjecture in the words of Castryck, Laterveer, Ounaies, arXiv:1208.5404v1 (Math. Comp. 83
  (2014)), (1.1) Conjecture 1; their Theorem 3 (of Graf von Bothmer, Labs, Schicho, van de Woestijne), the bad
  primes of degree 4 (3, 5, 7, due to De Jong and Draisma, cited, not read; as cited in (1.7)), Theorem 4 and Table 1
  (bad primes of degrees 5, 6, 7) and the list (6.5) of open degrees `d <= 100`.
* Graf von Bothmer, Labs, Schicho, van de Woestijne, J. Algebra 316 (2007), arXiv:math/0605090v2: the conjecture in
  the degrees `p^k` and `2p^k` (abstract). Lean claims of this theorem, not built here:
  yooeonwoo/casas-alvero-lean at commit f73d9ed2 (29 November 2026) and ChironTheCentaur/formal-conjectures-proofs,
  `CasasAlveroFC.lean` (formal-conjectures pull request 8802, 8 December 2026; commit not recorded).
* Castryck, Laterveer, Ounaies, abstract: "an extension of the proof of Graf von Bothmer et al. to the cases 5p^k,
  6p^k and 7p^k (that is, for each of these cases, we elaborate the finite list of primes p for which their proof is
  not applicable)"; the 53 bad primes of degree 6 in Table 1.
* Chellali and Salinier (cited, not read; as cited in Castryck, Laterveer, Ounaies after Theorem 4, their reference
  [4], "La conjecture de Casas-Alvero pour les degrés 5p^e"): the bad primes of degree 5, elaborated by hand.
* The bad primes of degree 8 are determined in an unrefereed preprint (Yan, Zhao, Wang, Gan, Huang,
  doi:10.5281/zenodo.24599833, 28 November 2026; abstract read).
* Marashdeh, arXiv:2608.14726v1 (12 August 2026): centred normal form (Lemma 2.2, Definition 2.3), the support
  reduction (Corollary 3.2), the triangular form of the conditions (Theorem 4.1), Theorem D (no characteristic-zero
  CA-polynomial with a two-element support) and the sentence after it, with Theorem B for one-element supports: "The
  centred normal form of a counterexample to the Casas-Alvero conjecture has at least four nonzero terms".
* Wu and Peng, repository zxcipo753/casas-alvero-sparse-support-and-cyclic-code-bounds at commit 11c8d17a
  (10 December 2026; unrefereed; statements read, proofs not read, code not run): Theorem 1.1 (degree `p + 1`,
  `p >= 5` prime, `|S| >= 4`) and Theorem 1.3(i) (degrees 24 and 30, `|S| >= 5`).
* Cuixjnoob/AI4Maths, folder CasasAlvero, commit f23856567704d4570558d9945bdc297f3fe2ceeb (13 December 2026),
  manuscript "Distinct Roots and Sparse Expansions in the Casas--Alvero Problem", author line "AI-generated
  mathematical results by ChatGPT 6.3 Astra" (`main.tex`, line 19). Its Theorem sparse ("in centred form either
  f = X^n or |S| >= 4", `sparse.tex`, lines 13-16) and, for `n = 2m` with `m >= 100000` (the standing assumption of
  `sparse.tex`, line 235), Lemma sparse-first ("The support {2,m,2m-1} is impossible", lines 247-248); for odd
  `3 <= m < 100000` the argument rests on a script (`sparse.tex`, line 226), which we did not run. The manuscript is
  unrefereed; the README of the folder says: "The Lean companion verifies the normalized derivative and witness
  recurrences, including the characteristic-p prime-power obstruction" (line 14); the README of its Lean folder
  (lines 3-7) names the Lean files `Appell.lean` and `CoeffRecurrence.lean`.
  Dates, as facts: the theorem `CasasAlveroThreeTerm.not_normalForm_F₁_complex` used here was committed on
  11 December 2026; the manuscript is dated 13 December 2026.

### Reading of the source
* That Theorem sparse of the AI-generated manuscript, read at degree `2q` with the three-element support
  `{2, q, 2q - 1}`, asserts `Statement` for every `q >= 3` (the note, Section 1: "The impossibility of the support
  {2,m,2m-1} is stated with an argument in an unrefereed AI-generated manuscript").
* That, by the README of the manuscript's Lean folder (lines 3-7), its Lean files `Appell.lean` and
  `CoeffRecurrence.lean` state the derivative and witness recurrences, not Theorem sparse or Lemma sparse-first.

### Argued in the note
* The overlap with the cited results (Section 1, paragraph after the remarks): in degree `2q` the degrees `p^k` and
  `2p^k` of Graf von Bothmer et al. are the `q = p^k`; Theorem 3 of Castryck, Laterveer, Ounaies with the bad primes
  `3, 5, 7` of degree 4 gives the conjecture in the degrees `4p^k`, `p` not in `{3, 5, 7}`, that is `q = 2p^k`; the
  cases `6p^k` and the bad primes of degree 8 bear in the same way on `q = 3p^k` and `q = 4p^k`; the degrees `p + 1`
  of Wu and Peng are the `2q` with `2q - 1` prime, and their degree 30 is `q = 15`.
* For three-element supports, Lemma 3 (`lem:support`, `hasCasasAlveroProperty_threeTerm_iff_lin`) is the support
  reduction and the triangular form of Marashdeh (Corollary 3.2, Theorem 4.1) (Section 2).
