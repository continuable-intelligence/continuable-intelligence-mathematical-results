# Gaps and distribution of dense Golomb rulers

This Lean project accompanies the note "Gaps and distribution of dense Golomb rulers" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `GolombRuler.lean`; the definitions and the statements are in
`GolombRuler/Statement.lean`.

## Formal scope

`StrongWTTriple υ α β`: a strong WT-triple; the random pair is given by a probability space in `Type`, the functions have
values in the nonnegative reals and are jointly measurable. `IsGolomb γ A`: every positive integer is a difference of two elements of
`A` at most `γ` times. `mark A i`: the `i`-th element, counted from `0`, so the element `a_ℓ` of the note is `mark A i` with `ℓ = i + 1`.
`StatementGap` and `StatementDistribution`: the two theorems; each fixes the triple, `γ` and `b` before choosing `C`.
The positional statement also fixes `δ` at this stage. Both estimates apply without a minimum size threshold. The proofs are intended to use no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.

| Note | Lean declarations |
| --- | --- |
| `thm:gap` | `GolombRuler.main_gap`, `GolombRuler.StatementGap`, `GolombRuler.gap_real`, `GolombRuler.short_real` |
| `thm:distribution` | `GolombRuler.main_distribution`, `GolombRuler.StatementDistribution`, `GolombRuler.distribution_large`, `GolombRuler.distribution_small`, `GolombRuler.long_of_large`, `GolombRuler.two_sided`, `GolombRuler.card_le_mark`, `GolombRuler.card_reflect`, `GolombRuler.product_le` |
| `lem:cells` | `GolombRuler.tsum_cell`, `GolombRuler.cell_shift`, `GolombRuler.lintegral_cell`, `GolombRuler.lintegral_cell_sq`, `GolombRuler.corr_sub`, `GolombRuler.tsum_corr`, `GolombRuler.card_diff_le`, `GolombRuler.lintegral_sum_sq` |
| `lem:basic` | `GolombRuler.lintegral_mul_sq_le`, `GolombRuler.lintegral_test`, `GolombRuler.basic`, `GolombRuler.basic_real` |
| `lem:tables` | `GolombRuler.IsTable`, `GolombRuler.Witness.table_const`, `GolombRuler.Witness.table`, `GolombRuler.Witness.glue_one`, `GolombRuler.Witness.glue_cost`, `GolombRuler.IsTable.shift`, `GolombRuler.Witness.test_mono` |
| `lem:lift` | `GolombRuler.Witness.lift_cost`, `GolombRuler.Witness.lift_test`, `GolombRuler.Witness.lift_test_left`, `GolombRuler.Witness.glue_cost_left` |
| `lem:cut` | `GolombRuler.cut_inequality` |
| `lem:two` | `GolombRuler.two_tables`, `GolombRuler.gap_inequality`, `GolombRuler.gap_inequality_const`, `GolombRuler.sup_cost` |
| `lem:deficit` | `GolombRuler.deficit`, `GolombRuler.deficitConst`, `GolombRuler.cut_real`, `GolombRuler.choose_parameter`, `GolombRuler.sqrt_bound`, `GolombRuler.gain_le`, `GolombRuler.le_gain` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the definitions, the triple `(1, 1, 1)` | `GolombRuler.FiniteTriple.strong`, `GolombRuler.strong_one`, `GolombRuler.golomb_pair`, `GolombRuler.StrongWTTriple.witness` |
| Section 4, shifts and reflections of rulers | `GolombRuler.IsGolomb.affine`, `GolombRuler.card_affine` |

## Outside the Lean project

### Cited from the literature
* From Carter, O'Bryant and Tao ([arXiv:2610.36207v2](https://arxiv.org/abs/2610.36207v2)): the definition of a strong WT-triple (Definition 2.1),
  Conjecture 4.1, Theorems 2.4 and 2.5 with the constants `√(8β(α+υ))` and `√(8αβ)`, their remark that a
  variant of the argument may save the factor `√2`, a triple with `2√(αβ) < 1.88607`, their bound
  for the diameter, and their Section 4 on the error in Cilleruelo's Corollary 6 (remark after
  `thm:distribution`).
* Cilleruelo's Corollary 6 (cited, not read; as reported by Carter, O'Bryant and Tao) and his earlier bounds, Riblet's
  Theorem 3.1 and inequality (3.4), and the uniform distribution of dense Sidon sets by Erdős and Freud (cited, not read;
  as reported by Carter, O'Bryant and Tao) (same remark).
* I. O. Bado, *Gap-tail inequalities and sharp positional stability for dense Golomb rulers*
  (preprint, 2026), cited through Cintioli, §1.2 and reference 1. Bado obtained the largest-gap
  estimate with additive error two and the conjectured positional coefficient for fixed triples.
* P. Cintioli, *On the Distribution of Dense Golomb Rulers*
  ([arXiv:2612.00687v1](https://arxiv.org/abs/2612.00687v1), 1 December 2026,
  [v3](https://arxiv.org/abs/2612.00687v3), 16 December 2026), Corollary 1.7.
  The first version already proves the uniform form and predates this record of 4 December 2026.

### Scope of the comparison

Cintioli takes the positional remainder constant and size threshold before quantifying over the
strong WT-triple and `δ`. Both depend only on `γ` and `b`. The additive gap error above that threshold is two.
Our independent Lean proofs establish the fixed-triple estimates with the conjectured leading coefficients.
The statements permit constants that depend on the triple. The literature comparison is outside Lean.

### Argued in the note
* For `b ≥ 1.88607` the hypothesis of both theorems fails for large `k`, by the diameter bound of Carter,
  O'Bryant and Tao using Lemma 2.2 and Theorem 2.3 (remark after `thm:distribution`).
* The gap bound for Sidon sets with the error `O(k)` follows from Riblet's Theorem 3.1 (error `o(k^{3/2})`)
  and from his inequality (3.4) with `u = ⌈n^{3/4}/√2⌉` (error `O(k)`) (same remark).
