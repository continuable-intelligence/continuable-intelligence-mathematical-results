# Positive realization order at quarter-turn poles

This project accompanies the note by SOTA PROJECT.

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In the
directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake build
```

First-time setup requires network access for the Lean 4.33.1 toolchain and the
dependencies pinned in `lake-manifest.json`. The Mathlib revision is
`0df444a360eaa60ab8c11dca51a86af692955474`. Running
`lake exe cache get` before the build can speed it up by downloading available
precompiled Mathlib files. The entry point is `PositiveRealizationOrder.lean`.

## Statement correspondence

| Note | Lean declaration |
| --- | --- |
| Realization Hankel factorization and ordinary dimension lower bound | hankel_factor, hankel_nonneg_factor, order_at_least_three |
| Hankel determinant and forced three-state recurrence data | hankel_signal_det, rec3_coefficients, forced_spectral_data |
| Spectral obstruction and diagonal equality | radius_sq_le_third, boundary_diagonal |
| Theorem 1 from the reduced transfer denominator and its explicit witness | boundary_order_three_iff_of_laurent_denominator, boundary_realizes |
| Four-state companion and its all-index moment identity | positive_order_four, companion4_realizes |
| Theorem 2 | cosine_minimal_order, sine_boundary_minimal_order |
| Literal controllable Markov companion matrices and their exact minimum orders | positiveCompanion_iff_recurrence, cosine_companion_order_four, sine_companion_order_four |
| Finite Hankel nonnegative rank is bounded by positive realization order | hankel_nonnegative_rank_le_order |
| Every finite rectangular cosine Hankel block has nonnegative rank at most three, with equality for the leading three-by-three block | cosine_nonnegative_rank_le_three, cosine_leading_nonnegative_rank |
| Theorem 3, exact nonnegative rank and exact positive order | sine_robust_nonnegative_rank_four, sine_robust_minimal_order_four |
| The displayed strict witness amplitude, positivity of every impulse coefficient, exact positive order and leading Hankel nonnegative rank four | sine_exact_amplitude |
| The three main results together, including the witness at its stated amplitude | quarter_turn_positive_realization |
| Actual Laurent series, three simple poles and the exact denominator | quarterTurn_hasSum_transfer, quarterTurn_exact_rescaled_poles, quarterTurn_exact_rescaled_denominator |
| Positive rescaling preserves positive and companion orders and all finite nonnegative Hankel ranks | hasPositiveOrder_rescale_iff, positiveCompanion_rescale_iff, hankel_nonnegFactor_rescale_iff |

Every declaration is in the PositiveRealizationOrder namespace.
Realizes uses actual matrix powers and requires equality at every natural
index. NonnegativeRank.rank is the attained minimum number of nonnegative
rank-one factors of a finite matrix. PositiveRecurrence encodes a monic
companion recurrence with nonnegative coefficients on its right-hand side
and nonnegative initial moments. HasReducedQuarterTurnLaurentDenominator
expresses the reduced transfer denominator using a coprime numerator and
formal power series.

## Outside the Lean project

### Reading of the source
- Positive realizations, the least state dimension d_+ and the Markov companion dimension N_M follow Taghavian–Sjölund, Sections II–III; their pole criterion, Section V, (24), certifies exactness of a companion upper bound when a pole lies outside the preceding Karpelevič region (first paragraph).
- The spectral triangle and the circulant construction are classical, Ran–Teng, Sections 1–2, Propositions 2, 3 and 7; the coefficient criterion uses the corresponding input–output moments (paragraph after Theorem 1).
- The F_r order transition coincides with the classical pole boundary; for r > 1/√3, order four for these poles already follows from the companion upper bound and the pole test of Taghavian–Sjölund, Theorem 1 and Section V, (24) (paragraph after Theorem 2).
- At r = 1 the factorization of Section 3 is Example 4 of Benvenuti–Farina up to a factor of eight (Section 3, first paragraph).
- The zero-diagonal certificate at a = 1, together with Bocci–Carlini–Rapallo, Theorem 3.1, already gives persistence for a sufficiently close to one (paragraph after Theorem 3).

### Earlier classification

Kevin Fathi’s [working paper](https://doi.org/10.5281/zenodo.24047297) ([v1, 8 Nov 2026](https://doi.org/10.5281/zenodo.24047298), [v8, 19 Nov 2026](https://doi.org/10.5281/zenodo.24356987)) predates the checks on 27 November and the first publication of this record on 2 December 2026. We cite these deposits as unrefereed work. The following numbers refer to the v8 companion *Positive Realization. Structural Methods and Exact Minimum Problems*.

- Theorem 68.1 treats nonnegative degree-three responses with a positive real pole and a conjugate pair of nonreal poles of no larger modulus. Theorem 78.4 gives the critical test (78.5). Our boundary moments are positive multiples of those three quantities, with factors 1, 3/2 and 9/4. Remark 78.5 identifies the normal form (I + 2P)/3 up to permutation and diagonal similarity.
- Proposition 77.2 and Theorem 78.1 give the F_r transition with q = r². At q = 1/3, substituting (1, 1 + 3a, 1) in (78.5) gives 4/9 − 2a ≥ 0 and the G_{r,a} threshold a = 2/9. The same classification and normal form appear in v1, Proposition 25.2, Theorems 26.1 and 26.4 and Remark 26.5.
- The companion matrix used here is the case μ = −q of v8 Theorem 79.1. Section 77 notes that positive rescaling preserves positive order. The factorization in the proof of Theorem 11.1 also specializes to the cosine response.

### Scope

Lean starts from the reduced denominator for Theorem 1, with no advance sign assumption on the response. The project also verifies the all-block nonnegative-rank bound for F_r, the Sperner certificate for rank and order four for G_{r,a}, the strictly positive witness, exact minimality of the literal Markov companions and rescaling of both orders and finite Hankel ranks. The literature comparison is outside Lean.
