# divisible-cptp-intrinsic-time

Two first steps toward a strongly continuous unitary dilation of a divisible family of CPTP maps of
geometric growth (R. Dahya, [arXiv:2508.07511v3](https://arxiv.org/abs/2508.07511v3), Remark 6.4): the intrinsic time of a divisible
family of contractions of geometric growth, and the convex cone, closed under pointwise limits, of GKSL maps
(`IsGKSL`: trace-annihilating, Hermiticity-preserving, conditionally completely positive) on `M_d(ℂ)`, which contains every Lindblad generator and `T - 1` for every
CPTP map `T`.

These are exact theorems in our setting and a partial result toward the question of Remark 6.4, which stays open.

## Build

```sh
lake exe cache get
lake build
```

## Files

| File | Content |
| --- | --- |
| `DivisibleIntrinsicTime/Statement.lean` | `DivisibleIntrinsicTime.IntrinsicTime`, `DivisibleIntrinsicTime.Mat`, `DivisibleIntrinsicTime.Superop`, `DivisibleIntrinsicTime.choi`, `DivisibleIntrinsicTime.IsCPTP`, `DivisibleIntrinsicTime.IsGKSL`, `DivisibleIntrinsicTime.GKSLCone`, `DivisibleIntrinsicTime.Statement` |
| `DivisibleIntrinsicTime/Time.lean` | chains, the variation `DivisibleIntrinsicTime.variation`, `DivisibleIntrinsicTime.intrinsicTime` |
| `DivisibleIntrinsicTime/Cone.lean` | linearity of `DivisibleIntrinsicTime.choi`, `DivisibleIntrinsicTime.isGKSL_add`, `DivisibleIntrinsicTime.isGKSL_smul`, `DivisibleIntrinsicTime.isGKSL_sub_one`, `DivisibleIntrinsicTime.isGKSL_of_tendsto`, `DivisibleIntrinsicTime.gkslCone` |
| `DivisibleIntrinsicTime/Lindblad.lean` | Lindblad forms are GKSL: `DivisibleIntrinsicTime.isGKSL_of_form`, `DivisibleIntrinsicTime.isGKSL_lindblad` |
| `DivisibleIntrinsicTime/Main.lean` | `DivisibleIntrinsicTime.main` |
| `DivisibleIntrinsicTime/Sanity.lean` | `DivisibleIntrinsicTime.isCPTP_one`, `DivisibleIntrinsicTime.isGKSL_zero`, `DivisibleIntrinsicTime.not_isGKSL_transpose_sub_one`, `DivisibleIntrinsicTime.statement_witness` |

## Formal scope

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `DivisibleIntrinsicTime.Statement`, `DivisibleIntrinsicTime.main`, `DivisibleIntrinsicTime.intrinsicTime`, `DivisibleIntrinsicTime.gkslCone` |
| `lem:subadd` | `DivisibleIntrinsicTime.intrinsicTime` |
| `lem:variation` | `DivisibleIntrinsicTime.variation`, `DivisibleIntrinsicTime.le_variation`, `DivisibleIntrinsicTime.variation_le`, `DivisibleIntrinsicTime.variation_add`, `DivisibleIntrinsicTime.chainSum_le`, `DivisibleIntrinsicTime.exists_split`, `DivisibleIntrinsicTime.chain_append` |
| `lem:cone` | `DivisibleIntrinsicTime.isGKSL_add`, `DivisibleIntrinsicTime.isGKSL_smul`, `DivisibleIntrinsicTime.isGKSL_sub_one`, `DivisibleIntrinsicTime.isGKSL_of_tendsto`, `DivisibleIntrinsicTime.choi_one_mulVec`, `DivisibleIntrinsicTime.conjTranspose_map_of_isHermitian` |
| `prop:lindblad` | `DivisibleIntrinsicTime.isGKSL_of_form`, `DivisibleIntrinsicTime.isGKSL_lindblad` |
| `lem:transpose` | `DivisibleIntrinsicTime.not_isGKSL_transpose_sub_one`, `DivisibleIntrinsicTime.antisym_value` |
| Intrinsic time: for a divisible family of contractions with `‖Φ u v - 1‖ ≤ ℓ u v`, `ℓ` superadditive and continuous on `{u ≤ v}`, some monotone continuous `τ` has `‖Φ u v - 1‖ ≤ τ v - τ u ≤ ℓ u v` | `DivisibleIntrinsicTime.IntrinsicTime`, `DivisibleIntrinsicTime.intrinsicTime` |
| The intrinsic time is the variation of `‖Φ - 1‖` over chains; it is additive | `DivisibleIntrinsicTime.variation`, `DivisibleIntrinsicTime.variation_add`, `DivisibleIntrinsicTime.le_variation`, `DivisibleIntrinsicTime.variation_le` |
| `T - 1` is GKSL for every CPTP `T` | `DivisibleIntrinsicTime.isGKSL_sub_one` |
| GKSL maps form a convex cone closed under pointwise limits | `DivisibleIntrinsicTime.isGKSL_add`, `DivisibleIntrinsicTime.isGKSL_smul`, `DivisibleIntrinsicTime.isGKSL_of_tendsto`, `DivisibleIntrinsicTime.gkslCone` |
| Lindblad forms satisfy `IsGKSL` | `DivisibleIntrinsicTime.isGKSL_of_form`, `DivisibleIntrinsicTime.isGKSL_lindblad` |
| The positivity clause is not vacuous: transpose minus identity on `M_2` | `DivisibleIntrinsicTime.not_isGKSL_transpose_sub_one` |
| Main theorem | `DivisibleIntrinsicTime.Statement`, `DivisibleIntrinsicTime.main` |

## Cited from the literature

- The converse of `DivisibleIntrinsicTime.isGKSL_of_form`: every map with `IsGKSL` has a Lindblad form (Gorini-Kossakowski-Sudarshan 1976; Lindblad 1976; cited, not read).
- Choi's criterion of complete positivity (Choi 1975; cited, not read), taken as the definition `DivisibleIntrinsicTime.IsCPTP`.

The next question toward Remark 6.4 is the dilation statement (T1) of the note (section "Result").
