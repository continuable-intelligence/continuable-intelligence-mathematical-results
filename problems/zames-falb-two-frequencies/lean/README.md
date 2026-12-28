# Two frequencies that exclude a Zames-Falb multiplier

The duality inequalities at finitely many frequencies exclude all discrete-time Zames-Falb multipliers
of a plant. The library gives plants with a finite impulse response that are excluded by two
frequencies and by no single frequency, for both classes of multipliers.

## Build

```sh
lake exe cache get
lake build
```

## Formal scope

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ZamesFalbFrequencies.Statement`, `ZamesFalbFrequencies.main`, `ZamesFalbFrequencies.not_single_A`, `ZamesFalbFrequencies.weighted_A_le` |
| `thm:odd` | `ZamesFalbFrequencies.OddStatement`, `ZamesFalbFrequencies.odd_main`, `ZamesFalbFrequencies.not_single_B`, `ZamesFalbFrequencies.weighted_B_le` |
| `prop:sanity` | `ZamesFalbFrequencies.re_pos_of_not_single`, `ZamesFalbFrequencies.hasSuitable_of_re_pos`, `ZamesFalbFrequencies.excludedBy_neg_one`, `ZamesFalbFrequencies.response_zero_pos`, `ZamesFalbFrequencies.HasSuitable.odd`, `ZamesFalbFrequencies.re_pos_of_not_single_odd`, `ZamesFalbFrequencies.response_not_nonpos` |
| `lem:sound` | `ZamesFalbFrequencies.not_hasSuitable`, `ZamesFalbFrequencies.not_hasSuitable_odd` |
| `lem:c` | `ZamesFalbFrequencies.weighted_A`, `ZamesFalbFrequencies.weighted_B`, `ZamesFalbFrequencies.weighted_A_zero`, `ZamesFalbFrequencies.weighted_B_zero` |

Remarks of the note that quote the literature are not checked in Lean.
