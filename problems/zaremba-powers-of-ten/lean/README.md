# Zaremba's conjecture for the powers of ten

This Lean project accompanies the note "Zaremba's conjecture for the powers of ten" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ZarembaTen.lean`; the definitions and the statements are in
`ZarembaTen/Statement.lean`.

## Formal scope

`quotients a q`: the partial quotients of `a / q` for `0 ≤ a < q`, by the Euclidean algorithm. `IsZaremba A q`: some `a < q`, coprime to `q`, has partial
quotients at most `A`. `Statement`: `10 ^ n` for `n ≥ 1`; `StatementDouble`: `2 * 10 ^ n`; both with the constant five. The base words are in
`Certificates.lean`; they are checked by the multiplication of matrices. The proofs are intended to use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ZarembaTen.main`, `ZarembaTen.Statement`, `ZarembaTen.pairs` |
| `thm:double` | `ZarembaTen.main_double`, `ZarembaTen.StatementDouble` |
| `lem:words` | `ZarembaTen.mat`, `ZarembaTen.mat_append`, `ZarembaTen.mat_reverse`, `ZarembaTen.mat_den`, `ZarembaTen.coprime_word`, `ZarembaTen.quotients_word`, `ZarembaTen.isZaremba_word` |
| `lem:entries` | `ZarembaTen.fold_entries`, `ZarembaTen.fold` |
| `lem:fold` | `ZarembaTen.fold_word`, `ZarembaTen.fold_one`, `ZarembaTen.StartA`, `ZarembaTen.StartB`, `ZarembaTen.EndA`, `ZarembaTen.EndB` |
| `lem:pair` | `ZarembaTen.Pair`, `ZarembaTen.Pair.one`, `ZarembaTen.Pair.int`, `ZarembaTen.Pair.half`, `ZarembaTen.pair_straight`, `ZarembaTen.pair_cross` |
| `lem:base` | `ZarembaTen.pair_2000`, `ZarembaTen.pair_10000`, `ZarembaTen.pair_20000`, `ZarembaTen.pair_100000`, `ZarembaTen.pair_200000`, `ZarembaTen.pair_1000000`, `ZarembaTen.pair_2000000` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 3, the denominator of a pair | `ZarembaTen.Pair.isZaremba` |

Not claimed in Lean: statements about the literature.

## Later literature

Toru Tanaka, [The 4-Zaremba Bound on 5-Smooth Cones and Composite Power Sequences via Half-Integer Continuant Pair Folding](https://hexagonmath.org/2612.05671v1), hexagon:2612.05671v1, 21 December 2026. Theorem 1.4(b,c)
claims `K(10^n) ≤ 4` for `n ≥ 1` and `K(2 · 10^n) ≤ 4` for `n ≥ 0`. Here `K(q)` is the minimum over
reduced fractions in `(0,1)` of denominator `q ≥ 2` of the largest canonical partial quotient.
The introduction and reference 2 credit the unrefereed bound-five construction published on 4 December 2026,
citing the version at commit `7ee92fce9b747dcb22562c5665475d63b4ad2e0e`.

This later preprint is unrefereed. Hexagon reports that its text is primarily AI-generated and lists no
part as checked and understood by a human. Table 3 names `zarembaBounded_ten_pow_four` and
`zarembaBounded_two_mul_ten_pow_four`. We have not independently verified the proof or the reported
Lean formalization. Neither is used by the two bound-five theorems here.
