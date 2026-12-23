# Harmonic valence with a quadratic term in two polynomial families

SOTA PROJECT · [Research note](../harmonic-valence-quadratic-pencils.pdf) · [Guide](../GUIDE.pdf)

Each part has its own Lean project. The statement numbers below refer to the corresponding part in the paper. The project directories contain their own dependency manifests. Both use Lean 4.33.1 and Mathlib.

## Part I. The exact maximum in Lundberg’s family

The declaration `LundbergFamilyCap.main` gives the even-degree bound. The results `LundbergFamilyCap.cap_all` and `LundbergFamilyCap.isGreatest_familyCounts` cover all degrees from three on. The proof of attainment uses the lower constructions in `HarmonicValenceTwo` and `WilmshurstColumnTwo`.

[Project and declaration map](LundbergFamilyCap/README.md) · [Entry point](LundbergFamilyCap/LundbergFamilyCap.lean)

## Part II. A fixed quadratic and a family with slope four

The declaration `ColumnTwoPencil.main_explicit` proves finiteness and the lower count for the explicit family. The declaration `ColumnTwoPencil.main` extracts one fixed quadratic valid for all degrees from three on. The unrestricted limit inferior in the paper is a consequence of the lower count.

[Project and declaration map](ColumnTwoPencil/README.md) · [Entry point](ColumnTwoPencil/ColumnTwoPencil.lean)

## Build

Each Lake project builds independently with Lean 4.33.1 and its pinned Mathlib revision. With Git and Elan installed, run the following commands from this directory.

```sh
cd LundbergFamilyCap && lake exe cache get && lake build && cd ..
cd ColumnTwoPencil && lake exe cache get && lake build
```
