# Rational parameters for mortality of a pair of matrices

SOTA PROJECT · [Research note](../pair-mortality-rational-parameters.pdf) · [Guide](../GUIDE.pdf)

Each part has its own Lean project. The statement numbers below refer to the corresponding part in the paper. The project directories contain their own dependency manifests. Both use Lean 4.33.1 and Mathlib.

## Part I. An orbit criterion and a p-adic invariant

The declaration `PairMortalityOrbit.main` combines the orbit criterion for invertible matrices with the valuation test and the two sufficient conditions for mortality. The reduction to a plane is proved in `PairMortalityThree.Transfer`.

[Project and declaration map](PairMortalityOrbit/README.md) · [Entry point](PairMortalityOrbit/PairMortalityOrbit.lean)

## Part II. A finite set of rational parameters

The declaration `PairMortalityFinite.main` uses the plane reduction from Part I together with two new invariants. The denominator bound is `PairMortalityFinite.den_dvd`. The absolute-value bound is expressed as the exclusion `PairMortalityFinite.not_mortal_of_large`. Together they yield `PairMortalityFinite.finite_mortal`.

[Project and declaration map](PairMortalityFinite/README.md) · [Entry point](PairMortalityFinite/PairMortalityFinite.lean)

## Build

Each Lake project builds independently with Lean 4.33.1 and its pinned Mathlib revision. With Git and Elan installed, run the following commands from this directory.

```sh
cd PairMortalityOrbit && lake exe cache get && lake build && cd ..
cd PairMortalityFinite && lake exe cache get && lake build
```
