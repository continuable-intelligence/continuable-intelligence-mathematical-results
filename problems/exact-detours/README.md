# Exact detours in token sliding on subdivided stars

Fix $`k\ge 3`$ and $`r\ge 1`$. Take a star with three arms of length $`\lfloor k/2\rfloor`$ and one of length $`kr`$. Both endpoint configurations carry a token at the center and at positions $`k,2k,\ldots,rk`$ on the long arm. The remaining token starts next to the center on one short arm and finishes next to it on another. Each slide moves one token along an edge and must preserve coverage of every path on $`k`$ vertices.

The minimum number of slides is

```math
2r\bigl(k-\lfloor(k-1)/2\rfloor\bigr)+2.
```

The net transport across edge cuts is two. For fixed $`k`$, the distance grows linearly in the tree size. For comparison, [D. A. Hoang, A. Suzuki and T. Yagita](https://arxiv.org/abs/1911.03026v2) give the exact distance on paths by summing the displacements of the tokens in order. This example quantifies the cost of temporary displacements in a family motivated by D. A. Hoang’s question about constructing polynomial-length routes in polynomial time on trees. [Source paper, §6](https://arxiv.org/html/2610.31261v1)

## Why the long arm has to move twice

1. Put $`a=\lfloor k/2\rfloor`$ and $`b=\lfloor(k-1)/2\rfloor`$, so $`a+b+1=k`$. A path avoiding the center lies in one arm. A path through an empty center uses prefixes of at most two arms. Coverage therefore reduces to hitting every internal interval of length $`k`$ and forbidding two empty prefixes that, together with the center, contain $`k`$ vertices.
2. The center token must move because the source and target counts on a short arm differ. At the first such move, one formerly empty short arm must receive this token. Another short arm remains empty, forcing the first long-arm token to lie at position at most $`b`$. Consecutive tokens have gaps at most $`k`$, so token $`i`$ lies at position at most $`b+(i-1)k`$. The sum of long-arm positions has fallen by at least $`r(k-b)`$. Reversing the final part of any route gives the same preparation cost at the other end.
3. To attain the bound, shift each long-arm token inward by $`k-b`$, starting at the far end. This order keeps all successive gaps between one and $`k`$. Move the center token onto the target short arm and the source short-arm token into the center, then undo the long-arm sweep. The two center moves account for the final additive two.

## Formal scope

Lean works with the finite subdivided star, paths and admissible unit slides. It proves existence of a route of the displayed length and the lower bound for every route. On these stars it also checks the cut identity: length equals net transport plus twice the number of oppositely directed crossing pairs, summed over edges. Thus every shortest route has exactly $`r(k-b)`$ such pairs.

For reachable pairs on arbitrary trees, the [polynomial route theorem](../tree-path-covers/) gives a bound of $`6n^4`$ for $`k\ge2`$. The [cubic bounds](../tree-slides-not-quadratic/) give $`18n^3`$ for $`k\ge2`$ and matching cubic lower bounds for each fixed $`k\ge3`$. Thus the least exponent is three for each such $`k`$, ruling out the quadratic bound in Hoang’s Section 6. These results establish route lengths without claiming a construction algorithm or a running time.

[Source question](https://arxiv.org/abs/2610.31261v1)

## Files and verification

[Guide](GUIDE.pdf) · [Research note](exact-detours.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md) · [Exact slide-distance theorem in Lean](lean/PathCoverDetours/Lower.lean#L404)

With Git and Elan installed, run the following commands from this directory. Elan selects Lean 4.33.1 from the project’s toolchain file. Lake uses the Mathlib revision recorded in the dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
