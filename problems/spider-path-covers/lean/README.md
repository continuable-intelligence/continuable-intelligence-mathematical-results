# A quadratic number of slides for k-path vertex covers of spiders

This Lean project accompanies the note "A quadratic number of slides for k-path vertex covers of
spiders" by SOTA PROJECT. The question is from D. A. Hoang, [arXiv:2610.31261v1](https://arxiv.org/abs/2610.31261v1),
Section 6.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SpiderPathCovers.lean`.

| Module | Content |
| --- | --- |
| `SpiderPathCovers.Statement` | k-path vertex covers, slides, routes, spiders, the three statements |
| `SpiderPathCovers.Sanity` | instances of the definitions, models of the hypotheses |
| `SpiderPathCovers.Leg` | one leg: valid sets, descent, packed sets |
| `SpiderPathCovers.Model` | subdivided stars and the covering criterion |
| `SpiderPathCovers.Encode` | token sets given by positions, slides of a leg |
| `SpiderPathCovers.Transfer` | good vectors, transfers through the center, exchange, connectivity |
| `SpiderPathCovers.Spider` | the bound on a subdivided star |
| `SpiderPathCovers.Tree` | spiders are subdivided stars; the upper bound |
| `SpiderPathCovers.Lower` | the lower bound on paths |
| `SpiderPathCovers.Paths` | paths are spiders; the lower bound on spiders; no smaller exponent |

`Model` and parts of `Encode` are adapted from the Lean project of "Exact detours in token sliding
on subdivided stars" by the same authors, with an arbitrary number of legs in place of four.

## Formal scope

`SpiderPathCovers.mainExplicit`: for every `k ≥ 2`, every finite tree `G` in which any two vertices
of degree at least three are equal, and all `k`-path vertex covers `X`, `Y` joined by slides, there
is a sequence of at most `3 * n ^ 2` slides from `X` to `Y`, `n` the number of vertices.
`SpiderPathCovers.main` proves `Statement`, the same with an existential constant chosen before `k`
and `G`. `SpiderPathCovers.mainLower`: for `k ≥ 2` and `m ≥ 1` some reachable pair on the path with
`2 * m * k` vertices has all its routes of length at least `k * (k - 1) * m ^ 2`.

| Note | Lean declarations |
| --- | --- |
| `thm:upper` | `SpiderPathCovers.mainExplicit`, `SpiderPathCovers.main` |
| `thm:lower` | `SpiderPathCovers.mainLower` |
| `cor:order` | `SpiderPathCovers.spider_lower`, `SpiderPathCovers.path_spider` |
| `cor:exponent` | `SpiderPathCovers.exponent` |
| `lem:coords` | `SpiderPathCovers.exists_center`, `SpiderPathCovers.coordIso`, `SpiderPathCovers.card_legs` |
| `lem:cover` | (a) `SpiderPathCovers.pvc_iff_legal`, `SpiderPathCovers.cover_iff_intervals_prefixes`, `SpiderPathCovers.legal_of_pvc`, `SpiderPathCovers.cfg_pos`; (b) `SpiderPathCovers.Legal.mono` |
| `lem:descent` | `SpiderPathCovers.exists_down`, `SpiderPathCovers.down_of_le` |
| `lem:packed` | (a) `SpiderPathCovers.cnt_packed`, `SpiderPathCovers.packed_valid`, `SpiderPathCovers.card_packed`, `SpiderPathCovers.div_le_card`, `SpiderPathCovers.card_le`, `SpiderPathCovers.cnt_le_packed`; (b) `SpiderPathCovers.down_packed`; (c) `SpiderPathCovers.one_mem_packed`, `SpiderPathCovers.erase_one_valid`, `SpiderPathCovers.down_erase_one` |
| `lem:empty` | `SpiderPathCovers.packs_legal_false_iff`, `SpiderPathCovers.Legal.vec`, `SpiderPathCovers.Legal.good` |
| `lem:transfer` | (a) `SpiderPathCovers.within_out`; (b) `SpiderPathCovers.within_shift` |
| `lem:exchange` | `SpiderPathCovers.exchange`, `SpiderPathCovers.shift_vec`, `SpiderPathCovers.shift_good` |
| `prop:connect` | `SpiderPathCovers.connect` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, `k`-PVC, slide, route, reachable, spider | `SpiderPathCovers.IsPVC`, `SpiderPathCovers.Slide`, `SpiderPathCovers.Route`, `SpiderPathCovers.Reachable`, `SpiderPathCovers.IsSpider` |
| Section 1, slides can be reversed | `SpiderPathCovers.Slide.reverse`, `SpiderPathCovers.Route.reverse` |
| Section 2, subdivided stars, positions, valid sets | `SpiderPathCovers.graph`, `SpiderPathCovers.cfg`, `SpiderPathCovers.pos`, `SpiderPathCovers.cnt`, `SpiderPathCovers.Valid`, `SpiderPathCovers.Legal` |
| Section 2, steps are slides | `SpiderPathCovers.slide_down`, `SpiderPathCovers.within_of_down` |
| Section 4, admissible and good vectors, packed states | `SpiderPathCovers.Vec`, `SpiderPathCovers.Good`, `SpiderPathCovers.packs`, `SpiderPathCovers.packs_legal_true` |
| Section 5, packing all legs | `SpiderPathCovers.within_packs`, `SpiderPathCovers.within_num` |
| Section 5, the two cases of a route | `SpiderPathCovers.slide_cases`, `SpiderPathCovers.route_cases`, `SpiderPathCovers.near_within`, `SpiderPathCovers.route_card` |
| Section 5, the bound on a subdivided star | `SpiderPathCovers.model_bound` |
| Section 6, sets of the path, reachability, sums of positions | `SpiderPathCovers.pset_pvc`, `SpiderPathCovers.pset_reachable`, `SpiderPathCovers.route_total`, `SpiderPathCovers.card_rest` |

In Lean a step is one constructor of `SpiderPathCovers.Down`; the legs of a tree are indexed by all
its vertices, and an index that is not a neighbour of the center has length zero.
`SpiderPathCovers.Sanity.mainExplicit_witness` (the star with three leaves, `k = 3`, two slides
through the center) and `SpiderPathCovers.Sanity.mainLower_witness` are models of the hypotheses.

Not claimed in Lean:

* the remark on known results;
* trees with two or more vertices of degree at least three;
* an algorithm or a running time;
* the sharpness of the constants, or a lower bound for orders that are not multiples of `2 * k`.
