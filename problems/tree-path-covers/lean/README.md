# A polynomial number of slides for k-path vertex covers of trees

This Lean project accompanies the note "A polynomial number of slides for k-path vertex covers of
trees" by SOTA PROJECT. The question is from D. A. Hoang, [arXiv:2610.31261v1](https://arxiv.org/abs/2610.31261v1),
Section 6.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `TreePathCovers.lean`.

| Module | Content |
| --- | --- |
| `TreePathCovers.Statement` | k-path vertex covers, slides, routes, the two statements |
| `TreePathCovers.Sanity` | agreement with the definitions of the source, instances, degenerate cases, models of the hypotheses |
| `TreePathCovers.Basic` | rooted trees, covers and slides in recursive form |
| `TreePathCovers.Static` | values, needs and the filling order |
| `TreePathCovers.Packed` | canonical states: insertion, removal, normalization |
| `TreePathCovers.Invariant` | states in which every vertex can be vacated |
| `TreePathCovers.Reroot` | changing the root |
| `TreePathCovers.Rooted` | the bound on rooted trees |
| `TreePathCovers.Main` | graphs that are trees; the bound |
| `TreePathCovers.Line` | token sets on a line |
| `TreePathCovers.Lower` | the lower bound on paths, the exponent |
| `TreePathCovers.Fixed` | the statement for one fixed k, the least exponent |

Labels such as `Node K2` in comments number the steps of the proof; the table below gives the
corresponding statements of the note.

## Formal scope

`TreePathCovers.mainExplicit`: for every `k ≥ 2`, every finite tree `G` and all `k`-path vertex
covers `X`, `Y` joined by slides, there is a sequence of at most `6 * n ^ 4` slides from `X` to `Y`,
`n` the number of vertices. `TreePathCovers.main` proves `Statement`, the same with an existential
constant and exponent chosen before `k` and `G`. Reachability is a hypothesis; the reachability
characterization of the source is neither used nor proved.

| Note | Lean declarations |
| --- | --- |
| `thm:upper` | `TreePathCovers.mainExplicit`, `TreePathCovers.main` |
| `thm:lower` | `TreePathCovers.path_lower`, `TreePathCovers.path_lower_order`, `TreePathCovers.exponent` |
| `cor:exponent` | `TreePathCovers.least_exponent` |
| `lem:cover` | (a) `TreePathCovers.RT.ok_of_pvc`, `TreePathCovers.RT.pvc_of_ok`, `TreePathCovers.RT.ok_node`; (b) `TreePathCovers.RT.W.lift` |
| `lem:filling` | (a) `TreePathCovers.RT.adm_gs_iff`, `TreePathCovers.RT.dd_le_sum`; (b) `TreePathCovers.RT.exchange`; (c) `TreePathCovers.RT.gs_skip` |
| `lem:kan` | `TreePathCovers.RT.Kan.spec`, `TreePathCovers.RT.Sides.ok_of_mem`, `TreePathCovers.RT.Sides.ok_of_adm` |
| `lem:insrem` | (a), (b) `TreePathCovers.RT.ins_rem`; (c) `TreePathCovers.RT.openRoot`; (d) `TreePathCovers.RT.closeRoot` |
| `lem:norm` | `TreePathCovers.RT.norm`, `TreePathCovers.RT.norm_kan` |
| `lem:fat` | `TreePathCovers.RT.NR.fat`, `TreePathCovers.RT.fat.need_le`, `TreePathCovers.RT.fat.tau_le`; steps (i) `TreePathCovers.RT.fat.tau_le`, (ii) `TreePathCovers.RT.fat_free`, (iii) `TreePathCovers.RT.fat_of_conn` |
| `lem:free` | `TreePathCovers.RT.NR.free` |
| `lem:reroot` | `TreePathCovers.RT.reroot`; step (1) `TreePathCovers.RT.reroot_fin` |
| `lem:path` | `TreePathCovers.RT.path` |
| `lem:last` | `TreePathCovers.RT.exists_last`, `TreePathCovers.RT.first_exit` |
| `prop:pack` | `TreePathCovers.RT.pack` |
| `lem:line` | `TreePathCovers.pset_reachable`, `TreePathCovers.Line.exists_down`, `TreePathCovers.Line.down_of_le` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, `k`-PVC, slide, route, reachable | `TreePathCovers.IsPVC`, `TreePathCovers.Slide`, `TreePathCovers.Route`, `TreePathCovers.Reachable` |
| Section 1, slides can be reversed | `TreePathCovers.Slide.reverse`, `TreePathCovers.Route.reverse` |
| Section 1, the form "for every fixed `k`" | `TreePathCovers.FixedBound`, `TreePathCovers.treeBound_iff`, `TreePathCovers.every_fixed_k`, `TreePathCovers.two_le_of_fixedBound` |
| Section 2, rooted trees, size, `val`, fits, covers, slides, routes in a rooted tree | `TreePathCovers.RT`, `TreePathCovers.RT.size`, `TreePathCovers.RT.val`, `TreePathCovers.RT.Fits`, `TreePathCovers.RT.ok`, `TreePathCovers.RT.Step`, `TreePathCovers.RT.W` |
| Section 2, independence of the root | `TreePathCovers.RT.Same`, `TreePathCovers.RT.same_perm`, `TreePathCovers.RT.same_flip`, `TreePathCovers.RT.exists_root` |
| Section 2, a tree as a rooted tree | `TreePathCovers.RT.exists_rt` |
| Section 3, `τ`, the order, `d`, `need`, `cap` | `TreePathCovers.RT.tau_node`, `TreePathCovers.RT.sl`, `TreePathCovers.RT.dd`, `TreePathCovers.RT.dd_eq_zero_iff`, `TreePathCovers.RT.need_node`, `TreePathCovers.RT.need_lt_size`, `TreePathCovers.RT.cap_pos` |
| Section 3, admissible and free vectors, the filling | `TreePathCovers.RT.adm`, `TreePathCovers.RT.adm.mono`, `TreePathCovers.RT.Free`, `TreePathCovers.RT.seq`, `TreePathCovers.RT.gs`, `TreePathCovers.RT.gs_sum`, `TreePathCovers.RT.gs_le_cap`, `TreePathCovers.RT.gs_succ` |
| Section 4, canonical states, canonical children | `TreePathCovers.RT.Kan`, `TreePathCovers.RT.Kan.unique`, `TreePathCovers.RT.kan_perm`, `TreePathCovers.RT.Sides` |
| Section 5, nonrigid states | `TreePathCovers.RT.NR`, `TreePathCovers.RT.NR.of_W`, `TreePathCovers.RT.Same.NR` |
| Section 7, slides in the children with the root occupied | `TreePathCovers.RT.FW.kid`, `TreePathCovers.RT.combine` |
| Section 7, the empty set | `TreePathCovers.RT.kan_empty` |
| Section 7, the bound on a rooted tree | `TreePathCovers.RT.bound` |
| Section 8, valid sets, the packed set, sets of the path, sums of positions | `TreePathCovers.Line.Valid`, `TreePathCovers.Line.down_packed`, `TreePathCovers.pset_pvc`, `TreePathCovers.route_total`, `TreePathCovers.card_rest` |

In Lean `Kan B t q S` says that `S` agrees with `K_q(t)` on the vertices of `t`; `W B t m S S'`
says that at most `m` slides in `t` lead from `S` to a set that agrees with `S'` on `t`; `B` is
`k - 2`. The children of a rooted tree form a list, and the order of the list does not matter.
`TreePathCovers.Sanity.mainExplicit_witness` (a tree with two vertices of degree three, `k = 4`,
three slides) is a model of the hypotheses.

**Shared Lean code.** `TreePathCovers` shares `Basic`, `Invariant` and `Packed` with [TreeSlides](../../tree-slides-not-quadratic/) under renamed namespaces. `Main` adapts `Upper`, `Static` adapts `Fill`, and `Rooted` and `Reroot` share proof blocks. `Line` shares `cnt` and the subsequent counting and sliding lemmas with [SpiderPathCovers](../../spider-path-covers/) in `Leg`. `Lower` also shares parts of `Lower`, `Encode` and `Paths` with that project.

The three remarks of the note (known results; what is taken from the source; the companion notes in the section
"Further questions") are outside this Lean project.

### Cited from the literature
* The remark of the section "Further questions": the bound `18 n ^ 3` for every `k ≥ 2` and the cubic lower bounds
  for every `k ≥ 3` of the companion note [SO2], proved in its own Lean project; the program of the companion note
  [SO3], proved in its own Lean project, which for every `k ≥ 2`, every tree of order `n` and all sets `X`, `Y` decides
  whether `Y` is reachable from `X` and, if so, returns a route of at most `18 n ^ 3` slides, using at most
  `14100 (n + 1) ^ 9` ticks of a cost model declared there.
* The remark "known results" of Section 1: Theorems 1.1 and 1.2 of Hoang (2026) and his characterization of the reachable
  pairs by the rigid tokens; Theorem 2 and Section 3.4 of Demaine et al.; the theorem of Hoang, Suzuki and Yagita on
  paths; the routes of Hoang (2023) on caterpillars, with the time stated in Section 1 of Hoang (2026); the bound `3 n ^ 2`
  on spiders of our note [SO]. The remark "what is taken from the source": the notions and results of Hoang (2026) named
  there (Lemma 2.1, Sections 2.4, 3.2, 4.1 to 4.4) and his attribution of the procedure of Section 4.4 to Demaine et al.

### Reading of the source
* In the remark "known results": that Hoang does not claim that his algorithm must use exponentially many slides; that
  `thm:lower` is the count of Hoang, Suzuki and Yagita for one explicit pair; that `thm:upper` does not contain the bound
  of [SO].
* In the remark "what is taken from the source": that Lemma `lem:cover`(a) is a form of Lemma 2.1 of Hoang, that the pair
  `(need, τ)` is given by his recurrence of Section 4.1, that the bounds of Lemma `lem:fat` are contained in his Sections
  4.2 and 4.3, that Lemma `lem:last` follows his procedure of Section 4.4, and how the canonical covers of the note differ
  from those of his Section 3.2.

### Argued in the note
* For `k = 2` the number of `cor:exponent` is `2`, from the bounds of Demaine et al. (remark "known results").
* With the companion note [SO2]: for every fixed `k ≥ 3` the number of `cor:exponent` is `3`, and the second sentence of
  Section 6 of Hoang (2026) is answered in the negative (remark of the section "Further questions").
