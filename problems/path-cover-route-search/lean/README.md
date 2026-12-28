# A counted program for token sliding routes between k-path vertex covers of trees

This Lean project accompanies the note "A counted program for token sliding routes between
k-path vertex covers of trees" by SOTA PROJECT. The question is from D. A. Hoang,
[arXiv:2610.31261v1](https://arxiv.org/abs/2610.31261v1), Section 6, first sentence.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `RouteSearch.lean`.

| Module | Content |
| --- | --- |
| `RouteSearch.Definitions` | k-path vertex covers, slides, routes, reachability |
| `RouteSearch.Statement` | the statement: ticks, decision and answer of the program `RouteSearch.cfind` |
| `RouteSearch.Tick` | the counting monad `RouteSearch.T`; counted list programs |
| `RouteSearch.TickPow` | bounds of the form `c * N ^ e`; the class `RouteSearch.Cmp` of counted comparisons |
| `RouteSearch.Basic` | rooted trees, covers and slides in recursive form |
| `RouteSearch.FillC` | values, needs and the filling order |
| `RouteSearch.PackedC` | canonical states: insertion, removal, normalisation |
| `RouteSearch.InvariantC` | states in which every vertex can be vacated |
| `RouteSearch.RerootC` | changing the root along an edge |
| `RouteSearch.RootedC` | changing the root along a path; packing a rooted tree |
| `RouteSearch.MainC` | trees as graphs and as rooted trees |
| `RouteSearch.Comps` | the components of a rooted tree without a set of vertices |
| `RouteSearch.CompsStep` | covers and slides on the components |
| `RouteSearch.Locate` | the path from a vertex to the root |
| `RouteSearch.Closure` | the thawing closure: soundness, completeness, reachability |
| `RouteSearch.Legal` | lists of slides |
| `RouteSearch.Slides` | the lists of slides of insertion, removal and normalisation |
| `RouteSearch.Reroot` | the lists of slides of a change of the root |
| `RouteSearch.Up` | moving the root of the packing along a path; one thawing step |
| `RouteSearch.Find` | the thawing loop and the search in a rooted tree |
| `RouteSearch.FindGraph` | the search in a tree given as a graph |
| `RouteSearch.Static` | counted programs for the static data |
| `RouteSearch.Need` | counted programs for sizes and needs |
| `RouteSearch.Rows` | counted programs for the children of a vertex, the filling, free vectors |
| `RouteSearch.Cuts` | counted programs for the components and for the cover test |
| `RouteSearch.Moves` | counted programs for insertion, removal and normalisation |
| `RouteSearch.Walks` | counted programs for the change of the root and for one thawing step |
| `RouteSearch.Search` | the counted search in a rooted tree |
| `RouteSearch.BuildTree` | the rooted tree of an adjacency table; the whole program `RouteSearch.cfind` |
| `RouteSearch.Main` | the theorem `RouteSearch.main` |
| `RouteSearch.Sanity` | agreement with the definitions of the source, degenerate cases, witnesses |

## Formal scope

`RouteSearch.main` proves `Statement`: for every `n`, every tree `G` on `Fin n`, every table
`adj` with `adj a b = true ↔ G.Adj a b`, every `k ≥ 2` and all duplicate-free lists `X`, `Y` of
vertices, the program `cfind n adj k X Y` uses at most `14100 * (n + 1) ^ 9` ticks; it returns an
answer if and only if `Y.toFinset` is reachable from `X.toFinset` by slides of `k`-path vertex
covers; and every answer is a list of slides (`RouteList`) of length at most `18 * n ^ 3` that leads
from `X.toFinset` to `Y.toFinset`. The polynomial does not depend on `k`. The text of all programs
called by `cfind` is part of the statement; what a tick counts is the declared cost model below.

`RouteSearch.Sanity.answer_route` turns an answer into a `Route`, `RouteSearch.Sanity.exists_answer`
gives an answer for every reachable pair, `RouteSearch.Sanity.main_witness` satisfies the hypotheses
on one vertex, and `RouteSearch.Sanity.two_vertex_witness` is an instance with `X ≠ Y` (two
vertices, `k = 2`, `[0]` to `[1]`) whose answer is a nonempty route.

## Cost model

`T α` (`RouteSearch.T`) is a value with a natural number, the ticks. `T.op e` costs one tick,
`T.test p` costs one tick, `bind` adds the ticks, `pure` costs none. The monad does not enforce
anything: `T.mk a 0` is a legal term, and `T.op e` costs one tick whatever `e` computes. An
existential statement "some counted program has at most so many ticks" would therefore be empty.
The content of the bound in `Statement` is the definitions of `cfind` and of the programs it calls,
which are part of the statement. In the dependency closure of `cfind`, every
price is made of `T.op` and `T.test`: `T.mk` occurs only in `T.op` and in the monad instance, and
`pure` does not occur.

What one tick covers (the declared model):

* `T.op e`: `e` is built from bound variables by at most 8 of the following: a constructor (`::`,
  pair, `some`, `node`, `Row.mk`), a field read, `+`, truncated `-`, `max` on numbers, `&&`, `||`,
  `!`, `if` on a Boolean, the test that a list is empty, one look-up `adj v u` in the table.
* `T.test p`, `T.lt`, `T.eqn`: one comparison `=`, `<` or `≤` of two numbers or of two labels in
  `Fin n` (also `some u = p`).
* Every branch of every recursion contains an `op` or a `test`, directly or in a called program, so
  every program costs at least one tick on every input.
* Numbers and labels have unit cost (a word RAM with words of `O(log n + log k)` bits). The only
  number that is not polynomial in `n` is `B = k - 2`, and it occurs only on the right of `≤`.

Reading every definition in the dependency closure of `cfind` gives the following list of the
elementary actions that have no tick of their own:

* U1, branch selection: the case split at the entry of a call (list, number, option, tree node,
  pair), once per call, charged to the tick of the branch.
* U2, `if`, `match` and `&&` on computed values in a program body: a fixed number per call, at most
  four (`creroot`), and one `if` with four `&&` in `cfindS`.
* U3, `+` and `-` in the arguments of a call that itself ticks (`cins k A.c (A.need + g)`): at most
  two per call.
* U4, constructors in arguments: at most five per call (`cnorm`).
* U5, field reads in arguments: at most six per call (`cleR`).
* U6, `bind`, closures and the passing of lists and trees: one per sub-call, hence at most the
  number of ticks; lists and trees are passed as shared pointers.
* U7, `cmpOf`: the field `bnd := 4 * l.length + 6` of the comparison instance is computed once,
  when the instance is built, by a walk over the `n` cells of a list. It is read by proofs only, no
  program reads it; the program `cverts`, which ticks at least `n` times, runs just before. This is
  the only unticked step whose cost grows with `n`.
* U8, `ord`: the order on the labels is a structure of closures built once; of its fields the
  programs use only the equality test of `Fin n` and the counted comparison `ccmp` (`4 n + 6`
  ticks).
* U9, inside one `op` or `test`: at most seven elementary actions (`cadm`).

So, by this reading, the number of elementary steps is at most a constant times the number of
ticks, plus the one walk of U7. This reading is not checked in Lean. No machine model (for instance
a Turing machine of Mathlib) and no step semantics of a programming language is used; a theorem
about such a semantics would make the model a theorem. The source counts "unit-cost array
accesses, arithmetic operations on integer labels and counts, and reads and writes of slide
records" ([arXiv:2610.31261v1](https://arxiv.org/abs/2610.31261v1), Section 5.4); a tick covers a bounded bundle of such actions.

The input is `n`, the table `adj`, `k` and the two lists; `n ≥ 1` follows from `G.IsTree`.
`Nodup` of the lists is used for the cost bound only. For a graph that is not a tree nothing is
claimed.

## Note and Lean

| Note | Lean declarations |
| --- | --- |
| `thm:program` | `RouteSearch.main`, `RouteSearch.find_poly`; `RouteSearch.Sanity.answer_route`, `RouteSearch.Sanity.exists_answer`, `RouteSearch.Sanity.two_vertex_witness` |
| `thm:reach` | (a) `RouteSearch.RT.thaw_rigid`, `RouteSearch.rigid_correct`, `RouteSearch.RT.exists_stuck`; (b) `RouteSearch.RT.reach_iff`, `RouteSearch.RT.pack_comps`, `RouteSearch.RT.Kan.unique` |
| `lem:comps` | (a) `RouteSearch.RT.ok_comps`; (b) `RouteSearch.RT.step_comps`; (c) `RouteSearch.RT.lift_comps`, `RouteSearch.RT.W_comps` |
| `lem:sound` | `RouteSearch.RT.Thaws.nr`; steps `RouteSearch.RT.nr_merge`, `RouteSearch.RT.nr_thaw`, `RouteSearch.RT.pack_side`, `RouteSearch.RT.pack`, `RouteSearch.RT.combine`, `RouteSearch.RT.openRoot` |
| `lem:stuck` | (a) `RouteSearch.RT.stuck_step`, `RouteSearch.RT.NR.fat`; (b) `RouteSearch.RT.stuck_W`, `RouteSearch.RT.canThaw_congr` |
| `lem:step` | (a) `RouteSearch.RT.thawS_spec`, `RouteSearch.RT.up_spec`, `RouteSearch.RT.norm_spec`, `RouteSearch.RT.rerootS_spec`, `RouteSearch.RT.NR.free`; (b) `RouteSearch.RT.run_spec`, `RouteSearch.RT.loop_spec`, `RouteSearch.RT.kan_empty` |
| `lem:find` | `RouteSearch.RT.findS_isSome`, `RouteSearch.RT.findS_spec`, `RouteSearch.find_correct`, `RouteSearch.RT.Leg.symm` |
| `lem:values` | `RouteSearch.RT.val_cfindS`, `RouteSearch.RT.val_crun`, `RouteSearch.presents_cbuild` |
| `lem:cost` | in the order of the table: `RouteSearch.RT.cost_cokv`, `RouteSearch.RT.cost_ccomps`, `RouteSearch.RT.cost_cloc`, `RouteSearch.RT.cost_crows`, `RouteSearch.RT.cost_cgr`, `RouteSearch.RT.cost_cfree`, `RouteSearch.RT.cost_ctry`, `RouteSearch.RT.cost_cnormal`, `RouteSearch.RT.cost_creroot`, `RouteSearch.RT.cost_cup`, `RouteSearch.RT.cost_cside`, `RouteSearch.RT.cost_cthaw`, `RouteSearch.RT.cost_cloop`, `RouteSearch.RT.cost_crun`, `RouteSearch.RT.cost_cfindS`, `RouteSearch.cost_cbuild`; the comparison `RouteSearch.cost_cidx`, `RouteSearch.cmpOf` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, `k`-PVC, slide, route, reachable, list of slides | `RouteSearch.IsPVC`, `RouteSearch.Slide`, `RouteSearch.Route`, `RouteSearch.Reachable`, `RouteSearch.RouteList`, `RouteSearch.Sanity.pvc_iff_list`, `RouteSearch.Sanity.route_iff_seq`, `RouteSearch.RouteList.route` |
| Section 1, the program and the monad | `RouteSearch.cfind`, `RouteSearch.T`, `RouteSearch.T.op`, `RouteSearch.T.test` |
| Section 2, rooted trees, covers, values, slides inside a tree | `RouteSearch.RT`, `RouteSearch.RT.ok`, `RouteSearch.RT.val`, `RouteSearch.RT.Fits`, `RouteSearch.RT.W`, `RouteSearch.RT.cnt` |
| Section 2, `τ`, `need`, `cap`, admissible and free vectors, the filling | `RouteSearch.RT.tau`, `RouteSearch.RT.need`, `RouteSearch.RT.cap`, `RouteSearch.RT.adm`, `RouteSearch.RT.Free`, `RouteSearch.RT.gs` |
| Section 2, canonical and nonrigid states; labels decreasing downwards | `RouteSearch.RT.Kan`, `RouteSearch.RT.NR`, `RouteSearch.RT.Dec`, `RouteSearch.Presents`, `RouteSearch.exists_presents` |
| Section 2, components, the test, the closure | `RouteSearch.RT.comps`, `RouteSearch.RT.FreeAt`, `RouteSearch.RT.CanThaw`, `RouteSearch.RT.Thaws`, `RouteSearch.RT.Stuck` |
| Section 3, the loop and the search | `RouteSearch.RT.tryThaw`, `RouteSearch.RT.loop`, `RouteSearch.RT.run`, `RouteSearch.RT.findS`, `RouteSearch.RT.thawS` |
| Section 4, the counted programs | `RouteSearch.RT.ctry`, `RouteSearch.RT.cthaw`, `RouteSearch.RT.crun`, `RouteSearch.RT.cfindS`, `RouteSearch.cbuild`, `RouteSearch.ccmp`, `RouteSearch.cmpOf`, `RouteSearch.Cmp` |

In Lean `B` is `k - 2`, so the covers of `RouteSearch.RT.ok B` are those for paths on `B + 2`
vertices. `W B t m S S'` says that at most `m` slides inside `t` lead from `S` to a set that agrees
with `S'` on `t`. `Kan B t q S` says that `S` agrees with the canonical state `K_q(t)` on the
vertices of `t`. `comps F t` lists the components of `t` without `F`, each rooted at its vertex
nearest to the root of `t`. Labels in comments such as `Node K3` or `T4` number the steps of the
proof.

**Shared Lean code.** The [TreeSlides project](../../tree-slides-not-quadratic/) supplies the proofs in `RouteSearch/Basic` and the modules `FillC`, `PackedC`, `InvariantC`, `RootedC` and `RerootC`, which correspond to `Fill`, `Packed`, `Invariant`, `Rooted` and `Reroot`. `MainC` corresponds to `Upper`. The namespaces and some imports differ. `Slides` and `Reroot` also adapt parts of `Packed` and `Reroot`.

## Outside the Lean project

### Cited from the literature
* The remark on known results (Section 1): Theorems 1.1 and 1.2 of Hoang (decision in `O(kn^2)` time, routes of at
  most `8n^2 3^⌈n/2⌉` slides in `O(n^10 3^(n/2))` time) and what his running times count (his Section 5.4); the
  route of length `O(n^2)` for `k = 2` of Demaine et al. (cited, not read; as reported in Section 6 of Hoang).
* The negative answer on `O(n^2)` slides: our earlier work [SO1], proved in its own Lean project.

### Reading of the source
* The remark on what is taken from other sources (Section 1): that the criterion of `thm:reach`(b) is that of
  Section 3.3 of Hoang; that the scheme of the thawing closure is that of his procedure for the rigid tokens
  (his Section 4.4, after Demaine et al.); and how our test and our output differ from his.
* In the remark on the reading of the model (Section 4): that a tick covers a bounded bundle of the actions that
  Section 5.4 of Hoang counts, so that the orders of the bounds are comparable and the numbers are not.

### Scope
* A time bound on a machine model, or on a language with a step semantics, is the next question.
* Whether the exponent `9` or the constants are best, a bound on the decision alone below the one of `main`, and
  a comparison of our thawing test with Hoang's are further questions.
* Graphs that are not trees are a further question. Of the other questions of Section 6 of the source, the
  number of slides is answered in [SO1] (above), and decision in linear time for each fixed `k ≥ 3` is the next
  question.

### Argued in the note
* The reading of the cost model (Section 4, the list U1-U9 and the remark on the reading of the model): the
  number of elementary steps of `cfind` is at most a constant times its number of ticks, plus the one walk of U7.
  The note states it as a reading of the program text; it becomes a theorem once `main` is proved for a step
  semantics.
