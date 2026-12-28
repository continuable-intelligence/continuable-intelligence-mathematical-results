# A two-state prioritized Borel game with three priorities in which Eve needs two memory states

This Lean project accompanies the note "A two-state prioritized Borel game with three priorities in which Eve needs two memory states"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build BCMPK1
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in `lean-toolchain` and the
dependencies in `lake-manifest.json`.

The entry point is `BCMPK1.lean`. The main theorem is `BCMPK1.main`, of type `BCMPK1.Statement`; the game `H_1` and the statement are in
`BCMPK1/Statement.lean`. `BCMPK1/Games.lean` states Definitions 1, 10 and 18 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (tree-like arenas, strategies with
memory, prioritized Borel games) and Conjectures 2 and 19, which are stated as propositions and not asserted.

## Formal scope

Encoding: the directions `c1, c2` are `false, true : Bool`; the priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3` (priority = label + 1),
so "priority 3" of the note is the label `2`. `H1.W 0`, `H1.W 1`, `H1.W 2` are `W_1`, `W_2`, `W_3`. A strategy with memory `M` is
`BCMP.MemStrategy`; "Eve wins with memory `M`" is `BCMP.WinsWithMemory H1.toGame .eve M`. `Statement` is the conjunction of
`H1.IsBorel`, `WinsWithMemory H1.toGame .eve (Fin 2)` and, for every type `M` with `Fintype M` and `Fintype.card M ≤ 1`,
`¬ WinsWithMemory H1.toGame .eve M`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK1.main`, `BCMPK1.Statement` |
| `lem:class` | `BCMPK1.H1`, `BCMPK1.card_h1State`, `BCMPK1.h1_W0`, `BCMPK1.h1_W1`, `BCMPK1.h1_W2`, `BCMPK1.h1_isBorel`, `BCMPK1.h1_inGalt` (H_1 ∈ G_alt(2)), `BCMPK1.h1_W2_eq_iInter` (W_3 is ⋂ a, ⋃ m ≥ a of the cylinders b m = c2), `BCMPK1.h1_W2_cylinder_isBorel`, `BCMP.isBorelBranchSet_infOften`, `BCMP.isBorelBranchSet_cylinder` |
| `prop:upper` | `BCMPK1.eveTwo`, `BCMPK1.eveTwo_wins_play`, `BCMPK1.eveTwo_isWinning`, `BCMPK1.h1_upper` |
| `lem:memoryless` | `BCMPK1.ans`, `BCMPK1.step_eve` |
| `lem:reach` | `BCMPK1.adamPlan`, `BCMPK1.plan_reach` |
| `lem:invariant` | `BCMPK1.PlanInv`, `BCMPK1.plan_invariant` |
| `lem:caseA` | `BCMPK1.goalA`, `BCMPK1.caseA` |
| `lem:caseB` | `BCMPK1.caseB_of_goal` (every goal map T with a ⊑ T a and ans (T a) ≠ 2), `BCMPK1.caseB`, `BCMPK1.caseB_eq_instance` (the choice used in Proposition 13) |
| `prop:lower` | `BCMPK1.h1_lower`, `BCMPK1.planPlay`, `BCMP.Profile.isPlay`, `BCMP.Profile.consistent`, `BCMP.Game.IsWinning.wonBy_play` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| Definition 1 (arena, edge, play, branch) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch` |
| Definition 2 (strategy, consistency, strategy with memory, winning) | `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.Game.IsWinning`, `BCMP.WinsWithMemory` |
| Definition 3 (prioritized game, Borel sets) | `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.IsBorelBranchSet`, `BCMP.IsMaxInfOften` |
| Definition 4 (the game `H_1`) | `BCMPK1.H1State`, `BCMPK1.H1Owner`, `BCMPK1.H1Edge`, `BCMPK1.H1` |
| Section 1, the class `G_alt(n)` | `BCMPK1.InGalt` |
| Section 1, Conjecture 19 (stated, not asserted) | `BCMP.Conjecture19` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, the paragraph after the remark (`W_1` of Proposition 40 for `k ≥ 2` is not the set of all branches) | `BCMP.prop40W`, `BCMP.prop40W_zero_not_mem_const`, `BCMP.prop40W_zero_ne_univ` |
| Section 2, after Definition 4 (`W_3` is the condition of `G_s` that the highest child direction occurring infinitely often is even) | `BCMPK1.h1_W2_iff_highest_even` |
| Section 2, after Theorem 6 (item 3: Eve has no memoryless winning strategy, the memory `Unit`) | `BCMPK1.h1_lower` |
| Section 5, first sentence (a game of `G_alt(2)` that Eve wins with two memory states and not with one) | `BCMPK1.h1_inGalt`, `BCMPK1.main` |

## Outside the Lean project

### Cited from the literature
* Definitions 1 and 18 and Conjecture 19 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), quoted in Section 1; Definitions 1, 10 and 18 are formalised in
  `BCMPK1/Games.lean`, and Conjecture 19 is stated there as `BCMP.Conjecture19`.
* Proposition 41, Lemma 42 and the game `G_s` (pp. 29–30), the sentence of Section 5.2.2 (p. 19) on three priorities, Proposition 24,
  Proposition 40, its sets `W_i` and the simulation of `C`-branching games on the binary tree (p. 28), cited in the remark of Section 1;
  the remark contains only these citations. The paragraph after it is ours and is proved (table above). "Further questions" refers
  to this remark for the games `G_s`.

### Reading of the source
* In [Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches, LICS 2026, LIPIcs 380, pp. 21:1–21:24, 9 July 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.21), §5.3.2, the game `G_1` is `H_1` up to names. Proposition 28 and Lemma 29 already state the two-versus-one memory result at `s = 1`. This project gives a precise formulation and a Lean proof.
* The description of `H_1` as a variant in Section 2 refers to [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1). On p. 4 the authors explain that two memory states suffice in the original family. Their corrected Proposition 41 and Lemma 42 use `2s + 1` states per node in place of `2s`. Identifying `q̂` and `q_1` in that version of `G_1` gives the graph of `H_1` and can introduce new histories. The revision also corrects Remark 25 and the proof of Proposition 26.
* [Sven Manthe’s thesis](https://hdl.handle.net/20.500.11811/14650), §3.6.2, gives an analogous case at `d = 1`. The comparison with this external source is outside the Lean proof.
* The [companion project](../../bcmp-k7-hs-memory/) of 4 December 2026 proves `BCMPK7.HsMemory` for every `s ≥ 1`. At `s = 1` identify `false, true` in `Bool` with `0, 1` in `Fin 2`. The reachable edges and winning sets agree with those of `H_1`. A request always reaches `(w,p)` along `c₁`, so the companion’s filler edge at `(w,p)` for other words is unreachable. Both proofs give exactly two memory states for Eve. The comparison of the two encodings is made here in prose.
* Section 2, first sentence: the definitions of the note follow Definition 10 and Section 4.1 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1).
* "Further questions", paragraph on the classes `G_alt(n)`: the question there is the second sentence of Conjecture 19 read on the
  subclass of binary games with three priorities, `W_1 = 2^ω` and `W_2 = ∅`.
* The Lean formalisation in the ancillary files of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) was read to compare the notions of arena, play, strategy, memory and
  Borel set; no code from it was copied.

### Scope
* The memory needed on the class `G_alt(2)`, and a computable memory bound on the classes `G_alt(n)`, are the next questions, stated in
  "Further questions".
