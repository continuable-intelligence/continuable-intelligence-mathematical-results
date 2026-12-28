# Two memory states suffice for Eve in a class of three-priority games with a public filler bound

This Lean project accompanies the note "Two memory states suffice for Eve when Adam's filler bound is public" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build BCMPK14
```

## Modules

* `BCMPK14/Games.lean`: tree-like arenas on `D^*` for a type `D` of directions, histories, plays, strategies with memory,
  prioritized games (Definitions 1, 10 and 18 and Section 4.1 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), with page references in the docstrings),
  and Conjectures 2 and 19 (stated, not asserted).
* `BCMPK14/Statement.lean`: the class `IsPublicBound`, `PublicBoundTwo`, the game `H_s^pub` (`HsPub`, `pubBound`),
  `HsPubMemory` and `Statement`, with the sentences of the paper they rest on quoted in the docstrings.
* `BCMPK14/Word.lean`: the bound `λ_s` of a word; Lemma 7 (a), (b) of the note.
* `BCMPK14/Instance.lean`: the invariant of reached positions of `H_s^pub` and its membership in the class.
* `BCMPK14/Sanity.lean`: the edges of `H_s^pub`, the case `s = 1`, degenerate data, the position of Lemma 10 of the note,
  regression guards at `s = 2`, and the model of the telescope of `Statement`.
* `BCMPK14/Borel.lean`: the sets of `H_s^pub` are Borel.
* `BCMPK14/Upper.lean`: public nodes, the counts `N_j`, the strategy `Σ` (`pubSigma`), the bound `μ` along a play, Case A
  and Case B; Eve wins every game of the class with two memory states.
* `BCMPK14/Lower.lean`: no memory set of at most one element wins `H_s^pub`.
* `BCMPK14/Main.lean`: `main : Statement`.
* `BCMPK14/K2/*.lean`: the Lean modules of the accompanying note on `G_s` that this project needs (namespace `BCMPK2`), with
  the import lines renamed to this project.

## Formal scope

Encoding: the directions `c_1, …, c_{2s}` are `Fin (2 * s)`, with `c_j` the index `j - 1`; the priorities `1, 2, 3` are the
labels `0, 1, 2 : Fin 3` (priority = label + 1); the level `j ∈ {1, …, s}` is the value `j.val + 1` of `j : Fin s`, so
`c_{2j-1}` is `BCMPK14.reqDir j` (index `2 * j.val`), `c_{2j}` is `BCMPK14.ansDir j` (index `2 * j.val + 1`), `c_1` is
`BCMPK14.firstDir j` (index `0`), and "`d ≤ c_{2λ(w)}`" is `d.val < 2 * ((λ w).val + 1)`. `B_s` is `BCMPK14.GsW3 s`. A game
with a public filler bound is `BCMPK14.IsPublicBound G pE lam` with `G : PrioritizedGame (Fin (2 * s)) Q 3` for any
`Q : Type`; "reached" is "the end position `G.arena.endPos h` of a history `h`" (`BCMP.Arena.IsHistory`). "Player `pl`
wins `G` with memory `M`" is `BCMP.WinsWithMemory G.toGame pl M`; the memory set `{0, 1}` is `Fin 2`; "a finite `M` with
`|M| ≤ 1`" is a type `M` with `Fintype M` and `Fintype.card M ≤ 1`. `λ_s` is `BCMPK14.pubBound s hs`.

`Statement` is `PublicBoundTwo ∧ HsPubMemory`.
* `PublicBoundTwo`: for every `s`, every `Q : Type`, every `G : PrioritizedGame (Fin (2 * s)) Q 3`, `pE : Q` and
  `lam : Node (Fin (2 * s)) → Fin s` with `IsPublicBound G pE lam`, `WinsWithMemory G.toGame .eve (Fin 2)`.
* `HsPubMemory`: for every `s` with `0 < s`, `Fintype.card PState = 2`, `(HsPub s hs).IsBorel`,
  `IsPublicBound (HsPub s hs) .p (pubBound s hs)`, `WinsWithMemory (HsPub s hs).toGame .eve (Fin 2)`, and for every type `M`
  with `Fintype M` and `Fintype.card M ≤ 1`, `¬ WinsWithMemory (HsPub s hs).toGame .eve M`.

Numbered statements of the note:

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK14.main`, `BCMPK14.Statement`, `BCMPK14.PublicBoundTwo`, `BCMPK14.HsPubMemory` |
| `lem:borel` | `BCMPK14.gsW3_eq` (the formula for B_s), `BCMPK2.isBorelBranchSet_infOften` (I_j is Borel), `BCMPK14.isBorel_gsW3`, `BCMPK14.isBorel` |
| `lem:word` | (a) `BCMPK14.lambda_change`; (b) `BCMPK14.lambda_rise_public`; (c) `BCMPK14.pubBound_answer`, `BCMPK14.pubBound_nil`; the proof: `BCMPK14.pubBound_append_pair`, `BCMPK14.pubBound_append_noPair`, `BCMPK14.pubBound_single`, `BCMPK14.pairLevel_req_right` |
| `lem:edges` | (1) `BCMPK14.card_pState`; (2) `BCMPK14.pEdge_q_label`, `BCMPK14.pEdge_request`; (3) `BCMPK14.pEdge_into_p`; (4) `BCMPK14.pEdge_p_request`; (5) `BCMPK14.hsPub_W` |
| `lem:reached` | `BCMPK14.reached_inv`, `BCMPK14.PInv`, `BCMPK14.pinv_step` |
| `lem:unreached` | `BCMPK14.unreached_filler_raises` |
| `prop:member` | `BCMPK14.isPublicBound` |
| `lem:choice` | `BCMPK14.sigChoose_spec` |
| `lem:count` | `BCMPK14.pubCount_append` |
| `lem:toggles` | `BCMPK14.memory_toggles`, `BCMPK14.toggles` |
| `lem:mu` | `BCMPK14.mu`, `BCMPK14.mu_adam`, `BCMPK14.mu_eve`; (a) `BCMPK14.adam_adam`; (b) `BCMPK14.adam_eve`; (c) `BCMPK14.eve_step` |
| `lem:counter` | (a) `BCMPK14.counter_hits`, `BCMPK14.counter_parity`; (b) `BCMPK14.exists_top_level` |
| `lem:top` | `BCMPK14.wins_of_top` |
| `lem:finite` | `BCMPK14.wins_finite_eve` |
| `prop:caseA` | `BCMPK14.wins_caseA` |
| `prop:caseB` | `BCMPK14.wins_caseB` |
| `thm:upper` | `BCMPK14.pubSigma_wins`, `BCMPK14.upper` |
| `lem:loop` | `BCMPK2.exists_loop_play` |
| `prop:lower` | `BCMPK14.lower` |

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:arena` (arena, edge, target, history, end position, play, branch, strategy with memory, consistency, winning) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.IsHistory`, `BCMP.Arena.endPos`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch`, `BCMP.Game`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.Strategy.Consistent`, `BCMP.Game.IsWinning`, `BCMP.WinsWithMemory` |
| `def:prio` (prioritized game, Borel sets) | `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.IsBorelBranchSet`, `BCMP.IsMaxInfOften` |
| `B_s` (Section 2) | `BCMPK14.GsW3` |
| `def:class` (clauses (i) to (iv)) | `BCMPK14.IsPublicBound` (fields `BCMPK14.IsPublicBound.owner`, `BCMPK14.IsPublicBound.winning`, `BCMPK14.IsPublicBound.adam`, `BCMPK14.IsPublicBound.eve`) |
| pairs and `λ_s` (Section 2) | `BCMPK14.pairLevel`, `BCMPK14.lastPairRev`, `BCMPK14.pubBound` |
| `def:hpub` (the game `H_s^pub`) | `BCMPK14.PState`, `BCMPK14.POwner`, `BCMPK14.PEdge`, `BCMPK14.HsPub` |
| `def:sigma` (public nodes, `N_j`, the strategy `Σ`) | `BCMPK14.IsPub`, `BCMPK14.isPub_req`, `BCMPK14.pubCount`, `BCMPK14.WantTwo`, `BCMPK14.wantTwo_req`, `BCMPK14.wanted`, `BCMPK14.sigChoose`, `BCMPK14.sigUpdate`, `BCMPK14.pubSigma` |
| Section 5, configuration, step, path | `BCMPK2.Step`, `BCMPK2.nextCfg`, `BCMPK2.SPath` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after the quotations: Eve wins every game of the class with two memory states, whatever the number of states of Adam and `s` | `BCMPK14.upper`, `BCMPK14.PublicBoundTwo` |
| Section 1, after the quotations: `H_s^pub` belongs to the class and needs both memory states | `BCMPK14.isPublicBound`, `BCMPK14.lower`, `BCMPK14.HsPubMemory` |
| Section 2, after `def:class`: the set `Q` is arbitrary, finite or not | `BCMPK14.PublicBoundTwo` (`Q : Type`) |
| Section 2, after `def:class`: clause (iv) asks only that Eve's two answers exist; the strategy of Section 4 does not use further edges | `BCMPK14.IsPublicBound.eve`, `BCMPK14.sigChoose_spec` |
| Section 2, after `def:class`: the clauses are read at reached positions, which is needed for `H_2^pub` | `BCMPK14.IsPublicBound`, `BCMPK14.unreached_filler_raises` |
| Section 2, after `def:class`: for `s = 0` no arena exists | `BCMPK14.no_arena_zero` |
| Section 2, after `def:hpub`: the third clause makes every position have an outgoing edge and applies at no reached position | `BCMPK14.HsPub` (its field `BCMP.Arena.total`), `BCMPK14.pEdge_into_p`, `BCMPK14.hsPub_W` |
| Section 2, after `def:hpub`: the case `s = 1` (the edges from `(w, q)`; `W_3` is "`c_2` occurs infinitely often") | `BCMPK14.pEdge_one_q`, `BCMPK14.gsW3_one` |
| Section 2, after `thm:main`: the least size of a memory set with which Eve wins `H_s^pub` is 2; items (1) and (2) from the statements named there | `BCMPK14.HsPubMemory`, `BCMPK14.main`, `BCMPK14.not_winsWithMemory_empty` |
| Section 4, after `lem:mu`: along a play consistent with `Σ` the bound `μ` rises only at a step of Eve from a public node | `BCMPK14.eve_step`, `BCMPK14.adam_adam`, `BCMPK14.adam_eve`, `BCMPK14.isPub_req` |
| Section 4, after `def:sigma`: `Σ` reads the alternation at public nodes from the parity of `N_j` and keeps one bit for all other nodes | `BCMPK14.WantTwo`, `BCMPK14.sigUpdate`, `BCMPK14.pubSigma` |
| Section 6, after the quotation: in `H_s^pub` Adam has one state `q`, the bound on his fillers at `(w, q)` is `c_{2λ_s(w)}`, a function of the node, and Theorem 5 (2) gives 2 | `BCMPK14.PState`, `BCMPK14.POwner`, `BCMPK14.PEdge`, `BCMPK14.pubBound`, `BCMPK14.HsPubMemory` |
| Section 6: `H_s^pub` and the class live on the tree with `2s` directions | `BCMPK14.HsPub` (type `PrioritizedGame (Fin (2 * s)) PState 3`), `BCMPK14.PublicBoundTwo` (games `PrioritizedGame (Fin (2 * s)) Q 3`) |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| No arena for `s = 0`; no win with an empty memory set | `BCMPK14.no_arena_zero`, `BCMPK14.not_winsWithMemory_empty` |
| Model of the telescope of `Statement` | `BCMPK14.statement_witness` |
| Histories: prefixes and end positions | `BCMPK14.IsHistory.of_append_single`, `BCMPK14.endPos_append_single`, `BCMPK14.hist_isHistory` |

The binary tree: the class of Definition 18 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) lives on `2^*`, and `H_s^pub` and the class of
`IsPublicBound` live on the tree with `2s` directions; `Statement` makes no claim on `2^*`.

## Outside the Lean project

**Source versions.** Proposition 28 and Lemma 29 in [LICS 2026, LIPIcs 380, pp. 21:1–21:24, 9 July 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.21) correspond to Proposition 41 and Lemma 42 in [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (6 November 2026). The authors explain on p. 4 that two memory states suffice for the original family. The arXiv revision changes the transitions and the number of states. Its game `G_s` has `2s+1` states per tree node in place of `2s`. The arXiv version also corrects the topological claim in Remark 25 and the proof of Proposition 26.

### Cited from the literature
* Definition 1 (p. 3), Definition 18 (p. 14), Conjecture 19 and Remark 20 (p. 15), the sentence of Definition 10 that every
  position has an outgoing edge (p. 9) and the sentence on strategies with memory of Section 4.1 (pp. 9-10), Proposition 41,
  the sentence on Eve's alternating strategy (p. 29) and the formal definition of `G_s` (pp. 29-30) of M. Bojańczyk,
  A. Casares, S. Manthe, P. Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*,
  [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), quoted in Section 1 of the note and in the docstrings of `BCMPK14/Statement.lean` and
  `BCMPK14/Games.lean`.
* Lemma 42 (p. 30), Claims 43 and 44 (p. 30), the play of the proof of Claim 43 (p. 30) and the final play (p. 31) of
  [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), quoted in the remark of Section 5 of the note. The game `G_s`, Proposition 41, Lemma 42 and Claims 43
  and 44 are theirs.

### Cited from the accompanying notes
* `lem:loop` is Lemma 10 of the accompanying note on `G_s` (same authors), proved in `BCMPK14/K2`.
* The proof of `prop:lower` adapts the proof for the game `H_1` of the accompanying note on `H_1` (same authors); the note
  states this as an attribution (paragraph after `prop:lower`) and makes no further claim on `H_1`.
* Section 6 of the note quotes two sentences of the abstract of the accompanying note on `H_s` (same authors): "It has one
  state of Eve, which reads the level of the current request from the last letter of the node, and `s` states of Adam,
  from each of which Adam may request every level and may move down to every lower state. We prove that Eve wins `H_s` with
  `s+1` memory states and does not win it with any memory of at most `s` states." The remark of Section 5 says that `H_s` is
  built on Lemma 42 and Claims 43 and 44 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) and that `def:hpub` is derived from its definition.
* The definition of `HsPub`, the Borel module and parts of `BCMPK14/Sanity.lean` adapt the Lean project of the accompanying
  note on `H_s`; `hist_isHistory` adapts a lemma of the Lean project of the accompanying note on Theorem R (same authors).

### Reading of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1)
* That Definitions 1, 10 and 18 and Section 4.1 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) are formalised in `BCMPK14/Games.lean`; the class of
  the note allows any type `Q` of states, while Definition 1, Item 1 asks for a finite `Q`.
* "Not all edges that move to children need to be available" (Definition 1, Item 1, p. 3) is read as: the edge relation may
  depend on the node, so Adam's fillers may be bounded by a function of the node and Eve's edges may depend on the last
  letter of the node (`BCMPK14.PEdge`).
* "every position has at least one outgoing edge" (p. 9) is read as the field `BCMP.Arena.total`; `H_s^pub` meets it through
  the third clause of `def:hpub`, at positions that are reached by no history.
* In `G_s` (pp. 29-30) the bound `c_{2i}` on Adam's directions is the index of Adam's state `q_i` (Section 1 of the note).
* The strategy `Σ` alternates Eve's answers separately for each level, as the strategy of Proposition 41's game (p. 29,
  "alternating her choices (`c_1` or `c_{2i}`) separately for each `i`"); at public nodes it reads the alternation from the
  node, as the parity of `N_j`, and keeps one bit for all other nodes (sentence after `def:sigma`).
* That the two cases of `prop:lower` follow the proof of Lemma 42 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) at one level: the second case is the
  play of the proof of Claim 43, the first the final play (paragraph after `prop:lower`).

### Scope
* The next question, stated in Section 6 of the note: is there a number `c(2)` such that every game of `G_alt(2)` that Eve
  wins, she wins with at most `c(2)` memory states? `G_alt(2)` is the class of prioritized games on the binary tree with
  three priorities, at most two states, Borel sets, `W_1` full and `W_2` empty; it includes the games with one state of
  Adam and one state of Eve that do not meet the conditions of `def:class`.
