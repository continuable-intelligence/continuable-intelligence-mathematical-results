# The profile tower of a winning strategy: a Boolean combination of 2|Q|+2 Fσ sets inside W3

This Lean project accompanies the note "The profile tower of a winning strategy: a Boolean combination of `2|Q|+2` Fσ sets
inside `W_3`" by SOTA PROJECT.

`BCMPK6.Statement`: for every prioritized game with three priorities in which `W1 = 2^ω` and `W2 = ∅` (labels `0, 1, 2` =
priorities `1, 2, 3`), on a tree with finite directions `D` and finite states `Q`, with `W3` arbitrary and any initial position,
and for every winning strategy `σ` of Eve, the profile tower `W3' σ` is contained in `W3` and is a Boolean combination of
`2 |Q| + 2` Fσ sets. `BCMPK6.main : BCMPK6.Statement`.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory, with the pinned toolchain and Mathlib of
`lakefile.toml`:

```sh
lake exe cache get
lake build BCMPK6
```

## Modules

* `BCMPK6/Games.lean`: the game notions of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (Definitions 1, 10 and 18, strategies with memory, Conjectures 2
  and 19 stated and not asserted).
* `BCMPK6/Statement.lean`: σ-histories `IsSigmaHistory`; profiles `prof`; the order `LexLt`; prefixes of a branch
  `prefixNode`; `InfNodes`, `FinNodes` (co-Büchi condition on nodes); `IsFsigma`, `BoolFsigma`; `Wsigma`; witnesses
  `SeesTopFrom`, `lastWit`, `IsWitness`, `witSet`; `Hq`, `Reach`, `IsLexGreatest`, the maximal profile `lam`; `IsPrevReach`,
  `incrSet`, `decrSet`; the tower `W3'`; `Statement`.
* `BCMPK6/Sanity.lean`: `LexLt` unfolded; no arena without states or without directions; `BoolFsigma 0` is `{∅, 2^ω}`,
  monotonicity of `BoolFsigma` in `m`, closed sets and `∅` are Fσ; `lam` is the lexicographic maximum when one exists and the
  constant `false` otherwise (independent of the choice); the root is a witness; a game in which Adam owns every position; a model
  of all hypotheses in which every node is a witness and the tower is all of `2^ω`.
* `BCMPK6/Basic.lean`, `BCMPK6/Konig.lean`, `BCMPK6/LexLimit.lean`: finitely many histories of each length; Kőnig's lemma over
  σ-histories (`konig_play`); limits of lexicographically nondecreasing sequences in `{0,1}^ω`.
* `BCMPK6/Nodes.lean`: prefix nodes and the directions of histories; `Hq` is finite and `lam` is attained at σ-reachable
  positions; `FinNodes N` is Fσ; `Wσ` is closed.
* `BCMPK6/Cases.lean`: the witness case and the tower case of `W3' σ ⊆ W3`.
* `BCMPK6/Main.lean`: the count `boolFsigma_W3'` and `theorem main : Statement`.
* `BCMPK6/Next.lean`: the conclusion without conditions on `W1`, `W2`; one state; the game `withW3 G X`; `NextQuestion`, stated
  and not asserted.

## Formal scope

Encoding: the priorities `1, 2, 3` of the note are the labels `0, 1, 2 : Fin 3` (priority = label + 1), so `W_1`, `W_2`, `W_3`
are `G.W 0`, `G.W 1`, `G.W 2`. The note's `prof_3(h)` is `prof 2 h ∈ {0,1}^ω`, padded with `false`; `f <_lex g` is `LexLt f g`
(Mathlib's order on `Lex (ℕ → Bool)`); `λ_q(w)` is `lam σ q w`; `H_σ(w, q)` is `Hq σ w q`; "σ-reachable" is `Reach`; "previous
`q`-reachable depth" is `IsPrevReach`; "sees priority 3 from depth `d`" is `SeesTopFrom`; `lw(v, k)` is `lastWit σ v k`;
`Wit_σ` is `witSet σ`; `x[:n]` is `prefixNode x n`; `Inf(N)`, `Fin(N)` are `InfNodes N`, `FinNodes N`; `incr_q`, `decr_q` are
`incrSet σ q`, `decrSet σ q`; `W_σ` is `Wsigma σ`; `W_3'(σ)` is `W3' σ`; `Bool_m` is `BoolFsigma m`; `G[W_3 := X]` is
`withW3 G X`. The root `w_0` is the node of the initial position. Fσ and closed sets refer to the product of discrete topologies
on `D^ω` (`BCMP.branchTopology`).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK6.main`, `BCMPK6.Statement`, `BCMPK6.W3'`, `BCMPK6.BoolFsigma`, `BCMPK6.IsFsigma` |
| `thm:general` | `BCMPK6.tower_general`, `BCMPK6.statement_of_general` |
| `prop:one` | `BCMPK6.reach_of_mem_wsigma`, `BCMPK6.isPrevReach_parent`, `BCMPK6.mem_incrSet_iff_parent`, `BCMPK6.mem_decrSet_iff_parent` |
| `lem:finite` | `BCMPK6.endPos_length`, `BCMPK6.endPos_node`, `BCMPK6.dir_of_endPos`, `BCMPK6.histories_finite`, `BCMPK6.hq_finite`, `BCMPK6.lam_attained`, `BCMPK6.lam_eq_of_isLexGreatest`, `BCMPK6.isPrevReach_unique` |
| `lem:lex` | `BCMPK6.lex_stab`, `BCMPK6.lex_limit`, `BCMPK6.infinite_true_of_frequently_lt` |
| `lem:konig` | `BCMPK6.KGood`, `BCMPK6.isSigmaHistory_take`, `BCMPK6.kgood_take`, `BCMPK6.konig_play`, `exists_seq_forall_proj_of_forall_finite` |
| `lem:fin` | `BCMPK6.finNodes_isFsigma`, `BCMPK6.isClosed_prefixNode_preimage` |
| `lem:wsigma` | `BCMPK6.wsigma_eq`, `BCMPK6.wsigma_isClosed`, `BCMPK6.endNodes`, `BCMPK6.isSigmaHistory_hist`, `BCMPK6.endPos_hist_node` |
| `lem:count` | `BCMPK6.boolFsigma_W3'`, `BCMPK6.boolFsigma_of_fintype`, `BCMPK6.towerSets`, `BCMPK6.isFsigma_of_isClosed` |
| `lem:witcase` | `BCMPK6.witness_mem_W2`, `BCMPK6.infOften_two_of_witness`, `BCMPK6.mem_W2_of_play`, `BCMPK6.seesTop_of_witness`, `BCMPK6.lastWit_monotone`, `BCMPK6.lastWit_congr`, `BCMPK6.lastWit_prefix`, `BCMPK6.lastWit_of_witness`, `BCMPK6.src_depth` |
| `lem:towercase` | `BCMPK6.tower_mem_W2`, `BCMPK6.branch_eq_of_dir`, `BCMPK6.mem_W2_of_play` |
| `prop:transfer` | `BCMPK6.isWinning_of_withW3`, `BCMPK6.winsWithMemory_of_withW3`, `BCMPK6.winsWithMemoryBound_of_withW3` |
| `prop:class` | `BCMPK6.withW3_tower`, `BCMPK6.boolFsigma_univ`, `BCMPK6.boolFsigma_emptyset` |

The proof of `thm:main` and `thm:general` in the note is `BCMPK6.tower_general`, which has no hypothesis on `G.W 0` and `G.W 1`;
`BCMPK6.main` is the same proof under the hypotheses of `BCMPK6.Statement`.

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:arena` (arena, edge, history, play, branch, strategy, consistency, prioritized game, winning) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.endPos`, `BCMP.Arena.IsHistory`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch`, `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.IsMaxInfOften`, `BCMP.Game.IsWinning` |
| `def:prof` (σ-history, `H_σ(w, q)`, σ-reachable, profile, lexicographic order, maximal profile) | `BCMPK6.IsSigmaHistory`, `BCMPK6.Hq`, `BCMPK6.Reach`, `BCMPK6.prof`, `BCMPK6.LexLt`, `BCMPK6.lexLt_iff`, `BCMPK6.IsLexGreatest`, `BCMPK6.lam`, `BCMPK6.lam_eq_of_not_exists` |
| `def:wit` (sees priority 3 from depth `d`, `lw`, witness) | `BCMPK6.SeesTopFrom`, `BCMPK6.lastWit`, `BCMPK6.IsWitness`, `BCMPK6.witSet` |
| `def:tower` (`W_σ`, `Inf`, `Fin`, previous reachable depth, increases, decreases, tower) | `BCMPK6.Wsigma`, `BCMPK6.prefixNode`, `BCMPK6.InfNodes`, `BCMPK6.FinNodes`, `BCMPK6.IsPrevReach`, `BCMPK6.incrSet`, `BCMPK6.decrSet`, `BCMPK6.W3'` |
| `def:bool` (Fσ, `Bool_m`) | `BCMPK6.IsFsigma`, `BCMPK6.BoolFsigma` |
| `def:withw3` (`G[W_3 := X]`) | `BCMPK6.withW3` |
| Section 5, the question (stated, not asserted) | `BCMPK6.NextQuestion`, `BCMP.PrioritizedGame.IsBorel`, `BCMP.Game.Wins` |
| Section 5, memory (`prop:transfer`) | `BCMP.MemStrategy`, `BCMP.WinsWithMemory`, `BCMP.WinsWithMemoryBound` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Abstract and Section 1: the tower lies in `W_3` and in `Bool_{2 card(Q) + 2}` for every `W_1`, `W_2`, `W_3`; replacing `W_3` by it keeps the arena, `W_1` full and `W_2` empty, puts each winning set in `Bool_{2 card(Q) + 2}`, and a strategy of Eve winning the new game wins the old one with the same memory | `BCMPK6.tower_general`, `BCMPK6.withW3_tower`, `BCMPK6.winsWithMemory_of_withW3`, `BCMPK6.isWinning_of_withW3` |
| Section 1, after the remark: Lemmas 14-16 carry the count and the arguments (i), (ii) of Remark 25 to three priorities, one maximal profile per state compared with the previous `q`-reachable prefix, with the count `2 card(Q) + 2` | `BCMPK6.W3'`, `BCMPK6.incrSet`, `BCMPK6.decrSet`, `BCMPK6.IsPrevReach`, `BCMPK6.boolFsigma_W3'`, `BCMPK6.witness_mem_W2`, `BCMPK6.tower_mem_W2` |
| Section 1, after the remark: with one state, increases and decreases are those of a node and its child on the branches of `W_σ` | `BCMPK6.mem_incrSet_iff_parent`, `BCMPK6.mem_decrSet_iff_parent` |
| Section 2, after `def:wit`: the root is a witness | `BCMPK6.isWitness_root` |
| Section 2, after `def:bool`: `Bool_m ⊆ Bool_m'` for `m ≤ m'`, and `Bool_0 = {∅, D^ω}` | `BCMPK6.boolFsigma_mono`, `BCMPK6.boolFsigma_zero_iff` |
| Section 5, after the question: a positive answer replaces `W_3` by a smaller subset in `Bool_{2 card(Q) + 2}` so that Eve still wins, with a bound depending only on the number of states | `BCMPK6.withW3_tower`, `BCMPK6.winsWithMemoryBound_of_withW3` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| Hypotheses of `Statement` hold together in a game with one state and one direction, in which the tower is all of `2^ω` | `BCMPK6.statement_witness`, `BCMPK6.w3'_twoSigma`, `BCMPK6.isWitness_two`, `BCMPK6.wsigma_twoSigma` |
| No arena without states or without directions | `BCMPK6.arena_isEmpty_of_states`, `BCMPK6.arena_isEmpty_of_directions` |
| The maximal profile does not read the value of the choice; it is the constant `false` at positions that are not σ-reachable | `BCMPK6.lam_eq_of_isLexGreatest`, `BCMPK6.lam_eq_of_not_exists`, `BCMPK6.lam_eq_of_not_reach` |
| When Adam owns every position, σ-histories are the histories | `BCMPK6.idleSigma`, `BCMPK6.isSigmaHistory_iff_of_adam` |
| Closed sets and the empty set are Fσ | `BCMPK6.isFsigma_of_isClosed`, `BCMPK6.isFsigma_empty` |

## Outside the Lean project

**Source versions.** Proposition 28 and Lemma 29 in [LICS 2026, LIPIcs 380, pp. 21:1–21:24, 9 July 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.21) correspond to Proposition 41 and Lemma 42 in [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (6 November 2026). The authors explain on p. 4 that two memory states suffice for the original family. The arXiv revision changes the transitions and the number of states. Its game `G_s` has `2s+1` states per tree node in place of `2s`. We cite Remark 25 in the arXiv version, which corrects the topological claim and the proof of Proposition 26.

### Cited from the literature
* Definition 18 (p. 14), Conjecture 19 (p. 15) and two sentences of Section 5.2.1 (p. 17) of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), quoted in
  Section 1 of the note. Definitions 1, 10 and 18 are formalised in `BCMPK6/Games.lean`, Conjecture 19 is stated there as
  `BCMP.Conjecture19`. The first sentence of the quotation from Section 5.2.1 (winning sets that are Boolean combinations of at most
  `m` Fσ sets give a memory bound depending on `k` and `m`) is not formalised; the note uses it only to explain the next question.
* The remark of Section 1, quoted from [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1): Section 4.3 (p. 13: Fσ sets, co-Büchi conditions on nodes); the proof of
  Proposition 23 (p. 16: `W_σ`) and the sentence after it (p. 17: `W_σ` is closed); the proof of Proposition 24 (p. 17: witness
  nodes); Remark 25 (p. 19: a single state, the lexicographically maximal profile, increases and decreases "from a node to its
  child", the set `W_2'`, the proof of `W_2' ⊆ W_2` through (i), (ii), the limit of the maximal profiles and Kőnig's lemma, Eve
  still winning after replacing `W_1`, `W_2` by `W_1'`, `W_2'`, and the coloring count: Boolean combinations of Fσ sets).
* The remark of Section 1, quoted from the ancillary files of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), file `PAPER-VS-FORMALIZATION.md`, Section A11:
  for one state the authors' Lean statement of Remark 25 gives `W_2'` as a Boolean combination of four Fσ sets (`W_σ` and the
  sets of branches visiting finitely many witnesses, decreases, increases).
* The remark of Section 1, quoted from S. Manthe, Decidability in Borel Monadic Logic, Dissertation, Universität Bonn, 2026:
  Definition 3.4.3(c) (p. 67: the `p`-maximizing order), the proof of Proposition 3.4.1 (p. 67: the choice of a history and the
  replay of `σ_0` after it), Remark 3.4.4 (p. 68: Kőnig's lemma).
* Kőnig's lemma for inverse systems of finite nonempty sets: Mathlib, `Mathlib/Order/KonigLemma.lean`,
  `exists_seq_forall_proj_of_forall_finite` (library use in `BCMPK6.konig_play`).
* `BCMPK6/Konig.lean`, `BCMPK6/LexLimit.lean` and section 1 of `BCMPK6/Basic.lean` are copied from the Lean project of the
  accompanying note "Phantom drift: a reduction of Eve's memory in three-priority games with `W_1` full and `W_2` empty" (same
  authors).

### Reading of the source
* What is taken from the sources: witness nodes, the lexicographically maximal profile at a node, `W_σ` and its closedness, and the use of Kőnig's lemma along a
  branch are taken from these sources. The proofs of `lem:witcase` and `lem:towercase` carry the arguments (i) and (ii) of
  Remark 25, with Cases (1) and (3) of the proof of Proposition 24 (pp. 18-19), from two priorities and one state to three
  priorities (priority 3 in the role of priority 2) and one maximal profile per state; `lem:count` is the coloring count of
  Remark 25 taken per state, whose one-state form is the four sets of Section A11. For two priorities and one state Remark 25 shows
  that Eve still wins after the replacement; for three priorities this is the next question. Ours are the tower `W3'` (one maximal
  profile per state, compared between a node and the previous `q`-reachable prefix), the count `2 |Q| + 2`, the statements of the
  note and their proofs here.
* "Boolean combinations of at most `m` Fσ sets" (Section 5.2.1) is read as `BoolFsigma m`: a set decided by the pattern of
  membership in `m` Fσ sets (Section 4.3: "whether a branch belongs to `X` depends on which sets `F` are visited infinitely
  often"); "at most" and "exactly" agree by `BCMPK6.boolFsigma_mono`.
* "between the previous witness node and `v`" (Proposition 24) is read on σ-histories ending at the node `v`, in any state: an
  edge of priority 3 whose source node has depth at least the depth of the previous witness. Priority 3, the largest of three,
  takes the role of priority 2, the largest of two.
* "padding it with ones" (Remark 25): with three priorities the profile records priority 3 only (`prof 2`), and the padding is
  `false`, the lowest value.
* "from a node to its child" (Remark 25, one state) is read, for several states, as "from a `q`-reachable node to the next
  `q`-reachable node below it", one maximal profile per state; with one state the two readings agree on the branches of `W_σ`
  (`prop:one`).
* "the subset of branches that can be produced when Eve follows the strategy `σ`" (proof of Proposition 23) is read literally as
  the branches of plays consistent with `σ` (`Wsigma`).
* The sets `W_i ⊆ 2^ω` of Definition 18 are taken on `D^ω` for a finite set `D` of directions; the binary tree is `D = Bool`.
* The Lean formalisation in the ancillary files of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) was read to compare the notions of Boolean combinations of
  Fσ sets and of witness nodes; no code from it was copied.

### Scope
* The next question, stated in Section 5 of the note and as `BCMPK6.NextQuestion`: in every prioritized game with three
  priorities on finite `D` and `Q`, with Borel sets, `W_1 = D^ω` and `W_2 = ∅`, that Eve wins, is there a winning `σ` such that Eve
  wins `withW3 G (W3' σ)`?
