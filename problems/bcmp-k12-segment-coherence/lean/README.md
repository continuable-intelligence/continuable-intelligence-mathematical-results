# bcmp-k12-segment-coherence

`BCMPK12.Statement`: Eve's memory as the coherence of segment strategies, for prioritized games with
three priorities. The statement is ours; the game notions are those of M. Bojańczyk, A. Casares,
S. Manthe, P. Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of
Branches*, [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (Definitions 1, 10 and 18, the strategies with memory of Section 4.1).

Class: prioritized games with three priorities on a tree `D^*` (finite `D`, finite `Q`), `W_1 = 2^ω`,
`W_2 = ∅`, `W_3` arbitrary, any initial position. Priority 3 is the label `Fin.last 2`.

**Theorem.** For every game `G` of the class, every choice `rep` that assigns to every strategy `σ`
of Eve and every landing `y` of `σ` a σ-history ending at `y` (empty or ending with an edge of
priority 3) with lexicographically greatest profile of priority-3 edges, and every `c : ℕ`: Eve wins
`G` with at most `c` memory states iff there are a winning strategy `σ` of Eve and a segment strategy
`τ` such that `τ` wins the segment game from every landing `y` of `σ` (every path from `y`
consistent with `τ` has a first priority-3 edge landing in `T rep σ y`, or no priority-3 edge and
finitely many priority-2 edges) and the coherence `coh τ u` (the number of distinct segment
residuals over the histories of the composed strategy `sigmaStar τ` that end at `u`) is at most `c`
at every position `u`. Equivalently (`paperForm`), the least memory equals the least `⨆ u, coh τ u`
in `ℕ∞`.

Modules.

* `BCMPK12/Games.lean`: the game notions of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1).
* `BCMPK12/K10/`: profiles, lexicographic limits, Kőnig's lemma over σ-histories, the split of a
  history at its last top edge (`BCMPK10.landing`, `BCMPK10.suf`), copied from the Lean project of
  the accompanying note on the reset at top-priority edges (same authors).
* `BCMPK12/K8/`: residuals, the residual index and the backward direction of the residual-index
  theorem (`BCMPK8.backward`), copied from the Lean project of the accompanying note on the residual
  index (same authors), which is "the note" in the docstrings of `BCMPK12.K8.Shift` and
  `BCMPK12.K8.Backward`.
* `BCMPK12/Statement.lean`: `Hland`, `Dom`, `IsRepChoice`, `T`, `SegStrategy`, `IsPathInf`,
  `SegStrategy.Consistent`, `WinsSeg`, `lnd`, `sigmaStar`, `segResidual`, `coh`, `Statement`.
* `BCMPK12/Paths.lean`: paths from a position, the extension of finite consistent segments,
  `repEps`, `Hland_init`.
* `BCMPK12/Coherence.lean`: residuals of the composed strategy (`residualIndex_sigmaStar_le`).
* `BCMPK12/Forward.lean`: memory to coherence (`memTau`, `winsSeg_memTau`, `coh_memTau_le`,
  `forward`).
* `BCMPK12/Composition.lean`: the composed strategy wins (`sigmaStar_winning`).
* `BCMPK12/Sanity.lean`: degenerate cases and a model of every hypothesis (`statement_witness`).
* `BCMPK12/Main.lean`: `main : Statement`.
* `BCMPK12/Consequences.lean`: the form with least values (`PaperForm`, `paperForm`,
  `statement_iff_paperForm`), `rep_exists`, `segStrategy_of_partial`, `branch_mem_W3`, the game
  `tieGame` and `T_depends_on_rep`, the class `G_alt(n)` and Question O1 (`InGalt`, `QuestionO1`,
  stated and not asserted), `questionO1_iff_coh`.

## Build

From this directory, with the pinned toolchain and Mathlib of `lakefile.toml`:

```sh
lake exe cache get
lake build
```

## Formal scope

Encoding: priorities `1, 2, 3` are the labels `0, 1, 2 : Fin 3`; `W_1 = D^ω` is `G.W 0 = Set.univ`,
`W_2 = ∅` is `G.W 1 = ∅`, `W_3` is `G.W (Fin.last 2)`. "Eve wins with at most `c` memory states" is
`BCMP.WinsWithMemoryBound G.toGame .eve c`. In the note: `L(h)` is `lnd h`, `suf(h)` is
`BCMPK10.suf h`, `prof(h)` is `BCMPK10.topProf h`, `H^l_σ(y)` is `Hland σ y`, `Dom σ` is `Dom σ`,
`rep(σ, y)` is `rep σ y` with `IsRepChoice rep`, `T_rep(σ, y)` is `T rep σ y`, `τ_y(g)` is
`τ.move y g`, `end_y(g)` is `BCMPK8.endFrom A y g`, "`τ` wins `Γ_y`" is `WinsSeg rep σ τ y`,
`σ*_τ` is `sigmaStar τ`, `τ_y|g` is `segResidual τ y g`, `coh_τ(u)` is `coh τ u` (a `Set.encard` in
`ℕ∞`), `ι_σ(u)` is `BCMPK8.residualIndex σ u`, `τ^S` is `memTau S rep`. The numbers of elements are
`Set.encard` in `ℕ∞`.

Numbered statements of the note:

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BCMPK12.main`, `BCMPK12.Statement` |
| `thm:paper` | `BCMPK12.paperForm`, `BCMPK12.PaperForm`, `BCMPK12.statement_iff_paperForm`, `BCMPK12.eq_sInf_iff_nat_le`, `BCMPK12.eq_of_nat_le_iff`, `BCMPK12.sInf_le_nat_iff`, `BCMPK12.memory_sInf_le_iff`, `BCMPK12.winsWithMemoryBound_mono` |
| `prop:tie` | `BCMPK12.T_depends_on_rep`, `BCMPK12.tieGame`, `BCMPK12.tieArena`, `BCMPK12.tieSigma`, `BCMPK12.tieSigma_winning`, `BCMPK12.tieY`, `BCMPK12.tieE0`, `BCMPK12.tieE1`, `BCMPK12.tieH1`, `BCMPK12.tieH2`, `BCMPK12.tieH_mem`, `BCMPK12.tie_prof`, `BCMPK12.tieRep`, `BCMPK12.tieRep1`, `BCMPK12.tieRep2`, `BCMPK12.tieRep_isRepChoice`, `BCMPK12.tieRep_eq` |
| `thm:res` | `BCMPK8.backward` |
| `lem:lexkonig` | `BCMPK10.lex_limit`, `BCMPK10.infinite_true_of_frequently_lt`, `BCMPK10.konig_play` |
| `lem:memseg` | `BCMPK12.winsSeg_memTau`, `BCMPK12.memTau`, `BCMPK12.append_hist_isSigmaHistory`, `BCMPK12.play_of_hist` |
| `lem:cohmem` | `BCMPK12.coh_memTau_le`, `BCMPK12.segResidual_memTau`, `BCMPK12.memResidual` |
| `prop:forward` | `BCMPK12.forward`, `BCMPK12.memTau`, `BCMPK12.winsSeg_memTau`, `BCMPK12.coh_memTau_le` |
| `lem:step` | `BCMPK12.step_mem_T`, `BCMPK12.T_subset_Dom`, `BCMPK12.exists_consistent_extension`, `BCMPK12.segInv`, `BCMPK12.step_T`, `BCMPK12.hist_top`, `BCMPK12.hist_noTop` |
| `lem:fin` | `BCMPK12.finite_case` |
| `lem:landings` | `BCMPK12.prof_rep_le_succ`, `BCMPK12.prof_rep_lt_succ`, `BCMPK12.infinite_case`, `BCMPK12.branch_mem_W3`, `BCMPK12.prof_le_append`, `BCMPK10.prof_lt_snoc`, `BCMPK10.map_dir_eq_of_endPos` |
| `thm:comp` | `BCMPK12.sigmaStar_winning` |
| `lem:res` | `BCMPK12.residual_sigmaStar_eq`, `BCMPK12.residualIndex_sigmaStar_le`, `BCMPK12.lnd_append_of_noTop`, `BCMPK12.suf_append_of_noTop`, `BCMPK12.lnd_append_of_top`, `BCMPK12.suf_append_of_top` |
| `cor:o1` | `BCMPK12.questionO1_iff_coh`, `BCMPK12.QuestionO1`, `BCMPK12.InGalt`, `BCMPK12.repEps_isRepChoice` |

Theorem 7 of the note is Proposition 14 of the accompanying note on the residual index; Lemma 8 of
the note is Lemmas 16 and 17 of the accompanying note on the reset at top-priority edges. Both are
proved in the copied modules.

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:game` (position, arena, edge, target, end position, path from a position, history, play, branch, strategy, consistency, σ-history, strategy with memory, winning with at most `c` memory states, prioritized game) | `BCMP.Pos`, `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.endPos`, `BCMPK8.endFrom`, `BCMPK8.IsPathFrom`, `BCMP.Arena.IsHistory`, `BCMP.Arena.IsPlay`, `BCMP.Arena.branch`, `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMPK8.IsSigmaHistory`, `BCMP.MemStrategy`, `BCMP.MemStrategy.toStrategy`, `BCMP.WinsWithMemoryBound`, `BCMP.Game.IsWinning`, `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.toGame` |
| `def:T` (`L`, `suf`, profile, lexicographic order, landing histories, landings, choice, targets) | `BCMPK12.lnd`, `BCMPK10.landing`, `BCMPK10.suf`, `BCMPK10.topSplit`, `BCMPK10.prof`, `BCMPK10.topProf`, `BCMPK10.IsLexGreatest`, `BCMPK12.Hland`, `BCMPK12.Dom`, `BCMPK12.IsRepChoice`, `BCMPK12.T` |
| `def:seg` (segment strategy, consistent infinite path, segment game, composed strategy, restriction, coherence) | `BCMPK12.SegStrategy`, `BCMPK12.IsPathInf`, `BCMPK12.SegStrategy.Consistent`, `BCMPK12.WinsSeg`, `BCMPK12.sigmaStar`, `BCMPK12.segResidual`, `BCMPK12.coh` |
| Theorem 7 of the note, the residual index | `BCMPK8.residual`, `BCMPK8.residuals`, `BCMPK8.residualIndex` |
| Section 1 and Section 5, the class `G_alt(n)` and Question O1 (stated, not asserted) | `BCMPK12.InGalt`, `BCMPK12.QuestionO1` |

Unnumbered sentences of the note that are ours:

| Note | Lean declarations |
| --- | --- |
| Section 1, after Question O1: the least memory exactly as the least coherence; every finite `D`, finite `Q`, initial position and `W_3`; every choice, although the targets depend on it; Question O1 on coherence | `BCMPK12.main`, `BCMPK12.Statement`, `BCMPK12.paperForm`, `BCMPK12.T_depends_on_rep`, `BCMPK12.questionO1_iff_coh` |
| Section 2, after `def:T`: `H^l_σ(v_0) = {ε}`, `v_0 ∈ Dom σ`; the targets are landings; a choice exists | `BCMPK12.Hland_init`, `BCMPK12.init_mem_Dom`, `BCMPK12.T_subset_Dom`, `BCMPK12.rep_exists`, `BCMPK12.repEps` |
| Section 2, after `def:seg`: a family given after paths ending at Eve's positions extends to a segment strategy; a consistent infinite path exists from every position; the composed strategy reads `τ_y` only on lists without priority-3 edges, the restriction also on continuations with such edges, and coherence counts restrictions; the move `σ*_τ(h)` depends only on `L(h)` and `suf(h)` | `BCMPK12.segStrategy_of_partial`, `BCMPK12.exists_consistent_path`, `BCMPK12.sigmaStar`, `BCMPK12.suf_noTop`, `BCMPK12.segResidual`, `BCMPK12.coh`, `BCMPK12.sigmaStar_move` |
| Section 3, first paragraph after `prop:tie`: two σ-histories with the same profile at `y`, continued differently; both are admissible choices; the theorem for each choice | `BCMPK12.tie_prof`, `BCMPK12.tieH_mem`, `BCMPK12.tieSigma`, `BCMPK12.tieRep_isRepChoice`, `BCMPK12.main` |
| Section 3, second paragraph after `prop:tie`: `T`, `Γ_y` and coherence are defined from the arena, `rep`, `σ` and `τ`; Proposition 11 of the note assumes only `W_2 = ∅` and Theorem 15 of the note only `W_1 = D^ω`; `c = 0`; positional segment strategies; the two games | `BCMPK12.T`, `BCMPK12.WinsSeg`, `BCMPK12.coh`, `BCMPK12.forward`, `BCMPK12.sigmaStar_winning`, `BCMPK12.statement_zero`, `BCMPK12.coh_le_one_of_positional`, `BCMPK12.topGame`, `BCMPK12.topGame_rhs`, `BCMPK12.oneGame`, `BCMPK12.oneTau`, `BCMPK12.oneTau_not_winsSeg`, `BCMPK12.statement_witness` |
| Section 5, after `cor:o1`: the quantity to bound is the least coherence of Theorem 5 of the note; the conditions `Γ_y` and the role of `W_3` | `BCMPK12.paperForm`, `BCMPK12.questionO1_iff_coh`, `BCMPK12.WinsSeg`, `BCMPK12.T` |

Sanity facts:

| Fact | Lean declarations |
| --- | --- |
| The models `topGame`, `oneGame` and `tieGame` witness only that the hypotheses can be met, that the segment condition is not met by every segment strategy, and that the targets depend on the choice | `BCMPK12.statement_witness`, `BCMPK12.topGame_rhs`, `BCMPK12.oneTau_not_winsSeg`, `BCMPK12.T_depends_on_rep` |
| Degenerate bound `c = 0`; coherence at the initial position is at least `1` | `BCMPK12.statement_zero`, `BCMPK12.one_le_coh_init` |

## Outside the Lean project

**Source versions.** Proposition 28 and Lemma 29 in [LICS 2026, LIPIcs 380, pp. 21:1–21:24, 9 July 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.21) correspond to Proposition 41 and Lemma 42 in [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (6 November 2026). The authors explain on p. 4 that two memory states suffice for the original family. The arXiv revision changes the transitions and the number of states. Its game `G_s` has `2s+1` states per tree node in place of `2s`. The arXiv version also corrects the topological claim in Remark 25 and the proof of Proposition 26.

### Cited from the literature
* Definition 10 (p. 9), the sentences on strategies and on strategies with memory of Section 4.1
  (pp. 9-10), Definition 18 (p. 14), Conjecture 19 and Remark 20 (p. 15) of M. Bojańczyk, A. Casares,
  S. Manthe, P. Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of
  Branches*, [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), quoted in Section 1 of the note; Definition 1, Item 1 (p. 3) of
  [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) is used in Section 2 of the note; three sentences of Case (3) of the proof of
  Proposition 24 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (pp. 18-19) are quoted in the remark of Section 4 of the note.
* S. Manthe, *Decidability in Borel Monadic Logic*, Dissertation, Universität Bonn, 2026:
  Definition 3.4.5, Proposition 3.4.6 and the first sentence of its proof, the sentence "Moreover, for Eve the converse always
  holds: ..." of the paragraph after that proof, Definition 3.4.7 (p. 68),
  the second and third sentences after Definition 3.4.7 (pp. 68-69), Proposition 3.4.1 and Definition 3.4.3(c)
  (p. 67) and Proposition 3.4.8 (p. 69) of that thesis, quoted in the remark of Section 4 of the note.
  Page numbers are the printed ones.
* Proposition 14 and Definition 2 of the accompanying note on the residual index, and Lemmas 15, 16,
  17 and 19 of the accompanying note on the reset at top-priority edges (same authors): their Lean
  modules are copied into `BCMPK12/K8/` and `BCMPK12/K10/` and proved there.
* Kőnig's lemma: Mathlib, `Mathlib/Order/KonigLemma.lean`, theorem
  `exists_seq_forall_proj_of_forall_finite`, used in `BCMPK10.konig_play`.

### Reading of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1)
* That Definitions 1, 10 and 18 and Section 4.1 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) are formalised in
  `BCMPK12/Games.lean` (as read in the items below).
* The class `G_alt(n)` and Question O1 are ours. The classes of Definitions 1 and 18 of
  [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) are on the binary tree `2^*`; the theorem is proved for every finite set of
  directions `D`, and the class `G_alt(n)` is the case `D = Bool` (`InGalt`). The theorem does not
  involve the number of states.
* Borelness of `W_3` is not used: the theorem holds for every set `W_3`.
* Definition 10 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) allows any initial position; the theorem holds for every
  initial position, and landings are read along histories from it, so `Hland σ A.init = {[]}`
  (`Hland_init`).
* "uses at most `c_{n,k}` memory states" (Remark 20 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), p. 15) is read as
  `BCMP.WinsWithMemoryBound`: a finite memory set `M` with `|M| ≤ c` and a winning strategy with
  memory `M`, with memory updates that read the edges of both players ("finite state transducers
  reading the edges in the game", [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), p. 9).
* A segment strategy outputs an edge from the end of the segment, as a strategy of Section 4.1 of
  [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) "outputs an edge that extends this path" (field `SegStrategy.move_src`); a
  family given only at the positions of Eve extends to a segment strategy
  (`segStrategy_of_partial`).

### Reading of Manthe's thesis
* That the segment game `Γ_y` (`WinsSeg`) has the shape of the internal game at `y` of the 3-external
  game of Definitions 3.4.5 and 3.4.7 of S. Manthe, *Decidability in Borel Monadic Logic*, with the
  target of the first priority-3 edge restricted to `T rep σ y`; that `memTau S rep` is the residual
  strategy of the proof of Proposition 3.4.6 of that thesis taken after `rep σ y`; that `sigmaStar τ`
  is the strategy of the sentence of p. 68 of that thesis after the proof of Proposition 3.4.6
  ("Eve wins the original game by simulating a run of the external game and following her strategy
  for the current internal game"), for the external strategy that picks `τ` at the landing, and that
  `sigmaStar_winning` proves that it wins with no winning external strategy assumed; that the choice
  `rep` uses the order of Definition 3.4.3(c) of that thesis; that `lnd h` is the component for
  priority 3 of the memory of Proposition 3.4.8 of that thesis (p. 69: "for each priority `p` the
  position of the last occurrence of `p`"), read as the target of the last edge of priority 3, and
  the initial position before the first one.
* Ours, as stated in the remark of Section 4 of the note: the segment games `Γ_y` with the target
  sets `T rep σ y`, the coherence count and the equality of Eve's memory with the least coherence
  (Theorems 4 and 5 of the note), and Proposition 6 of the note.

### Scope
* Theorem 4 of the note holds game by game. The next question is a computable bound `c(n)` on the
  least coherence over the games of `G_alt(n)` that Eve wins; by `questionO1_iff_coh` it is
  Question O1.
