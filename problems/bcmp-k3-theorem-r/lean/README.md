# bcmp-k3-theorem-r

`BCMPK3.Statement := LemmaY1 ∧ TheoremR`: the phantom-drift reduction and the reduction theorem for prioritized games with three priorities in which `W1 = 2^ω` and `W2 = ∅` (labels `0, 1, 2` = priorities `1, 2, 3`), on a tree with finite directions `D` and finite states `Q`; `W3` is arbitrary and the initial position is arbitrary.

* `BCMPK3/Games.lean`: the game notions of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), Definitions 10 and 18, strategies with memory).
* `BCMPK3/Statement.lean`: transducers `Transducer` and `Transducer.run`; σ-histories `IsSigmaHistory`; `Hset`; profiles `prof`; the order `LexLt` and the key `histKey = (prof 2, prof 1)`; the representative `rep` (`Classical.epsilon` of a greatest element); the strategy `sigmaT` with memory `M`; `IsPhantomDrift`; `LemmaY1`, `TheoremR`, `Statement`.
* `BCMPK3/Sanity.lean`: `LexLt` unfolded; the choice of `σ_T` is independent of the value of `Classical.epsilon` (fallback edge without a greatest σ-history, `σ` on a greatest σ-history otherwise); no transducer over an empty memory; Theorem R at `c = 0`; a model of all hypotheses (`statement_witness`).

* `BCMPK3/Plays.lean`: play infrastructure (values occurring infinitely often, histories along plays, strategy profiles).
* `BCMPK3/Basic.lean`: the order key unfolded (`histKey_le_iff`); finiteness of `H_σ(v, m)` (`hset_finite`); along plays of `σ_T` the representative is a greatest σ-history (`rep_greatest_along`, `move_along`); Theorem R from Lemma Y.1 (`lemmaY1_imp_theoremR`).
* `BCMPK3/LexLimit.lean`: a lexicographically nondecreasing sequence in `{0,1}^ω` converges pointwise to a dominating limit (`lex_limit`), and its corollaries.
* `BCMPK3/Konig.lean`: Kőnig's lemma over σ-histories along prescribed directions with constrained labels (`konig_play`).
* `BCMPK3/Drift.lean`: monotonicity of both keys along a play (`prof2_mono`, `prof2_strict`, `prof1_mono`, `prof1_strict`), the case of infinitely many labels `2` (`y15_branch`), the case of infinitely many labels `1` without drift (`y17_false`), and `lemmaY1`.
* `BCMPK3/Main.lean`: `main : Statement`.
* `BCMPK3/Consequences.lean`: forms of the result used in the note, derived from `main`: Lemma Y.1 in the direct form (`lemmaY1_iff_loses`, `lemmaY1_loses`), phantom-drift plays are lost (`phantomDrift_not_won`), `σ_T` is winning iff it has no phantom-drift play (`sigmaT_winning_iff`), the class `G_alt(n)` (`InGalt`) and Theorem R on it (`theoremR_galt`), Question O1 stated and not asserted (`QuestionO1`) and its form given by Theorem R (`questionO1_iff`).

Lemma Y.1 is stated in contrapositive form ("not a phantom-drift play ⇒ Eve wins"), equivalent to "Eve loses ⇒ phantom-drift play".

## Build

From this directory, with the pinned toolchain and Mathlib of `lakefile.toml`:

```sh
lake exe cache get
lake build BCMPK3
```

## Formal scope

Encoding: the priorities `1, 2, 3` of the note are the labels `0, 1, 2 : Fin 3` (priority = label + 1), so `W_1`, `W_2`, `W_3` are
`G.W 0`, `G.W 1`, `G.W 2`, the note's `prof_3` is `prof 2` and its `prof_2` is `prof 1`. "Eve wins with at most `c` memory states" is
`BCMP.WinsWithMemoryBound G.toGame .eve c`; "Eve wins `π`" is `G.toGame.WonBy .eve π`; `π_{<n}` is `A.hist π n`, its end position `v_n`
is `A.endPos (A.hist π n)`, `m_n` is `T.run (A.hist π n)`, and `h_n` is `repAt σ T π n`. The order `f <_lex g` is `LexLt f g`, the key of
a history is `histKey`. `Statement := LemmaY1 ∧ TheoremR`.

| Note | Lean declarations |
| --- | --- |
| `thm:y1` (Lemma Y.1) | `BCMPK3.lemmaY1`, `BCMPK3.LemmaY1` |
| `cor:y1` | `BCMPK3.lemmaY1_iff_loses`, `BCMPK3.lemmaY1_loses`, `BCMPK3.LemmaY1Loses` |
| `lem:lost` | `BCMPK3.phantomDrift_not_won` |
| `cor:winning` | `BCMPK3.sigmaT_winning_iff` |
| `thm:r` (Theorem R) | `BCMPK3.lemmaY1_imp_theoremR`, `BCMPK3.TheoremR`, `BCMPK3.memChoose_congr`, `BCMPK3.main`, `BCMPK3.Statement` |
| `cor:galt` | `BCMPK3.theoremR_galt`, `BCMPK3.InGalt`, `BCMPK3.NoPhantomDrift` |
| `prop:o1` | `BCMPK3.questionO1_iff`, `BCMPK3.QuestionO1` |
| `lem:finite` | `BCMPK3.endPos_length`, `BCMPK3.edges_from_finite`, `BCMPK3.histories_finite`, `BCMPK3.hset_finite`, `BCMPK3.greatest_of_nonempty`, `BCMPK3.rep_isGreatestKey` |
| `lem:along` | `BCMPK3.rep_greatest_along`, `BCMPK3.move_along`, `BCMPK3.snoc_mem`, `BCMPK3.snoc_mem_along`, `BCMPK3.repAt_length`, `BCMPK3.repAt_dir`, `BCMPK3.endPos_node` |
| `lem:mono` | `BCMPK3.prof_le_snoc`, `BCMPK3.prof_lt_snoc`, `BCMPK3.key_le_along`, `BCMPK3.histKey_le_iff`, `BCMPK3.prof2_mono`, `BCMPK3.prof2_strict`, `BCMPK3.prof1_mono`, `BCMPK3.prof1_strict` |
| `lem:lex` | `BCMPK3.lex_stab`, `BCMPK3.lex_limit`, `BCMPK3.eventually_eq_of_finite_true`, `BCMPK3.infinite_true_of_frequently_lt`, `BCMPK3.eventually_const_of_finite_lt` |
| `lem:konig` | `BCMPK3.KGood`, `BCMPK3.isSigmaHistory_take`, `BCMPK3.kgood_take`, `BCMPK3.konig_play`, `exists_seq_forall_proj_of_forall_finite` |
| `lem:inf3` | `BCMPK3.kgood_rep`, `BCMPK3.y15_branch`, `BCMPK3.branch_congr` |
| `lem:inf2` | `BCMPK3.y17_false` |

The proof of `thm:y1` in the note is the case split of `BCMPK3.lemmaY1` on `BCMP.exists_unique_isMaxInfOften`. `lem:inf2` is stated in
Lean as its contrapositive: with finitely many strict increases of `prof 2 (repAt σ T π n)`, `y17_false` derives `False`.

Definitions of the note:

| Note | Lean declarations |
| --- | --- |
| `def:arena` (arena, edge, end position, history, play, prefix, branch) | `BCMP.Arena`, `BCMP.Arena.Edge`, `BCMP.Arena.Edge.target`, `BCMP.Arena.endPos`, `BCMP.Arena.IsHistory`, `BCMP.Arena.IsPlay`, `BCMP.Arena.hist`, `BCMP.Arena.branch` |
| `def:memory` (strategy, consistency, memory, prioritized game, winning) | `BCMP.Strategy`, `BCMP.Strategy.Consistent`, `BCMP.MemStrategy`, `BCMP.MemStrategy.memory`, `BCMP.MemStrategy.toStrategy`, `BCMP.PrioritizedGame`, `BCMP.PrioritizedGame.eveWins`, `BCMP.IsMaxInfOften`, `BCMP.Game.WonBy`, `BCMP.Game.IsWinning`, `BCMP.Game.Wins`, `BCMP.WinsWithMemory`, `BCMP.WinsWithMemoryBound` |
| `def:prof` (transducer, run, σ-history, `H_σ(v, m)`, profile, lexicographic order, key) | `BCMPK3.Transducer`, `BCMPK3.Transducer.run`, `BCMPK3.IsSigmaHistory`, `BCMPK3.Hset`, `BCMPK3.prof`, `BCMPK3.LexLt`, `BCMPK3.lexLt_iff`, `BCMPK3.histKey`, `BCMPK3.IsGreatestKey` |
| `def:sigmaT` (representative, `σ_T`, fallback edge, `h_n`, phantom-drift play) | `BCMPK3.rep`, `BCMPK3.fallbackEdge`, `BCMPK3.sigmaTChoose`, `BCMPK3.sigmaT`, `BCMPK3.sigmaTChoose_of_greatest`, `BCMPK3.sigmaTChoose_of_not_greatest`, `BCMPK3.repAt`, `BCMPK3.IsPhantomDrift` |

Some further facts:

| Note | Lean declarations |
| --- | --- |
| Section 1, Conjecture 19 (stated, not asserted) | `BCMP.Conjecture19` |
| Section 1, Question O1 (stated, not asserted) | `BCMPK3.QuestionO1` |
| Hypotheses of `Statement` hold together in a game with one state and one direction | `BCMPK3.statement_witness` |
| Theorem R at `c = 0`, both sides false | `BCMPK3.theoremR_zero`, `BCMPK3.transducer_isEmpty` |

## Outside the Lean project

**Source versions.** Proposition 28 and Lemma 29 in [LICS 2026, LIPIcs 380, pp. 21:1–21:24, 9 July 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.21) correspond to Proposition 41 and Lemma 42 in [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (6 November 2026). The authors explain on p. 4 that two memory states suffice for the original family. The arXiv revision changes the transitions and the number of states. Its game `G_s` has `2s+1` states per tree node in place of `2s`. We cite Proposition 26 in the arXiv version, which corrects its proof and the topological claim in Remark 25.

### Cited from the literature
* S. Manthe, Decidability in Borel Monadic Logic, Dissertation, Universität Bonn, 2026, quoted in the remark of Section 1: Definition
  3.4.3 (p. 67: the set `H(x)` of histories consistent with `σ_0`, the `p`-profile, item (c) the `p`-maximizing order), the proof of
  Proposition 3.4.1 (p. 67: the lexicographic order of the `≤_p`, higher priorities first, and the strategy that plays `σ_0(h)` for a
  minimal `h ∈ H(x)`, with the convergence of the chosen histories), Remark 3.4.4 (p. 68: Kőnig's lemma in place of the tie-break) and
  Remark 3.4.18 (p. 70: three priorities).
* Definition 18 (p. 14) and Conjecture 19 (p. 15) of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), quoted in Section 1; Definitions 1, 10 and 18 are formalised in
  `BCMPK3/Games.lean`, and Conjecture 19 is stated there as `BCMP.Conjecture19`.
* The remark of Section 1: the sentence of Section 5.2.2 (p. 19) on three priorities; the choice of a history with a lexicographically
  maximal profile and the replay of `σ` after it in the proof of Proposition 24 (pp. 17–19), with its monotone convergence of profiles and
  Kőnig's lemma; the `p`-profile and the worst history of the proof of Proposition 26 (pp. 20–21); the content of the ancillary Lean files
  of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) on Proposition 26 (replay after a selected worst history, a Kőnig argument over histories with prescribed
  profiles, profiles encoded as natural numbers).
* Kőnig's lemma for inverse systems of finite nonempty sets: Mathlib, `Mathlib/Order/KonigLemma.lean`,
  `exists_seq_forall_proj_of_forall_finite` (library use in `BCMPK3.konig_play`).

### Reading of the source
* That the mechanism of choosing a history and replaying the winning strategy after it is taken from Manthe's thesis and from
  [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1); ours are the restriction of the choice to histories with the same position and the same transducer state
  (`Hset`, `sigmaT`), the statements `LemmaY1` and `TheoremR`, and their proofs here.
* That the proof of Proposition 24 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) uses the same mechanism as the proof of Proposition 3.4.1 of Manthe's
  thesis (remark of Section 1).
* The Lean formalisation in the ancillary files of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) was read for the remark of Section 1 and to compare the notions of
  arena, play, strategy and memory; no code from it was copied.

### Argued in the note
* With the `p`-maximizing orders of Manthe's thesis for the priorities 3 and 2, the first two components of his order `≤'` are
  the comparison of histories by the key of `def:prof`, reversed (remark of Section 1).

### Scope
* Question O1 (a computable memory bound `c(n)` for Eve on `G_alt(n)`) is the next question; Proposition `prop:o1` gives its equivalent
  form in terms of phantom-drift plays, stated in Section 5 of the note.
