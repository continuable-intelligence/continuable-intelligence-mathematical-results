# Phantom drift: a reduction of Eve's memory in three-priority games with W_1 full and W_2 empty

We prove, in a precise form stated by us, that in every prioritized game with three priorities on a tree with finitely many directions and states, $`W_1`$ the set of all branches and $`W_2=\emptyset`$, Eve wins with at most $`c`$ memory states if and only if some winning strategy $`\sigma`$ and some transducer $`T`$ with at most $`c`$ states give a strategy $`\sigma_T`$ without phantom-drift plays. The class of such games with three priorities is where Bojańczyk, Casares, Manthe and Parys write that they have not succeeded in proving their Conjecture 19, a finite memory bound computable from the numbers of states and priorities. On the binary-tree games of this class the theorem turns the question of a computable bound into an equivalent question about phantom-drift plays; it does not decide Conjecture 19. [Source paper: Conjecture 19 and its status for three priorities](https://arxiv.org/abs/2611.10136v1) Published version: Mikołaj Bojańczyk, Antonio Casares, Sven Manthe and Paweł Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*, LICS 2026, LIPIcs volume 380, pp. 21:1–21:24, 9 July 2026, DOI [10.4230/LIPIcs.LICS.2026.21](https://doi.org/10.4230/LIPIcs.LICS.2026.21). The conference version numbers Proposition 28 and Lemma 29 where arXiv:2611.10136v1 numbers Proposition 41 and Lemma 42 and changes $`G_s`$ from $`2s`$ to $`2s+1`$ states per node; arXiv v1 also corrects Remark 25 and the proof of Proposition 26. References here to Proposition 41, Lemma 42, Remark 25 and Proposition 26 are to arXiv:2611.10136v1.

## Result

A prioritized game with three priorities is played on positions $`(w,q)`$ of a node $`w`$ of a tree with a finite set $`D`$ of directions and a state $`q`$ of a finite set $`Q`$; every edge moves to a child and carries a priority $`1`$, $`2`$ or $`3`$; Eve wins a play when its branch lies in $`W_i`$ for the largest priority $`i`$ occurring infinitely often. Here $`W_1=D^\omega`$ and $`W_2=\emptyset`$; $`W_3`$ is arbitrary, Borel or not. Let $`\sigma`$ be a strategy of Eve, with no bound on its memory.

- A **transducer** $`T=(M,m_0,\mathrm{upd})`$ reads edges; $`T(h)`$ is its state after the edges of $`h`$.
- A **$`\sigma`$-history** is a finite history whose every edge from a position of Eve is the one $`\sigma`$ chooses after the edges before it. $`H_\sigma(v,m)`$ is the set of $`\sigma`$-histories ending at the position $`v`$ with $`T(h)=m`$.
- The **profile** $`\mathrm{prof}_r(h)\in\{0,1\}^\omega`$ has bit $`i`$ equal to $`1`$ exactly when edge $`i`$ of $`h`$ has priority $`r`$. Profiles are compared lexicographically, and histories by the key $`(\mathrm{prof}_3(h),\mathrm{prof}_2(h))`$: first the priority-$`3`$ profile, then the priority-$`2`$ profile.
- The strategy **$`\sigma_T`$** has the memory of $`T`$: at memory $`m`$ and a position $`v`$ of Eve it plays what $`\sigma`$ plays after a fixed greatest element $`\mathrm{rep}(v,m)`$ of $`H_\sigma(v,m)`$.
- Along a play $`\pi`$ of $`\sigma_T`$ let $`h_n`$ be the representative at step $`n`$. The play is a **phantom-drift play** if priority $`2`$ occurs infinitely often, priority $`3`$ finitely often, and $`\mathrm{prof}_3(h_n)\lt _{\mathrm{lex}}\mathrm{prof}_3(h_{n+1})`$ for infinitely many $`n`$.

**Lemma Y.1.** If $`\sigma`$ is winning, $`T`$ is a transducer over any set and $`\pi`$ is a play consistent with $`\sigma_T`$ that is not a phantom-drift play, then Eve wins $`\pi`$. Equivalently, every play of $`\sigma_T`$ that Eve loses is a phantom-drift play.

**Theorem R.** For every $`c\in\mathbb N`$, Eve wins with at most $`c`$ memory states if and only if there are a winning strategy $`\sigma`$, a finite set $`M`$ with $`|M|\le c`$ and a transducer $`T`$ over $`M`$ such that no play consistent with $`\sigma_T`$ is a phantom-drift play.

Eve loses every phantom-drift play, since its largest recurring priority is $`2`$ and $`W_2=\emptyset`$. On the class $`\mathcal G_{\mathrm{alt}}(n)`$ of binary-tree games with at most $`n`$ states, Borel sets, $`W_1`$ full and $`W_2`$ empty, a computable bound $`c(n)`$ on Eve's memory exists if and only if every such game that Eve wins has a winning $`\sigma`$ and a transducer with at most $`c(n)`$ states whose $`\sigma_T`$ has no phantom-drift play.

## How the proof works

- **Finite choice.** Every element of $`H_\sigma(v,m)`$ has the length of the node of $`v`$ minus that of the start, and positions have finitely many edges, so $`H_\sigma(v,m)`$ is finite and has a greatest element when it is nonempty.
- **Along a play the representatives grow.** By induction, $`h_n\in H_\sigma(v_n,m_n)`$, the edge $`\pi_n`$ is what $`\sigma`$ plays after $`h_n`$, and $`h_n\pi_n\in H_\sigma(v_{n+1},m_{n+1})`$. Since $`h_{n+1}`$ is greatest there, $`\mathrm{prof}_3(h_n)\le_{\mathrm{lex}}\mathrm{prof}_3(h_{n+1})`$, strictly at a priority-$`3`$ step; when $`\mathrm{prof}_3`$ stays equal, $`\mathrm{prof}_2`$ does not decrease and increases strictly at a priority-$`2`$ step.
- **Lexicographic limits.** A nondecreasing sequence in $`\{0,1\}^\omega`$ converges prefix by prefix to a limit $`\alpha`$; infinitely many strict increases force infinitely many $`1`$s in $`\alpha`$, and finitely many make the sequence eventually constant.
- **Kőnig's lemma.** The prefixes of the representatives are $`\sigma`$-histories along the directions of $`\pi`$ with prescribed priorities; Kőnig's lemma for an inverse system of finite nonempty sets (from Mathlib) gives a play of $`\sigma`$ along the same branch with exactly those priorities.
- **Lemma Y.1.** If priority $`3`$ recurs, the limit of $`\mathrm{prof}_3(h_n)`$ has infinitely many $`1`$s, the Kőnig play of $`\sigma`$ has largest priority $`3`$, and since $`\sigma`$ wins, the common branch lies in $`W_3`$. If priority $`2`$ is the largest recurring one and $`\mathrm{prof}_3(h_n)`$ were eventually constant, the same argument on $`\mathrm{prof}_2`$ would give a play of $`\sigma`$ with largest priority $`2`$, lost since $`W_2=\emptyset`$; so $`\mathrm{prof}_3(h_n)`$ increases infinitely often, which is phantom drift.
- **Theorem R.** A winning strategy with memory $`M`$ gives $`\sigma`$ and $`T`$ over $`M`$ for which $`\sigma_T`$ plays as the strategy itself, so its plays are won and are not phantom-drift plays. Conversely, $`\sigma_T`$ has memory $`M`$ and, by Lemma Y.1, wins.

In our reading, the choice of a history with a lexicographically greatest profile and the replay of $`\sigma`$ after it are taken from Manthe's thesis (Definition 3.4.3 and the proof of Proposition 3.4.1) and from the proofs of Propositions 24 and 26 of arXiv:2611.10136v1 (where Proposition 26 is corrected), and the proof of Proposition 24 uses the same mechanism as that of Proposition 3.4.1. The restriction of the choice to the histories with the same position and the same transducer state, and the statements of Lemma Y.1 and Theorem R with their proofs, are ours. Manthe's Remark 3.4.18 says that there is no analogous approach to three priorities; by Lemma Y.1, every play that the replay of a winning strategy loses is a phantom-drift play.

## Formal verification

Lean proves Lemma Y.1 and Theorem R as stated, for every finite set of directions, every finite set of states, every initial position, every set $`W_3`$ and every transducer, together with every numbered lemma and corollary: the finiteness of $`H_\sigma(v,m)`$, the monotonicity of the representatives, the lexicographic limits, Kőnig's lemma over $`\sigma`$-histories, the loss of every phantom-drift play, the characterisation of winning $`\sigma_T`$, the corollary for $`\mathcal G_{\mathrm{alt}}(n)`$ and the equivalent form of the question of a computable bound, which is stated in Lean as a proposition and not asserted. Kőnig's lemma for inverse systems is used from Mathlib. Cited and outside Lean: Definition 18 and Conjecture 19 of the source, the sentence of its Section 5.2.2 on three priorities, the history-selection mechanism of its Propositions 24 and 26 and of its ancillary Lean files, and Definition 3.4.3, Proposition 3.4.1 and Remarks 3.4.4 and 3.4.18 of S. Manthe, *Decidability in Borel Monadic Logic* (Bonn, 2026), all read in the originals. Our reading of the sources, outside Lean: that the mechanism of choosing a history and replaying $`\sigma`$ after it is taken from Manthe's thesis and from the source, and that the proof of Proposition 24 uses the same mechanism as that of Proposition 3.4.1. Argued in the note, outside Lean: with the $`p`$-maximizing orders of Manthe's thesis for the priorities 3 and 2, the first two components of his order $`\le'`$ are the comparison of histories by the key $`(\mathrm{prof}_3,\mathrm{prof}_2)`$, reversed.

[Lemma Y.1 and Theorem R](lean/BCMPK3/Main.lean#L15 "BCMPK3.main") · [Every lost play of σ_T is a phantom-drift play](lean/BCMPK3/Drift.lean#L311 "BCMPK3.lemmaY1") · [σ_T wins iff it has no phantom-drift play](lean/BCMPK3/Consequences.lean#L69 "BCMPK3.sigmaT_winning_iff") · [The equivalent form of the computable bound on binary games](lean/BCMPK3/Consequences.lean#L117 "BCMPK3.questionO1_iff")

[Guide](GUIDE.pdf) · [Research note](bcmp-k3-theorem-r.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK3`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
