# A two-state prioritized Borel game with three priorities in which Eve needs two memory states

We prove, in a precise form stated by us, that a prioritized Borel game $`H_1`$ on the binary tree with two states, three priorities, $`W_1=2^\omega`$ and $`W_2=\emptyset`$ is won by Eve with two memory states and not with one. Bojańczyk, Casares, Manthe and Parys already state this two-versus-one result in [Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches, LICS 2026, LIPIcs 380, pp. 21:1–21:24, 9 July 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.21). In §5.3.2 their $`G_1`$ is $`H_1`$ up to names, the case $`s=1`$ of Proposition 28 and Lemma 29. We give a precise formulation and a Lean proof.

In [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1), p. 4, the authors explain that two memory states suffice for the original family. The revised Proposition 41 and Lemma 42 use games $`G_s`$ with $`2s+1`$ states per node in place of $`2s`$ and establish growing memory requirements with three priorities. Identifying the two Adam states of the revised $`G_1`$ gives the graph of $`H_1`$. This identification can introduce new histories. The revision also corrects Remark 25 and the proof of Proposition 26. Conjecture 19 asks whether every prioritized Borel game has a winner with finite memory bounded by a computable function of the numbers of states and priorities.

[Sven Manthe’s thesis](https://hdl.handle.net/20.500.11811/14650), §3.6.2, gives an analogous case at $`d=1`$. This comparison with the literature is outside the Lean proof.

The [companion study of the family](../bcmp-k7-hs-memory/) of 4 December 2026 proves `HsMemory` for every $`s\ge1`$. At $`s=1`$ its game agrees with $`H_1`$ on reachable positions after identifying the directions in `Bool` and `Fin 2`. Both give exactly two memory states for Eve. The companion’s filler edge at $`(w,p)`$ applies only where $`w`$ does not end in $`c_1`$, so it is unreachable.

## Result

A prioritized game is played on positions $`(w,q)`$, where $`w`$ is a node of the binary tree, a word over the directions $`c_1,c_2`$, and $`q`$ is a state from a finite set $`Q`$; each state belongs to Adam or to Eve. Every edge moves to a child $`wd`$ and carries a priority in $`\{1,\dots,k\}`$. For an infinite play, let $`i`$ be the largest priority occurring infinitely often; Eve wins when the branch of the play, the infinite sequence of directions, lies in $`W_i`$. A strategy of Eve with memory $`M`$ is an initial memory $`m_0\in M`$, an update $`\delta\colon M\times\text{edges}\to M`$ that reads the edges of both players, and a choice $`\sigma(m,v)`$ of an edge at each position $`v`$ of Eve; Eve wins with memory $`M`$ if some such strategy wins every play consistent with it.

The game $`H_1`$ has states $`q`$ (Adam) and $`p`$ (Eve) and starts at the root in state $`q`$. At every node $`w`$:

- from $`(w,q)`$ Adam emits priority $`1`$ and either moves to $`(wd,q)`$ for either direction $`d`$ (a filler) or moves to $`(wc_1,p)`$ (a request);
- from $`(w,p)`$ Eve either emits priority $`2`$ and moves to $`(wc_2,q)`$, or emits priority $`3`$ and moves to $`(wc_1,q)`$.

Its winning sets are $`W_1=2^\omega`$, $`W_2=\emptyset`$ and $`W_3=\{b: c_2 \text{ occurs infinitely often in } b\}`$.

**Theorem.** In the game $`H_1`$: (1) the sets $`W_1,W_2,W_3`$ are Borel; (2) Eve wins with memory $`\{0,1\}`$; (3) for every finite set $`M`$ with $`|M|\le1`$, Eve does not win with memory $`M`$.

Item (3) says that Eve has no memoryless winning strategy. The set $`W_3`$ is a countable intersection of countable unions of cylinders,

```math
W_3=\bigcap_{a}\bigcup_{m\ge a}\{b: b_m=c_2\},
```

and for two directions it is the condition of $`G_s`$ that the highest child direction occurring infinitely often is even. So $`H_1`$ lies in the class $`\mathcal G_{\mathrm{alt}}(2)`$ of prioritized Borel games on the binary tree with at most two states, three priorities, $`W_1=2^\omega`$ and $`W_2=\emptyset`$.

## How the proof works

- **Two states suffice.** Eve keeps a bit $`\ell`$, starting at $`0`$, flipped by each of her own moves and kept by Adam's. She answers with priority $`3`$ and direction $`c_1`$ when $`\ell=1`$, and with priority $`2`$ and direction $`c_2`$ when $`\ell=0`$. If she moves finitely often, the largest priority seen infinitely often is $`1`$ and $`W_1`$ is everything. Otherwise two consecutive moves of hers carry opposite bits, so both priority $`3`$ and direction $`c_2`$ recur, and the branch lies in $`W_3`$.
- **A memoryless Eve has one answer per node.** With $`|M|\le1`$ the memory never changes, so at a position $`(uc_1,p)`$ Eve's priority is a fixed label $`\mathrm{ans}(u)`$ of the node $`u`$.
- **Adam steers by a goal map.** For a map $`T`$ on nodes with $`a\preceq T(a)`$, Adam keeps a goal $`g`$, starting at $`T(\varepsilon)`$ and reset to $`T(a)`$ after each move of Eve to a node $`a`$; he follows the letters of $`g`$ by fillers and requests once he reaches it. Then Eve moves at arbitrarily late steps, and an invariant along the play keeps every request at a node that the goal map chose.
- **Case A.** If beyond some node $`w_1`$ every answer is priority $`3`$, Adam first steers to $`w_1`$ and then always requests. From then on every direction is $`c_1`$ while priority $`3`$ recurs, so the largest priority is $`3`$ and the branch is outside $`W_3`$.
- **Case B.** Otherwise every node $`a`$ has an extension $`T(a)`$ with $`\mathrm{ans}(T(a))\ne3`$. Adam requests only at such nodes, so Eve only ever emits priority $`2`$, which recurs; the largest priority is $`2`$, and $`W_2`$ is empty.

For example, against an Adam who requests at once at every node, the two-state strategy produces the edges with priorities $`1,2,1,3`$ repeated forever and the branch $`(c_1c_2c_1c_1)^\omega`$: the largest priority seen infinitely often is $`3`$, $`c_2`$ occurs infinitely often, and Eve wins.

## Formal verification

Lean proves the theorem in the form above: the three sets are Borel, Eve wins $`H_1`$ with memory `Fin 2`, and for every finite type $`M`$ with at most one element she does not win with memory $`M`$; it also proves that $`H_1`$ lies in $`\mathcal G_{\mathrm{alt}}(2)`$, the formula for $`W_3`$, its reading as the condition of $`G_s`$, and every lemma of the two directions. The definitions of arenas, strategies with memory and prioritized Borel games follow Definitions 1, 10 and 18 of [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) and are formalised in the project, with Conjecture 19 stated there as a proposition and not asserted. Cited from the source and outside Lean: the wording of Definitions 1 and 18 and of Conjecture 19, Proposition 41 with Lemma 42 and the games $`G_s`$, the sentence of its Section 5.2.2 on three priorities, Proposition 24 and Proposition 40 with its simulation on the binary tree. Our own sentence that the set $`W_1`$ of the games of Proposition 40 is not the set of all branches for $`k\ge2`$ directions is proved in Lean.

[Eve needs exactly two memory states in H₁](lean/BCMPK1/Main.lean#L15 "BCMPK1.main") · [The two-state strategy wins](lean/BCMPK1/Upper.lean#L113 "BCMPK1.h1_upper") · [No memoryless winning strategy](lean/BCMPK1/Lower.lean#L346 "BCMPK1.h1_lower") · [H₁ lies in the class with W₁ full and W₂ empty](lean/BCMPK1/Class.lean#L30 "BCMPK1.h1_inGalt")

[Guide](GUIDE.pdf) · [Research note](bcmp-k1-h1.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK1`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
