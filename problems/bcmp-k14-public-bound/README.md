# Two memory states suffice for Eve in a class of three-priority games with a public filler bound

We prove a precise form, stated by us, of the memory question for the three-priority games of Bojańczyk, Casares, Manthe and Parys. Their game $`G_s`$ shows that Eve’s required memory can grow with the number of arena states. Their bound on Adam’s filler directions is determined by his state. We study a class in which the bound is a function of the visible tree node and show that Eve wins with two memory states. An explicit Borel game with one state per player shows that both memory states are needed. [Source paper, Proposition 41 and Lemma 42](https://arxiv.org/html/2611.10136v1#S5.SS3.SSS2) · [LICS 2026, LIPIcs 380, pp. 21:1–21:24, 9 July 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.21)

**Source versions.** Proposition 28 and Lemma 29 in the conference paper correspond to Proposition 41 and Lemma 42 in [arXiv:2611.10136v1](https://arxiv.org/abs/2611.10136v1) (6 November 2026). The authors explain on p. 4 that two memory states suffice for the original family. The arXiv revision changes the transitions and the number of states. Its game $`G_s`$ has $`2s+1`$ states per tree node in place of $`2s`$. The arXiv version also corrects the topological claim in Remark 25 and the proof of Proposition 26.

## Result

Fix $`s\ge 1`$ and ordered tree directions $`c_1,\ldots,c_{2s}`$. Eve owns the positions in one designated arena state. Priority 1 accepts every branch, priority 2 accepts none, and priority 3 accepts precisely the branches whose largest infinitely recurring direction has even index. Let $`\lambda(w)`$ be a level between 1 and $`s`$ determined by the visible node $`w`$.

At a reached Adam position, all edges have priority 1, and all edges that stay in Adam’s states use directions at most $`c_{2\lambda(w)}`$ and cannot raise $`\lambda`$. Every reached Eve position ends in a request direction $`c_{2j-1}`$ for some level $`j`$. At each such position she has an answer of priority 2 in direction $`c_{2j}`$ and one of priority 3 in direction $`c_1`$. Both return to Adam and set the level to $`j`$.

Every game satisfying these conditions has a winning strategy for Eve with two memory states. For every $`s\ge1`$, the explicit game $`H_s^{\mathrm{pub}}`$ has two arena states and requires exactly two memory states. Its public level is read from the last request-and-answer pair encoded in the node, with initial value $`s`$.

## How the proof works

- If the request level $`j`$ exceeds the bound before the request, the odd request direction cannot have been a filler. The visible node therefore records these requests. Eve alternates answers on them by reading their parity separately for each level.
- On all other requests Eve toggles a single shared bit. If bound-raising requests recur, the largest level occurring infinitely among them controls all later directions. Otherwise the bound eventually stabilizes if Eve continues moving, and recurring requests stay at that level. In either case both answer priorities recur and the largest direction recurring infinitely often is even. If Eve moves only finitely often, priority 1 wins.
- Against a strategy with one memory state in $`H_s^{\mathrm{pub}}`$, Adam can use only the two directions of level 1. If some subtree forces every level-1 answer to take priority 3, repeating requests wins on an odd branch. Otherwise Adam keeps reaching a node that elicits priority 2, so priority 2 recurs without priority 3.

## Formal verification

Lean proves the class-wide upper bound, membership and Borelness of $`H_s^{\mathrm{pub}}`$, and the lower bound for every $`s\ge1`$. The upper bound depends on the node-dependent filler bound and the prescribed answers. The research note credits the levelwise alternation in Proposition 41 and the lower-bound argument in Lemma 42 of the source.

[Two memory states are necessary and sufficient in the example](lean/BCMPK14/Main.lean#L20 "BCMPK14.main") · [Upper bound for the class](lean/BCMPK14/Upper.lean#L687 "BCMPK14.upper") · [Lower bound](lean/BCMPK14/Lower.lean#L88 "BCMPK14.lower")

[Guide](GUIDE.pdf) · [Research note](bcmp-k14-public-bound.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK14`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
