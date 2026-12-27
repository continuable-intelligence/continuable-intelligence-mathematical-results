# The profile tower of a winning strategy: a Boolean combination of 2|Q|+2 F_sigma sets inside W_3

We prove, in a precise form stated by us, that in every prioritized game with three priorities on a tree with finitely many directions and finitely many states $`Q`$, every winning strategy $`\sigma`$ of Eve has a profile tower $`W_3'(\sigma)\subseteq W_3`$ that is a Boolean combination of $`2|Q|+2`$ $`F_\sigma`$ sets. Bojańczyk, Casares, Manthe and Parys conjecture that whenever Eve wins a prioritized Borel game, the winning sets can be replaced by smaller Boolean combinations of $`F_\sigma`$ sets of bounded complexity so that Eve still wins, and note that this implies their Conjecture 19; their Remark 25 builds such a set for two priorities and one state. The tower is the analogous set for three priorities, with one maximal profile per state; whether Eve still wins after $`W_3`$ is replaced by it is the question this result leads to. [Source paper: Section 5.2.1, Remark 25 and Conjecture 19](https://arxiv.org/abs/2611.10136v1) Published version: Mikołaj Bojańczyk, Antonio Casares, Sven Manthe and Paweł Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*, LICS 2026, LIPIcs volume 380, pp. 21:1–21:24, 9 July 2026, DOI [10.4230/LIPIcs.LICS.2026.21](https://doi.org/10.4230/LIPIcs.LICS.2026.21). The conference version numbers Proposition 28 and Lemma 29 where arXiv:2611.10136v1 numbers Proposition 41 and Lemma 42 and changes $`G_s`$ from $`2s`$ to $`2s+1`$ states per node; arXiv v1 also corrects Remark 25 and the proof of Proposition 26. References here to Proposition 41, Lemma 42, Remark 25 and Proposition 26 are to arXiv:2611.10136v1.

## Result

A prioritized game with three priorities is played on positions $`(w,q)`$ of a node $`w`$ of a tree with a finite set $`D`$ of directions and a state $`q\in Q`$; edges move to children and carry priorities $`1,2,3`$, and Eve wins a play when its branch lies in $`W_i`$ for the largest priority $`i`$ occurring infinitely often. Fix a strategy $`\sigma`$ of Eve.

- A **$`\sigma`$-history** is a history in which every edge of Eve is the one $`\sigma`$ chooses; $`(w,q)`$ is **$`\sigma`$-reachable** if some $`\sigma`$-history ends there. The **profile** $`\mathrm{prof}_3(h)`$ is the 0/1 sequence marking the edges of $`h`$ with priority $`3`$, and $`\lambda_q(w)`$ is the lexicographically greatest profile of a $`\sigma`$-history ending at $`(w,q)`$ (the constant $`0`$ if there is none).
- **Increases and decreases.** For a state $`q`$, a $`\sigma`$-reachable $`(w,q)`$ is an increase (decrease) for $`q`$ if $`\lambda_q`$ at $`w`$ is lexicographically larger (smaller) than at the previous prefix of $`w`$ at which $`q`$ is $`\sigma`$-reachable.
- **Witnesses.** The start is a witness, and a node is the next witness when every $`\sigma`$-history ending there has an edge of priority $`3`$ whose source has depth at least that of the previous witness on the same branch.
- **The tower.** With $`W_\sigma`$ the set of branches of the plays consistent with $`\sigma`$, and $`\mathrm{Inf}(N)`$, $`\mathrm{Fin}(N)`$ the branches passing infinitely or finitely many nodes of $`N`$,

```math
W_3'(\sigma)=W_\sigma\cap\Bigl(\mathrm{Inf}(\mathrm{Wit}_\sigma)\cup\bigcup_{q\in Q}\bigl(\mathrm{Fin}(\mathrm{decr}_q)\cap\mathrm{Inf}(\mathrm{incr}_q)\bigr)\Bigr).
```

A set is in $`\mathrm{Bool}_m`$ if membership in it is decided by the pattern of membership in $`m`$ fixed $`F_\sigma`$ sets, countable unions of closed sets.

**Theorem.** For every prioritized game with three priorities on a tree with finitely many directions and finitely many states $`Q`$, with any $`W_1,W_2,W_3`$ and any initial position, and every winning strategy $`\sigma`$ of Eve: $`W_3'(\sigma)\subseteq W_3`$ and $`W_3'(\sigma)\in\mathrm{Bool}_{2|Q|+2}`$.

**Replacing $`W_3`$.** If $`W_1`$ is all branches and $`W_2=\emptyset`$, the game with $`W_3`$ replaced by $`W_3'(\sigma)`$ has the same arena, $`W_1`$ full, $`W_2`$ empty and all three winning sets in $`\mathrm{Bool}_{2|Q|+2}`$; and, for any $`X\subseteq W_3`$, every strategy of Eve that wins the game with $`W_3`$ replaced by $`X`$ wins the original game, with the same memory.

## How the proof works

- **The count.** $`W_\sigma`$ is closed: a branch lies in it exactly when each of its prefixes ends a $`\sigma`$-history, by Kőnig's lemma. Every $`\mathrm{Fin}(N)`$ is $`F_\sigma`$, and $`\mathrm{Inf}(N)`$ is its complement. So the $`2|Q|+2`$ sets $`W_\sigma`$, $`\mathrm{Fin}(\mathrm{Wit}_\sigma)`$, $`\mathrm{Fin}(\mathrm{decr}_q)`$ and $`\mathrm{Fin}(\mathrm{incr}_q)`$ for $`q\in Q`$ decide membership in the tower.
- **Witness case.** Along a branch of $`W_\sigma`$ with infinitely many witnesses, every play of $`\sigma`$ on that branch sees priority $`3`$ between consecutive witnesses, so priority $`3`$ recurs; $`\sigma`$ wins the play, and the branch lies in $`W_3`$.
- **Tower case.** If for some $`q`$ the profiles $`\lambda_q`$ at the $`q`$-reachable prefixes decrease finitely often and increase infinitely often, they converge lexicographically to a limit with infinitely many $`1`$s. Kőnig's lemma over $`\sigma`$-histories gives a play of $`\sigma`$ along the same branch with priority $`3`$ exactly at those places; $`\sigma`$ wins it, so the branch lies in $`W_3`$.
- **Replacement.** A play won in the modified game is won in the original one, since only $`W_3`$ changes and $`X\subseteq W_3`$; the arena, and with it every strategy with memory, is the same.

In our reading, witness nodes, the maximal profile at a node, $`W_\sigma`$ and its closedness, and Kőnig's lemma along a branch are taken from the source (Propositions 23 and 24, and the Remark 25 corrected in arXiv:2611.10136v1) and from Manthe's thesis; the witness and tower cases carry the arguments (i) and (ii) of Remark 25 from two priorities and one state to three priorities, with priority $`3`$ in the role of priority $`2`$, and the count is the coloring count of Remark 25 taken per state. The tower with one maximal profile per state compared with the previous $`q`$-reachable prefix, the count $`2|Q|+2`$, and the statements are ours. With one state, increases and decreases are those from a node to its child on the branches of $`W_\sigma`$, as in Remark 25.

## Formal verification

Lean proves the theorem for every $`W_1,W_2,W_3`$, its form with $`W_1`$ full and $`W_2`$ empty, the one-state reading, the replacement statements with the same memory, and every lemma: finiteness of $`\sigma`$-histories, lexicographic limits, Kőnig's lemma over $`\sigma`$-histories (Kőnig's lemma for inverse systems from Mathlib), closedness of $`W_\sigma`$, the $`F_\sigma`$ count and the two cases. The question whether Eve still wins after the replacement is stated in Lean as a proposition and not asserted. Cited and outside Lean, all read in the originals: Definition 18, Conjecture 19 and two sentences of Section 5.2.1 of the source, including the step from winning sets in $`\mathrm{Bool}_m`$ to a memory bound depending on the numbers of priorities and sets; its Section 4.3, the proofs of Propositions 23 and 24, and Remark 25; Section A11 of its ancillary comparison of paper and formalization, which gives four $`F_\sigma`$ sets for one state; and Definition 3.4.3(c), the proof of Proposition 3.4.1 and Remark 3.4.4 of S. Manthe, *Decidability in Borel Monadic Logic* (Bonn, 2026). Our reading of the sources, outside Lean: what the proof takes from them, as said above, and the formal readings of their phrases (Boolean combinations of $`F_\sigma`$ sets, witness nodes, increases from a node to its child, the branches produced by $`\sigma`$).

[The tower lies in W₃ and is a Boolean combination of 2|Q| + 2 F_σ sets](lean/BCMPK6/Main.lean#L62 "BCMPK6.main") · [The same for every W₁ and W₂](lean/BCMPK6/Next.lean#L29 "BCMPK6.tower_general") · [Replacing W₃ by the tower keeps the class](lean/BCMPK6/Next.lean#L151 "BCMPK6.withW3_tower") · [A strategy winning the modified game wins the original one](lean/BCMPK6/Next.lean#L113 "BCMPK6.isWinning_of_withW3")

[Guide](GUIDE.pdf) · [Research note](bcmp-k6-profile-tower.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK6`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
