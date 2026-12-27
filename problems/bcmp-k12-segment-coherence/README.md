# The exact memory of three-priority games as segment coherence

We prove a precise form, stated by us, of the memory question posed by Bojańczyk, Casares, Manthe and Parys for three-priority Borel games. For their strategy model with three priorities, when the winning branch set for priority 1 is full and that for priority 2 is empty, we characterize Eve’s minimum memory game by game using the strategies played between successive priority-3 edges. The construction uses the internal and external games of Manthe’s dissertation and specifies the compatibility needed to compose the segments. [Source paper, §4.1 and Conjecture 19](https://arxiv.org/html/2611.10136v1#S4.SS1) · [Manthe’s dissertation, §3.4](https://hdl.handle.net/20.500.11811/14650). Published version: Mikołaj Bojańczyk, Antonio Casares, Sven Manthe and Paweł Parys, *Automata for MSO over Infinite Trees with Quantification over Borel Sets of Branches*, LICS 2026, LIPIcs volume 380, pp. 21:1–21:24, 9 July 2026, DOI [10.4230/LIPIcs.LICS.2026.21](https://doi.org/10.4230/LIPIcs.LICS.2026.21). The conference version numbers Proposition 28 and Lemma 29 where arXiv:2611.10136v1 numbers Proposition 41 and Lemma 42 and changes $`G_s`$ from $`2s`$ to $`2s+1`$ states per node; arXiv v1 also corrects Remark 25 and the proof of Proposition 26. References here to Proposition 41, Lemma 42, Remark 25 and Proposition 26 are to arXiv:2611.10136v1.

## Result

Take a tree arena with finitely many directions and states, any initial position, and any branch set $`W_3`$. A play is judged by the largest priority occurring infinitely often. Let $`\sigma`$ be a winning strategy. Its landings are the initial position and positions reached by a priority-3 edge along histories consistent with $`\sigma`$. At each landing $`y`$, choose a representative whose binary profile of priority-3 edge positions is lexicographically greatest. Define $`T(\sigma,y)`$ to be the possible next landings when continuing $`\sigma`$ from this representative.

A segment strategy wins at $`y`$ if every consistent path either takes a first priority-3 edge into $`T(\sigma,y)`$ or takes no priority-3 edge and only finitely many priority-2 edges. Composed play restarts the segment strategy at each landing. For each history of the composed strategy ending at $`u`$, take the residual of the segment strategy at that history’s landing and suffix. The number of distinct residuals of the segment strategy over those histories is its coherence at $`u`$.

For every $`c`$, Eve wins with at most $`c`$ memory states exactly when some winning $`\sigma`$ admits a segment strategy winning at all its landings and of coherence at most $`c`$ at every position. Thus the minimum memory equals the minimum of the maximum coherence, with infinity allowed. A tie example shows that the target sets can depend on the representative. The equivalence holds for every permitted choice.

## How the proof works

- A finite-memory winning strategy supplies each segment by taking its residual after the representative history. At a fixed position, equal memory states yield equal continuation strategies. Therefore the memory bound also bounds coherence.
- In the reverse direction, compose the segments by restarting at each priority-3 edge. If there are only finitely many, the last segment permits only finitely many further priority-2 edges, and priority 1 wins. If there are infinitely many, the lexicographically maximal representatives and Kőnig’s lemma supply a play of $`\sigma`$ on the same branch with infinitely many priority-3 edges.
- Two histories with equal segment residuals induce the same continuation of the composed strategy. Before the next priority-3 edge they agree by residual equality, and after it they restart at the same landing. The resulting residuals can be coded by at most $`c`$ memory states at each position.

## Formal verification

Lean proves the equivalence, its minimum-value form, composition, and dependence of the target sets on the chosen representatives. The theorem gives a game-by-game criterion. A computable uniform bound over games with a fixed number of states requires a uniform bound on their least coherence. Manthe’s internal game construction and the profile argument in the source’s Proposition 24 are credited in the research note. [Manthe, Definitions 3.4.3, 3.4.5 and 3.4.7](https://hdl.handle.net/20.500.11811/14650) · [Source paper, Proposition 24](https://arxiv.org/html/2611.10136v1#S5.SS2.SSS2)

[Exact memory characterization](lean/BCMPK12/Main.lean#L19 "BCMPK12.main") · [Equality of least values](lean/BCMPK12/Consequences.lean#L127 "BCMPK12.paperForm") · [Composition of winning segments](lean/BCMPK12/Composition.lean#L331 "BCMPK12.sigmaStar_winning")

[Guide](GUIDE.pdf) · [Research note](bcmp-k12-segment-coherence.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BCMPK12`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
