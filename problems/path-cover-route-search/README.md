# A counted program for token sliding routes between k-path vertex covers of trees

We settle the case of D. A. Hoang's first question in which running time is measured in a declared cost model: one program, written as a Lean function that counts its own operations, decides for every $`k\ge2`$, every tree with $`n`$ vertices and any two vertex sets whether the second $`k`$-path vertex cover is reachable from the first by token slides, using at most $`14100(n+1)^9`$ ticks, and then returns a route of at most $`18n^3`$ slides. Hoang writes in Section 6 of his paper: "It remains open whether TS-sequences of polynomial length between reachable $`k`$-PVCs of trees can be found in polynomial time for every fixed $`k\geq 3`$." Lean checks the count of ticks; what one tick covers is a declared model stated in full, not a machine model. The problem comes from a list of open problems drawn from the research literature. [Source paper, §6](https://arxiv.org/abs/2610.31261v1)

## Result

Let $`k\ge2`$. A $`k`$-path vertex cover ($`k`$-PVC) of a graph is a set of vertices that meets every path on $`k`$ vertices; its vertices carry tokens. A slide replaces a $`k`$-PVC $`S`$ by a $`k`$-PVC $`S-u+v`$ along an edge $`uv`$ with $`u\in S`$, $`v\notin S`$; a route (a TS-sequence) is a list of slides $`(u_1,v_1),\dots,(u_m,v_m)`$ through $`k`$-PVCs, and $`Y`$ is reachable from $`X`$ if a route leads from $`X`$ to $`Y`$.

The program receives $`n`$, the adjacency table $`\mathrm{adj}`$ of a tree $`G`$ on $`\{0,\dots,n-1\}`$, the number $`k`$ and two lists $`X,Y`$ of vertices without repetitions, and returns a value together with its number of ticks.

**Theorem 1.** For every $`n`$, every tree $`G`$ on $`\{0,\dots,n-1\}`$ with table $`\mathrm{adj}`$, every $`k\ge2`$ and all lists $`X,Y`$ without repetitions:

1. the program uses at most $`14100\,(n+1)^9`$ ticks;
2. it returns an answer if and only if $`Y`$ is reachable from $`X`$;
3. every answer is a list of slides that is a route from $`X`$ to $`Y`$ of length at most $`18n^3`$.

The polynomial does not depend on $`k`$, which enters only as the number $`B=k-2`$ on the right of comparisons. If a list is not a $`k`$-PVC, there is no answer. One tick covers a primitive operation built from at most eight constructors, field reads, additions, truncated subtractions, maxima, Boolean connectives and one table look-up, or one comparison of two numbers or labels, with numbers of unit cost as in a word RAM. Lean does not impose this model: its content is the text of the program and of every program it calls, which is part of the formal statement.

## How the program works

- **Components and the thawing test.** For a set $`F`$ of occupied vertices, the covers of the tree are exactly the sets that cover every component of the tree without $`F`$. A token at $`r\in F`$ passes the test if the component $`D`$ of $`r`$ in the tree without $`F\setminus\{r\}`$, rooted at $`r`$, has a child and the vector of surpluses of tokens over the needs of these children is free, with needs, values $`\tau`$ and free vectors as in the companion work on the number of slides.
- **The thawing closure finds the rigid tokens.** Starting from $`F=S`$, the closure removes tokens that pass the test until it is stuck. On every component of the tree without the current $`F`$ the set is nonrigid, and at a stuck $`F`$ no slide can move a token of $`F`$. So a stuck $`F`$ is exactly the set of vertices occupied in every cover reachable from $`S`$.
- **Reachability.** $`Y`$ is reachable from $`X`$ exactly when the two closures stop at the same set $`F`$ and $`X`$ and $`Y`$ have the same number of tokens on every component of the tree without $`F`$. This is a criterion of the form of Hoang's characterization, proved again here in a form that a program can test.
- **Slides at every thawing step.** The program keeps every component in its canonical state. A thawing step makes the merged component canonical with at most $`9|D|^2`$ slides (a change of root, a normalization, a change of root back), so a whole closure emits at most $`9n^3`$ slides, and the answer is the slides for $`X`$ followed by the reversed slides for $`Y`$.
- **Counting.** Every counted program is proved to compute the uncounted function it mirrors, and its ticks are bounded by induction over its definition: for example $`200N^5`$ for testing one token, $`6500N^8`$ for one thawing step and $`14000N^9`$ for the search, with $`N=n+1`$.

For $`k=3`$ on the star with centre $`v`$ and leaves $`a,b,c`$, the set $`\{v\}`$ is stuck at once: the three leaves have need $`0`$ and $`\tau=1`$, and since $`1+1\gt k-2`$ no vector with at most one positive entry is admissible, so $`v`$ is rigid. From $`\{a,b\}`$ the token at $`a`$ passes the test (its child, the path $`v\,c`$, has need $`0`$ and $`\tau=2`$), then the token at $`b`$ passes (its child, the rest of the tree, has need $`1`$ and $`\tau=0`$), so the closure ends with no rigid token, and $`\{a,b\}`$ and $`\{b,c\}`$ are reachable from each other.

## Formal verification

Lean proves Theorem 1 as one proposition about the program, with the bound on ticks, the equivalence of an answer with reachability and the length bound $`18n^3`$ for every answer, together with the criterion for rigid tokens and reachability, the lemmas on components, soundness and completeness of the closure, the slides of one thawing step and of the loop, the agreement of the counted programs with the uncounted ones and every bound on ticks. A two-vertex instance with $`k=2`$ has a nonempty answer. Outside Lean lie the reading of the cost model, that the elementary steps of the program are at most a constant times its ticks plus one walk over the list of vertices, which becomes a theorem only for a language with a step semantics; Hoang's Theorems 1.1 and 1.2 and what his running times count; and what the note takes from his paper, namely that the criterion is that of his Section 3.3 and the scheme of the closure that of his procedure for rigid tokens in Section 4.4, with a different test and an output of slides here.

**Shared Lean code.** `RouteSearch` reuses the tree and slide proofs of the [cubic-distance study](../tree-slides-not-quadratic/) with renamed modules. The common code includes `Basic`, `FillC`, `PackedC`, `InvariantC`, `RootedC` and `RerootC`. `MainC` carries over the upper-bound proof from `TreeSlides/Upper`.

[The program: ticks, decision and routes](lean/RouteSearch/Main.lean#L12 "RouteSearch.main") · [Rigid tokens and reachability](lean/RouteSearch/Closure.lean#L340 "RouteSearch.RT.reach_iff") · [The thawing loop computes the rigid tokens](lean/RouteSearch/FindGraph.lean#L122 "RouteSearch.rigid_correct")

[Guide](GUIDE.pdf) · [Research note](path-cover-route-search.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `RouteSearch`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
