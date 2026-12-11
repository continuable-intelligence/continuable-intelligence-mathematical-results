# An explicit number of functions for the family of composition tasks

We answer the second sentence of the first open problem of Zubić, Li, Wang and Scaramuzza exactly as they posed it, in the reading "for every fixed depth", with a family whose size parameter is written down: for the number $`K(r)`$ of functions defined below by a recursion, the composition of $`K(r)`$ functions on $`[r]`$ forces $`(r-1)^2\le4L^2d^2p`$ on every $`L`$-layer state space model with state dimension $`d`$ and precision $`p`$ that solves it, some $`L`$-layer model with $`d=2r`$ and one bit solves it, and $`K(r)\le2^{(r+2)^{r+5}}`$. The question asks for tasks $`T_N`$ on which every solving model has $`d^2p=\Omega(f(N))`$ while some solving model has $`d^2p=O(f(N))`$ and $`dp=o(f(N))`$ [Source paper, Discussion, open problem Q1](https://arxiv.org/abs/2604.14501v3). An earlier note of the same authors proves the two bounds for some number $`K(r)`$ obtained by an existence argument; here the numbers of that argument are carried through, so the input length $`1+rK(r)`$ of each task is known.

## Result

The model is that of Definition 1 of the source: $`L`$ layers with states in $`\mathbb R^d`$, updated by $`h_{\ell,t}=A_{\ell,t}h_{\ell,t-1}+B_{\ell,t}y_{\ell-1,t}`$, where the matrices may depend on the layer, the time, the input length and the layer input, and the outputs $`y_{\ell,t}`$ are arbitrary functions of the state and the input. Precision $`p`$ means that the entries of the composed affine maps of all layers over all nonempty time intervals, on all instances, lie in one set of at most $`2^p`$ reals; full precision $`p`$ adds the entries of the input matrices, the states and the outputs. The composition task with $`K`$ functions on $`[r]=\{0,\dots,r-1\}`$ streams a point $`a`$ and then the tables of $`f_1,\dots,f_K`$; the answer is $`f_K(\cdots f_1(a)\cdots)`$, and solving means that one decoder reads it from the last output.

The numbers are defined with truncated subtraction. Put $`c_n(0)=0`$ and $`c_n(j+1)=n\,(c_n(j)+1)`$, and for $`D,C\ge1`$

```math
\ell_{D,C}(0,r)=1,\qquad \ell_{D,C}(L+1,r)=c_n(D)+1,\quad n=\ell_{D,C}(L,r-D)\,\bigl(4(r-D)+1\bigr)\max\bigl(1,C^{r^2}\bigr)+1,
```

```math
K(r)=1+\max\bigl\{\ell_{d+1,\,2^c}(L,r)\;:\;L\le r,\ d\le r,\ c\le r^2\bigr\}.
```

**Theorem 1.** (a) For all $`r`$ and all $`L,d,p\ge1`$, every $`L`$-layer model with state dimension $`d`$ and precision $`p`$ that solves the composition task with $`K(r)`$ functions on $`[r]`$ satisfies $`(r-1)^2\le4L^2d^2p`$. (b) For all $`L,r\ge1`$ some $`L`$-layer model with state dimension $`2r`$ and full precision $`1`$ solves it.

**Theorem 2.** $`K(r)\le2^{(r+2)^{r+5}}`$ for all $`r`$.

The bound is doubly exponential in $`r`$; the note makes no claim that $`K(r)`$ is small or optimal.

## How the numbers arise

- **Moves (Lemma 3).** A move of $`[q]`$ sends one point to another and fixes the rest, or is the identity. If $`X\subset[q]`$ has $`n`$ points and misses a point of $`[q]`$, every map $`X\to X`$ is the restriction of a product of exactly $`4n+1`$ moves: with the missing point as a buffer a transposition costs three moves, so a permutation that moves $`k`$ points costs at most $`3k\le3n`$; moving points onto the representatives of their classes costs at most $`n`$; identities fill the rest.
- **One layer removed.** The proof of the earlier note eliminates the first layer of a cascade of linear maps on $`\mathbb R^d\times\mathbb R`$, of dimension $`D=d+1`$. The interval of chunks it needs has length $`c_n(D)`$ with $`n`$ chunks. The remaining layers work on an alphabet smaller by $`D`$ and need $`\ell_{D,C}(L,r-D)`$ letters; each letter is spelled by $`4(r-D)+1`$ moves, and each move by a block of $`\max(1,C^{r^2})`$ free positions, where $`C\le2^{(d^2+d)p}`$ bounds the number of interval summaries. This is the recursion for $`\ell_{D,C}`$.
- **The choice of $`K`$.** The maximum over $`L\le r`$, $`d\le r`$ and $`c\le r^2`$ covers every case with $`(d^2+d)p\le r^2`$ and $`r\ge L(d+1)+2`$, and the added one is the last table, taken to be the identity. In the other cases the inequality (a) holds by the arithmetic of the earlier note. Part (b) is the two-register construction of the earlier note.
- **The closed bound.** By induction, $`c_n(j)+1\le(n+1)^j`$. Fix $`R`$; by induction on $`L`$, simultaneously for all $`r\le R`$, $`D\le R+1`$ and $`C\le2^{R^2}`$, one has $`\ell_{D,C}(L,r)\le2^{(R^4+R+4)(R+2)^{L+1}}`$. With $`r=R`$ and $`L\le R`$ this gives Theorem 2.

For $`r=1`$, substituting into the definition: $`r-D=0`$, so $`n=C^{1}+1\le3`$ for $`c\le1`$, and $`\ell_{D,C}(1,1)=c_n(D)+1`$ is largest at $`D=2`$, $`n=3`$, where $`c_3(2)=3\cdot(3+1)=12`$; hence $`K(1)=1+13=14`$, far below $`2^{3^6}`$.

## Formal verification

Lean proves Theorems 1 and 2 and Lemma 3; the number $`K`$ of the main theorem is the explicitly defined function of the note, not an existential witness. The elimination with explicit numbers, the recursion of the step and the closed bound are separate Lean theorems. The project contains copies of the modules of the package "One family of composition tasks for state space models of every depth" of the same authors, adapted to the explicit numbers; their model definitions come in turn from the package "Function composition by multi-layer state space models". The remark of the note, including that $`K(r)`$ is probably far from optimal, is outside Lean, and no lower bound on the number of functions that the elimination needs is claimed.

[Main theorem: both bounds with the explicit number of functions](lean/SsmOneFamilyExplicit/Main.lean#L19 "SsmOneFamilyExplicit.main") · [The closed bound on K(r)](lean/SsmOneFamilyExplicit/Bound.lean#L74 "SsmOneFamilyExplicit.main_bound") · [Every map of the labels in exactly 4n + 1 moves](lean/SsmOneFamilyExplicit/Moves.lean#L247 "SsmOneFamilyExplicit.Moves.exists_length") · [The bound on the recursion](lean/SsmOneFamilyExplicit/Bound.lean#L28 "SsmOneFamilyExplicit.depthLength_le")

[Guide](GUIDE.pdf) · [Research note](ssm-one-family-explicit.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SsmOneFamilyExplicit`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
