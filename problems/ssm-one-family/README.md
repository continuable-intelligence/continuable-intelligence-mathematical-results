# One family of composition tasks for state space models of every depth

We answer the second sentence of the first open problem of Zubić, Li, Wang and Scaramuzza exactly as they posed it, in the reading "for every fixed depth": for a suitable number $`K(r)`$ of functions, the composition tasks $`T_r`$ on $`[r]`$ are one family on which every $`L`$-layer state space model with state dimension $`d`$ and precision $`p`$ that solves $`T_r`$ has $`(r-1)^2\le4L^2d^2p`$, while some $`L`$-layer model with $`d=2r`$ and one bit solves $`T_r`$, so $`d^2p`$ is of order $`r^2`$ and $`dp=2r=o(r^2)`$. The authors ask whether there is a family of tasks $`T_N`$ for which "$`d^2p`$ is the correct complexity measure in the base model", with $`d^2p=\Omega(f(N))`$ for every solving model, $`d^2p=O(f(N))`$ for some solving model and $`dp=o(f(N))`$ [Source paper, Discussion, open problem Q1](https://arxiv.org/abs/2604.14501v3). The constant $`1/(4L^2)`$ depends on the depth, the models are deterministic, and the index $`r`$ of the family is the size of the alphabet; the input of $`T_r`$ has length $`1+rK(r)`$, and $`K(r)`$ is given by an existence proof.

## Result

An $`L`$-layer model with state dimension $`d`$ is the one of Definition 1 of the source: $`y_{0,t}=\mathrm{emb}(x_t,t)\in\mathbb R^m`$ and, for $`1\le\ell\le L`$ and $`t\ge1`$,

```math
h_{\ell,t}=A_{\ell,t}h_{\ell,t-1}+B_{\ell,t}\,y_{\ell-1,t},\qquad y_{\ell,t}=\mathrm{out}_{\ell,t}(h_{\ell,t},y_{\ell-1,t}),
```

with $`h_{\ell,t}\in\mathbb R^d`$, a fixed initial state $`h_{\ell,0}`$, no bound on the width $`m`$, and matrices $`A_{\ell,t},B_{\ell,t}`$ that may depend on $`\ell`$, $`t`$, the input length and $`y_{\ell-1,t}`$. The composition task with $`K`$ functions on $`[r]=\{0,\dots,r-1\}`$ has the token $`a`$ at time $`1`$, then the tables of $`f_1,\dots,f_K`$, each in the order of its $`r`$ arguments, and the answer $`f_K(\cdots f_1(a)\cdots)`$. A model solves a task if one decoder, the same for all instances, recovers the answer from $`y_{L,t}`$ at the last time. A model has precision $`p`$ on a task if one set of at most $`2^p`$ reals contains all entries of the composed affine maps $`h\mapsto Mh+b`$ of every layer over every nonempty time interval, on every instance (arithmetic is exact); it has full precision $`p`$ if that set also contains all entries of the matrices $`B_{\ell,t}`$, all states and all layer outputs that occur.

**Theorem 1.** There is $`K:\mathbb N\to\mathbb N`$ such that the composition tasks $`T_r`$ with $`K(r)`$ functions on $`[r]`$ satisfy:

- (a) for all $`L,d,p\ge1`$, every $`L`$-layer model with state dimension $`d`$ and precision $`p`$ that solves $`T_r`$ has $`(r-1)^2\le4L^2d^2p`$;
- (b) for all $`L,r\ge1`$, some $`L`$-layer model with state dimension $`2r`$ and full precision $`1`$ solves $`T_r`$.

So, at every fixed depth $`L`$, $`f(r)=r^2`$ is the order of $`d^2p`$ on the family, and the model of (b) has $`dp=2r`$. The lower bound is a bound on the dimension itself:

**Theorem 2.** $`K`$ can be chosen so that, besides Theorem 1(b), for all $`L\ge1`$ and all $`d,p\ge0`$ every $`L`$-layer model with state dimension $`d`$ and precision $`p`$ that solves $`T_r`$ has

```math
r\le L(d+1)+1\qquad\text{or}\qquad r^2\lt (d^2+d)\,p .
```

Below the threshold $`(d^2+d)p\le r^2`$, which is our choice, extra precision does not help the model. Theorem 1(a) follows: the first alternative gives $`r-1\le2Ld`$, the second $`(r-1)^2\le r^2\lt (d^2+d)p\le2d^2p`$.

## How the proof works

- **From a model to a cascade (Lemma 3).** Write an affine map $`h\mapsto Mh+b`$ of $`\mathbb R^d`$ as the linear map $`(h,c)\mapsto(Mh+cb,c)`$ of $`E=\mathbb R^d\times\mathbb R`$, of dimension $`D=d+1`$. Fix the token $`a`$ and take the last table to be the identity; the remaining tables are letters, maps of $`[r]`$ to itself. Layer by layer, the composed map over a table depends only on the table and on the states of the lower layers before it. This is a cascade of $`L`$ layers whose products over intervals lie in a set of at most $`2^{(d^2+d)p}`$ linear maps, none of them $`0`$, and two words with the same final states of all layers get the same answer.
- **Two confused words (Lemma 4).** If $`LD+2\le r`$ and the products lie in a set of at most $`C`$ nonzero maps, then for all sufficiently long words there are two words that send $`a`$ to different points and end in the same states of all layers. The proof is an induction on $`L`$ that removes the first layer; for $`L=0`$ two constant letters serve.
- **Chunks of bounded rank (Lemma 5).** A descent on the pair $`(q,R)`$, from $`q=r-D`$ and $`R=1`$, finds $`r-D\lt q\le r`$, a rank $`R`$ and $`n`$ consecutive chunks, each followed by a free position, such that every word with at least $`q-1`$ values on the interval has a first-layer product of rank at least $`R`$, and on each chunk some word with $`q`$ values has rank at most $`R`$. The descent stops because rank cannot exceed $`D`$.
- **Segments that return (Lemma 6).** A *move* is a map of $`[q]`$ that sends one point to another and fixes the rest, or the identity; it is idempotent. Colour each free position by the products of the moves from it to the end of the block applied to the state reached so far; there are at most $`C^{q^2}`$ colours. Among $`N+1\ge C^{q^2}+1`$ positions two share a colour, and the injectivity of the chunk products on the relevant range shows that every move, repeated between these two positions, takes the first layer to the same state as the identity.
- **Moves generate (Lemma 7).** On a set $`X\subset[q]`$ that misses a point, every map $`X\to X`$ is the restriction of a product of moves of one fixed length: with the missing point as a buffer, three moves exchange two points, and moves onto representatives of classes produce any kernel.
- **The step.** On $`r-D`$ labels, groups of segments spell every map of the labels, and the first layer is in the same state at the end of every group. Layers $`2,\dots,L`$, read at the ends of the groups, form a cascade with $`L-1`$ layers over these maps, and $`(L-1)D+2\le r-D`$ lets the induction hypothesis produce the two words.
- **The choice of $`K`$.** $`K(r)`$ exceeds the lengths given by Lemma 4 plus one for all $`L,d\le r`$ with $`L(d+1)+2\le r`$ and all $`C\le2^{r^2}`$. If $`(d^2+d)p\le r^2`$ and $`r\ge L(d+1)+2`$, two instances with different answers have equal final outputs, so no model solves $`T_r`$; this is Theorem 2.
- **The construction (Theorem 1(b)).** One layer holds two registers $`u,v\in\mathbb R^r`$: $`u`$ is the indicator of the current pointer and $`v=0`$. At the entry $`y=f_i(x)`$ of a table the vector $`u_xe_y`$ is added to $`v`$; after the last entry of the table $`u`$ is replaced by $`v`$ and $`v`$ by $`0`$. The maps of all intervals send unit vectors to vectors with entries $`0`$ and $`1`$, so one bit suffices. The other layers copy their input.

For example, substituting $`r=3`$, $`a=0`$ and two tables, $`f_1=(2,0,1)`$ and $`f_2=(1,1,0)`$ (values at $`0,1,2`$), into the construction, which works for any number of functions, $`v`$ becomes $`e_2`$ at the first entry of $`f_1`$, $`u`$ becomes $`e_2`$ at its end, $`v`$ becomes $`e_0`$ at the last entry of $`f_2`$, and the final pointer $`f_2(f_1(0))=0`$ is read off $`u`$. For one layer, one dimension and one bit, Theorem 2 gives $`r\le3`$, while the construction for $`r=3`$ uses dimension $`6`$.

## Formal verification

Lean proves Theorems 1 and 2 and Lemmas 3 to 7 for all parameters, with the model, the task, precision and full precision defined as above, and the main theorem has exactly the type of Theorem 1. The definitions of the model and the construction machine are copied from the package "Function composition by multi-layer state space models" of the same authors. Outside Lean, the note discusses the literature: the earlier answers of that package, whose tasks depend on the depth or whose upper bound uses a depth that grows with the size; the complexity $`r-1`$ of the full transformation semigroup on $`r`$ points in the theory of Krohn and Rhodes, cited from the survey of Margolis, Rhodes and Schilling (the proof uses no semigroup theory); and the neighbouring results of Kambites on triangular representations over finite fields and of Shakerinava, Khavari, Ravanbakhsh and Chandar on diagonal models that track groups. No bound of this kind for state space models was found in a search of 24 November 2026. Randomised models are not considered.

[Main theorem: one family with both bounds at every depth](lean/SsmOneFamily/Main.lean#L22 "SsmOneFamily.main") · [Strong form: the dimension alone below the threshold](lean/SsmOneFamily/Main.lean#L14 "SsmOneFamily.strong_form") · [Two confused words in a cascade](lean/SsmOneFamily/Step.lean#L279 "SsmOneFamily.confused") · [The construction with dimension 2r and one bit](lean/SsmOneFamily/Upper.lean#L295 "SsmOneFamily.upper")

[Guide](GUIDE.pdf) · [Research note](ssm-one-family.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SsmOneFamily`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
