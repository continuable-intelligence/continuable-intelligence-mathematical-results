# Zaremba's conjecture with the constant five for the integers 2^(5K-n) 7^n

We prove, in a precise form that we state, the bound five of Zaremba's conjecture for one family of denominators: for every power of two $`K`$ and every $`0\le n\lt K`$ the integer $`2^{5K-n}\,7^n`$ is the denominator of a reduced fraction whose partial quotients are all at most $`5`$, and hence every power $`7^n`$, $`n\ge1`$, has a multiple $`2^m7^n`$ with $`4n\lt m\le9n`$ that is the denominator of such a fraction. Dubno states the strong conjecture, that every integer $`d\ge2`$ is the denominator of such a fraction, as a conjecture that remains unproven [Dubno, Amer. Math. Monthly 131 (2024), Section 1](https://arxiv.org/abs/2310.11279v1), and Hughes asks for the bound five for every $`7^n`$, $`n\ge1`$, simultaneously [Hughes, Edition 5, Section 6, Conjecture 5(3)](https://mathdiscoveries.org/results/zaremba-powers-of-7). We choose the mixed family in this note. The theorem says nothing about $`7^n`$ itself or about any denominator outside the family, and for $`n=0`$, the powers of two $`2^{5K}`$, it adds nothing to Niederreiter's theorem (as reported by Hughes and by Correia).

## Result

For $`0\lt a\lt q`$ let $`a/q=[0;a_1,\dots,a_r]`$ be the expansion produced by the Euclidean algorithm, so that $`a_r\ge2`$. Call $`q`$ $`A`$-Zaremba if some $`a`$ with $`0\le a\lt q`$ and $`\gcd(a,q)=1`$ has all $`a_i\le A`$. Zaremba's conjecture with the constant five, in the form stated by Dubno, says that every integer $`d\ge2`$ is $`5`$-Zaremba.

**Theorem.** Let $`k\ge0`$, $`K=2^k`$ and $`0\le n\lt K`$. Then

```math
2^{5K-n}\,7^n\quad\text{is }5\text{-Zaremba.}
```

**Corollary.** For every $`n\ge1`$ there is $`m`$ with $`4n\lt m\le9n`$ such that $`2^m7^n`$ is $`5`$-Zaremba; one can take $`m=5\cdot2^k-n`$ with $`k=\lfloor\log_2n\rfloor+1`$, since then $`2^{k-1}\le n\lt2^k`$.

The smallest members show the shape of the family. For $`k=n=0`$ the member is $`2^5=32`$, with $`\frac7{32}=[0;4,1,1,3]`$; for $`k=n=1`$ it is $`2^9\cdot7=3584`$, with $`\frac{785}{3584}=[0;4,1,1,3,3,4,1,1,3]`$. Every member is at least $`32`$. The predicate is a real constraint at the constant four: the fractions with denominator $`6`$ coprime to it are $`\frac16=[0;6]`$ and $`\frac56=[0;1,5]`$, so $`6`$ is not $`4`$-Zaremba.

**Powers of seven.** Hughes (Edition 5) proves the bound five when the largest odd divisor of $`n`$ is at most $`41`$ or $`n\in\{43,86\}`$, and Correia for $`7^{c\cdot2^j}`$ with $`c\in\{43,45\}`$; both texts are announced as not refereed. Komatsu (as reported by Hughes and by Shulga) proved the bound three for $`7^{c\cdot2^j}`$ with odd $`c\le11`$.

**Later reports on pure powers.** Both appeared after this note's release on 11 December 2026. Write $`n=c\,2^j`$, with $`c`$ positive and odd and $`j\ge0`$. For each digit bound, count distinct reduced fractions $`a/7^n`$ in $`(0,1)`$ whose canonical continued fraction has all partial quotients within the bound.

- [Ziheng Wang, Bounded continued fractions for powers of seven](https://hexagonmath.org/2612.03262v1) (Hexagon 2612.03262v1, 17 December 2026, Theorem 1) reports at least $`4\cdot2^j`$ such fractions for $`c\le73`$ at bound five, $`c\le53`$ at bound four and $`c\le39`$ at bound three. This unrefereed preprint reports Lean proofs.
- [SU-sakana, inazuma-7](https://github.com/SU-sakana/inazuma-7) (first commit 20 December 2026) [reports the same multiplicity](https://github.com/SU-sakana/inazuma-7/blob/330b49e69beae5956c8b8f1d455d4625b7de1f97/multiplicity.en.md) for $`c\le99`$, $`c\le59`$ and $`c\le41`$ at bounds five, four and three respectively. The authors [describe this computational claim](https://github.com/SU-sakana/inazuma-7/blob/330b49e69beae5956c8b8f1d455d4625b7de1f97/README.en.md) as unrefereed and without formal verification, and make no priority claim.

We have not independently checked either report. These ranges restrict the odd part of the exponent. Our theorem allows every positive exponent of seven by introducing a power of two into the denominator.

Zhang states that Zaremba conjectured the constant five and, in a preprint with no journal reference, announces the conjecture with a large absolute constant in place of five; this is a claim of that preprint [Zhang, arXiv:2605.02518v2, Theorem 1.2 and Remark 1.3](https://arxiv.org/abs/2605.02518v2). On the side of multiples, Moshchevitin and Shkredov show that every prime $`p`$ has a multiple $`q=O(p^C)`$ with a reduced fraction $`a/q`$ whose partial quotients are at most $`2`$.

The questions the theorem leaves open: whether $`7^n`$ is $`5`$-Zaremba for every $`n\ge1`$, as Hughes asks; whether some constant $`c\lt4`$ makes $`2^m7^n`$ $`5`$-Zaremba for some $`m\le cn`$, for every $`n\ge1`$; whether $`2^{6K-1-2n}\,7^n`$ is $`4`$-Zaremba for every power of two $`K`$ and every $`0\le n\lt K`$; and whether some constant $`C`$ makes $`2^m\,11^n`$ $`5`$-Zaremba for some $`m\le Cn`$.

## How the proof works

- **Words and matrices.** For a word $`w=(a_1,\dots,a_r)`$ of positive integers put $`M(w)=\prod_i\begin{pmatrix}a_i&1\\1&0\end{pmatrix}=\begin{pmatrix}q&b\\a&s\end{pmatrix}`$. The map $`M`$ is multiplicative, reversing the word transposes the matrix, and $`a`$ and $`q`$ are coprime. If $`a_r\ge2`$, then $`0\lt a\lt q`$ and the partial quotients of $`a/q`$ are the letters of $`w`$; so a word with letters at most $`5`$ and last letter at least $`2`$ makes its denominator $`5`$-Zaremba.
- **Folding.** For words $`u,v`$ and an integer $`x`$ put $`F(u,x,v)=M(u)\begin{pmatrix}x&-1\\1&0\end{pmatrix}M(v)^{\mathsf T}`$, whose denominator is $`xq_uq_v+b_uq_v-q_ub_v`$. When $`v`$ ends with $`k\in\{2,3,4\}`$, or with $`c,1`$ for $`c\in\{1,2,3\}`$, an identity such as $`\begin{pmatrix}x&-1\\1&0\end{pmatrix}\begin{pmatrix}k&1\\1&0\end{pmatrix}=\begin{pmatrix}x-1&1\\1&0\end{pmatrix}\begin{pmatrix}1&1\\1&0\end{pmatrix}\begin{pmatrix}k-1&1\\1&0\end{pmatrix}`$ shows that $`F(u,x,v)`$ is again the matrix of a word with letters at most $`5`$, for $`2\le x\le5`$, and for $`x=1`$ when $`u=v`$.
- **Pairs.** A pair for $`q`$ is two words $`w,v`$ with letters at most $`5`$ and determinant $`1`$, with the same denominator $`q`$, numerators $`a(v)=a(w)+\frac q2`$ and $`b(v)=b(w)\pm\frac q2`$, and prescribed shapes at both ends. One of the two words ends with a letter in $`\{2,3,4\}`$, so the denominator of a pair is $`5`$-Zaremba.
- **Two folds.** Folding each word of a pair with itself ($`x=1`$) gives a pair for $`q^2`$: the numerators of the folded words are $`qa_w+1`$ and $`qa_v+1`$, which differ by $`\frac12q^2`$. Folding the two words with each other, $`F(w,4,v)`$ and $`F(v,3,w)`$ (with $`4`$ and $`3`$ interchanged when the sign is $`-`$), gives a pair for $`\frac72q^2`$, because

```math
4q^2+b_wq-qb_v=\tfrac72q^2=3q^2+b_vq-qb_w
```

  when $`b_v=b_w+\frac q2`$; the folded words begin as $`w`$ and $`v`$ and end as the reversed $`v`$ and $`w`$, and the sign of the folded pair is reversed.
- **The base pair.** The words $`w=(4,1,1,3)`$ and $`v=(1,2,1,1,3,1)`$ have

```math
M(w)=\begin{pmatrix}32&9\\7&2\end{pmatrix},\qquad M(v)=\begin{pmatrix}32&25\\23&18\end{pmatrix},
```

  both of determinant $`1`$, with $`23=7+16`$ and $`25=9+16`$: a pair for $`32`$.
- **Induction on the binary digits of the exponent of seven.** For $`n'\lt2^{k+1}`$ write $`n'=2n`$ or $`n'=2n+1`$ with $`n\lt2^k`$, and let $`q=2^{5\cdot2^k-n}7^n`$. A zero digit gives $`2^{5\cdot2^{k+1}-n'}7^{n'}=q^2`$, a one digit gives $`2\cdot2^{5\cdot2^{k+1}-n'}7^{n'}=7q^2`$, and the two folds carry the pair from $`q`$ to the member of exponent $`n'`$. Starting from $`32`$ at $`k=0`$, this gives a pair, and so the theorem, for every $`k`$ and every $`n\lt2^k`$.

For example, the fold of the base pair at the factor $`\frac72`$ has the denominator $`4\cdot32^2+9\cdot32-32\cdot25=3584=2^9\cdot7`$, the member $`k=n=1`$, and the numerator $`4\cdot7\cdot32+2\cdot32-7\cdot25=785`$, and $`\frac{785}{3584}=[0;4,1,1,3,3,4,1,1,3]`$.

The fold of two fractions whose values differ by $`\frac12`$, and the word lemmas, are those of our note on the powers of ten, where the factor is $`\frac52`$; here the factor is $`\frac72`$. Hughes and Correia attribute the folding identity to Mendès France, and Dubno uses the folding lemma.

## Formal verification

Lean defines the partial quotients of $`a/q`$ by the Euclidean algorithm and proves the theorem literally: for all $`k`$ and all $`n\lt2^k`$ some $`a\lt2^{5\cdot2^k-n}7^n`$, coprime to it, has all partial quotients at most $`5`$. It also proves the corollary with $`4n\lt m\le9n`$, the lemmas on words and matrices, the entries of a fold, the folding identities, the two folds of a pair with the factors $`1`$ and $`\frac72`$, the base pair by the multiplication of its two matrices, the induction, the expansions of $`\frac7{32}`$ and $`\frac{785}{3584}`$, the lower bound $`32`$ for the members, and the facts that $`6`$ is not $`4`$-Zaremba and that $`1`$ is $`0`$-Zaremba. The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Cited from the literature and outside the Lean project: from Dubno, the definition of an $`A`$-Zaremba integer, the strong conjecture stated as unproven, his Corollary 4 (powers of $`2`$, $`3`$, $`5`$ and $`6`$ at five), his Algorithm 5 and Corollary 7 (powers of $`12`$ and $`18`$ at five); from Zhang, Conjecture 1.1 as he quotes it, the constant five attributed to Zaremba, and the claim of his preprint with a large absolute constant; from Shulga, the bound $`\mathrm{rad}(q)-1`$ for $`q`$ other than powers of $`2`$ and $`3`$ and the bound five for all $`2^n3^m`$; from Hughes, his Theorem 1, his Conjecture 5 and the bound six that Dubno's algorithm gives for $`d=7`$, and from Correia his Theorem 1 and Corollary 2, with the Lean repository of Hughes, whose README we read and which we did not build; and the abstract of Moshchevitin and Shkredov. Cited through other sources are Niederreiter's bounds for the powers of $`2`$, $`3`$ and $`5`$ and Komatsu's bound three, as reported by Hughes, Correia and Shulga; the folding identity of Mendès France, as reported by Hughes and Correia; the results of Bourgain and Kontorovich (constant $`50`$, density one) and of Huang (constant five, density one), as reported by Dubno and Zhang.

The multiplicities reported by [Wang, Hexagon 2612.03262v1](https://hexagonmath.org/2612.03262v1) and [SU-sakana, inazuma-7](https://github.com/SU-sakana/inazuma-7/blob/330b49e69beae5956c8b8f1d455d4625b7de1f97/multiplicity.en.md) are also external. Neither the preprint's reported Lean proofs nor the repository's numerical checks enter this project.

[Every integer 2^(5K−n)·7^n with K a power of two and n below K is the denominator of a reduced fraction with partial quotients at most 5](lean/ZarembaTwoSeven/Main.lean#L43 "ZarembaTwoSeven.main") · [Every 7^n with n ≥ 1 has such a multiple 2^m·7^n with 4n below m and m ≤ 9n](lean/ZarembaTwoSeven/Extras.lean#L13 "ZarembaTwoSeven.multiple_seven_pow") · [A pair for q gives a pair for every Q with 2Q = 7q²](lean/ZarembaTwoSeven/Pairs.lean#L138 "ZarembaTwoSeven.Pair.seven") · [The base pair for 32](lean/ZarembaTwoSeven/Base.lean#L12 "ZarembaTwoSeven.pair_32")

[Guide](GUIDE.pdf) · [Research note](zaremba-two-seven-family.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ZarembaTwoSeven`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
