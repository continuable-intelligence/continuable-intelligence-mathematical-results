# Linear codes with distance five and covering radius three from three cubic curves

In his 1994 thesis *Covering codes* (Construction 4.28, Remark 4.29), Struik asked whether linear codes could match the parameters of his nonlinear family. For every even $`m\ge4`$ we construct a binary linear code of length $`2^m+2^{m-1}-2`$, redundancy $`3m-2`$, minimum distance $`5`$ and covering radius $`3`$. For even $`m\ge6`$ its parity-check columns are the nonzero points of three labelled cubic curves over $`\mathbb F_{2^{m-1}}`$. For $`m=4`$ we start with $`q=8`$ and take a quotient by the line spanned by a difference of two columns.

For odd $`m`$ the curves over $`\mathbb F_{2^m}`$ give two further code families. We also obtain maximal Sidon sets of size at most $`3\cdot2^{r/3}`$ in $`\mathbb F_2^r`$ for $`r\equiv3,4,5\pmod6`$, in the [setting of Redman, Rose and Walker, §3](https://arxiv.org/abs/2109.00292v3). These are sets in binary vector spaces. The curves give the bound in all these dimensions except $`r=4,5`$, which follow by counting pair sums.

## Result

All codes are binary. A code has minimum distance $`d`$ if the least weight of a nonzero word is $`d`$, and covering radius $`R`$ if every vector is within distance $`R`$ of the code and some vector is at distance exactly $`R`$.

**Theorem 1.** For every even $`m\ge4`$ there is a linear code of length $`2^m+2^{m-1}-2`$, redundancy $`3m-2`$, minimum distance $`5`$ and covering radius $`3`$.

**Theorem 2.** For every odd $`m\ge3`$ there is a linear code of length $`3\cdot2^m-3`$, redundancy $`3m`$, minimum distance $`5`$ and covering radius $`3`$.

**Theorem 3.** For every odd $`m\ge5`$ there is a linear code of length $`3\cdot2^m-1`$, redundancy $`3m+2`$, minimum distance $`5`$ and covering radius $`3`$.

**Theorem 4.** For $`r\equiv3,4,5\pmod6`$ there is a maximal Sidon set $`A`$ in $`\mathbb F_2^r`$ with $`|A|\le3\cdot2^{r/3}`$.

Theorem 2 has redundancy $`3`$ modulo $`6`$, one of the two classes ($`1`$ or $`3`$ modulo $`6`$) for which Etzion and Mounits asked for such codes with finite covering density; Theorem 3 answers no question found in the sources. The covering densities $`\beta(n)/2^r`$, with $`\beta(n)=\sum_{i\le3}\binom ni`$ the size of a ball of radius three, tend to $`9/4`$, $`9/2`$ and $`9/8`$. Every maximal Sidon set in a group of exponent two has $`|A|^3\ge|G|`$, so Theorem 4 has the right order $`2^{r/3}`$ in half of the residue classes; Redman, Rose and Walker proved an upper bound of order $`(r2^r)^{1/3}`$ for all $`r`$.

## The three curves

- **Construction.** Let $`F=\mathbb F_q`$ with $`q=2^k`$ and $`k`$ odd. Then $`q-1`$ is coprime to three, so cubing is bijective and $`t^2+t+1`$ has no root in $`F`$. With labels in $`L=\mathbb F_2^s`$, take the union $`A`$ of $`C_1=\{(l_1;x,0,x^3)\}`$, $`C_2=\{(l_2;0,y,y^3)\}`$ and $`C_3=\{(l_3;z,z,z^3)\}`$ in $`L\times F^3`$. For $`s=0`$ the labels are all zero. For $`s=1`$ use $`(0,0,1)`$ and for $`s=2`$ use $`(00,10,01)`$. Both labelled cases require $`q\gt2`$ for the covering argument.
- **Sidon property.** Four points of $`A`$ with sum zero have the same parameter sum on each curve, and the cubic coordinate forces the relation to be trivial; for four points on one curve this is $`(x+y)(x+z)(y+z)=0`$.
- **Every vector is a sum of three points.** A vector with label $`l_1+l_2+l_3`$ is a sum of one point from each curve because cubing is bijective. For the other labels we use an element of $`F`$ outside $`\{0,1\}`$ for sums on a single curve. For mixed sums the image of $`t\mapsto t^2+t`$ has index two and misses $`1`$, so one of two quadratic equations is solvable. This makes $`A`$ maximal, with $`3q-2`$, $`3q-1`$ or $`3q`$ elements for $`s=0,1,2`$, respectively.
- **Maximal Sidon sets.** Write $`r=3k+s`$ with $`k`$ odd and $`s\in\{0,1,2\}`$. The curves give $`|A|\le3q\le3\cdot2^{r/3}`$ for all such $`r`$ except $`4,5`$. In those dimensions take any maximal Sidon set, which exists by finiteness. Counting unordered pairs gives $`|A|(|A|-1)\le2^{r+1}`$, hence $`|A|\le6`$ for $`r=4`$ and $`|A|\le8`$ for $`r=5`$.
- **From Sidon sets to codes.** For even $`m\ge6`$ in Theorem 1 take $`k=m-1`$ and $`s=1`$. For Theorems 2 and 3 take $`k=m`$ and $`s=0,2`$, respectively. The $`n=|A|-1`$ nonzero points are the parity-check columns. No sum of one to four distinct columns vanishes, and five distinct columns sum to zero. Thus the minimum distance is $`5`$. Every syndrome is a sum of at most three columns, and $`(n+1)^2\lt2^r`$ rules out covering radius $`2`$ or less.
- **The case $`m=4`$.** With $`q=8`$ and $`s=2`$, sums of up to three of the $`23`$ nonzero points cover $`\mathbb F_2^{11}`$ exactly once because $`1+23+253+1771=2^{11}`$. For distinct columns $`a,b`$ take the quotient by the line spanned by $`a+b`$ and remove one of their two equal images. This gives $`22`$ columns in $`\mathbb F_2^{10}`$ and a code of distance $`5`$ and radius $`3`$.

## Formal verification

Lean proves the four theorems with codes as subspaces of $`(\mathbb Z/2)^n`$, mathlib's Hamming norm and distance, minimum distance and covering radius in their exact form (both bounds), and redundancy as $`n`$ minus the dimension. For Theorem 4, `odd_case` uses the curves and `small_case` handles dimensions $`4`$ and $`5`$ by counting. It also proves the lower bound $`|A|^3\ge|G|`$ for maximal Sidon sets, every lemma of the construction, the dictionary between Sidon sets and codes, the case of $`23`$ vectors in $`\mathbb F_2^{11}`$, the ball size and the limits of the covering densities. Struik's sentence and his note on the punctured Golay code, the question of Etzion and Mounits, the results of Redman, Rose and Walker, of Czerwinski and Pott on the dictionary, and of Davydov, Marcugini, Pambianco and Wu are cited and lie outside Lean; the codes of Etzion and Greenberg are cited, not read, through Etzion and Mounits.

[Struik's parameters, linear](lean/SmallMaximalSidon/Families.lean#L247 "SmallMaximalSidon.main_struik") · [Redundancy 3m](lean/SmallMaximalSidon/Families.lean#L174 "SmallMaximalSidon.main_three") · [Redundancy 3m + 2](lean/SmallMaximalSidon/Families.lean#L221 "SmallMaximalSidon.main_five") · [Small maximal Sidon sets](lean/SmallMaximalSidon/Main.lean#L161 "SmallMaximalSidon.main_sidon")

[Guide](GUIDE.pdf) · [Research note](small-maximal-sidon-sets.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SmallMaximalSidon`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
