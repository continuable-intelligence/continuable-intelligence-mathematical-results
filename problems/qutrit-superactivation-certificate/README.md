# Exact positive coherent information of a qutrit PPT channel with the 50% erasure channel

We prove a precise form, stated by us, of the smallest known qutrit example of superactivation by Ozols, Smith and Smolin: for an explicit qutrit channel with four Kraus operators, built from a table of integers with sum $`381`$, whose Choi matrix equals its partial transpose, the coherent information of its tensor product with the $`50\%`$ erasure channel on $`\mathbb C^4`$ at an explicit input is at least $`3/2000`$ nats, and the private information of the qutrit channel at an explicit ensemble is at least $`3/1000`$ nats. The problem comes from a list of open problems drawn from the research literature, which asks for minimal channel pairs with strict superadditivity of coherent or private information. Ozols, Smith and Smolin construct bound entangled states with a private key from joint distributions, give numerical lower bounds on the key, and write that "our $`3\times3`$ state gives rise to a zero-capacity channel acting on a single qutrit that can be superactivated by a $`50\%`$ erasure channel with $`4`$-dimensional input, the smallest known example" [Source of the construction, Table II and the discussion](https://arxiv.org/abs/1305.0848v2). The construction is theirs; the integers, the input and the exact bound are ours, and nothing is claimed optimal. That both channels have zero quantum capacity is known from the literature ([Smith and Yard](https://arxiv.org/abs/0807.4935v2) and the references there) and is not part of the theorem.

## Result

Logarithms are natural, and the entropy of a positive matrix is $`-\sum\lambda\log\lambda`$ over its eigenvalues. A family $`(K_e)`$ with $`\sum K_e^*K_e=\mathbf 1`$ is a channel $`\rho\mapsto\sum K_e\rho K_e^*`$, with complementary map $`\rho\mapsto(\mathop{\mathrm{tr}}\nolimits K_e\rho K_f^*)_{e,f}`$. The coherent information of a channel $`N`$ at a unit vector $`\varphi\in X\otimes A`$ is $`S(N(\mathop{\mathrm{tr}}\nolimits _X\varphi))-S((\mathrm{id}_X\otimes N)(\varphi))`$; the private information at an ensemble is the Holevo quantity of the channel minus that of the complementary map. Let

```math
(P_{ab})=\begin{pmatrix}72&72&1\\36&36&6\\144&12&2\end{pmatrix},\qquad
(e(a,b))=\begin{pmatrix}0&1&3\\1&0&2\\3&2&0\end{pmatrix},
```

$`P_{b|a}=P_{ab}/\sum_{b'}P_{ab'}`$ and $`K_e|a\rangle=\sum_{b:\,e(a,b)=e}\sqrt{P_{b|a}}\,|b\rangle`$ for $`e=0,1,2,3`$. Let $`\mathcal E`$ be the erasure channel $`\rho\mapsto\frac12\rho\oplus\frac12\mathop{\mathrm{tr}}\nolimits \rho`$ on $`\mathbb C^4`$, with Kraus operators $`\sqrt{1/2}\,|{*}\rangle\langle i|`$ and $`\sqrt{1/2}\,(\mathbf 1\oplus0)`$, and let

```math
\varphi=\tfrac1{\sqrt{1143}}\bigl(\sqrt{435}\,|000\rangle+\sqrt{234}\,|111\rangle+\sqrt{316}\,|022\rangle+\sqrt{158}\,|123\rangle\bigr)\in\mathbb C^2\otimes\mathbb C^3\otimes\mathbb C^4 .
```

Let $`I_B`$ and $`I_E`$ be the mutual informations of the joint distributions with the tables $`\begin{pmatrix}504&240&7\\252&120&20\end{pmatrix}`$ and $`\begin{pmatrix}220&216&24&291\\110&108&30&144\end{pmatrix}`$ divided by $`1143`$.

**Theorem.** (1) $`(K_e)`$ is a channel; its Choi matrix is positive, equals its partial transpose and has rank $`4`$. (2) $`\mathcal E`$ is a channel, and the complementary map of its five Kraus operators is $`\mathcal E`$ itself. (3) $`\varphi`$ is a unit vector, and the coherent information of $`(K_e)\otimes\mathcal E`$ at $`\varphi`$, with reference $`\mathbb C^2`$, equals $`\frac12(I_B-I_E)\ge\frac3{2000}`$. (4) At the ensemble of the diagonal states $`(435,0,316)/751`$ and $`(0,234,158)/392`$ with probabilities $`751/1143`$ and $`392/1143`$, the private information of $`(K_e)`$ equals $`I_B-I_E\ge\frac3{1000}`$.

The quantum capacity is not defined in the theorem; the dimension is not claimed minimal.

## How the proof works

- **Labelled channels.** For a label map $`s(a,b)`$, injective in $`b`$ for each $`a`$ and in $`a`$ for each $`b`$, and conditional probabilities $`Q_{ab}`$, the operators $`K_e|a\rangle=\sum_{s(a,b)=e}\sqrt{Q_{ab}}|b\rangle`$ form a channel. The Choi matrix has the entry $`\sqrt{Q_{ab}Q_{a'b'}}`$ at $`(a,b),(a',b')`$ when the labels agree and $`0`$ otherwise; it equals its partial transpose when equal labels are closed under exchanging $`b,b'`$ and $`Q_{ab}Q_{a'b'}=Q_{ab'}Q_{a'b}`$. Here the three cross conditions are $`72\cdot36=72\cdot36`$, $`36\cdot2=6\cdot12`$ and $`72\cdot2=1\cdot144`$, and the rank is the number of labels, $`4`$.
- **Entropies from Gram matrices.** If $`W^*W`$ is diagonal with entries $`d_i`$, then $`S(WW^*)=-\sum d_i\log d_i`$, because $`WW^*`$ and $`W^*W`$ have the same nonzero eigenvalues. The outputs with and without the reference are $`WW^*`$ for matrices with orthogonal columns, labelled by the output symbol or the environment label and the erasure flag.
- **Two tables.** So the coherent information is $`\frac12[H(XE)+H(B)-H(E)-H(XB)]`$ for the joint distributions of the reference symbol $`X`$ with the output $`B`$ and with the label $`E`$; since both tables have row sums $`751`$ and $`392`$, this is $`\frac12(I_B-I_E)`$. For diagonal input states both the output and the complementary output are diagonal, which gives the private information $`I_B-I_E`$.
- **One integer inequality.** $`1143\,(I_B-I_E)\ge\log32`$ is equivalent to the inequality below between two natural numbers, whose bases are the cells and the column sums of the two tables. Then $`5\log2\gt 3.4657`$ and $`3.4657/1143\gt 0.003`$.

```math
32\cdot756^{756}360^{360}27^{27}220^{220}216^{216}24^{24}291^{291}110^{110}108^{108}30^{30}144^{144}
\le330^{330}324^{324}54^{54}435^{435}504^{504}240^{240}7^7252^{252}120^{120}20^{20}
```

The tables come from the input by substitution: the reference symbol $`0`$ carries the terms $`435\,|0\rangle`$ and $`316\,|2\rangle`$ of the qutrit, so its row of the first table is $`435\cdot(72,72,1)/145+316\cdot(144,12,2)/158=(504,240,7)`$, and the labels $`(0,1,3)`$ and $`(3,2,0)`$ of the rows $`a=0`$ and $`a=2`$ of $`P`$ sort the same six numbers into $`(220,216,24,291)`$.

## Formal verification

Lean proves all four parts of the theorem, with the channels as finite Kraus families, the Choi matrix, the partial transpose, the complementary map, the von Neumann entropy over the eigenvalues, the coherent information, the Holevo quantity, the private information and the Shannon mutual information of an integer table as definitions, and the statement has no hypotheses. The labelled-channel lemma, the Gram-matrix entropy lemma and both table reductions are proved, and the integer inequality is evaluated by the Lean kernel with natural numbers (`decide +kernel`), as one fixed inequality. Cited from the literature and not formalised: the construction of Ozols, Smith and Smolin and their numbers, the superactivation of Smith and Yard, and the zero quantum capacity of channels with a positive partial transpose and of symmetric channels such as the $`50\%`$ erasure channel.

[Qutrit channel, erasure channel and the exact bounds](lean/QutritSuperactivation/Main.lean#L215 "QutritSuperactivation.main") · [The integer inequality](lean/QutritSuperactivation/Numbers.lean#L36 "QutritSuperactivation.int_ineq") · [Coherent information as half a difference of mutual informations](lean/QutritSuperactivation/Main.lean#L135 "QutritSuperactivation.coherentInfo_eq") · [Choi matrix equal to its partial transpose for labelled channels](lean/QutritSuperactivation/Choi.lean#L50 "QutritSuperactivation.partialTranspose_choi_labelled")

[Guide](GUIDE.pdf) · [Research note](qutrit-superactivation-certificate.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `QutritSuperactivation`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
