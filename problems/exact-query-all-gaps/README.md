# Toward the exact quantum query complexity of EXACT at every gap: laws of the recursion of Ambainis, Iraids and Nagaj, in Lean

Ambainis, Iraids and Nagaj study the symmetric function $`\mathrm{EXACT}^n_{k,l}`$, which is $`1`$ exactly when an $`n`$-bit input has $`k`$ or $`l`$ ones, and write $`d=l-k`$; their Conjecture 1 reads: "If $`d\ge2`$, then $`Q_E(\mathrm{EXACT}^n_{k,l})=\max\{n-k,l\}-1`$" [A. Ambainis, J. Iraids and D. Nagaj, arXiv:1608.02374v2](https://arxiv.org/abs/1608.02374v2). They prove it for $`d\in\{2,3\}`$, the lower bound for every $`d\ge1`$ and the upper bound $`\max\{n-k,l\}+1`$ for $`d\ge4`$; Yao and Ye prove the cases $`k=0`$ and $`(k,l)=(1,n-1)`$ [P. Yao and Z. Ye, arXiv:2303.10935v5](https://arxiv.org/abs/2303.10935v5). This package proves laws of the recursion of Ambainis, Iraids and Nagaj that reduce the column of every even gap $`d\ge4`$ to finitely many promise problems, and reduces the family $`k=2`$, $`l=n-2`$ to two rows. It states the conjecture for every gap as one Lean proposition; the case $`d=8`$, for all $`n`$ and $`k`$, proved in an earlier note of the same authors ([Exact quantum query complexity of EXACT with gap eight, for all n and k](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/exact-query-unbalance-eight)), is included with its Lean proof.

## Our contribution

Theorems proved here, each checked by the Lean kernel:

- **The envelope law (Proposition 9).** For every $`d\ge2`$ and $`m\ge2d^2`$, $`0\le\gamma\le2/(m-2+d^2)`$ implies $`\mathrm{next}(d,m,\gamma)\le2/(m+d^2)`$; a closed form for every $`d`$ of the envelope device of Ambainis, Iraids and Nagaj (Section 3.1 there). `ExactGapFamilyTwo.next_le_envelope`
- **The block law (Proposition 10).** One query over a block $`B`$ reduces the main routine $`U(d+2j,d+j-1)`$ to the promise problem $`\mathrm{Prom}(d,j,b)`$ under $`s_B\ne0`$; one block per size gives the whole column; an odd block is the main routine itself. `ExactGapFamilyTwo.U_of_baseYb`, `ExactGapFamilyTwo.column_of_prom`, `ExactGapFamilyTwo.prom_odd_iff`
- **No small blocks (Proposition 10(f)).** For $`d\ge1`$ and $`1\le b<2j`$, $`\mathrm{Prom}(d,j,b)`$ fails in the model of $`\mathrm{EXACT}^{d+2j}_{j,j+d}`$; a block size that serves every model has $`b\ge2j`$. `ExactGapFamilyTwo.not_promAll_lt`
- **The separatrix (Proposition 11).** For $`d\ge4`$ and $`d^2+4\le2m\le3d^2`$, $`\gamma\le(2(m-2)-d^2)/(m-2)^2`$ implies $`\mathrm{next}(d,m,\gamma)\le(2m-d^2)/m^2`$; the recursion is linear in $`Q`$ with $`\gamma=1-Q'/Q`$. `ExactGapFamilyTwo.riccati_step`, `ExactGapFamilyTwo.column_sep`, `ExactGapFamilyTwo.column_linear`
- **The exact tail (Proposition 12).** The chain from $`\gamma=0`$ at $`m_0>d`$ is $`Q=P(1-KS)`$ in closed form and stays below $`1`$ for ever if and only if $`KW\le2d`$; at $`m_0=d^2/2`$ this holds for every $`d\ge4`$, so for even $`d\ge4`$ the column follows from the promise problems on at most $`d^2/2`$ signs. `ExactGapFamilyTwo.tailQ_pos_iff`, `ExactGapFamilyTwo.tailQ_pos_onset`, `ExactGapFamilyTwo.column_onset`
- **The top step (Proposition 13).** For $`d\ge4`$, the base $`G(d)`$ gives $`U(d+4,d+1)`$. `ExactGapFamilyTwo.U_top_of_G`
- **The family $`k=2`$, $`l=n-2`$ (Theorem 14).** If two degree-two rows hold for every $`d\ge9`$, then $`Q_E(\mathrm{EXACT}^n_{2,n-2})=n-3`$ for every $`n\ge6`$; an exact dual certificate refutes the row $`\mathrm{ESD}_1(4;a)`$ at every $`a\ge0`$. `ExactGapFamilyTwo.statement_of_ESD_weight_one`, `ExactGapFamilyTwo.NoESD.not_baseESDAll_one_four`

The case $`d=8`$ for all $`n`$ and $`k`$ (Theorem 3) is proved in an earlier note of the same authors, [Exact quantum query complexity of EXACT with gap eight, for all n and k](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/tree/7ee92fce9b747dcb22562c5665475d63b4ad2e0e/problems/exact-query-unbalance-eight). Proved again here, with credit: the lower bound for every gap (Theorem 2; A. Ambainis, J. Iraids and D. Nagaj, arXiv:1608.02374v2, Theorem 5), their two recursive steps (Proposition 6; Lemmas 4 and 5 there), their gaps $`d\in\{2,3\}`$ at the level of the main routine (Theorem 8; Theorem 2 there), the case $`(k,l)=(1,n-1)`$ of P. Yao and Z. Ye (Theorem 7(b); arXiv:2303.10935v5, Theorem 2 with Lemma 2), and the semidefinite characterization of exact algorithms of H. Barnum, M. Saks and M. Szegedy, CCC 2003, in the form with an explicit algorithm of A. Montanaro, R. Jozsa and G. Mitchison, arXiv:1111.0475v2, Theorem 4 and Section 4.1 (Proposition 5).

## Result

Put $`j=\max\{k,n-l\}`$ and $`m=d+2j`$; then $`\max\{n-k,l\}-1=d+j-1`$, and after padding the question is whether $`m`$ signs have sum $`\pm d`$. $`U(m,T)`$ is the main routine and $`R(m,\gamma,T)`$ the subroutine of the recursion, with $`T`$ queries (Definition 4 of the note).

**Theorem 2 (lower bound for every gap).** If an algorithm with $`T`$ queries computes $`\mathrm{EXACT}^n_{k,k+d}`$ exactly, $`d\ge1`$, then $`T\ge n-k-1`$ and $`T\ge k+d-1`$.

**Theorem 3 (the gap eight, from the earlier note above).** For all $`n,k`$ with $`k+8\le n`$: $`Q_E(\mathrm{EXACT}^n_{k,k+8})=\max\{n-k,k+8\}-1`$.

**Proposition 5.** A solvable kernel $`\mathrm{Solv}(T,1)`$ gives an exact algorithm with $`T`$ queries; a dual chain of kernels bounds every solvable kernel from below.

**Proposition 6, Theorems 7 and 8.** The two recursive steps of Ambainis, Iraids and Nagaj; $`U(d,d-1)`$ for $`d\ge1`$ and $`U(d+2,d)`$ for $`d\ge2`$; $`U(d+2j,d+j-1)`$ for every $`j`$ at $`d=2`$ and at $`d=3`$.

**Propositions 9 to 13.** The envelope law for $`m\ge2d^2`$; the block law, which reduces the column of a gap to one promise problem per size, every odd block being the main routine itself, and no block of size $`b<2j`$ serving every model; the separatrix $`(2m-d^2)/m^2`$; the exact tail: the chain from $`\gamma=0`$ at $`m_0`$ is $`Q=P(1-KS)`$ in closed form, it stays below $`1`$ for ever if and only if $`KW\le2d`$, and this holds at $`m_0=d^2/2`$ for every $`d\ge4`$, so for even $`d\ge4`$ the whole column follows from the promise problems on at most $`d^2/2`$ signs; and the top step from one base $`G(d)`$ to $`U(d+4,d+1)`$.

**Theorem 14 (the family $`k=2`$, $`l=n-2`$).** Two degree-two rows for $`d\ge9`$ give $`Q_E(\mathrm{EXACT}^n_{2,n-2})=n-3`$ for every $`n\ge6`$; an exact dual certificate refutes the row $`\mathrm{ESD}_1(4;a)`$ at every weight $`a\ge0`$.

Of the two demands of the conjecture, the lower bound holds for every gap in the two halves of Theorem 2, and the matching algorithm is Theorem 3 at $`d=8`$; Section 5 of the note states, for the other gaps, the column statements from which the conjecture follows, each with its opening step.

## How the proof works

- **Lower bound.** After $`T`$ queries every amplitude is a polynomial of degree at most $`T`$; an alternating sum over the subsets of a set $`C`$ of variables kills every monomial of degree below $`|C|-1`$ and does not kill the amplitude of an accepting state, so $`T\ge|C|-1`$. Two choices of $`C`$, of sizes $`n-k`$ and $`l`$, give the two halves.
- **Kernels.** An algorithm is replaced by the Gram kernels of its states: one query splits a kernel into Gram parts $`M_i`$ and multiplies the part of index $`i`$ by $`x_iy_i`$. Two families of vectors with the same Gram matrix differ by a unitary, so a solvable kernel is an algorithm (Proposition 5).
- **The recursion.** One query in the uniform superposition over a set $`A`$ of $`m`$ signs splits the kernel into a sum part and pair parts; the pair parts are instances on $`m-2`$ signs, and the sum part is decided by the subroutine $`R`$ with the constant $`\mathrm{next}(d,m,\gamma)`$ (Proposition 6). The columns of Theorems 7 and 8 climb from explicit bases.
- **The gap eight.** Thirteen starting subroutines $`R(m,0,\frac m2+2)`$, $`m=8,\dots,32`$, are given by exact rational data; the recursion carries rational bounds to $`m=130`$ and the envelope $`2/(m+53)`$ beyond, which gives $`U(m,\frac m2+3)`$ for every even $`m\ge8`$; padding with $`|n-2k-8|`$ constant bits and Theorem 2 give Theorem 3.
- **Laws.** The envelope numerator is a polynomial in $`(t,u)`$ with $`24`$ nonnegative terms; the block law splits one query over a block $`B`$; the recursion is a Möbius map, whose linear form has the hypergeometric solution $`P`$ and, by reduction of order, the second solution $`PS`$; a telescoping identity and the bound $`1/x\le\frac14(\log(x+2)-\log(x-2))`$ settle the tail.

The exact rational data of the starting subroutines, of the bases behind Theorem 14 and of its dual certificate were located with floating-point semidefinite programs and completed exactly over the rationals; no floating-point number enters a proof.

## Formal verification

Lean proves every numbered statement of the note; the [formalization notes](lean/README.md) match each of them to its declarations. The three projects use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Definition 1 | Conjecture 1 for every gap `d ≥ 2` as one Lean proposition (`IsLeast` of the exact query counts) | [`Statement.lean:67`](lean/ExactQueryAllGaps/ExactQueryAllGaps/Statement.lean#L67 "ExactQueryAllGaps.Statement") `Statement` |
| Theorem 2 | every exact algorithm for `EXACT^n_{k,k+d}`, `d ≥ 1`, makes at least `n − k − 1` and at least `k + d − 1` queries | [`Lower.lean:204`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/Lower.lean#L204 "ExactGapFamilyTwo.lower_left") `lower_left`, [`Lower.lean:234`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/Lower.lean#L234 "ExactGapFamilyTwo.lower_right") `lower_right` |
| Theorem 3 | `Q_E(EXACT^n_{k,k+8}) = max{n − k, k + 8} − 1` for all `n, k` with `k + 8 ≤ n` | [`Main.lean:79`](lean/ExactUnbalanceEight/ExactUnbalanceEight/Main.lean#L79 "ExactUnbalanceEight.main") `main`, [`Statement.lean:50`](lean/ExactUnbalanceEight/ExactUnbalanceEight/Statement.lean#L50 "ExactUnbalanceEight.Statement") `Statement` |
| Proposition 5 | a solvable kernel `Solv(T, 1)` gives an exact algorithm with `T` queries; a dual chain bounds every solvable kernel | [`Realize.lean:223`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/Realize.lean#L223 "ExactGapFamilyTwo.computesExactly_of_solv") `computesExactly_of_solv`, [`NoESD.lean:659`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/NoESD.lean#L659 "ExactGapFamilyTwo.NoESD.le_pairK_of_dual_noesd") `NoESD.le_pairK_of_dual_noesd` |
| Proposition 6 | the two recursive steps of Ambainis, Iraids and Nagaj (their Lemmas 4 and 5) | [`Family.lean:94`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/Family.lean#L94 "ExactGapFamilyTwo.R_succ") `R_succ`, [`Family.lean:199`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/Family.lean#L199 "ExactGapFamilyTwo.U_succ") `U_succ` |
| Theorem 7 | `U(d, d − 1)` for `d ≥ 1` and `U(d + 2, d)` for `d ≥ 2` | [`Equality.lean:130`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/Equality.lean#L130 "ExactGapFamilyTwo.U_equality") `U_equality`, [`Odd.lean:357`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/Odd.lean#L357 "ExactGapFamilyTwo.U_minority_all") `U_minority_all` |
| Theorem 8 | the columns of the gaps two and three, every `j` | [`SmallTwo.lean:80`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/SmallTwo.lean#L80 "ExactGapFamilyTwo.U_column_two") `U_column_two`, [`SmallThree.lean:324`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/SmallThree.lean#L324 "ExactGapFamilyTwo.U_column_three") `U_column_three` |
| Proposition 9 | the envelope `γ ≤ 2/(m − 2 + d²)` passes to `next ≤ 2/(m + d²)` for `m ≥ 2d²` | [`EnvLaw.lean:43`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/EnvLaw.lean#L43 "ExactGapFamilyTwo.next_le_envelope") `next_le_envelope` |
| Proposition 10 | the block law; an odd block is the main routine; no block `b < 2j` serves every model; no `γ = 0` start at odd size in the family `k = 2` | [`LawBlock.lean:150`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/LawBlock.lean#L150 "ExactGapFamilyTwo.U_of_baseYb") `U_of_baseYb`, [`LawBlock.lean:207`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/LawBlock.lean#L207 "ExactGapFamilyTwo.column_of_prom") `column_of_prom`, [`LawBlock.lean:104`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/LawBlock.lean#L104 "ExactGapFamilyTwo.prom_odd_iff") `prom_odd_iff`, [`PromCube.lean:173`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/PromCube.lean#L173 "ExactGapFamilyTwo.not_promAll_lt") `not_promAll_lt`, [`LawBlock.lean:248`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/LawBlock.lean#L248 "ExactGapFamilyTwo.not_R_zero_odd") `not_R_zero_odd` |
| Proposition 11 | the separatrix `(2m − d²)/m²` and the linear form of the recursion | [`RiccatiStrip.lean:78`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/RiccatiStrip.lean#L78 "ExactGapFamilyTwo.riccati_step") `riccati_step`, [`RiccatiStrip.lean:217`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/RiccatiStrip.lean#L217 "ExactGapFamilyTwo.column_sep") `column_sep`, [`RiccatiLinear.lean:34`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/RiccatiLinear.lean#L34 "ExactGapFamilyTwo.next_mobius") `next_mobius`, [`RiccatiLinear.lean:125`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/RiccatiLinear.lean#L125 "ExactGapFamilyTwo.column_linear") `column_linear` |
| Proposition 12 | the exact tail of the chain from `γ = 0`: below `1` for ever iff `K W ≤ 2d`; true at `m₀ = d²/2` for `d ≥ 4`; the column from that window | [`TailExact.lean:255`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/TailExact.lean#L255 "ExactGapFamilyTwo.tailQ_pos_iff") `tailQ_pos_iff`, [`TailExact.lean:214`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/TailExact.lean#L214 "ExactGapFamilyTwo.tailQ_neg_of_gt") `tailQ_neg_of_gt`, [`TailExact.lean:396`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/TailExact.lean#L396 "ExactGapFamilyTwo.tailQ_pos_onset") `tailQ_pos_onset`, [`TailExact.lean:422`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/TailExact.lean#L422 "ExactGapFamilyTwo.column_onset") `column_onset` |
| Proposition 13 | the top step `G(d) ⇒ U(d + 4, d + 1)` | [`ReductionToBaseG.lean:233`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/ReductionToBaseG.lean#L233 "ExactGapFamilyTwo.U_top_of_G") `U_top_of_G` |
| Theorem 14 | the family `k = 2`, `l = n − 2` from two degree-two rows; the row `ESD_1(4)` fails at every weight | [`StatementWeightOne.lean:21`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/StatementWeightOne.lean#L21 "ExactGapFamilyTwo.statement_of_ESD_weight_one") `statement_of_ESD_weight_one`, [`NoESD.lean:810`](lean/ExactGapFamilyTwo/ExactGapFamilyTwo/NoESD.lean#L810 "ExactGapFamilyTwo.NoESD.not_baseESDAll_one_four") `NoESD.not_baseESDAll_one_four` |

Outside Lean, argued in the note: the reading of the query model of Ambainis, Iraids and Nagaj as the Lean definition `ComputesExactly` (Definition 1); the identification of $`U`$ and $`R`$ with their main routine and subroutine; the passage from the columns of Theorem 8 to the functions $`\mathrm{EXACT}^n_{k,k+d}`$ for $`d\in\{2,3\}`$, which is their Theorem 2; and the statements of Section 5. The lower bound of Theorem 2 is proved on the definitions of `ExactGapFamilyTwo`, identical up to the namespace with those of `ExactQueryAllGaps.Statement`.

Credits: the recursion and its two steps are those of A. Ambainis, J. Iraids and D. Nagaj, arXiv:1608.02374v2 (Lemmas 3 to 6, Theorems 2, 3 and 5); the invariant of Theorem 7(b) is that of P. Yao and Z. Ye, arXiv:2303.10935v5 (Lemma 2). Both papers were read; no third-party code is copied or adapted. Also cited: the Lean formalization of Yao and Ye in google-deepmind/formal-papers-2023, and the rational certificates for nine triples in doi:10.5281/zenodo.23509172; D. Deutsch, Proc. R. Soc. Lond. A 400 (1985), cited, not read, for the one-query algorithm that checks the definitions; H. Barnum, M. Saks and M. Szegedy, Proc. 18th IEEE CCC (2003), for the semidefinite characterization behind Proposition 5, read in the restatement of A. Montanaro, R. Jozsa and G. Mitchison, arXiv:1111.0475v2 (Theorem 4, Section 4.1).

[Guide](GUIDE.pdf) · [Research note](exact-query-all-gaps.pdf) · [Lean projects](lean/) · [Formalization notes](lean/README.md)

## Build

Each of the three Lean projects builds on its own with the pinned Lean 4.33.1 toolchain and dependency manifest. With Git and Elan installed, from this directory:

```sh
cd lean/ExactGapFamilyTwo
lake exe cache get
lake build
```

and the same in `lean/ExactQueryAllGaps` and `lean/ExactUnbalanceEight`. The default targets are `ExactQueryAllGaps`, `ExactGapFamilyTwo` and `ExactUnbalanceEight`.
