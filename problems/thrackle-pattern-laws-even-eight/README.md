# Laws of abstract thrackle patterns on the even figure-eight

A thrackle is a drawing of a graph in the plane in which every two edges meet exactly once, at a common end or at a proper
crossing. Conway conjectured, in the words of R. Fulek and J. Pach ([arXiv:1002.3904](https://arxiv.org/abs/1002.3904)), that
"every thrackle has at most as many edges as vertices". I. Filković ([arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1))
reduces the conjecture to abstract crossing patterns with two conditions (T) and (K), and asks in Section 5, item 2, whether
every figure-eight, dumbbell or theta graph without 4-cycles fails "to admit an abstract pattern satisfying (T) and (K)". We settle the case of dumbbells with two odd cycles.
In fact, for all odd $`p,q\ge3`$, any graph with vertex-disjoint cycles of lengths $`p`$ and $`q`$ admits no pattern
satisfying even (K2). Filković's Lemma 3.3 gives the parity law for drawings. Our proof works directly with abstract patterns.

For even figure-eights $`C_{2p}\vee C_{2q}`$, $`p,q\ge3`$, Filković asks for a uniform obstruction to patterns
satisfying (T) and (K) with the touching rotation ([second preprint](https://arxiv.org/abs/2612.39642v1), Section 5, question 3).
We reduce exclusion under (K) with this rotation to the no-block and no-switch laws. On the diagonal $`p=q`$ the two
laws together are equivalent to exclusion under (K) at **any** rotation. We also derive signed identities at the common
vertex, parity and rank laws along cuts, and obstructions to specific sign and order patterns on $`C_{10}\vee C_{10}`$.
The two laws in general and Conway's conjecture remain open here.

## Our contribution

Proved here, on Filković's question and toward the even figure-eights $`C_{2p}\vee C_{2q}`$, $`p,q\ge3`$ (numbering of the note):

- **Theorem 3(a)–(c) (parity laws for patterns).** From (K) alone, two vertex-disjoint cycles of lengths $`p,q\ge3`$ force the product $`p\cdot q`$ to be even, already under (K2) (the answered case: no dumbbell with two odd cycles admits a (K)-pattern, at every size); a figure-eight forces $`pq\equiv\beta_{1}+\beta_{2}`$; a theta graph with paths of lengths $`a,b\ge1`$, $`a+b\ge3`$, $`c\ge3`$, inside any graph, forces $`ab+bc+ca+[\rho=\rho_{0}]\equiv0`$. Neighbours: for drawings these are the laws of L. Lovász, J. Pach and M. Szegedy ([Discrete Comput. Geom. 18 (1997) 369–376](https://doi.org/10.1007/PL00009322), Lemmas 2.1(ii), 2.2, 2.3) and Filković's Lemma 3.3; for patterns, Filković's public Lean code for [arXiv:2612.39642v1](https://arxiv.org/abs/2612.39642v1) (GitHub trivial-si/ctc, 24 December 2026) proves the theta law on $`\Theta(a,b,c)`$ with $`a,b,c\ge2`$. Added here: abstract patterns for (a) and (b); in (c) a path of one edge and a theta graph inside any graph. `dumbbell_law`, `figureEight_law`, `theta_law`.
- **Theorem 1(b) (pull-back of (K)).** (K) pulls back along every embedding of graphs with directed edges. Neighbours: the invariance of (K) under relabelling (Filković, [arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1), Lemma 2.9) and, in his public Lean code, the pull-back of (K2) to the cycles of a theta graph and to the lobes of a touching figure-eight. `condK_comap`.
- **Theorem 2, the rank-parity congruence.** For every (K)-pattern on $`C_{n}`$, $`n\ge5`$, and independent edges $`a_{i},a_{j}`$ at distance $`d`$: $`\mathop{\mathrm{rank}}\nolimits_{a_i}(a_j)+\mathop{\mathrm{rank}}\nolimits_{a_j}(a_i)\equiv(d-1)(n-d-1)+n\pmod2`$. Neighbour: Filković observed it and verified it "across all 16 drawings of C6 and all 5088 drawings of C8" ([arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1), Section 5, item 3). `rankParity`.
- **Theorem 5 (the split).** For $`p,q\ge3`$ every (K)-pattern on $`C_{2p}\vee C_{2q}`$ has equal hub bits (for drawings this is Filković's Lemma 2.4 in [arXiv:2612.39642v1](https://arxiv.org/abs/2612.39642v1): "A thrackled figure-eight with two even lobes has touching rotation"), and the mirror negates both hub bits (Theorem 4, second part); "no (K)-pattern with the touching rotation, for all $`p,q\ge3`$" is equivalent to the no-block law together with the no-switch law; and these two laws imply Filković's question for all even figure-eights. `nb3_XF_iff`, `nb3_eightQuestion`.
- **Propositions 6–11.** Closed forms of (K2) on block tables: adjacent pairs at the hub switch, the hub reading, the place reading, alternating sums, vertex chords with two free bits, the twist at the hub. `hub_switch_first`, `hub_cf`, `piR_read`, `xfAlt_telescope`, `cplc_all`, `cplc_tau_eq`.
- **Theorems 12 and 14, Proposition 13 (signed laws along the second cycle).** The edge-sum law with an invariant height, the place law, the flip chain, the consistency law, and the transversal laws: the right side of (K2) on two vertices of $`B`$ is the same along every cut off the hub, and its left side vanishes when the cut changes sign at both vertices with opposite signs. They are integer laws of (K2), uniform in $`m,n`$, of the kind Filković's Section 5, item 3, names as needed beyond finite verification. `omg_edgeSum`, `omg_place`, `omg_flipChain`, `omg_consist`, `omg_transversal`, `omg_tvOdd`.
- **Proposition 15.** A block table on $`C_{6}\vee C_{6}`$ meets the place system, both flip chains and Theorem 14(b) and is no (K)-pattern, so these laws alone do not exclude block tables. `n3h_not_condK2`.
- **Proposition 16 (mixed pairs at the hub).** If a cut $`A_{x}`$ off the hub changes sign at $`b_{1}`$ and $`B_{1}`$ meets the leg at $`a_{0}`$ of a hub edge $`A_{j}`$, then $`A_{x}<_{B_{1}}A_{j}`$; the same at $`b_{n-1}`$. `hubMixed_succ`, `hubMixed_pred`.
- **Theorem 17 (symmetries and the gauge of the no-switch law).** Exchanging the two cycles carries the block law along one cycle to the block law along the other (that it keeps (K) is Filković's relabelling invariance, listed below). At every size, if no (K)-pattern with the touching rotation has a switch along $`B`$, then no (K)-pattern has one; so the no-switch law for all $`p,q\ge3`$ is equivalent to its half along $`B`$ with no hub condition. On the diagonal $`C_{2p}\vee C_{2p}`$ the no-switch law says that every (K)-pattern is a block table, and no (K)-pattern exists exactly when the no-switch law and the no-block law hold there. `block_swapPat`, `noSwitchA_of_rho0`, `nb3_NoSw3_iff_noSwA3`, `noSwDiag_iff_blockTable`, `noK_diag_iff`, `eightQuestion_diag`.
- **Theorem 18 (the turn law).** On every graph, under (K2): for a directed path $`e_{0}\to e_{1}\to e_{2}`$ of edges independent of $`r`$ with one sign against $`r`$, the crossing term of $`e_{0},e_{2}`$ is the turn of the order along $`r`$ at $`e_{1}`$. On $`C_{m}\vee C_{n}`$, $`n\ge4`$, a cut off the hub with one sign against every edge of $`B`$ forces signs $`\mathop{\mathrm{sgn}}\nolimits(B_{k-1},B_{k+1})`$ of both values. `turn_law_pos`, `turn_law_neg`, `eight_constWord_turn_signs`.
- **Theorem 19 (cups along a cut).** Under (K2), for all $`m,n\ge3`$ and every cut $`A_{x}`$ off the hub: the signed meetings of the legs of two cups of $`B`$ equal the right side of (K2); the number of pairs of cups whose chords interleave has the parity of the number of independent pairs of edges of $`C_{n}`$ (odd for $`n=10`$); the ranks of the two edges of a cup have the parity of the sign change plus these meetings; under the block law along $`B`$ the meetings do not depend on the cut. `cupLegs_rhs`, `cupCount_parity_all`, `cupCount_odd_ten`, `cup_rank_parity`, `cupLegs_cut_free`.
- **Theorem 20 (rank laws).** Under (K2) and the block law along $`A`$, the ranks of every edge of $`A`$, the hub edges included, along two adjacent cuts $`B_{l-1},B_{l}`$ off the hub add up to $`m`$ plus the sign change modulo 2, the residue of two consecutive edges is the same along every cut, and the potentials along all cuts are in closed form. Under (K2) and the block law along $`B`$, $`m\,n`$ modulo 2 is the product of two side bits at the hub; on an eight with $`m`$ or $`n`$ even, a cut $`B_{s}`$, $`2\le s\le n-3`$, that crosses $`A_{m-1}`$ and $`A_{0}`$ with one sign sees $`B_{0}`$ and $`B_{n-1}`$ on one side of its block. `rank_shift`, `cutRes_cut_free`, `cutPot_closed`, `hubRank_parity_swap`, `hubRank_even_swap`.
- **Proposition 21 (explicit classes on $`C_{10}`$ and $`C_{10}\vee C_{10}`$).** A (K)-pattern on $`C_{10}`$ with the orders of Conway's doubling of the pentagram has its signs or all of them negated. On $`C_{10}\vee C_{10}`$ no pattern with (K2) has a cut off the hub with one sign against $`B`$ and the distance-two signs of that doubling on $`B`$; none has alternating signs and the index order of $`A`$ along an edge of $`B`$ off the hub; none has alternating signs and a fixed order of $`B`$ along an edge of $`A`$ off the hub. Neighbours: $`C_{10}\vee C_{10}`$ admits no thrackle by Filković's computer-assisted Theorem 1.1(b) of [arXiv:2612.39642v1](https://arxiv.org/abs/2612.39642v1), with certificates on patterns with the touching rotation, and by B. Daley's unrefereed manuscript (GitHub brian-egra/conway-thrackle-50-41, 2 December 2026) for drawings; here the named classes are excluded by (K2) alone, at any rotation. `sgn_P10_or_neg`, `column_p10_no_carrier`, `columnB_no_carrier`, `tableCut_no_carrier`.
- **Proposition 22 (the vertex potential).** On every graph, (K2) implies that the vertex potential, the two (K2) terms of an edge at one vertex plus the arc bit of its leg end, is the same for all edges at that vertex. At the hub of $`C_{m}\vee C_{n}`$, against the pair $`(A_{y-1},A_{y})`$ at an interior vertex $`a_{y}`$ and under the block law along $`A`$, the potential of a hub edge of $`A`$ is a closed form in the place bits $`\Pi(y-1,x)`$, $`\Pi(y,x)`$ and the place of the block of $`B`$ along the cut: for each interior $`y`$ one equation. `vtxPot_eq`, `hubSame_eq`, `hubSame_block`.

## State of the question

Write $`n=\lvert V\rvert`$ and $`m=\lvert E\rvert`$. Y. Xu obtained $`m\le1.393(n-1)`$ (Appl. Math. Comput. 389
(2021) 125573). The following bounds are reported in unrefereed work from 2026.

- 13 October — T. Scoppetto, [arXiv:2610.17508](https://arxiv.org/abs/2610.17508), Theorem 1.1, $`m\le18(n-1)/13`$ for $`n\ge4`$.
- 22 October, revised 4 November — D. G. Simon, [arXiv:2610.31589](https://arxiv.org/abs/2610.31589), $`m\le\lfloor4(n-1)/3\rfloor`$ for $`n\ge4`$.
- 1 December — I. Filković, [arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1), Theorems 1.1 and 1.2, computer-assisted verification through 16 vertices and $`m\le\lfloor5(n-1)/4\rfloor`$ for $`n\ge5`$. For bipartite graphs the bound is $`\lfloor5(n-2)/4\rfloor`$ for $`n\ge10`$.
- 4 December — X. Song, [arXiv:2612.06932](https://arxiv.org/abs/2612.06932), $`m\le\lfloor(87n-90)/70\rfloor`$ for $`n\ge6`$.
- 17 December — A. Houlberg, [Zenodo](https://doi.org/10.5281/zenodo.25348903), $`24m\le29n-30`$ for $`n\ge6`$.
- 23 December — I. Filković, [arXiv:2612.39642v1](https://arxiv.org/abs/2612.39642v1), Theorem 1.2, computer-assisted bound $`m\le\lfloor6(n-1)/5\rfloor`$ for $`n\ge6`$.

Simon also credits M. Tóth for the bound $`18/13`$ obtained independently by Scoppetto, and [T. S. Tomar](https://doi.org/10.5281/zenodo.23549048) for a contemporaneous $`4/3`$ bound.

Theorem 1.1(b) of Filković’s second preprint excludes every $`C_s\vee C_t`$ with even $`s,t\ge6`$, $`s+t\le22`$, from thrackles.
This includes all eight such figure-eights on 17, 19 and 21 vertices. The certificates use (T) and (K) with the touching rotation.
Proposition 21(b)–(d) below excludes specific classes on $`C_{10}\vee C_{10}`$ using only (K2), without a rotation hypothesis.

## Known results re-proved in Lean

These statements of the note were proved earlier; the package gives independent proofs checked by the Lean kernel.

- **Theorem 1(a).** A thrackle restricts to a thrackle of every subgraph: "if G has this property, then any subgraph of G does" (R. Fulek and J. Pach, [arXiv:1002.3904](https://arxiv.org/abs/1002.3904), Section 1). `restrict`.
- **Theorem 1(c).** A finite graph with $`\lvert E\rvert>\lvert V\rvert`$ contains two vertex-disjoint cycles, a figure-eight or a theta graph: the structure lemma in the proof of Filković's Lemma 3.1 ([arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1)). `bicyclic_of_card`.
- **Theorem 2, first sentence.** The pattern of a thrackled $`C_n`$, $`n\ge5`$, without triple points satisfies (K): the case of cycles of Filković's Proposition 2.7, "The crossing pattern of every thrackle satisfies (T) and (K)." `O6cyc`.
- **Theorem 3(d).** (K2) excludes every graph with a 4-cycle: Filković, [arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1), Section 2.3, for $`C_4`$, and his public Lean code for [arXiv:2612.39642v1](https://arxiv.org/abs/2612.39642v1) for every graph with a 4-cycle. `no_four_cycle`.
- **Theorem 4, first part (the mirror law).** Negating every sign and reversing every rotation keeps (K): Filković, [arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1), Lemma 2.9(b), and [arXiv:2612.39642v1](https://arxiv.org/abs/2612.39642v1), Lemma 2.7. `jmir_condK`.
- **Theorem 17(a), first sentence.** Exchanging the two cycles of the figure-eight keeps (K): an isomorphism, under which (K) is invariant by Filković's Lemma 2.9 ("The conditions do not depend on the names of the vertices and edges"). `condK_swapPat`.

## Result

The numbering is that of the [research note](thrackle-pattern-laws-even-eight.pdf).

- **Theorem 1.** A thrackle restricts to subgraphs; (K) pulls back along embeddings; a finite graph with $`\lvert E\rvert>\lvert V\rvert`$ contains two vertex-disjoint cycles, two cycles with one common vertex, or a theta graph.
- **Theorem 2.** For $`n\ge5`$, the pattern of a thrackled $`C_n`$ without triple points satisfies (K), and $`\mathop{\mathrm{rank}}\nolimits_{a_i}(a_j)+\mathop{\mathrm{rank}}\nolimits_{a_j}(a_i)\equiv(d-1)(n-d-1)+n \pmod 2`$.
- **Theorem 3.** For (K)-patterns: two disjoint cycles give $`pq`$ even; a figure-eight gives $`pq\equiv\beta_1+\beta_2`$; a theta graph gives $`ab+bc+ca+[\rho=\rho_0]\equiv0`$; (K2) excludes 4-cycles.
- **Theorem 4.** The mirror of a (K)-pattern (signs negated, rotations reversed) is a (K)-pattern (Filković, Lemma 2.9(b)); on the eight it negates both hub bits.
- **Theorem 5.** On $`C_{2p}\vee C_{2q}`$ the hub bits agree, and "no (K)-pattern with the touching rotation, for all $`p,q\ge3`$" is equivalent to the no-block law together with the no-switch law; the conjunction of these two laws implies Filković's figure-eight question for all $`p,q\ge3`$.
- **Propositions 6–11.** Closed forms of (K2) on block tables: adjacent pairs at the hub switch, the hub reading, the place reading, alternating-sum identities, the vertex-chord law with two free bits, and the twist law at the hub.
- **Theorem 12, Proposition 13, Theorem 14.** Along the cycle $`B`$: the edge-sum law and an invariant height, the place law, the flip chain, the consistency law, the transversal law, and the odd transversal law $`LT(l,k)=0`$ across two sides of an edge of $`A`$.
- **Proposition 15.** An explicit table on $`C_6\vee C_6`$ satisfies the place system and the odd transversal law with both hub chains active, and violates (K2) at a transversal instance with $`l-k`$ even and at a mixed hub instance.
- **Proposition 16.** Under (K2) and the block property, if a cut $`A_x`$ off the hub changes sign at $`b_1`$ and $`B_1`$ meets the leg at $`a_0`$ of a hub edge $`A_j`$, then $`A_x<_{B_1}A_j`$; in place bits, $`A_{m-1}<_{B_1}A_x`$ puts the block of $`B`$ before $`A_x`$ along $`A_{m-1}`$ and $`A_0<_{B_1}A_x`$ puts it after $`A_x`$ along $`A_0`$; the same at $`b_{n-1}`$ with the order along $`B_{n-2}`$ reversed.
- **Theorem 17.** Exchanging the cycles keeps (K) and maps $`\mathrm{Block}(S,T)`$ to $`\mathrm{Block}(T,S)`$; at one size, no switch along $`B`$ for (K)-patterns with $`\rho_0`$ gives no switch along $`B`$ for all (K)-patterns; $`\forall p,q\ge3\ \mathrm{NS}(p,q)`$ holds iff no (K)-pattern on any $`C_{2p}\vee C_{2q}`$, $`p,q\ge3`$, has a switch along $`B`$; for $`p\ge2`$, $`\mathrm{NS}(p,p)`$ holds iff every (K)-pattern on $`C_{2p}\vee C_{2p}`$ is a block table, and $`C_{2p}\vee C_{2p}`$ has no (K)-pattern iff $`\mathrm{NS}(p,p)`$ and $`\mathrm{NB}(p,p)`$ hold.
- **Theorem 18.** Under (K2), for a directed path $`e_0\to e_1\to e_2`$ of edges independent of $`r`$ with $`\mathop{\mathrm{sgn}}\nolimits(e_i,r)=s`$: $`[e_0\parallel e_2,\ r<_{e_0}e_2,\ e_0<_{e_2}r]\mathop{\mathrm{sgn}}\nolimits(e_0,e_2)`$ equals $`[e_1<_re_0]-[e_2<_re_1]`$ for $`s=1`$ and $`[e_0<_re_1]-[e_1<_re_2]`$ for $`s=-1`$. On $`C_m\vee C_n`$, $`n\ge4`$, if $`\mathop{\mathrm{sgn}}\nolimits(B_j,A_x)=c`$ for all $`j`$ along a cut $`A_x`$ off the hub, then $`\mathop{\mathrm{sgn}}\nolimits(B_{k-1},B_{k+1})`$ takes both values.
- **Theorem 19.** Under (K2), along a cut $`A_x`$ off the hub, with the cup at $`b_v`$ formed by the leg of $`B_{v-1}`$ after the cut and the leg of $`B_v`$ before it: $`\mathrm{CL}_x(v,w)=\mathrm{CR}_x(v,w)`$ for $`v\ne w`$; $`\sum_{v<w}\lvert\mathrm{CR}_x(v,w)\rvert\equiv N_n\pmod 2`$, $`N_n`$ the number of independent pairs of edges of $`C_n`$; $`\rho_x(B_{v-1})+\rho_x(B_v)\equiv[\mathop{\mathrm{sgn}}\nolimits(B_{v-1},A_x)\ne\mathop{\mathrm{sgn}}\nolimits(B_v,A_x)]+\sum_w\mathrm{CL}_x(v,w)\pmod 2`$. Under $`\mathrm{Block}(S,T)`$ alone, $`\mathrm{CL}_x=\mathrm{CL}_y`$ for all cuts off the hub.
- **Theorem 20.** Under (K2) and $`\mathrm{Block}(T,S)`$, with $`\rho'_s(a)`$ the number of edges of $`A`$ before $`A_a`$ along $`B_s`$: $`\rho'_{l-1}(a)+\rho'_l(a)\equiv m+[\mathop{\mathrm{sgn}}\nolimits(A_a,B_{l-1})\ne\mathop{\mathrm{sgn}}\nolimits(A_a,B_l)]`$ for $`2\le l\le n-2`$; the residue $`\rho'_s(v-1)+\rho'_s(v)+[\mathop{\mathrm{sgn}}\nolimits(A_{v-1},B_s)\ne\mathop{\mathrm{sgn}}\nolimits(A_v,B_s)]`$ is the same for all $`B_s`$ off the hub; $`\tau_{d+1}(a)\equiv\tau_1(a)+dm\pmod2`$ for $`0\le d\le n-3`$, with $`\tau_s(a)=\rho'_s(a)+[\mathop{\mathrm{sgn}}\nolimits(A_a,B_s)=-1]`$. Under (K2) and $`\mathrm{Block}(S,T)`$, for $`2\le s\le n-3`$: $`mn\equiv[\mathop{\mathrm{sgn}}\nolimits(B_s,A_{m-1})=\mathop{\mathrm{sgn}}\nolimits(B_s,A_0)]\cdot[[A_0<_{B_s}B_{n-1}]\ne[A_0<_{B_s}B_0]]\pmod 2`$.
- **Proposition 21.** (a) A (K)-pattern on $`C_{10}`$ with the orders of Conway's doubling $`P_{10}`$ of the pentagram has the signs of $`P_{10}`$ or their negatives. (b) $`P_{10}`$ has the sign $`-1`$ at distance two, and no pattern on $`C_{10}\vee C_{10}`$ with (K2) has these signs on $`B`$ and a cut $`A_x`$ off the hub with $`\mathop{\mathrm{sgn}}\nolimits(A_x,B_b)=(-1)^x`$. (c) None has, along some $`B_s`$, $`1\le s\le8`$, $`\mathop{\mathrm{sgn}}\nolimits(A_a,B_s)=(-1)^a`$ and the order $`A_0,\dots,A_9`$. (d) None has, along some $`A_x`$ off the hub, $`\mathop{\mathrm{sgn}}\nolimits(B_u,A_x)=(-1)^uc`$ and the order $`B_1,B_0,B_9,B_2,\dots,B_8`$ for odd $`x`$, reversed for even $`x`$.
- **Proposition 22.** For distinct vertices $`z,w`$ off the cut, fix distinct edges $`f_1,f_2`$ at $`w`$ and put $`Q_i=E(f_i,w)`$. With $`\Phi(e)=\varepsilon^{\mathrm{in}}_z(e)\sum_i\varepsilon^{(i)}_w(f_i)\mathop{\mathrm{sgn}}\nolimits(e,f_i)[e\parallel f_i,\ f_i\text{ meets leg}(e,z),\ e\text{ meets leg}(f_i,w)]+[E(e,z)\in(Q_1,Q_2)]`$: under (K2), $`\Phi(e_1)=\Phi(e_2)`$ for distinct edges at $`z`$; on $`C_m\vee C_n`$ under (K2) and $`\mathrm{Block}(T,S)`$, for a cut $`A_x`$ off the hub with $`z=h`$ and $`w=a_y`$ off that cut, $`(f_1,f_2)=(A_{y-1},A_y)`$, $`\Phi(A_j)=\varepsilon^{\mathrm{in}}_h(B_t)\sum_{k\in\{y-1,y\}}[B_t\parallel A_k,\ A_k\text{ meets leg}(B_t,h),\ A_k\not\parallel A_x\text{ or }\Pi(k,x)=[k=y]]\mathop{\mathrm{sgn}}\nolimits(B_t,A_k)+[E(B_t,h)\in(Q_1,Q_2)]`$ for hub edges $`A_j,B_t`$; and the leg ends of two edges of $`B`$ on one side of the cut lie in the arc of $`a_y`$ together or not at all.

## How the proof works

Condition (K2), read modulo 2, is bilinear in the cyclic order of the leg ends on the boundary of a cut. Summing it over the
vertex pairs of two cycles regroups the left sides into a sum over edge pairs, which yields the three parity laws; (K1) turns the
order of the leg ends at a hub into the rotation there. On the figure-eight with an even number of edges on each cycle the
figure-eight law forces the two hub bits to agree, and the mirror pattern moves a pattern with both bits true to the touching
rotation while keeping (K) and every order; with the switch law (a block table is a pattern with no switch) this splits the
exclusion of the touching rotation into the no-block law and the no-switch law. On block tables the side of every edge of one
cycle along an edge of the other is constant, so each instance of (K2) reduces to a few side and order bits; telescoping sums of
these readings give the alternating identities, and summing instances along the cycle $`B`$ gives the edge-sum, place and
transversal laws. The drawing side (Theorem 2) uses the winding index of closed plane curves: it jumps by one at each transverse
crossing, so the crossings of two legs with a closed curve formed by two other legs count both sides of (K2).

The exchange of the two cycles is an isomorphism of figure-eights; with the mirror and the hub parity it moves every
(K)-pattern to the touching rotation and turns switches along $`A`$ into switches along $`B`$, which removes both from the
no-switch law. Along a cut off the hub the edges of $`B`$ form $`n`$ cups, one at each vertex. (K2) at two vertices of $`B`$
is the cup law; an independent pair of edges crosses on exactly one pair of cups, so summing the cup law over the pairs gives the
parity of interleaving cups, and counting the leg ends inside one cup gives the parity of its ranks. Read through the exchange of
the cycles and the edge sum, these give the rank laws along the other cycle. On $`C_{10}\vee C_{10}`$ the parity of
interleaving cups is odd (35 independent pairs), which excludes the explicit classes in which no two cups interleave.

## Formal verification

Lean checks the 22 numbered results. `ConwayThrackle.Statement` defines the conjecture, which remains unproved here.
The intended axiom bound allows only `propext`, `Classical.choice` and
`Quot.sound`. The tactic `decide` runs only on fixed tables of constant size. The table lists the main declarations;
[the formalization notes](lean/README.md) match all twenty-two numbered statements to their declarations.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Conway's conjecture (definition only) | every thrackle has $`\lvert E\rvert\le\lvert V\rvert`$ | [`Statement.lean:55`](lean/ConwayThrackle/Statement.lean#L55 "ConwayThrackle.Statement") `Statement` |
| Theorem 1(a) | a thrackle restricts to every subgraph | [`O6Restrict.lean:34`](lean/ConwayThrackle/O6Restrict.lean#L34 "ConwayThrackle.Draw.O6Restrict.restrict") `restrict` |
| Theorem 1(b) | (K) pulls back along embeddings | [`GenRestrict.lean:170`](lean/ConwayThrackle/GenRestrict.lean#L170 "ConwayThrackle.Gen.DEmb.condK_comap") `condK_comap` |
| Theorem 1(c) | $`\lvert E\rvert>\lvert V\rvert`$ gives two disjoint cycles, a figure-eight or a theta graph | [`GenBicyclic.lean:269`](lean/ConwayThrackle/GenBicyclic.lean#L269 "ConwayThrackle.Gen.bicyclic_of_card") `bicyclic_of_card` |
| Theorem 2 | the pattern of a thrackled $`C_n`$, $`n\ge5`$, without triple points satisfies (K) | [`DrawO6.lean:16`](lean/ConwayThrackle/DrawO6.lean#L16 "ConwayThrackle.Draw.O6cyc") `O6cyc` |
| Theorem 2 | rank-parity identity on the drawing | [`DrawO6.lean:29`](lean/ConwayThrackle/DrawO6.lean#L29 "ConwayThrackle.Draw.rankParity_drawing") `rankParity_drawing` |
| Theorem 3(a) | dumbbell: $`pq`$ even | [`GenLaws.lean:165`](lean/ConwayThrackle/GenLaws.lean#L165 "ConwayThrackle.Gen.dumbbell_law") `dumbbell_law` |
| Theorem 3(b) | figure-eight: $`pq\equiv\beta_1+\beta_2`$ | [`GenEight.lean:94`](lean/ConwayThrackle/GenEight.lean#L94 "ConwayThrackle.Gen.figureEight_law") `figureEight_law` |
| Theorem 3(c) | theta: $`ab+bc+ca+[\rho=\rho_0]\equiv0`$ | [`GenTheta.lean:205`](lean/ConwayThrackle/GenTheta.lean#L205 "ConwayThrackle.Gen.theta_law") `theta_law` |
| Theorem 3(d) | no 4-cycle under (K2) | [`GenFour.lean:36`](lean/ConwayThrackle/GenFour.lean#L36 "ConwayThrackle.Gen.no_four_cycle") `no_four_cycle` |
| Theorem 4 | the mirror of a (K)-pattern is a (K)-pattern | [`EightMirLaw.lean:156`](lean/ConwayThrackle/EightMirLaw.lean#L156 "ConwayThrackle.Gen.jmir_condK") `jmir_condK` |
| Theorem 5(a) | hub parity $`\beta_1=\beta_2`$ on even eights | [`EightXFCons.lean:77`](lean/ConwayThrackle/EightXFCons.lean#L77 "ConwayThrackle.Gen.xfc_hub_par") `xfc_hub_par` |
| Theorem 5(b) | touching exclusion $`\iff`$ no-block law and no-switch law, all $`p,q\ge3`$ | [`EightNoBlock3.lean:66`](lean/ConwayThrackle/EightNoBlock3.lean#L66 "ConwayThrackle.Gen.EightHub.nb3_XF_iff") `nb3_XF_iff` |
| Theorem 5(c) | no-block and no-switch laws give Filković's figure-eight question for all $`p,q\ge3`$ | [`EightNoBlock3.lean:76`](lean/ConwayThrackle/EightNoBlock3.lean#L76 "ConwayThrackle.Gen.EightHub.nb3_eightQuestion") `nb3_eightQuestion` |
| Theorem 5(d) | on $`\mathcal F`$: no (K)-pattern with $`\rho_0`$ $`\iff`$ no block table with $`\rho_0`$ and every pattern with $`\rho_0`$ a block table | [`EightXFCons.lean:133`](lean/ConwayThrackle/EightXFCons.lean#L133 "ConwayThrackle.Gen.xfc_O10F_iff") `xfc_O10F_iff` |
| Theorem 5(d) | on $`\mathcal F`$: no block table with $`\rho_0`$ $`\iff`$ no block table at all | [`EightCplCOrd.lean:44`](lean/ConwayThrackle/EightCplCOrd.lean#L44 "ConwayThrackle.Gen.EightHub.cplc_CPLC_iff_noBlock") `cplc_CPLC_iff_noBlock` |
| Theorem 5(d) | on $`\mathcal F`$: every pattern with $`\rho_0`$ a block table $`\iff`$ no switch | [`EightBlkSwitch.lean:164`](lean/ConwayThrackle/EightBlkSwitch.lean#L164 "ConwayThrackle.Gen.jblk_blk_iff") `jblk_blk_iff` |
| Theorem 5(d) | on $`\mathcal F`$: the two block statements give the figure-eight question | [`EightMirLaw.lean:207`](lean/ConwayThrackle/EightMirLaw.lean#L207 "ConwayThrackle.Gen.jmir_eightQuestion") `jmir_eightQuestion` |
| Proposition 6 | adjacent-pair law at the hub switch, $`c`$ minimal | [`GenHubSwitch.lean:105`](lean/ConwayThrackle/GenHubSwitch.lean#L105 "ConwayThrackle.Gen.hub_switch_first") `hub_switch_first` |
| Proposition 6 | the same, $`c`$ maximal | [`GenHubSwitch.lean:121`](lean/ConwayThrackle/GenHubSwitch.lean#L121 "ConwayThrackle.Gen.hub_switch_last") `hub_switch_last` |
| Proposition 6 | the second hub-switch path, $`c`$ minimal | [`GenHubSwitch.lean:137`](lean/ConwayThrackle/GenHubSwitch.lean#L137 "ConwayThrackle.Gen.hub_switch_first'") `hub_switch_first'` |
| Proposition 6 | the second hub-switch path, $`c`$ maximal | [`GenHubSwitch.lean:153`](lean/ConwayThrackle/GenHubSwitch.lean#L153 "ConwayThrackle.Gen.hub_switch_last'") `hub_switch_last'` |
| Proposition 7 | hub reading $`\chi_{r_0}=I+H`$ | [`EightHubInv.lean:102`](lean/ConwayThrackle/EightHubInv.lean#L102 "ConwayThrackle.Gen.EightHub.hub_cf") `hub_cf` |
| Proposition 7 | closed form $`\rho(f_1)-\rho(f_2)=I+H`$ | [`EightHubRead.lean:119`](lean/ConwayThrackle/EightHubRead.lean#L119 "ConwayThrackle.Gen.EightHub.hubR_hub_eq") `hubR_hub_eq` |
| Proposition 8 | place reading of (K2) as a bilinear form | [`EightPiRead.lean:108`](lean/ConwayThrackle/EightPiRead.lean#L108 "ConwayThrackle.Gen.EightHub.piR_read") `piR_read` |
| Proposition 8 | place reading at $`J(1,t)`$ on the eight | [`EightPiRead.lean:162`](lean/ConwayThrackle/EightPiRead.lean#L162 "ConwayThrackle.Gen.EightHub.piR_eight") `piR_eight` |
| Proposition 9(a) | telescoping identity | [`EightXFAlt.lean:31`](lean/ConwayThrackle/EightXFAlt.lean#L31 "ConwayThrackle.Gen.EightHub.xfAlt_telescope") `xfAlt_telescope` |
| Proposition 9(b) | alternating hub sum from the hub equations | [`EightXFAlt.lean:189`](lean/ConwayThrackle/EightXFAlt.lean#L189 "ConwayThrackle.Gen.EightHub.xfAlt_sum_of_hub") `xfAlt_sum_of_hub` |
| Proposition 9(c) | alternating place sum | [`EightCpl.lean:142`](lean/ConwayThrackle/EightCpl.lean#L142 "ConwayThrackle.Gen.EightHub.cpl_alt") `cpl_alt` |
| Proposition 9(c) | $`\Phi(t)`$ is the self invariant along any interior cut | [`EightCpl.lean:175`](lean/ConwayThrackle/EightCpl.lean#L175 "ConwayThrackle.Gen.EightHub.cpl_K") `cpl_K` |
| Proposition 9(c) | coupling identity | [`EightCpl.lean:199`](lean/ConwayThrackle/EightCpl.lean#L199 "ConwayThrackle.Gen.EightHub.cpl_sum") `cpl_sum` |
| Proposition 9(c) | mirrored alternating sum at $`b_{n-1}`$ | [`EightCplCMirror.lean:183`](lean/ConwayThrackle/EightCplCMirror.lean#L183 "ConwayThrackle.Gen.EightHub.cplc_sumM") `cplc_sumM` |
| Proposition 10 | vertex-chord law | [`EightCplAll.lean:85`](lean/ConwayThrackle/EightCplAll.lean#L85 "ConwayThrackle.Gen.EightHub.cplc_all") `cplc_all` |
| Proposition 10 | two order bits enter no vertex-chord equation | [`EightCplAll.lean:134`](lean/ConwayThrackle/EightCplAll.lean#L134 "ConwayThrackle.Gen.EightHub.cplc_free") `cplc_free` |
| Proposition 11(a) | double-corner law | [`EightCplCHub.lean:150`](lean/ConwayThrackle/EightCplCHub.lean#L150 "ConwayThrackle.Gen.EightHub.cplc_dc") `cplc_dc` |
| Proposition 11(b) | twist law under (K1) | [`EightCplCTau.lean:96`](lean/ConwayThrackle/EightCplCTau.lean#L96 "ConwayThrackle.Gen.EightHub.cplc_tau_eq") `cplc_tau_eq` |
| Proposition 11(b) | double-corner law without the rotation | [`EightCplCTau.lean:116`](lean/ConwayThrackle/EightCplCTau.lean#L116 "ConwayThrackle.Gen.EightHub.cplc_dc_tau") `cplc_dc_tau` |
| Proposition 11(c) | cross form of the touching rotation | [`EightCplCRho.lean:108`](lean/ConwayThrackle/EightCplCRho.lean#L108 "ConwayThrackle.Gen.EightHub.cplc_rho0X") `cplc_rho0X` |
| Theorem 12 | edge-sum law | [`EightOmegaEdgeSum.lean:215`](lean/ConwayThrackle/EightOmegaEdgeSum.lean#L215 "ConwayThrackle.Gen.EightHub.omg_edgeSum") `omg_edgeSum` |
| Theorem 12 | segment law and the height $`h(x)`$ | [`EightOmegaEdgeSum.lean:450`](lean/ConwayThrackle/EightOmegaEdgeSum.lean#L450 "ConwayThrackle.Gen.EightHub.omg_segment") `omg_segment` |
| Theorem 12 | the table `MalNo.T` meets the vertex sums and breaks the edge sum | [`EightOmegaEdgeSum.lean:486`](lean/ConwayThrackle/EightOmegaEdgeSum.lean#L486 "ConwayThrackle.Gen.EightHub.omg_malNo_fail") `omg_malNo_fail` |
| Proposition 13(a) | place law of one (K2) instance | [`EightOmegaPlace.lean:192`](lean/ConwayThrackle/EightOmegaPlace.lean#L192 "ConwayThrackle.Gen.EightHub.omg_place") `omg_place` |
| Proposition 13(b) | flip chain | [`EightOmegaFlipChain.lean:57`](lean/ConwayThrackle/EightOmegaFlipChain.lean#L57 "ConwayThrackle.Gen.EightHub.omg_flipChain") `omg_flipChain` |
| Proposition 13(c) | consistency law | [`EightOmegaConsist.lean:43`](lean/ConwayThrackle/EightOmegaConsist.lean#L43 "ConwayThrackle.Gen.EightHub.omg_consist") `omg_consist` |
| Theorem 14(a) | transversal law | [`EightOmegaTransversal.lean:66`](lean/ConwayThrackle/EightOmegaTransversal.lean#L66 "ConwayThrackle.Gen.EightHub.omg_transversal") `omg_transversal` |
| Theorem 14(b) | odd transversal law: $`LT(l,k)=0`$ across two sides of $`A_y`$ | [`EightOmegaTvOdd.lean:75`](lean/ConwayThrackle/EightOmegaTvOdd.lean#L75 "ConwayThrackle.Gen.EightHub.omg_tvOdd") `omg_tvOdd` |
| Proposition 15 | the table `N3H` violates (K2) | [`EightOmegaN3H.lean:154`](lean/ConwayThrackle/EightOmegaN3H.lean#L154 "ConwayThrackle.Gen.EightHub.n3h_not_condK2") `n3h_not_condK2` |
| Proposition 15 | every instance of Theorem 14(b) holds on `N3H` | [`EightOmegaTvOdd.lean:127`](lean/ConwayThrackle/EightOmegaTvOdd.lean#L127 "ConwayThrackle.Gen.EightHub.n3h_tvOdd") `n3h_tvOdd` |
| Proposition 16 | mixed pair at $`b_1`$: the leg of a hub edge meets $`B_1`$ only if $`A_x<_{B_1}A_j`$ | [`EightHubMixed.lean:64`](lean/ConwayThrackle/EightHubMixed.lean#L64 "ConwayThrackle.Gen.EightHub.hubMixed_succ") `hubMixed_succ` |
| Proposition 16 | mixed pair at $`b_{n-1}`$ | [`EightHubMixed.lean:173`](lean/ConwayThrackle/EightHubMixed.lean#L173 "ConwayThrackle.Gen.EightHub.hubMixed_pred") `hubMixed_pred` |
| Proposition 16 | the leg of a hub edge at $`a_0`$ read as a place bit | [`EightHubMixed.lean:282`](lean/ConwayThrackle/EightHubMixed.lean#L282 "ConwayThrackle.Gen.EightHub.meetsLeg_hubIn") `meetsLeg_hubIn` |
| Proposition 16 | the place bit of $`A_{m-1}`$ forced at $`b_1`$ | [`EightHubMixed.lean:347`](lean/ConwayThrackle/EightHubMixed.lean#L347 "ConwayThrackle.Gen.EightHub.hubMixed_succ_last") `hubMixed_succ_last` |
| Proposition 16 | the place bit of $`A_0`$ forced at $`b_1`$ | [`EightHubMixed.lean:366`](lean/ConwayThrackle/EightHubMixed.lean#L366 "ConwayThrackle.Gen.EightHub.hubMixed_succ_first") `hubMixed_succ_first` |
| Theorem 17(a) | exchanging the two cycles keeps (K) | [`EightCycleSwap.lean:90`](lean/ConwayThrackle/EightCycleSwap.lean#L90 "ConwayThrackle.Gen.EightHub.condK_swapPat") `condK_swapPat` |
| Theorem 17(a) | the block law read from the other cycle | [`EightCycleSwap.lean:95`](lean/ConwayThrackle/EightCycleSwap.lean#L95 "ConwayThrackle.Gen.EightHub.block_swapPat") `block_swapPat` |
| Theorem 17(a) | the pattern seen from the other cycle | [`EightCycleSwap.lean:70`](lean/ConwayThrackle/EightCycleSwap.lean#L70 "ConwayThrackle.Gen.EightHub.swapPat") `swapPat` |
| Theorem 17(b) | no switch along $`B`$ with $`\rho_0`$ gives no switch along $`B`$ at all, one size | [`EightSwitchGauge.lean:63`](lean/ConwayThrackle/EightSwitchGauge.lean#L63 "ConwayThrackle.Gen.EightHub.noSwitchA_of_rho0") `noSwitchA_of_rho0` |
| Theorem 17(b) | the no-switch law $`\iff`$ no (K)-pattern has a switch along $`B`$, all $`p,q\ge3`$ | [`EightSwitchGauge.lean:85`](lean/ConwayThrackle/EightSwitchGauge.lean#L85 "ConwayThrackle.Gen.EightHub.nb3_NoSw3_iff_noSwA3") `nb3_NoSw3_iff_noSwA3` |
| Theorem 17(c) | on $`C_{2p}\vee C_{2p}`$: $`\mathrm{NS}(p,p)\iff`$ every (K)-pattern is a block table | [`EightSwitchGauge.lean:110`](lean/ConwayThrackle/EightSwitchGauge.lean#L110 "ConwayThrackle.Gen.EightHub.noSwDiag_iff_blockTable") `noSwDiag_iff_blockTable` |
| Theorem 17(c) | no (K)-pattern on $`C_{2p}\vee C_{2p}`$ $`\iff`$ $`\mathrm{NS}(p,p)`$ and $`\mathrm{NB}(p,p)`$ | [`EightSwitchGauge.lean:123`](lean/ConwayThrackle/EightSwitchGauge.lean#L123 "ConwayThrackle.Gen.EightHub.noK_diag_iff") `noK_diag_iff` |
| Theorem 17(c) | $`\mathrm{NS}(p,p)`$ and $`\mathrm{NB}(p,p)`$ give the figure-eight question at $`(p,p)`$ | [`EightSwitchGauge.lean:133`](lean/ConwayThrackle/EightSwitchGauge.lean#L133 "ConwayThrackle.Gen.EightHub.eightQuestion_diag") `eightQuestion_diag` |
| Theorem 18(a) | turn law, sign $`+1`$ | [`EightTurnLaw.lean:106`](lean/ConwayThrackle/EightTurnLaw.lean#L106 "ConwayThrackle.Gen.turn_law_pos") `turn_law_pos` |
| Theorem 18(a) | turn law, sign $`-1`$ | [`EightTurnLaw.lean:121`](lean/ConwayThrackle/EightTurnLaw.lean#L121 "ConwayThrackle.Gen.turn_law_neg") `turn_law_neg` |
| Theorem 18(b) | one sign against $`B`$ forces distance-two signs of both values | [`EightTurnLaw.lean:203`](lean/ConwayThrackle/EightTurnLaw.lean#L203 "ConwayThrackle.Gen.EightHub.eight_constWord_turn_signs") `eight_constWord_turn_signs` |
| Theorem 19(a) | the cup law at every pair of cups | [`EightCupInterleave.lean:52`](lean/ConwayThrackle/EightCupInterleave.lean#L52 "ConwayThrackle.Gen.EightHub.cupLegs_rhs") `cupLegs_rhs` |
| Theorem 19(b) | parity of interleaving cups under (K2) along every cut off the hub | [`EightCupInterleave.lean:83`](lean/ConwayThrackle/EightCupInterleave.lean#L83 "ConwayThrackle.Gen.EightHub.cupCount_parity_all") `cupCount_parity_all` |
| Theorem 19(b) | for $`n=10`$ the number of interleaving pairs is odd | [`EightCupInterleave.lean:126`](lean/ConwayThrackle/EightCupInterleave.lean#L126 "ConwayThrackle.Gen.EightHub.cupCount_odd_ten") `cupCount_odd_ten` |
| Theorem 19(c) | parity of the ranks of a cup | [`EightLegFree.lean:270`](lean/ConwayThrackle/EightLegFree.lean#L270 "ConwayThrackle.Gen.EightHub.cup_rank_parity") `cup_rank_parity` |
| Theorem 19(d) | on $`\mathrm{Block}(S,T)`$ the cup legs do not depend on the cut | [`EightCupConst.lean:53`](lean/ConwayThrackle/EightCupConst.lean#L53 "ConwayThrackle.Gen.EightHub.cupLegs_cut_free") `cupLegs_cut_free` |
| Theorem 20(a) | ranks of every edge of $`A`$ along adjacent cuts | [`EightCutPotential.lean:359`](lean/ConwayThrackle/EightCutPotential.lean#L359 "ConwayThrackle.Gen.EightHub.rank_shift") `rank_shift` |
| Theorem 20(a) | one residue for all cuts | [`EightCutPotential.lean:195`](lean/ConwayThrackle/EightCutPotential.lean#L195 "ConwayThrackle.Gen.EightHub.cutRes_cut_free") `cutRes_cut_free` |
| Theorem 20(a) | the potentials along all cuts in closed form | [`EightCutPotential.lean:376`](lean/ConwayThrackle/EightCutPotential.lean#L376 "ConwayThrackle.Gen.EightHub.cutPot_closed") `cutPot_closed` |
| Theorem 20(b) | $`mn`$ and the side of the hub edges of $`B`$ | [`EightHubRankSide.lean:401`](lean/ConwayThrackle/EightHubRankSide.lean#L401 "ConwayThrackle.Gen.EightHub.hubRank_parity_swap") `hubRank_parity_swap` |
| Theorem 20(b) | one side of the block on even eights | [`EightHubRankSide.lean:414`](lean/ConwayThrackle/EightHubRankSide.lean#L414 "ConwayThrackle.Gen.EightHub.hubRank_even_swap") `hubRank_even_swap` |
| Proposition 21(a) | signs of a (K)-pattern on $`C_{10}`$ with the orders of $`P_{10}`$ | [`CycleTenSigns.lean:352`](lean/ConwayThrackle/CycleTenSigns.lean#L352 "ConwayThrackle.RankParity.TenSigns.sgn_P10_or_neg") `sgn_P10_or_neg` |
| Proposition 21(b) | distance-two signs of $`P_{10}`$ | [`EightTurnLaw.lean:278`](lean/ConwayThrackle/EightTurnLaw.lean#L278 "ConwayThrackle.Gen.EightHub.p10_dist_two") `p10_dist_two` |
| Proposition 21(b) | no carrier of one sign against $`B`$ with these signs | [`EightTurnLaw.lean:282`](lean/ConwayThrackle/EightTurnLaw.lean#L282 "ConwayThrackle.Gen.EightHub.column_p10_no_carrier") `column_p10_no_carrier` |
| Proposition 21(c) | no carrier of alternating signs and the index order along $`B_s`$ | [`EightTurnLaw.lean:303`](lean/ConwayThrackle/EightTurnLaw.lean#L303 "ConwayThrackle.Gen.EightHub.columnB_no_carrier") `columnB_no_carrier` |
| Proposition 21(d) | no carrier of alternating signs and the given order along $`A_x`$ | [`EightCheckCupCount.lean:106`](lean/ConwayThrackle/EightCheckCupCount.lean#L106 "ConwayThrackle.Gen.EightHub.tableCut_no_carrier") `tableCut_no_carrier` |
| Proposition 22(a) | under (K2) the vertex potential is the same for all edges at a vertex | [`EightHubSameCycle.lean:161`](lean/ConwayThrackle/EightHubSameCycle.lean#L161 "ConwayThrackle.Gen.vtxPot_eq") `vtxPot_eq` |
| Proposition 22(a) | definition of the vertex potential | [`EightHubSameCycle.lean:154`](lean/ConwayThrackle/EightHubSameCycle.lean#L154 "ConwayThrackle.Gen.vtxPot") `vtxPot` |
| Proposition 22(b) | closed form of the potential at the hub against $`(A_{y-1},A_y)`$ | [`EightHubSameCycle.lean:278`](lean/ConwayThrackle/EightHubSameCycle.lean#L278 "ConwayThrackle.Gen.EightHub.hubSame_eq") `hubSame_eq` |
| Proposition 22(c) | under $`\mathrm{Block}(T,S)`$, leg ends of two edges of $`B`$ on the same side of the cut lie in the arc of $`a_y`$ together or not at all | [`EightHubSameCycle.lean:352`](lean/ConwayThrackle/EightHubSameCycle.lean#L352 "ConwayThrackle.Gen.EightHub.hubSame_block") `hubSame_block` |

Outside Lean, argued in the literature and cited: that the pattern of every thrackle satisfies (T) and (K) (Filković,
Proposition 2.7) and that a minimal counterexample is a figure-eight, a dumbbell or a theta graph (Filković, Lemma 3.1, with a
computer check up to 16 vertices); Theorem 2 covers cycles without triple points. The parity laws were proved for drawings by
L. Lovász, J. Pach and M. Szegedy ([Discrete Comput. Geom. 18 (1997) 369–376](https://doi.org/10.1007/PL00009322)); Theorem 3 proves them for abstract patterns from
(K); for patterns, Filković's public Lean code for [arXiv:2612.39642v1](https://arxiv.org/abs/2612.39642v1) proves the theta law when all three paths have at least
two edges, and the exclusion of 4-cycles.

Credits: the library `CurveIndex` of this project (winding index of closed plane curves, its local constancy, the jump at
transverse crossings, corner values) is written on mathlib. No third-party code is copied. The definitions of pattern, leg end,
rank and the conditions (K) and (T) follow Filković's paper; we also cite his [public verification code](https://github.com/trivial-si/ctc) (commit `8e3070d`) for the related pattern results above.
R. Fulek and J. Pach, [Comput. Geom. 44 (2011) 345–355](https://doi.org/10.1016/j.comgeo.2011.02.001), was read for the definition of a thrackle and Conway's doubling.

[Guide](GUIDE.pdf) · [Research note](thrackle-pattern-laws-even-eight.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ConwayThrackle`. With Git and Elan installed, build it from this problem directory using the pinned
Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
