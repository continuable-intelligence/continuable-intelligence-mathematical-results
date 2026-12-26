# Laws of abstract thrackle patterns on the even figure-eight

A thrackle is a drawing of a graph in the plane in which every two edges meet exactly once, at a common end or at a proper
crossing. Conway conjectured, in the words of R. Fulek and J. Pach ([arXiv:1002.3904](https://arxiv.org/abs/1002.3904)), that
"every thrackle has at most as many edges as vertices". I. Filković ([arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1))
reduces the conjecture to abstract crossing patterns with two conditions (T) and (K), and asks in Section 5, item 2, whether
every figure-eight, dumbbell or theta graph without 4-cycles fails "to admit an abstract pattern satisfying (T) and (K)". This package answers the case of dumbbells with two odd cycles: for all odd $`p,q\ge3`$, every graph containing
vertex-disjoint cycles of lengths $`p`$ and $`q`$, at every size, admits no abstract pattern satisfying (K2), hence none
satisfying (T) and (K). Filković's Lemma 3.3 states this parity law for drawings, and his computer-assisted computation excludes
patterns up to 16 vertices. The package also proves new laws toward the even figure-eights $`C_{2p}\vee C_{2q}`$: an exact
reduction to a no-block law and a no-switch law on block tables, and closed forms and signed laws of (K2) on block tables at the
hub, along the second cycle and at the mixed pairs of the hub. The general even figure-eight question remains open, while
Filković's follow-up ([arXiv:2612.39642](https://arxiv.org/abs/2612.39642)) settles the first cases after 16 vertices.

State of the question: Conway's conjecture holds for every graph with at most 16 vertices (Filković, Theorem 1.1,
computer-assisted); the best refereed bound is $`\lvert E\rvert\le1.393(\lvert V\rvert-1)`$ (Y. Xu, Appl. Math. Comput. 389 (2021) 125573);
Filković's Theorem 1.2 in the cited paper (computer-assisted) gives $`\lvert E\rvert\le\lfloor5(\lvert V\rvert-1)/4\rfloor`$ for
$`\lvert V\rvert\ge5`$ and $`\lfloor5(\lvert V\rvert-2)/4\rfloor`$ for bipartite graphs with $`\lvert V\rvert\ge10`$; his follow-up
([arXiv:2612.39642](https://arxiv.org/abs/2612.39642), submitted 23 December 2026) gives
$`\lvert E\rvert\le\lfloor6(\lvert V\rvert-1)/5\rfloor`$ for $`\lvert V\rvert\ge6`$ (bipartite $`\lvert V\rvert\ge12`$) and excludes
$`C_p\vee C_q`$ for even $`p,q\ge6`$ with $`p+q\le22`$, the eight even figure-eights on 17, 19 and 21 vertices. Three intervening claimed bounds are likewise unreferenced:
$`\lvert E\rvert\le1.385(\lvert V\rvert-1)`$ for $`\lvert V\rvert\ge4`$
(T. Scoppetto, [arXiv:2610.17508](https://arxiv.org/abs/2610.17508), 13 October 2026); $`\lvert E\rvert\le\lfloor4(\lvert V\rvert-1)/3\rfloor`$
for $`\lvert V\rvert\ge4`$ (D. G. Simon, [arXiv:2610.31589](https://arxiv.org/abs/2610.31589), 22 October 2026; v2 4 November 2026);
and $`\lvert E\rvert\le\lfloor(87\lvert V\rvert-90)/70\rfloor`$ for $`\lvert V\rvert\ge6`$ (X. Song,
[arXiv:2612.06932](https://arxiv.org/abs/2612.06932), 4 December 2026). A later unreferenced claim is
$`24\lvert E\rvert\le29\lvert V\rvert-30`$ for $`\lvert V\rvert\ge6`$ (A. Houlberg, Zenodo,
[doi:10.5281/zenodo.25348903](https://doi.org/10.5281/zenodo.25348903), 17 December 2026).

## Our contribution

Proved here, on Filković's question and toward the even figure-eights $`C_{2p}\vee C_{2q}`$, $`p,q\ge3`$ (numbering of the note):

* **Theorem 3 (parity laws for patterns).** From (K) alone, two vertex-disjoint cycles of lengths $`p,q\ge3`$ force the product $`p\cdot q`$ to be even (the answered case: no dumbbell with two odd cycles admits a (K)-pattern, at every size); a figure-eight forces $`pq\equiv\beta_1+\beta_2`$; a theta graph forces $`ab+bc+ca+[\rho=\rho_0]\equiv0`$; and (K2) excludes 4-cycles. `dumbbell_law`, `figureEight_law`, `theta_law`, `no_four_cycle`.
* **Theorem 5 (the split).** For $`p,q\ge3`$ every (K)-pattern on $`C_{2p}\vee C_{2q}`$ has equal hub bits; "no (K)-pattern with the touching rotation, for all $`p,q\ge3`$" is equivalent to the no-block law together with the no-switch law; and these two laws imply Filković's question for all even figure-eights. `nb3_XF_iff`, `nb3_eightQuestion`.
* **Theorem 4 (the mirror law).** Negating every sign and reversing every rotation keeps (K). `jmir_condK`.
* **Propositions 6–11.** Closed forms of (K2) on block tables: adjacent pairs at the hub switch, the hub reading, the place reading, alternating sums, vertex chords with two free bits, the twist at the hub. `hub_switch_first`, `hub_cf`, `piR_read`, `xfAlt_telescope`, `cplc_all`, `cplc_tau_eq`.
* **Theorems 12 and 14, Proposition 13 (signed laws along the second cycle).** The edge-sum law with an invariant height, the place law, the flip chain, the consistency law, and the transversal laws: the right side of (K2) on two vertices of $`B`$ is the same along every cut off the hub, and its left side vanishes when the cut changes sign at both vertices with opposite signs. They are integer laws of (K2), uniform in $`m,n`$, of the kind Filković's Section 5, item 3, names as needed beyond finite verification. `omg_edgeSum`, `omg_place`, `omg_flipChain`, `omg_consist`, `omg_transversal`, `omg_tvOdd`.
* **Proposition 15.** A block table on $`C_6\vee C_6`$ meets the place system, both flip chains and Theorem 14(b) and is no (K)-pattern, so these laws alone do not exclude block tables. `n3h_not_condK2`.
* **Proposition 16 (mixed pairs at the hub).** If a cut $`A_{x}`$ off the hub changes sign at $`b_{1}`$ and $`B_{1}`$ meets the leg at $`a_{0}`$ of a hub edge $`A_{j}`$, then $`A_x<_{B_1}A_j`$; the same at $`b_{n-1}`$. `hubMixed_succ`, `hubMixed_pred`.

Proved again here, with credit: condition (K) for the crossing pattern of a thrackle (I. Filković, arXiv:2612.01414v1, Proposition 2.7), for thrackled cycles $`C_{n}`$, $`n\ge5`$, without triple points (Theorem 2); the heredity of thrackles and of (K) and the structure lemma for $`\lvert E\rvert>\lvert V\rvert`$ behind his Lemma 3.1 (Theorem 1). For drawings the laws of Theorem 3 are due to L. Lovász, J. Pach and M. Szegedy, Discrete Comput. Geom. 18 (1997) 369–376, Lemmas 2.1(ii), 2.2 and 2.3. Theorem 2 also proves, for every (K)-pattern on $`C_{n}`$, the rank-parity congruence that Filković verified on all drawings of $`C_{6}`$ and $`C_{8}`$ (his Section 5, item 3).
## Result

The numbering is that of the [research note](thrackle-pattern-laws-even-eight.pdf).

* **Theorem 1.** A thrackle restricts to subgraphs; (K) pulls back along embeddings; a finite graph with $`\lvert E\rvert>\lvert V\rvert`$ contains two vertex-disjoint cycles, two cycles with one common vertex, or a theta graph.
* **Theorem 2.** For $`n\ge5`$, the pattern of a thrackled $`C_n`$ without triple points satisfies (K), and $`\mathop{\mathrm{rank}}\nolimits_{a_i}(a_j)+\mathop{\mathrm{rank}}\nolimits_{a_j}(a_i)\equiv(d-1)(n-d-1)+n \pmod 2`$.
* **Theorem 3.** For (K)-patterns: two disjoint cycles give $`pq`$ even; a figure-eight gives $`pq\equiv\beta_1+\beta_2`$; a theta graph gives $`ab+bc+ca+[\rho=\rho_0]\equiv0`$; (K2) excludes 4-cycles.
* **Theorem 4.** The mirror of a (K)-pattern (signs negated, rotations reversed) is a (K)-pattern.
* **Theorem 5.** On $`C_{2p}\vee C_{2q}`$ the hub bits agree, and "no (K)-pattern with the touching rotation, for all $`p,q\ge3`$" is equivalent to the no-block law together with the no-switch law; the conjunction of these two laws implies Filković's figure-eight question for all $`p,q\ge3`$.
* **Propositions 6–11.** Closed forms of (K2) on block tables: adjacent pairs at the hub switch, the hub reading, the place reading, alternating-sum identities, the vertex-chord law with two free bits, and the twist law at the hub.
* **Theorem 12, Proposition 13, Theorem 14.** Along the cycle $`B`$: the edge-sum law and an invariant height, the place law, the flip chain, the consistency law, the transversal law, and the odd transversal law $`LT(l,k)=0`$ across two sides of an edge of $`A`$.
* **Proposition 15.** An explicit table on $`C_6\vee C_6`$ satisfies the place system and the odd transversal law with both hub chains active, and violates (K2) at a transversal instance with $`l-k`$ even and at a mixed hub instance.
* **Proposition 16.** Under (K2) and the block property, if a cut $`A_x`$ off the hub changes sign at $`b_1`$ and $`B_1`$ meets the leg at $`a_0`$ of a hub edge $`A_j`$, then $`A_x<_{B_1}A_j`$; in place bits, $`A_{m-1}<_{B_1}A_x`$ puts the block of $`B`$ before $`A_x`$ along $`A_{m-1}`$ and $`A_0<_{B_1}A_x`$ puts it after $`A_x`$ along $`A_0`$; the same at $`b_{n-1}`$ with the order along $`B_{n-2}`$ reversed.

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

## Formal verification

Lean proves every numbered statement of the note; the proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`, and `decide` runs only on fixed tables of constant size. The table lists the main declarations;
[the formalization notes](lean/README.md) match all sixteen numbered statements to their declarations.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Theorem 1 | Conway's conjecture as a proposition: every thrackle has $`\lvert E\rvert\le\lvert V\rvert`$ | [`Statement.lean:55`](lean/ConwayThrackle/Statement.lean#L55 "ConwayThrackle.Statement") `Statement` |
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

Outside Lean, argued in the literature and cited: that the pattern of every thrackle satisfies (T) and (K) (I. Filković,
[arXiv:2612.01414v1](https://arxiv.org/abs/2612.01414v1), Proposition 2.7) and that a minimal counterexample is a figure-eight, a
dumbbell or a theta graph (Filković, arXiv:2612.01414v1, Lemma 3.1, with a computer check up to 16 vertices); Theorem 2 covers
cycles without triple points. The bounds and exclusions of the state of the question are Filković, arXiv:2612.01414v1,
Theorem 1.1 and Theorem 1.2 (computer-assisted), and I. Filković, [arXiv:2612.39642](https://arxiv.org/abs/2612.39642),
Theorem 1.1(b) and Theorem 1.2 (computer-assisted, 23 December 2026). The parity laws were proved for drawings by
L. Lovász, J. Pach and M. Szegedy (Discrete Comput. Geom. 18 (1997) 369–376); Theorem 3 proves them for abstract patterns from
(K).

Credits: the library `CurveIndex` of this project (winding index of closed plane curves, its local constancy, the jump at
transverse crossings, corner values) is written on mathlib. No third-party code is copied. The definitions of pattern, leg end,
rank and the conditions (K) and (T) follow Filković's paper; his reproducibility repository
([trivial-si/ctc](https://github.com/trivial-si/ctc), MIT licence for code) was read as text for these definitions only.
R. Fulek and J. Pach, Comput. Geom. 44 (2011) 345–355, was read for the definition of a thrackle and Conway's doubling.

[Guide](GUIDE.pdf) · [Research note](thrackle-pattern-laws-even-eight.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ConwayThrackle`. With Git and Elan installed, build it from this problem directory using the pinned
Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
