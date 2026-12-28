# Laws of abstract thrackle patterns on the even figure-eight

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `ConwayThrackle.lean`; it imports every module of the library `ConwayThrackle`, which in turn uses the
library `CurveIndex` (winding index of closed plane curves). Conway's thrackle conjecture is the proposition
`ConwayThrackle.Statement` (`ConwayThrackle/Statement.lean`): every finite simple graph with a `ConwayThrackle.Thrackle`
has at most as many edges as vertices. `Statement` is a definition. The conjecture remains unproved here.
The package proves the 22 numbered results below. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`. The tactic `decide` is used only on
fixed tables of constant size.

## Formal scope

* `Thrackle G`: points for the vertices, and for every edge a smooth injective regular arc on `[0, 1]` joining its ends and
  avoiding the other vertex points, such that two distinct edges meet in exactly one point, a common end or a transverse crossing
  interior to both. `Statement`: for every finite type `V` and simple graph `G` on `V`, a thrackle of `G` has at most `|V|`
  edges.
* `Gen.Pattern G` (Filković, Definition 2.1): on a graph with directed edges, a sign `sgn(e, f) = -sgn(f, e) ∈ {±1}` for
  independent edges, a linear order `<_e` on the edges independent of `e`, and a rotation system `rot u a b c`.
* `Gen.legEnd`, `Gen.MeetsLeg` (Definition 2.4): the end `E(e, z)` of the leg of `e` at `z` after cutting along `r`, and the
  meeting of an edge with a leg. `Gen.CondK1`, `Gen.CondK2`, `Gen.CondK`: conditions (K1), (K2) and their conjunction;
  `Gen.CondT`: condition (T) (Definition 2.2).
* `Glue.eight hm hn`: the figure-eight of the directed cycles `A` (edges `inl i`) and `B` (edges `inr j`) glued at the hub
  `a₀ = b₀`. `Gen.xfc_S`, `Gen.xfc_T`: the edges of `B` and of `A`. `Gen.xfc_b1`, `Gen.xfc_b2`: the hub bits
  `rot(h; A_{m-1}, B_{n-1}, A₀)` and `rot(h; A_{m-1}, B₀, A₀)`; `Gen.xfc_rho0`: both bits false (the touching rotation).
  `Gen.xfc_F p q`: `3 ≤ p`, `3 ≤ q`, `9 ≤ p + q`.
* `Gen.Block P S T`: along every edge of `S` no edge of `S` lies between two edges of `T`; `Gen.BlockTable P S T`: both
  `Block P S T` and `Block P T S`. `Gen.jblk_noSwitchA`, `Gen.jblk_noSwitchB`: along every edge of `B` (of `A`), two
  consecutive edges of the other cycle lie on the same side of every edge of the same cycle.
* `Gen.EightQuestion p q`: no pattern on `Glue.eight (2p) (2q)` satisfies (T) and (K) (Filković, Section 5, item 2).
  `Gen.EightHub.nb3_NoBlock3`, `Gen.EightHub.nb3_NoSw3`, `Gen.EightHub.nb3_XF`: for all `p, q ≥ 3`, no (K)-pattern on the
  even eight is a block table; every (K)-pattern with the touching rotation has no switch; no (K)-pattern has the touching
  rotation. `Gen.xfc_CPLC`, `Gen.xfc_BLK`, `Gen.xfc_O10F`, `Gen.EightHub.cplc_NoBlock`: the same kind of statements on the
  family `xfc_F` (no block table with the touching rotation; every (K)-pattern with the touching rotation is a block table; no
  (K)-pattern with the touching rotation; no block table).
* `Gen.jmir_pat P`: the mirror pattern (same orders, signs negated, rotations reversed). `Gen.DEmb`: an embedding of graphs with
  directed edges; `Gen.GCycle`, `Gen.GTheta`: a cycle and a theta graph in a graph.
* `Gen.EightHub.omg_Pi P j x`: the place bit, true when along the edge `A_j` some edge of `B` comes
  before `A_x` (on a block table: the block of `B` precedes `A_x`).
* `Gen.EightHub.N3H` and `MalNo.T`: two fixed patterns on `Glue.eight 6 6`, used as witnesses of non-implication.
* `Gen.EightHub.swapEmb`, `Gen.EightHub.swapPat P`: the isomorphism `Glue.eight hn hm → Glue.eight hm hn` that exchanges the
  two cycles, and the pattern pulled back along it (the pattern seen from the other cycle).
* `Gen.EightHub.noSwA3`: for all `p, q ≥ 3`, no (K)-pattern on `Glue.eight (2p) (2q)` has a switch along `B`
  (`jblk_noSwitchA`), with no hub condition. `Gen.EightHub.noSwDiag p`, `Gen.EightHub.noBlockDiag p`: the no-switch law
  with `ρ₀` and the no-block law on the diagonal eight `Glue.eight (2p) (2p)`.
* `Gen.EightHub.cupLegs P x v w`, `Gen.EightHub.cupRhs P x v w`: the left and the right side of (K2) along `A_x` for the
  cups at `b_v` and `b_w` (the cup at `b_v`: the leg of `B_{v-1}` after the cut and the leg of `B_v` before it).
  `Gen.EightHub.cutRank P x a`: the number of edges of `B` before `B_a` along `A_x`; `Gen.EightHub.cutPot P x a`: this
  rank plus the bit `[sgn(B_a, A_x) ≠ 1]` in `ZMod 2` (read along `B_s` through `swapPat`).
* `Gen.vtxPot P r z w f₁ f₂ e`: the vertex potential, the two terms of `e` in (K2) against the pair `(f₁, f₂)` at `w`
  plus the bit `[E(e, z) ∈ (E(f₁, w), E(f₂, w))]`.
* `EvenTouch.P10`, `SignSys.P10`: Conway's doubling of the pentagram, a pattern on `C₁₀` (both are
  `Double.dbl (k := 5)` of `pentagram`). `Gen.EightHub.checkO`, `Gen.EightHub.tablePos`: the order
  `B_1, B_0, B_9, B_2, …, B_8` along `A_x` for odd `x`, reversed for even `x`. `Gen.EightHub.columnS`,
  `Gen.EightHub.columnOB`: the sign bit `a mod 2` of `sgn(A_a, B_b)` and the index order of the edges of `A`.

## Literature and scope

Filković's [first preprint](https://arxiv.org/abs/2612.01414v1) gives the conditions (T) and (K).
His [second preprint](https://arxiv.org/abs/2612.39642v1) reports computer-assisted exclusions for even
figure-eights with both cycle lengths at least six and total length at most 22. The [record](../README.md)
lists the bounds from the literature. Those external computations are outside this Lean project.
Theorem 17(c) gives a criterion for excluding (K)-patterns on equal cycles. It leaves the two required laws open.
Proposition 21(b)–(d) rules out specific sign and order classes on `C₁₀ ∨ C₁₀` under (K2) alone.

## Numbered statements

| Note | Lean declarations |
| --- | --- |
| Theorem 1(a), restriction | `ConwayThrackle.Draw.O6Restrict.restrict` |
| Theorem 1(b), pullback | `ConwayThrackle.Gen.DEmb.condK_comap` |
| Theorem 1(c), bicyclic structure | `ConwayThrackle.Gen.bicyclic_of_card` |
| Theorem 2 | `ConwayThrackle.Draw.O6cyc`, `ConwayThrackle.Draw.rankParity_drawing`, `ConwayThrackle.RankParity.rankParity` |
| Theorem 3 | `ConwayThrackle.Gen.dumbbell_law`, `ConwayThrackle.Gen.figureEight_law`, `ConwayThrackle.Gen.theta_law`, `ConwayThrackle.Gen.no_four_cycle`, `ConwayThrackle.Gen.parity_laws` |
| Theorem 4 | `ConwayThrackle.Gen.jmir_condK`, `ConwayThrackle.Gen.jmir_pat` |
| Theorem 5 | `ConwayThrackle.Gen.xfc_hub_par`, `ConwayThrackle.Gen.EightHub.nb3_XF_iff`, `ConwayThrackle.Gen.EightHub.nb3_eightQuestion`, `ConwayThrackle.Gen.xfc_O10F_iff`, `ConwayThrackle.Gen.EightHub.cplc_CPLC_iff_noBlock`, `ConwayThrackle.Gen.jblk_blk_iff`, `ConwayThrackle.Gen.jmir_eightQuestion`, `ConwayThrackle.Gen.EightQuestion` |
| Proposition 6 | `ConwayThrackle.Gen.hub_switch_first`, `ConwayThrackle.Gen.hub_switch_last`, `ConwayThrackle.Gen.hub_switch_first'`, `ConwayThrackle.Gen.hub_switch_last'` |
| Proposition 7 | `ConwayThrackle.Gen.EightHub.hub_cf`, `ConwayThrackle.Gen.EightHub.hubR_hub_eq` |
| Proposition 8 | `ConwayThrackle.Gen.EightHub.piR_read`, `ConwayThrackle.Gen.EightHub.piR_eight` |
| Proposition 9 | `ConwayThrackle.Gen.EightHub.xfAlt_telescope`, `ConwayThrackle.Gen.EightHub.xfAlt_sum_of_hub`, `ConwayThrackle.Gen.EightHub.cpl_alt`, `ConwayThrackle.Gen.EightHub.cpl_K`, `ConwayThrackle.Gen.EightHub.cpl_sum`, `ConwayThrackle.Gen.EightHub.cplc_sumM` |
| Proposition 10 | `ConwayThrackle.Gen.EightHub.cplc_all`, `ConwayThrackle.Gen.EightHub.cplc_free` |
| Proposition 11 | `ConwayThrackle.Gen.EightHub.cplc_dc`, `ConwayThrackle.Gen.EightHub.cplc_tau_eq`, `ConwayThrackle.Gen.EightHub.cplc_dc_tau`, `ConwayThrackle.Gen.EightHub.cplc_rho0X` |
| Theorem 12 | `ConwayThrackle.Gen.EightHub.omg_edgeSum`, `ConwayThrackle.Gen.EightHub.omg_segment`, `ConwayThrackle.Gen.EightHub.omg_malNo_fail` |
| Proposition 13 | `ConwayThrackle.Gen.EightHub.omg_place`, `ConwayThrackle.Gen.EightHub.omg_flip`, `ConwayThrackle.Gen.EightHub.omg_flipChain`, `ConwayThrackle.Gen.EightHub.omg_consist` |
| Theorem 14 | `ConwayThrackle.Gen.EightHub.omg_transversal`, `ConwayThrackle.Gen.EightHub.omg_tvOdd`, `ConwayThrackle.Gen.EightHub.omg_bet_otherSide` |
| Proposition 15 | `ConwayThrackle.Gen.EightHub.N3H`, `ConwayThrackle.Gen.EightHub.n3h_blockTable`, `ConwayThrackle.Gen.EightHub.n3h_flip`, `ConwayThrackle.Gen.EightHub.n3h_place`, `ConwayThrackle.Gen.EightHub.n3h_chain`, `ConwayThrackle.Gen.EightHub.n3h_transversal_fail`, `ConwayThrackle.Gen.EightHub.n3h_hubMix_fail`, `ConwayThrackle.Gen.EightHub.n3h_not_condK2`, `ConwayThrackle.Gen.EightHub.n3h_tvOdd` |
| Proposition 16 | `ConwayThrackle.Gen.EightHub.hubMixed_succ`, `ConwayThrackle.Gen.EightHub.hubMixed_pred`, `ConwayThrackle.Gen.EightHub.meetsLeg_hubIn`, `ConwayThrackle.Gen.EightHub.meetsLeg_hubOut`, `ConwayThrackle.Gen.EightHub.hubMixed_succ_last`, `ConwayThrackle.Gen.EightHub.hubMixed_succ_first`, `ConwayThrackle.Gen.EightHub.hubMixed_pred_last`, `ConwayThrackle.Gen.EightHub.hubMixed_pred_first` |
| Theorem 17 | `ConwayThrackle.Gen.EightHub.swapPat`, `ConwayThrackle.Gen.EightHub.condK_swapPat`, `ConwayThrackle.Gen.EightHub.block_swapPat`, `ConwayThrackle.Gen.EightHub.noSwitchA_of_rho0`, `ConwayThrackle.Gen.EightHub.noSwA3`, `ConwayThrackle.Gen.EightHub.nb3_NoSw3_iff_noSwA3`, `ConwayThrackle.Gen.EightHub.noSwDiag`, `ConwayThrackle.Gen.EightHub.noBlockDiag`, `ConwayThrackle.Gen.EightHub.noSwDiag_iff_blockTable`, `ConwayThrackle.Gen.EightHub.noK_diag_iff`, `ConwayThrackle.Gen.EightHub.eightQuestion_diag`, `ConwayThrackle.Gen.EightHub.condK_diag_splits` |
| Theorem 18 | `ConwayThrackle.Gen.turn_law_pos`, `ConwayThrackle.Gen.turn_law_neg`, `ConwayThrackle.Gen.EightHub.eight_constWord_turn_signs` |
| Theorem 19 | `ConwayThrackle.Gen.EightHub.cupLegs`, `ConwayThrackle.Gen.EightHub.cupRhs`, `ConwayThrackle.Gen.EightHub.cupLegs_rhs`, `ConwayThrackle.Gen.EightHub.cupCount_parity_all`, `ConwayThrackle.Gen.EightHub.cupCount_odd_ten`, `ConwayThrackle.Gen.EightHub.cutRank`, `ConwayThrackle.Gen.EightHub.cup_rank_parity`, `ConwayThrackle.Gen.EightHub.cupLegs_cut_free` |
| Theorem 20 | `ConwayThrackle.Gen.EightHub.cutPot`, `ConwayThrackle.Gen.EightHub.rank_shift`, `ConwayThrackle.Gen.EightHub.cutRes_cut_free`, `ConwayThrackle.Gen.EightHub.cutPot_closed`, `ConwayThrackle.Gen.EightHub.hubRank_parity_swap`, `ConwayThrackle.Gen.EightHub.hubRank_even_swap` |
| Proposition 21 | `ConwayThrackle.RankParity.TenSigns.sgn_P10_or_neg`, `ConwayThrackle.Gen.EightHub.p10_dist_two`, `ConwayThrackle.Gen.EightHub.column_p10_no_carrier`, `ConwayThrackle.Gen.EightHub.columnS`, `ConwayThrackle.Gen.EightHub.columnOB`, `ConwayThrackle.Gen.EightHub.columnB_no_carrier`, `ConwayThrackle.Gen.EightHub.tablePos`, `ConwayThrackle.Gen.EightHub.checkPos`, `ConwayThrackle.Gen.EightHub.checkO`, `ConwayThrackle.Gen.EightHub.tableCut_no_carrier` |
| Proposition 22 | `ConwayThrackle.Gen.vtxPot`, `ConwayThrackle.Gen.vtxPot_eq`, `ConwayThrackle.Gen.EightHub.hubSame_eq`, `ConwayThrackle.Gen.EightHub.hubSame_block`, `ConwayThrackle.Gen.EightHub.omg_Pi` |
