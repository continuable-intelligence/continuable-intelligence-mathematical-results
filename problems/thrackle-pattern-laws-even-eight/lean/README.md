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
has at most as many edges as vertices. The package proves the sixteen numbered statements of the note; the numbering below is
that of the note. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`; `decide` is used only on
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

## Numbered statements

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `ConwayThrackle.Statement`, `ConwayThrackle.Thrackle`, `ConwayThrackle.Draw.O6Restrict.restrict`, `ConwayThrackle.Gen.DEmb.condK_comap`, `ConwayThrackle.Gen.bicyclic_of_card` |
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
