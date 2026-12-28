# An upper bound for the measure of non-Kochen-Specker sets

This Lean project accompanies the note "An upper bound for the measure of non-Kochen-Specker sets" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `KSMeasure.lean`. The main theorem is `KSMeasure.main`, of type
`KSMeasure.Statement`; the definitions and the statement are in `KSMeasure/Statement.lean`.

## Formal scope

The source [arXiv:2403.05230v2](https://arxiv.org/abs/2403.05230v2) asks for a non-KS set of maximal measure and gives no
number for an upper bound (the note applies its Proposition 12 to the thirty-one rays of Conway and Kochen and obtains `30/31`; see
"Argued in the note"); Appleby,
[arXiv:quant-ph/0308114](https://arxiv.org/abs/quant-ph/0308114), proved that the supremum is less than one. The bound `24/25` is ours. `Statement` says: every non-KS set `A` of the unit sphere of
`ℝ³` (Definition 3 of the source; `A` measurable, the valuation arbitrary) has surface measure at most
`24/25` of the total surface measure.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `KSMeasure.main`, `KSMeasure.missing_weight`, `KSMeasure.colouring` |
| `lem:ck` | `KSMeasure.ck31`, `KSMeasure.idx`, `KSMeasure.ck31_sub_rays`, `KSMeasure.idx_injective`, `KSMeasure.ck31_canon_injective`, `KSMeasure.ray37`, `KSMeasure.rays37`, `KSMeasure.rays37_nodup`, `KSMeasure.canon_ray37`, `KSMeasure.ray37_injective`, `KSMeasure.idx_range` |
| `lem:branch` | `KSMeasure.branch` |
| `prop:two` | `KSMeasure.two_missing`, `KSMeasure.frames_spec` |
| `prop:average` | `KSMeasure.share_mul`, `KSMeasure.share_const`, `KSMeasure.surface_act`, `KSMeasure.exists_act` |
| Section 1, the definitions | `KSMeasure.IsNonKS`, `KSMeasure.surface`, `KSMeasure.Statement` |
| Section 1, caps; the whole sphere | `KSMeasure.isNonKS_of_no_orthogonal`, `KSMeasure.isNonKS_cap`, `KSMeasure.not_isNonKS_univ` |
| Section 2, rays and colourings | `KSMeasure.heavy`, `KSMeasure.light`, `KSMeasure.canon`, `KSMeasure.Colouring`, `KSMeasure.rayA` |
| Section 3, the group and its action | `KSMeasure.G`, `KSMeasure.act`, `KSMeasure.haarG`, `KSMeasure.share` |

## Outside the Lean project

### Cited from the literature
* The list `v1, ..., v31` of the thirty-one rays of Conway and Kochen, from Trandafir and Cabello, [arXiv:2501.11640v3](https://arxiv.org/abs/2501.11640v3),
  Appendix H, display (33), in Lemma `lem:ck`; it is written out in `KSMeasure.ck31`; its containment in the
  thirty-seven rays, the distinctness of its rays and the six rays left out are checked in Lean (row `lem:ck`).
* Definition 3 (non-KS sets), the problem of a non-KS set of maximal measure, the construction of normalized measure
  `2 - √2 + √2 ln 2 / π ≈ 0.8978` (the lower bound `0.8978`), Conjecture 11, and Proposition 12, from Williams and Constantin, [arXiv:2403.05230v2](https://arxiv.org/abs/2403.05230v2), in the first remark of Section 1.
* Appleby, [arXiv:quant-ph/0308114](https://arxiv.org/abs/quant-ph/0308114) (Section 2, Lemma 2 and Appendix A): the deficit `d_B = 1 - sup μ` is positive for Borel sets
  and arbitrary colourings, his lower bound of the deficit for the set of Conway and Kochen is less than `0.013`, and his
  sentence on the values of the deficits, in the first remark of Section 1.
* The extremal densities of sets without orthogonal pairs and without orthogonal triples from the preprints [arXiv:2611.23097v1](https://arxiv.org/abs/2611.23097v1)
  and [arXiv:2610.27523v1](https://arxiv.org/abs/2610.27523v1), in the remark on measurable valuations.

### Reading of the source
* That `KSMeasure.ck31`, written out by hand, is the list (33) of Appendix H of Trandafir and Cabello (Lemma `lem:ck`).
* That no number for an upper bound was found in [arXiv:2403.05230v2](https://arxiv.org/abs/2403.05230v2), and that in the notation of Appleby Theorem 1 says
  `d_B ≥ 1/25`, in the first remark of Section 1.
* That the arguments for measurable valuations average the two classes separately and do not apply to valuations that are not
  measurable, and that no upper bound below `30/31` for arbitrary valuations was found (search of 24 November 2026), in the remark
  on measurable valuations.

### Scope
* Conjecture 11 of Williams and Constantin, that the construction of measure `0.8978` is the largest, is the next question.

### Argued in the note
* The value `30/31`: Proposition 12 of Williams and Constantin with `n = 31`, the thirty-one rays of Conway and Kochen, gives
  measure at most `1 - 1/31` (first remark of Section 1).
* For a non-KS set with a valuation `v` whose classes `{v = 1}` and `{v = 0}` are measurable: `{v = 1}` contains no orthogonal
  pair and `{v = 0}` no orthogonal triple, so the measure of the set is at most the sum of the two extremal densities, which
  with the densities of [arXiv:2611.23097v1](https://arxiv.org/abs/2611.23097v1) and [arXiv:2610.27523v1](https://arxiv.org/abs/2610.27523v1) gives `7/11 + 1 - 1/√2 ≈ 0.9293` (remark on measurable
  valuations).
