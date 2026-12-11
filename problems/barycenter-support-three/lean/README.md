# The largest minimal support of a Wasserstein barycenter of three uniform three-point measures

This Lean project accompanies the note "The largest minimal support of a Wasserstein barycenter of three uniform three-point measures" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in `lean-toolchain` and the
dependencies in `lake-manifest.json`.

The entry point is `BarycenterSupport.lean`. The main theorem is `BarycenterSupport.main`, of type `BarycenterSupport.Statement`; the
definitions and the statement are in `BarycenterSupport/Statement.lean`.

## Formal scope

`E d` is `EuclideanSpace ℝ (Fin d)`. `uniform x = ∑ a, (n : ℝ≥0∞)⁻¹ • dirac (x a)` for `x : Fin n → E d`, so coincident points are counted
with multiplicity. `IsCoupling μ ν π` says that the marginals of `π` are `μ` and `ν`; `w2sq μ ν` is the infimum over couplings of
`∫⁻ edist p.1 p.2 ^ 2 ∂π`, with values in `[0, ∞]`. `IsBarycenter μ ν`: `ν` is a probability measure and `∑ i, w2sq (μ i) ν` is at most the
same sum for every probability measure `ν'`. `CarriedBy ν k`: some finite set of at most `k` points has a complement of measure zero.
`Statement` says: for every `d` and all `x y z : Fin 3 → E d` some barycenter of the three uniform measures is carried by `7` points; and for
some `d` and `x y z` no barycenter is carried by `6` points. The witness is `px`, `py`, `pz` in dimension `18` (`BarycenterSupport.lower_config`).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BarycenterSupport.main`, `BarycenterSupport.first_conjunct`, `BarycenterSupport.lower`, `BarycenterSupport.lower_config` |
| `lem:mean` | `BarycenterSupport.sum_sq_eq`, `BarycenterSupport.cost_le`, `BarycenterSupport.ofReal_cost_le` |
| `lem:plan` | `BarycenterSupport.isCompact_plans`, `BarycenterSupport.exists_optimal`, `BarycenterSupport.exists_kernel`, `BarycenterSupport.reduce`, `BarycenterSupport.shrink`, `BarycenterSupport.exists_optimal_card_le` |
| `lem:upper` | `BarycenterSupport.isProbabilityMeasure_meanMeasure`, `BarycenterSupport.carriedBy_meanMeasure`, `BarycenterSupport.map_fst_x`, `BarycenterSupport.map_fst_y`, `BarycenterSupport.map_fst_z`, `BarycenterSupport.upper` |
| `lem:split` | `BarycenterSupport.ae_sum_share`, `BarycenterSupport.part_univ`, `BarycenterSupport.sum_part`, `BarycenterSupport.sum_part_cost`, `BarycenterSupport.decompose` |
| `lem:glue` | `BarycenterSupport.family_ae`, `BarycenterSupport.mix`, `BarycenterSupport.glue`, `BarycenterSupport.glue_le`, `BarycenterSupport.ofReal_le_sum_w2sq` |
| `lem:config` | `BarycenterSupport.card_S`, `BarycenterSupport.f_eq_zero`, `BarycenterSupport.f_ge`, `BarycenterSupport.isPlan_gstar`, `BarycenterSupport.sum_gstar_f`, `BarycenterSupport.mass_le_f`, `BarycenterSupport.rigid` |
| `lem:points` | `BarycenterSupport.inner_xy`, `BarycenterSupport.inner_xz`, `BarycenterSupport.inner_yz`, `BarycenterSupport.cost_eq_inner`, `BarycenterSupport.cost_eq`, `BarycenterSupport.V_eq`, `BarycenterSupport.mean_injective`, `BarycenterSupport.px_injective`, `BarycenterSupport.py_injective`, `BarycenterSupport.pz_injective` |

Some further facts:

| Note | Lean declarations |
| --- | --- |
| Section 1, barycenters exist for every configuration | `BarycenterSupport.exists_barycenter` |
| Section 1, a uniform measure on three points has mass one | `BarycenterSupport.uniform_univ` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: the bound of Theorem 2 of Anderes, Borgwardt and Miller, Example 1 and
  Corollary 1 of Emami and Pass, the Birkhoff-von Neumann theorem (cited, not read; as recalled by Emami and Pass), and the description of barycenters through optimal
  multi-marginal plans going back to Agueh and Carlier (cited, not read) and to Anderes, Borgwardt and Miller.

### Reading of the source
* That part (i) of Theorem 1 is the case `N = 3`, `|supp μ_i| ≤ 3` of the bound of Anderes, Borgwardt and Miller, and that the
  value of `s(3, 3)` was not found in the literature (remark of Section 1).

### Scope
* `s(N, n)` for `(N, n) ≠ (3, 3)`, the planar value of `s(3, 3)`, and the least dimension of a witness of the second conjunct are
  the next questions, stated in "Further questions".
