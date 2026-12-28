# The dual mean value inequality for polynomials with exactly two distinct critical points: a Lean formalization

This Lean project accompanies the note "The dual mean value inequality for polynomials with exactly two distinct
critical points: a Lean formalization" by SOTA PROJECT.

Lean formalization of a published theorem. The theorem is stated, in the strict form, in an anonymous preprint with its
own Lean project, posted on 8 December 2026: github.com/Visio-Vanitas/dual-smale-conjecture (Apache-2.0), commit
6bbd5c8c, `paper/dual_smale_conjecture.tex` (theorem "Complete All-Degree Full-Plane Two-Cluster Resolution", part 1;
the paper read at commit ae95e8ec of the same day) and `lean/DualSmaleTorus/Round11TwoClusterAllDegrees.lean`
(`twoCluster_max_norm_gt_one_all_degrees`, `dual_smale_of_twoCluster_partition`; the same file at both commits). That
project is read as text and not built. The Lean proof here is ours and proves the non-strict form; it is not a
solution of an open question.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

A run from a clean checkout needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `DualMeanValueTwo.lean`. The main
theorem is `DualMeanValueTwo.main`, of type `DualMeanValueTwo.Statement`; the definitions and the statement are in
`DualMeanValueTwo/Statement.lean`.

| Module | Content |
| --- | --- |
| `DualMeanValueTwo.Statement` | the class P_n, the hypothesis of two distinct critical points, the statement |
| `DualMeanValueTwo.Sanity` | the witness `z - z³/3`, `n ≥ 3`, the extremal polynomial `((z+1)^d - 1)/d` |
| `DualMeanValueTwo.Shifted`, `DualMeanValueTwo.Beta` | the polynomials `S_{a,b}`, disks with diameter `[0, D]`, the minimum principle for the real part, the value identity |
| `DualMeanValueTwo.FejerK`, `DualMeanValueTwo.Reduction` | the Fejér step on the disk with diameter `[0, 1]`, the factorization of f', the reduction to the key inequality |
| `DualMeanValueTwo.RowTwo`, `DualMeanValueTwo.RowTwoSmall` | the multiplicity `2` |
| `DualMeanValueTwo.MinPrinciple`, `DualMeanValueTwo.UnitDisk` | the unit disk for close multiplicities (Pascal convexity) |
| `DualMeanValueTwo.RowThree`, `DualMeanValueTwo.Split` | the tilted Fejér step, the multiplicity `3`, the tilted convexity criterion |
| `DualMeanValueTwo.Mode`, `DualMeanValueTwo.Ode`, `DualMeanValueTwo.ModeLe` | the split at the tangent disk, the differential relation of q, the bound for `K ≤ M` |
| `DualMeanValueTwo.Boundary`, `DualMeanValueTwo.Far`, `DualMeanValueTwo.Proj`, `DualMeanValueTwo.Band` | Eneström–Kakeya, the reduction to the circle, the three parts of the circle, lemmas T and E |
| `DualMeanValueTwo.Main` | the theorem |
| `DualMeanValueTwo.Classes` | the classes with a multiplicity at most `3` (not used by the main theorem) |

## Formal scope

`DualMeanValueTwo.main` proves `Statement`: for every `n ≥ 2` and every `f : ℂ[X]` with `InPn n f`
(`f.natDegree = n`, `f(0) = 0`, `f'(0) = 1`) and `TwoCriticalValues f`, there is `ζ` in the roots of `f'` with
`1/n ≤ ‖f(ζ)/ζ‖`. The hypothesis `TwoCriticalValues f` is `(derivative f).roots.toFinset.card = 2`: the derivative has
exactly two distinct zeros, that is, `f` has exactly two distinct critical points (the name keeps the recorded
fingerprint; it does not refer to the images `f(ζ)`). The multiplicities are not restricted.

The question read is the dual Smale mean value conjecture as quoted in [arXiv:2611.41097v1](https://arxiv.org/abs/2611.41097v1)
(p. 2): "For every f ∈ 𝔓_n, there exists a critical point ζ of f satisfying |f(ζ)/ζ| ≥ 1/n", with `𝔓_n` the class of
[arXiv:2303.17586v1](https://arxiv.org/abs/2303.17586v1) (p. 1), whose conjecture reads "min_{f∈𝔓_n} S(f) = 1/n". `Statement` is this conjecture with one added
hypothesis, `TwoCriticalValues f`. On that class the strict inequality is stated, with a Lean project, in the anonymous
preprint of 8 December 2026 named above; `Statement` is its non-strict form, and `main` is our Lean proof of it.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `DualMeanValueTwo.main`, `DualMeanValueTwo.Statement`, `DualMeanValueTwo.InPn`, `DualMeanValueTwo.TwoCriticalValues` |
| `prop:class` | `DualMeanValueTwo.witness_inPn`, `DualMeanValueTwo.witness_roots`, `DualMeanValueTwo.witness_two`, `DualMeanValueTwo.witness`, `DualMeanValueTwo.witness_main`, `DualMeanValueTwo.card_critical_le`, `DualMeanValueTwo.three_le_of_twoCriticalValues`, `DualMeanValueTwo.derivative_extremal`, `DualMeanValueTwo.extremal_inPn`, `DualMeanValueTwo.extremal_critical`, `DualMeanValueTwo.extremal_value` |
| `lem:reduction` | `DualMeanValueTwo.two_factor`, `DualMeanValueTwo.comp_scale`, `DualMeanValueTwo.value_eq`, `DualMeanValueTwo.expand_factor`, `DualMeanValueTwo.betaPrim_eval_one`, `DualMeanValueTwo.derivative_betaPrim`, `DualMeanValueTwo.increment_eq`, `DualMeanValueTwo.increment_of_derivative`, `DualMeanValueTwo.statement_of_key_on`, `DualMeanValueTwo.statement_of_key`, `DualMeanValueTwo.key_swap` |
| `lem:fejer` | `DualMeanValueTwo.coeff_K`, `DualMeanValueTwo.shiftedS_eq_fejerK`, `DualMeanValueTwo.fejerK_succ`, `DualMeanValueTwo.fejerK_one`, `DualMeanValueTwo.fejer_closed`, `DualMeanValueTwo.re_fejer_nonneg_of_sphere`, `DualMeanValueTwo.re_nonneg_of_sphere`, `DualMeanValueTwo.re_fejer_nonneg_disk`, `DualMeanValueTwo.re_fejerK_nonneg_disk`, `DualMeanValueTwo.re_shiftedS_nonneg_disk`, `DualMeanValueTwo.normSq_le_re_of_one_le_re`, `DualMeanValueTwo.one_le_re_of_one_le_re`, `DualMeanValueTwo.one_le_norm_of_one_le_re`, `DualMeanValueTwo.one_le_norm_of_re_nonneg`, `DualMeanValueTwo.key_of_crescent` |
| `lem:small` | `DualMeanValueTwo.shiftedS_one_right`, `DualMeanValueTwo.key_one`, `DualMeanValueTwo.shiftedS_two_left`, `DualMeanValueTwo.fejer2_nu`, `DualMeanValueTwo.crescent_real`, `DualMeanValueTwo.re_cubic`, `DualMeanValueTwo.key_two`, `DualMeanValueTwo.crescent_bounds_small`, `DualMeanValueTwo.poly_two`, `DualMeanValueTwo.poly_three`, `DualMeanValueTwo.re_fejer2_of_bound`, `DualMeanValueTwo.key_two_small`, `DualMeanValueTwo.key_of_min_le_two` |
| `lem:three` | `DualMeanValueTwo.abel_fejer`, `DualMeanValueTwo.re_sum_nonneg_of_convex`, `DualMeanValueTwo.re_shiftedS_nonneg_tilted`, `DualMeanValueTwo.conv_alg`, `DualMeanValueTwo.conv_three`, `DualMeanValueTwo.re_shiftedS_three_tilted`, `DualMeanValueTwo.b3_identity`, `DualMeanValueTwo.b3Poly_nonneg`, `DualMeanValueTwo.one_le_norm_q_three`, `DualMeanValueTwo.key_three` |
| `lem:disk` | `DualMeanValueTwo.value_one`, `DualMeanValueTwo.pascal`, `DualMeanValueTwo.ibp_diag`, `DualMeanValueTwo.conj_shiftedS`, `DualMeanValueTwo.re_diag_circle`, `DualMeanValueTwo.re_shiftedS_zero_right`, `DualMeanValueTwo.one_le_re_circle`, `DualMeanValueTwo.one_le_re_disk`, `DualMeanValueTwo.key_of_close` |
| `lem:split` | `DualMeanValueTwo.ModeBound`, `DualMeanValueTwo.zeta_mem_of_not_mem`, `DualMeanValueTwo.key_of_mode` |
| `lem:modele` | `DualMeanValueTwo.qc_succ`, `DualMeanValueTwo.q_ode`, `DualMeanValueTwo.hasDerivAt_shiftedS`, `DualMeanValueTwo.deriv_nonneg_of_min`, `DualMeanValueTwo.boundary_poly`, `DualMeanValueTwo.boundary_real`, `DualMeanValueTwo.re_shiftedS_nonneg_mode`, `DualMeanValueTwo.modeBound_of_le` |
| `lem:boundary` | `DualMeanValueTwo.ec`, `DualMeanValueTwo.one_add_shiftedS_eq_ec`, `DualMeanValueTwo.ec_zero`, `DualMeanValueTwo.ec_one`, `DualMeanValueTwo.ec_succ_eq`, `DualMeanValueTwo.ec_succ_le`, `DualMeanValueTwo.ec_pos`, `DualMeanValueTwo.ek_identity`, `DualMeanValueTwo.ek_ne_zero`, `DualMeanValueTwo.q_ne_zero_of_mem_ball`, `DualMeanValueTwo.modeBound_of_sphere` |
| `lem:far` | `DualMeanValueTwo.one_le_norm_far`, `DualMeanValueTwo.re_one_sub_mul`, `DualMeanValueTwo.one_le_norm_of_proj`, `DualMeanValueTwo.norm_one_sub_le_of_index`, `DualMeanValueTwo.cert_two`, `DualMeanValueTwo.cert_three`, `DualMeanValueTwo.cert_four`, `DualMeanValueTwo.cert_five`, `DualMeanValueTwo.cert_six`, `DualMeanValueTwo.sum_le_re_one_sub_mul`, `DualMeanValueTwo.im_mul_im_pow_nonneg`, `DualMeanValueTwo.one_le_re_of_im`, `DualMeanValueTwo.re_pow_polar`, `DualMeanValueTwo.tail_sum`, `DualMeanValueTwo.hardZone_far` |
| `lem:far`, lemma T of the proof | `DualMeanValueTwo.trig_band`, `DualMeanValueTwo.exp_neg_le_band` |
| `lem:far`, lemma E of the proof | `DualMeanValueTwo.five_sevenths_le_ec`, `DualMeanValueTwo.one_le_ec_mul_exp`, `DualMeanValueTwo.le_of_pi_sq_le` |
| Section 5, the proof of `thm:main` | `DualMeanValueTwo.statement_of_mode`, `DualMeanValueTwo.statement_of_modeBound_far`, `DualMeanValueTwo.modeBound_of_hardZone`, `DualMeanValueTwo.statement_of_hardZone`, `DualMeanValueTwo.main` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, `S_{a,b}` | `DualMeanValueTwo.shiftedS` |
| Section 2, the disk `Δ(D)` with diameter `[0, D]` and its circle `Γ(D)` | `DualMeanValueTwo.mem_closedBall_iff`, `DualMeanValueTwo.mem_sphere_iff` |
| Section 2, the key inequality `K_{k,m}(t)` | `DualMeanValueTwo.KeyAt` |
| Section 3, the Fejér kernel `K_b` and `G_k(m)` | `DualMeanValueTwo.fejer`, `DualMeanValueTwo.fejerK` |
| Section 3, the tilted coefficients | `DualMeanValueTwo.tilt` |
| Section 4, the assertion `B(K, M)` | `DualMeanValueTwo.ModeBound` |
| Section 4, the circle in the coordinate `z = x/D` | `DualMeanValueTwo.HardZone`, `DualMeanValueTwo.farRad`, `DualMeanValueTwo.farP` |

In Lean the proof of `thm:main` composes `statement_of_hardZone` with `hardZone_far`. `modeBound_of_hardZone` treats the
points of the circle where the real inequality `1 - r² ≤ ((1 - r) P(r))²` (`r = |z|`) holds by the quantitative
Eneström–Kakeya bound (`DualMeanValueTwo.qek`, `DualMeanValueTwo.one_le_norm_of_real`) and the other points by
`hardZone_far`, which is Lemma 11 of the note on the whole circle.

Not used in the note: `DualMeanValueTwo.statement_of_mult_le_two`, `DualMeanValueTwo.key_of_min_le_three`,
`DualMeanValueTwo.statement_of_mult_le_three`, `DualMeanValueTwo.statement_of_mult_le_three_or_close` (the statement
on the subclasses with a critical point of multiplicity at most `2` or `3`, or with multiplicities differing by at
most `1`), `DualMeanValueTwo.value_identity`, `DualMeanValueTwo.one_le_re_ball`,
`DualMeanValueTwo.boundary_of_far`, `DualMeanValueTwo.statement_of_far_boundary`, `DualMeanValueTwo.one_le_re_of_norm_q_le`,
`DualMeanValueTwo.key_of_boundary`, `DualMeanValueTwo.statement_of_split`, `DualMeanValueTwo.statement_of_B`,
`DualMeanValueTwo.conv_of_inner`, `DualMeanValueTwo.conv_of_a`, `DualMeanValueTwo.modeBound_one`,
`DualMeanValueTwo.hardZone_of_le`, `DualMeanValueTwo.CharBand`, `DualMeanValueTwo.charBand_of_le_six`,
`DualMeanValueTwo.one_le_norm_of_charBand`, `DualMeanValueTwo.statement_of_charBand`,
`DualMeanValueTwo.re_shiftedS_two_nonneg`, `DualMeanValueTwo.re_shiftedS_three_nonneg`,
`DualMeanValueTwo.re_shiftedS_one_nonneg` (lemmas and reductions of other arguments, proved and not used by `main`).

## Outside the Lean project

### Cited from the literature
* The conjecture as quoted: [arXiv:2611.41097v1](https://arxiv.org/abs/2611.41097v1) (Kayumov, Khammatova), p. 2; the class `𝔓_n`, `S(f)` and the form
  `min S(f) = 1/n`: [arXiv:2303.17586v1](https://arxiv.org/abs/2303.17586v1) (Hinkkanen, Kayumov, Khammatova), p. 1; the dual problem, `P*(z) = (z+1)^d - 1` with
  `T(P*, 0) = 1/d`, and the conjecture `L(d) = 1/d`: [arXiv:0906.4605v1](https://arxiv.org/abs/0906.4605v1) (Dubinin, Sugawa), p. 2.
* The status as reported in [arXiv:2611.41097v1](https://arxiv.org/abs/2611.41097v1), pp. 2–3 (the general case open at the time of that report, Tischler's conservative
  polynomials and `n ≤ 4`; the minimal-modulus approach up to `n ≤ 7`; the functional `F_n` and critical points on one
  ray); Theorem 1 of [arXiv:2303.17586v1](https://arxiv.org/abs/2303.17586v1) (`n = 7`). Tischler's paper (cited, not read, as reported in both), the paper
  of Hinkkanen, Kayumov and Khammatova for `n = 5, 6` (cited, not read, as reported in [arXiv:2303.17586v1](https://arxiv.org/abs/2303.17586v1), p. 2) and
  the paper on one ray (cited, not read, as reported in [arXiv:2611.41097v1](https://arxiv.org/abs/2611.41097v1), p. 3).
* Goel's large-degree claim with a non-effective threshold: [arXiv:2608.27047v2](https://arxiv.org/abs/2608.27047v2) (Jatar, Ng), p. 3, and the description of
  Zenodo record 24792878 (version 1.63), which also lists the sharp bound for critical points on a circle centered at the
  regular point (proved independently by Bešević); the text of the record not read.
* Besevic's claim for degree `n = 11` (Lean reduction plus a branch-and-bound certificate checked outside Lean):
  README of github.com/ivan-fr/dual-smale-n11, read on 2026-12-04; the repository not built.
* The polynomial `P_9` with exactly two critical points and `|P_9(1)| ≈ 0.00169`: [arXiv:2608.27047v2](https://arxiv.org/abs/2608.27047v2), p. 3.
* Anonymous preprint with a Lean project, github.com/Visio-Vanitas/dual-smale-conjecture (Apache-2.0), commit 6bbd5c8c
  (2026-12-08T09:11Z; files read at ae95e8ec of the same day, the two-cluster file byte-identical), read as text, not
  built: part 1 of the theorem "Complete All-Degree Full-Plane Two-Cluster Resolution" (`max(|v_in|, |v_out|) > 1` for
  every `k, m ≥ 1` and every `c_1 ∈ ℂ^× \ {1}`) with the Lean claims `twoCluster_max_norm_gt_one_all_degrees` and
  `dual_smale_of_twoCluster_partition`; the method sentences (Eneström-Kakeya telescoping on harmonic Möbius tangent
  disks; universal all-multiplicity Fejér convexity, `fejerBinomRatio_second_diff_nonneg`, `twoCluster_fejer_disk`);
  the three-cluster claims named in (Q1). Cited in the abstract, Section 1, the remark on [VV], Section 3, the proof of
  Lemma 10, (Q1) and (Q3).
* The Eneström-Kakeya argument with the maximum modulus principle on a disk: Besevic, proof of the "Exact All-Degree
  Single-Outlier / Diagonal GWS Theorem" (`paper/dual_smale_pascal_hierarchy.tex`), credited in the proof of Lemma 10.
* Besevic, github.com/ivan-fr/dual-smale-pascal-hierarchy, commit e52ee9a1 (2026-11-29), read as text, not built: the
  claim `two_cluster_dominant_dual_smale` (file `lean/DualSmalePascal/DiagonalTwoCluster.lean`), the "Exact All-Degree
  Single-Outlier / Diagonal GWS Theorem", the statement of Lemma 7 with its method (Pascal convexity, the monomial
  boundary identity, the minimum principle; Section 2 of `paper/dual_smale_pascal_hierarchy.tex`), and the existence of
  `θ` with `Re F_{a,b}(e^{iθ}) < 1` for `b ≥ a + 2`. The Lean proof of Lemma 7 here is ours.
* Teng Zhang, [*Remarks on Smale's mean value conjecture and a proof of its dual*](https://hexagonmath.org/2612.03671v1),
  `hexagon:2612.03671v1`, 19 December 2026, 332 pages. The abstract of this unrefereed preprint claims
  the full dual conjecture and a classification of all equality cases. Conjecture 1.9, (1.11) on p. 5,
  uses the normalization of `InPn`. The equality discussion on p. 14 claims that the maximum exceeds
  `1/n` whenever `p'` has at least two distinct zeros, hence on the class of `Statement`.
  Equation (1.35) gives the claimed equality family `p(z) = (1 − (1 − cz)ⁿ)/(nc)` for `c ≠ 0`.
  Hexagon credits Zhang and describes the text as partly human-written and partly AI-generated,
  with human checking and understanding reported for all parts. We have not independently verified the proof.

### Reading of the source
* The anonymous preprint of 8 December 2026 claims the strict inequality on this same class and includes
  a Lean project. Our proof of the non-strict inequality was published on 11 December 2026.
* The reading that `Statement` is the non-strict form of part 1 of the theorem "Complete All-Degree Full-Plane
  Two-Cluster Resolution" of that preprint.

### Scope
* The note of 11 December 2026 listed three questions beyond `Statement`. They concern three or more distinct
  critical points (Q1), the full conjecture (Q2) and strictness on this class (Q3). The strict inequality
  on the class (Q3) and some three-cluster configurations (Q1) are claimed in the anonymous preprint of 8 December 2026.
  [Teng Zhang’s unrefereed preprint](https://hexagonmath.org/2612.03671v1) of 19 December 2026 claims all three conclusions,
  including strictness in (Q3). We have not independently verified its proof. The Lean result here is non-strict.
