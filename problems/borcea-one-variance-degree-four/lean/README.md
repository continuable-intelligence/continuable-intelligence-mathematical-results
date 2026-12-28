# Borcea's mean deviation conjecture in degree four

This Lean project accompanies the note "Borcea's mean deviation conjecture in degree four" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The initial build needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The two
certificate modules `BorceaDegreeFour/CertL.lean` and `BorceaDegreeFour/CertU.lean` take the
longest to check.

The entry point is `BorceaDegreeFour.lean`. The main theorems are `BorceaDegreeFour.main`, of type
`BorceaDegreeFour.Statement`, and `BorceaDegreeFour.main_real_extreme`, of type
`BorceaDegreeFour.StatementRealExtreme`; the definitions and the statements are in
`BorceaDegreeFour/Statement.lean`. The corollary `BorceaDegreeFour.main_all_p` (every `p ≥ 1`) is in
`BorceaDegreeFour/AllP.lean`.

## Formal scope

`pVariance p F` is the `p`-variance of Khavinson, Pereira, Putinar, Saff and Shimorin
([arXiv:1010.5167v2](https://arxiv.org/abs/1010.5167v2), Definition 2.1), with the zeros counted with multiplicity and the minimum over
centres written as an infimum.

* `Statement`: for every complex polynomial `F` of degree four and every zero `a` of `F`, some
  zero `ζ` of `F'` satisfies `‖a - ζ‖ ≤ pVariance 1 F`. This is the case `n = 4` of Borcea's
  variance conjecture at `p = 1` in the zero-by-zero form of Zhang ([arXiv:2610.02035v1](https://arxiv.org/abs/2610.02035v1),
  Conjecture 1.1), which asks it for every degree `n ≥ 2`.
* `StatementRealExtreme`: the same conclusion for every complex polynomial of degree at least two
  all of whose zeros are real, at its smallest and at its largest zero.
* `main_all_p` (corollary): for every real `p ≥ 1`, every complex polynomial `F` of degree four and
  every zero `a` of `F`, some zero `ζ` of `F'` satisfies `‖a - ζ‖ ≤ pVariance p F`; that is
  Conjecture 1 of Khavinson, Pereira, Putinar, Saff and Shimorin for quartics, in the zero-by-zero
  form of `Statement`. It follows from `main` and `pVariance_one_le_pVariance`
  (`σ_1(F) ≤ σ_p(F)`, the case `p = 1` of their Lemma 2.1, proved here by the power mean inequality).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BorceaDegreeFour.main`, `BorceaDegreeFour.Statement`, `BorceaDegreeFour.pVariance` |
| `cor:allp` | `BorceaDegreeFour.main_all_p`, `BorceaDegreeFour.pVariance_one_le_pVariance`, `BorceaDegreeFour.meanDist_le_rpow_mean` |
| `thm:real` | `BorceaDegreeFour.main_real_extreme`, `BorceaDegreeFour.StatementRealExtreme` |
| `lem:basic` | `BorceaDegreeFour.exists_critical_of_multiple`, `BorceaDegreeFour.matching_le_pVariance_one`, `BorceaDegreeFour.le_pVariance_of_critical`, `BorceaDegreeFour.exists_critical_of_nearest` |
| `lem:walsh` | `BorceaDegreeFour.lag`, `BorceaDegreeFour.lag_lt_one`, `BorceaDegreeFour.lt_norm_of_lag`, `BorceaDegreeFour.lag_avg_two`, `BorceaDegreeFour.walsh_two`, `BorceaDegreeFour.polar3`, `BorceaDegreeFour.lag_avg_three`, `BorceaDegreeFour.laguerre_three`, `BorceaDegreeFour.walsh_three`, `BorceaDegreeFour.apolarForm`, `BorceaDegreeFour.critical_of_apolar` |
| `lem:closed` | `BorceaDegreeFour.pVariance_eq_diagonals`, `BorceaDegreeFour.pVariance_eq_triangle`, `BorceaDegreeFour.unit_sum_sq_le`, `BorceaDegreeFour.unit_sum_norm_le`, `BorceaDegreeFour.share_unit` |
| `lem:quad` | `BorceaDegreeFour.exists_root_of_rouche_two`, `BorceaDegreeFour.exists_root_of_gform` |
| `lem:median` | `BorceaDegreeFour.exists_critical_cube_le`, `BorceaDegreeFour.amgm_three`, `BorceaDegreeFour.exists_critical_of_median` |
| `prop:strata` | `BorceaDegreeFour.simple_triple`, `BorceaDegreeFour.graceAlpha`, `BorceaDegreeFour.graceBeta`, `BorceaDegreeFour.grace_sum`, `BorceaDegreeFour.grace_prod`, `BorceaDegreeFour.simple_simple_double`, `BorceaDegreeFour.exists_critical_or_distinct` |
| `prop:split` | `BorceaDegreeFour.exists_affine_dep`, `BorceaDegreeFour.four_point_cases`, `BorceaDegreeFour.K4c`, `BorceaDegreeFour.K4t`, `BorceaDegreeFour.exists_critical_iff_diagonals`, `BorceaDegreeFour.exists_critical_iff_triangle`, `BorceaDegreeFour.exists_critical_of_mem_triangle`, `BorceaDegreeFour.statement_iff_k4ct` |
| `lem:tests` | `BorceaDegreeFour.exists_critical_grace_heawood`, `BorceaDegreeFour.k4t_of_grace_heawood`, `BorceaDegreeFour.hpA`, `BorceaDegreeFour.hpB`, `BorceaDegreeFour.hpC`, `BorceaDegreeFour.apolarForm_hp`, `BorceaDegreeFour.jfA`, `BorceaDegreeFour.jfB`, `BorceaDegreeFour.jfC`, `BorceaDegreeFour.hp_jform`, `BorceaDegreeFour.exists_critical_of_jform`, `BorceaDegreeFour.jform_of_near`, `BorceaDegreeFour.dtP`, `BorceaDegreeFour.dtQ`, `BorceaDegreeFour.apolarForm_dt`, `BorceaDegreeFour.exists_critical_of_double_type` |
| `prop:ineqI` | `BorceaDegreeFour.IneqI`, `BorceaDegreeFour.exists_unit_mul`, `BorceaDegreeFour.ineqI_one`, `BorceaDegreeFour.ineqI` (Gram forms gramI_0 to gramI_9) |
| `prop:tracker` | `BorceaDegreeFour.IneqIIp`, `BorceaDegreeFour.TrackerOne`, `BorceaDegreeFour.gform_of_tracker`, `BorceaDegreeFour.jf_swap`, `BorceaDegreeFour.ineqIIp_of_trackerOne`, `BorceaDegreeFour.trackerOne`, `BorceaDegreeFour.ineqIIp` (Gram forms gramT_0 to gramT_25) |
| `thm:k4t` | `BorceaDegreeFour.jfA_ne_zero_of_gh`, `BorceaDegreeFour.k4t_of_ineqIIp`, `BorceaDegreeFour.k4t` |
| `lem:normal` | `BorceaDegreeFour.CritVieta`, `BorceaDegreeFour.K4cBox`, `BorceaDegreeFour.four_le_of_gh`, `BorceaDegreeFour.box_of_apolar`, `BorceaDegreeFour.k4c_of_k4cBox` |
| `lem:disk` | `BorceaDegreeFour.box_of_prod`, `BorceaDegreeFour.laguerre_in`, `BorceaDegreeFour.four_le_of_out`, `BorceaDegreeFour.box_of_disk`, `BorceaDegreeFour.not_all_in_of_moment`, `BorceaDegreeFour.not_all_in_of_prod`, `BorceaDegreeFour.boxRho`, `BorceaDegreeFour.K4cBoxR`, `BorceaDegreeFour.k4cBox_of_k4cBoxR` |
| `lem:slice` | `BorceaDegreeFour.sliceA`, `BorceaDegreeFour.sliceB`, `BorceaDegreeFour.sliceC`, `BorceaDegreeFour.apolarForm_slice`, `BorceaDegreeFour.box_of_slice`, `BorceaDegreeFour.SliceIneq` |
| `lem:corner` | `BorceaDegreeFour.moment_re_identity`, `BorceaDegreeFour.moment_re_lower`, `BorceaDegreeFour.boxRho_le_cases`, `BorceaDegreeFour.boxRho_sq_le`, `BorceaDegreeFour.moment_gt_of_corner_low`, `BorceaDegreeFour.moment_gt_of_corner_high`, `BorceaDegreeFour.slice_conj`, `BorceaDegreeFour.sliceIneq_of_conj`, `BorceaDegreeFour.moment_conj`, `BorceaDegreeFour.CornerSplit`, `BorceaDegreeFour.k4cBoxR_of_cornerSplit` |
| `prop:pieces` | `BorceaDegreeFour.sliceQ`, `BorceaDegreeFour.sliceIneq_of_sliceQ`, `BorceaDegreeFour.pieceL_real`, `BorceaDegreeFour.pieceU_real`, `BorceaDegreeFour.normal_coords`, `BorceaDegreeFour.cornerSplit` (Gram forms gramL_0 to gramL_13 and gramU_0 to gramU_13) |
| `lem:extreme` | `BorceaDegreeFour.sum_inv_real`, `BorceaDegreeFour.exists_critical_of_smallest`, `BorceaDegreeFour.pVariance_comp_neg`, `BorceaDegreeFour.exists_critical_of_largest` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the bound of Theorem 1 is attained at `z(z - 1)^3` | `BorceaDegreeFour.equality_witness` |
| Section 1, `σ_1` as the greatest lower bound of the mean distances | `BorceaDegreeFour.meanDist`, `BorceaDegreeFour.pVariance_one_eq`, `BorceaDegreeFour.pVariance_one_le`, `BorceaDegreeFour.le_pVariance_one` |
| Section 5, proof of Theorem 1 | `BorceaDegreeFour.statement_of_cornerSplit` |
| Satisfiability of the hypotheses of the two main theorems | `BorceaDegreeFour.degreeFour_witness`, `BorceaDegreeFour.main_telescope`, `BorceaDegreeFour.witness`, `BorceaDegreeFour.main_real_extreme_telescope`, `BorceaDegreeFour.degree_one_fails` |

The project also contains intermediate reductions that the main theorems do not use (the modules
`Balance`, `Cauchy`, `Lagrange`, `LStar`, `Local`, `Residual` and `RBound` apart from
`meanDist_four`, the definitions `IneqHP4`, `IneqJ`, `IneqDT`, `IneqII`, `QuarterSplit` with their
reduction theorems, and the closing lemmas of Laguerre's disk test for the two cases of `Split`);
none is cited in the note.

## Outside the Lean project

### Cited from the literature
* Khavinson, Pereira, Putinar, Saff and Shimorin, [arXiv:1010.5167v2](https://arxiv.org/abs/1010.5167v2): Definition 2.1 (the
  `p`-variance), Lemma 2.1 (`σ_p(F) ≤ σ_q(F)` for `0 < p < q < ∞`; its case `p = 1` is formalized as
  `pVariance_one_le_pVariance`) and the remark after Conjecture 1 that the conjecture at one `p`
  gives it at every `q ≥ p`, the quantity `h(F, F')` and Conjecture 1 (Section 2), Example 1
  (`F = z(z - 1)^{n-1}`, `h(F, F') = σ_1(F) = 1/n`; failure for `p < 1`), Theorem 4.1 (Grace) and
  the remark on equivalent forms by Szegő and Walsh (Section 4), Proposition 4.1
  (`h(F', F) ≤ σ_1(F)`, whose proof is formalized as `le_pVariance_of_critical`), the cubic case at
  `p = 1` (Section 4, attributed there to Borcea) with the circular deviation `σ_circ` defined there,
  and Theorem 6.1 (Borcea: for real zeros the disk `D(z_l, σ_2(F)/√(n - 1))` contains a critical
  point).
* Zhang, [arXiv:2610.02035v1](https://arxiv.org/abs/2610.02035v1): Conjecture 1.1 (zero-by-zero form, `p = 1` the strongest member), the
  list of known cases, and Theorem 1.2 (the case `p = 2`, with a Lean formalization of the author;
  that project was not built or imported here).
* (P1) S. Schubr, "Borcea's mean-deviation conjecture for quartic polynomials and for polynomials
  with three distinct zeros", Zenodo, [version 1, 11 December 2026](https://doi.org/10.5281/zenodo.25109672):
  Theorem 1.3 (every zero `a` of a quartic `F` has a critical point `w` with
  `|a - w| ≤ σ_circ(F) ≤ σ_1(F)`, `σ_circ(F)` one quarter of the largest sum of distances over the
  three pairings of the zeros, with the cases of equality; computer-assisted proof). It contains
  `Statement`. Theorem 1.2 (every polynomial of degree `n ≥ 2` with at most three distinct zeros
  satisfies `h(F, F') ≤ σ_1(F)`), and the sentence of Section 1.1 that Theorems 1.2 and 1.3 give
  Conjecture 1 of Khavinson et al. for every `p ∈ [1, ∞)` in these two classes.
* (P2) H. Sendov, A. Shen and M. Yuan, BorceaLean, https://github.com/Mengxu3/BorceaLean, release
  v3.0.0, commit c08f7e40e1ed of 12 December 2026: Theorem A (`h(f, f') ≤ σ_1(f)` for every complex
  polynomial of degree `n ≥ 2`) with a Lean development, Theorem B (cases of equality) and Theorem C
  (a localization for all degrees `n ≥ N`, `N` existential), and in its section "Consequences"
  `h(f, f') ≤ σ_r(f)` for `1 ≤ r ≤ ∞` by the monotonicity of power means (not presented as
  separately audited Lean declarations). Its statement files were read as text; the project was not
  built or imported here.
* (P3) J. Li, "A computer-assisted proof of Borcea's first-variance conjecture", Zenodo,
  [S17, 15 December 2026](https://doi.org/10.5281/zenodo.25252843) (abstract read): the bound `σ_1` in every degree
  `n ≥ 2`, with a Lean development of the same theorem, and by the monotonicity of power means the
  bound `σ_p` for every `p ≥ 1`; not built or imported here.
* (P4) Teng Zhang, "Borcea's variance conjecture for complex polynomials",
  [hexagon:2612.04066v1](https://hexagonmath.org/2612.04066v1), manuscript dated 15 December 2026,
  version 1 posted 18 December 2026. Theorem 1.4 gives a critical point within `σ_1(F)` of each
  zero of a complex polynomial of degree `n ≥ 2`. The same critical point works for every
  `1 ≤ r ≤ ∞`. Proposition 1.5 and Section 3.2 give the stronger pairing bound of P1 for
  quartics. We read the abstract, these statements and the README of the
  [verification code](https://github.com/zhangteng2000/borcea-p1-variance) at commit
  `9bc8380496bd` of 15 December 2026. We did not run or import that code.
* (P5) L. Eriksson, https://github.com/lluiseriksson/borcea-l1-variance-conjecture, commit
  2d560c118d68 of 10 December 2026: a claimed elementary proof of `h(P, P') ≤ σ_1(P)` for every
  real-rooted polynomial of degree `n ≥ 2` (Theorem 3), and as Theorem 4 a "Complete All-n Resolution
  for 3-Support Complex Polynomials" (README read; not built or run here).
* (P6) Yi Taifeng, "Borcea variance bounds", https://github.com/TaifengYi/borcea-variance, commits
  of 26 November to 1 December 2026, the latest e144fa87f5e5 of 1 December 2026 (README read): every
  zero lies within `σ_p`, the least `p`-th mean distance of the zeros from a common centre, of a
  critical point for `n ≥ 2`, `p ≥ 17/10` (Theorem 1), for `n ≥ 300`, `p ≥ 1` (Theorem 2) and for at
  most three distinct zeros, `n ≥ 2`, `p ≥ 1` (Theorem 3), each with a public Lean theorem. The general
  range `4 ≤ n ≤ 299` and `1 ≤ p < 17/10` lies outside the first two results. The project was not
  built or imported here.
* (P7) T. Newton, "Quartic mean-deviation bounds: a strict centroid spectral theorem and certified
  complex regions", Zenodo, [25 October 2026](https://doi.org/10.5281/zenodo.23640517)
  (abstract read): an earlier partial work on Borcea's mean-deviation conjecture for quartic
  polynomials; for quartics whose distinguished zero equals the centroid of the zeros, the least
  critical-point modulus is at most a constant multiple of the four-point circular deviation; bounds
  on the normalized real-coefficient and repeated-root loci, and exact rational certificates for
  specified open complex regions. This work predates the quartic results of Schubr and Zhang.
* This is an independent proof of the quartic bound. P1 and P4 give the stronger circular-deviation
  bound in degree four. P2, P3 and P4 report the mean-deviation bound in every degree `n ≥ 2`.

### Argued in the note
* The paragraph "Overlap with the cited claims" of Section 1: Theorem A of P2, the theorem of P3
  and Theorem 1.4 of P4,
  at degree four and at an extreme zero of a real-rooted polynomial, contain `Statement` and
  `StatementRealExtreme`, and with `σ_1(F) ≤ σ_p(F)` the statement of `main_all_p`; for quartics the
  sentence of P1 on every `p ∈ [1, ∞)` gives the statement of `main_all_p`; Theorem 3 of P5 contains
  `StatementRealExtreme`; Theorem 1 of P6 at degree four is the statement of `main_all_p` for
  `p ≥ 17/10`; Theorem 1.2 of P1 and Theorem 3 of P6 cover the quartics with at most three distinct
  zeros, the cases of `prop:strata`.
* The paragraph after the first remark of Section 1: for a real-rooted `F` with
  `σ_2(F) ≤ √(n - 1) σ_1(F)` the disk of Theorem 6.1 of Khavinson et al. lies in the disk of
  `StatementRealExtreme`, which is included as a check of the method, with its own proof.

### Computed outside Lean
* The Gram matrices of `IneqI.lean` (10 matrices of size 8), `TrackerCert.lean` (26 matrices) and
  `CertL.lean`, `CertU.lean` (14 matrices each, sizes 7 to 35) were found with a numerical
  semidefinite solver (clarabel) as a guide, rounded to rationals and completed by exact rational
  linear algebra. A generator script for each module (Python, exact rational arithmetic; the
  floating LDL factor of `TrackerCert.lean` uses numpy) reads the certificate data and writes the
  module; it re-checks every identity exactly, and two runs give byte-equal files. Certificate data
  (JSON), sha256: `IneqI` 72958372ea366606deff6891ea67e88860ceb0c3ad1cc000fb7b24ac44ab217a,
  `TrackerCert` 780ff59dc7e7966c4b8907b677e75d2fff22743d45c552fb0405ba074a41c69d, `CertL`
  df4833e7a23f3655afeb99832de3a29d9367a36ab9f00856041a7f27ec10cfdd, `CertU`
  f0a53b283debea51ed527450e9fd736d7defdaa6c732b239b09b486169316a4e. None of these scripts is part
  of a proof; the kernel checks every identity.
* The `maxHeartbeats` values of the certificate modules are four times measured heartbeat counts,
  as stated in the comments next to them.

### Scope
* Beyond the claims above, the note states two questions as formulas in "Further questions": the
  bound `|a - ζ| ≤ σ_circ(F)` in degree five, and Theorem C of P2 (the critical point in the disk of
  centre `((n - 1) z_i + c)/n` and radius `(1/n) Σ_{j ≠ i} |z_j - c|` for every `c`) in degree four.
