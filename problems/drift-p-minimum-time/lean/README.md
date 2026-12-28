# Minimum time on SU(2) with a drift that has a component in p

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `DriftMinTime.lean`. The main theorem is `DriftMinTime.main`, of type
`DriftMinTime.Statement`; the definitions and the statement are in `DriftMinTime/Statement.lean`.

## Formal scope

No question of this form was found in the sources read; the formulation is ours.

`SU(2)` is the group of unit quaternions, `su(2)` the imaginary quaternions, `k = ℝ i` and
`p = span {j, k}` (read as the diagonal and the off-diagonal matrices under
`z + w j ↦ [[z, w], [-conj w, conj z]]`). The system is `X' = X (A + u)`, `X 0 = 1`, with a drift
`A ∈ su(2)` and a control `u` continuous on `[0, T]` with values in the unit ball of `p`
(`IsTrajectory`, `Reachable`). The minimum time to `Xf` is the least element of
`reachTimes A Xf`. With `A = A_k + A_p`, `V⋆ = A + A_p / ‖A_p‖` and `ρ = ‖V⋆‖`, `Statement` says:

1. (`RayMinimumTime`) for every drift with `A_p ≠ 0` and every `0 ≤ t ≤ π / ρ`, the minimum time
   to `exp (t V⋆)` is `t`;
2. (`MovingTargetFails`) for some drift with `A_k ≠ 0` and `A_p ≠ 0` and some `t > 0`, the
   minimum time to `exp (t V⋆)` is `t`, and `exp (t V⋆)` lies neither in `R_U(t) exp (t A)` nor in
   `exp (t A) R_U(t)`, where `R_U(t)` is the reachable set at time `t` of the system without drift.

The explicit drift of part 2 is the content of `thm:moving`
(`DriftMinTime.movingTarget_qA`, in `DriftMinTime/Extras.lean`; the statement and its fingerprint are
unchanged).

| Note | Lean declarations |
| --- | --- |
| `thm:ray` | `DriftMinTime.rayMinimumTime`, `DriftMinTime.reachable_ray` |
| `thm:moving` | `DriftMinTime.movingTarget_qA`, `DriftMinTime.exp_fastDirection_qA`, `DriftMinTime.not_reachable_witness` |
| `cor:main` | `DriftMinTime.main`, `DriftMinTime.movingTargetFails`, `DriftMinTime.kPart_qA_ne_zero`, `DriftMinTime.pPart_qA_ne_zero` |
| `prop:needed` | `DriftMinTime.rayMinimumTime_needs_pPart`, `DriftMinTime.rayMinimumTime_hyps`, `DriftMinTime.topSpeed_qj`, `DriftMinTime.reachable_zero_one`, `DriftMinTime.statement_witness` |
| `lem:arc` | `DriftMinTime.angle_le_of_speed`, `DriftMinTime.norm_sub_eq_two_mul_sin`, `DriftMinTime.angle_le_pi_div_two_mul_norm_sub`, `DriftMinTime.angle_sub_cube_le_norm_sub` |
| `lem:traj` | `DriftMinTime.IsTrajectory.norm_eq_one`, `DriftMinTime.IsTrajectory.angle_le`, `DriftMinTime.inner_mul_of_re_eq_zero` |
| `lem:speed` | `DriftMinTime.topSpeed_sq`, `DriftMinTime.norm_kPart_sq`, `DriftMinTime.one_le_topSpeed`, `DriftMinTime.norm_add_le_topSpeed` |
| `lem:exp` | `DriftMinTime.re_exp_smul`, `DriftMinTime.angle_one_eq_arccos`, `DriftMinTime.exp_re_imI` |
| `lem:theta` | `DriftMinTime.theta_le_theta_add_angle`, `DriftMinTime.theta_traj_le`, `DriftMinTime.theta_one` |
| `lem:psi` | `DriftMinTime.abs_psi_end_le`, `DriftMinTime.psi_hasDerivWithinAt`, `DriftMinTime.abs_psiD_le`, `DriftMinTime.w_div_le_tan`, `DriftMinTime.w_sq_of_unit`, `DriftMinTime.cos_le_zAbs`, `DriftMinTime.abs_sub_le_of_deriv`, `DriftMinTime.psi_one` |
| `lem:point` | `DriftMinTime.witness_point`, `DriftMinTime.topSpeed_qA_sq`, `DriftMinTime.norm_qA_sq`, `DriftMinTime.six_norm_qA`, `DriftMinTime.norm_pPart_qA`, `DriftMinTime.topSpeed_qA_bounds`, `DriftMinTime.t_bounds`, `DriftMinTime.cos_one_fifth_le` |
| `lem:cert` | `DriftMinTime.certificate_lt` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, `k`, `p`, the components of the drift | `DriftMinTime.pSpace`, `DriftMinTime.kPart`, `DriftMinTime.pPart` |
| Section 1, trajectories, reachable sets, minimum time | `DriftMinTime.IsTrajectory`, `DriftMinTime.Reachable`, `DriftMinTime.reachTimes` |
| Section 1, `V⋆` and `ρ` | `DriftMinTime.fastDirection`, `DriftMinTime.topSpeed` |
| Section 1, the statement | `DriftMinTime.RayMinimumTime`, `DriftMinTime.MovingTargetFails`, `DriftMinTime.Statement` |
| Section 3, `abs z`, `θ`, `ψ`, the derivative of `ψ` | `DriftMinTime.zAbs`, `DriftMinTime.theta`, `DriftMinTime.psi`, `DriftMinTime.psiD` |
| Section 3, the drift `(8 / √11) i + j` | `DriftMinTime.qA` |

## Outside the Lean project

### Cited from the literature
* The remark on the sources: the sources state `R(t) = e^{At} R_U(t)` for a drift `A` in the block-diagonal
  subalgebra, with the system written as `X' = A X + Σ B_j X u_j` ([arXiv:1606.09280v1](https://arxiv.org/abs/1606.09280v1), Remark 4.1;
  [arXiv:1803.06687v1](https://arxiv.org/abs/1803.06687v1), Section 1); D'Alessandro, Sheller and Zhu ([J. Math. Phys. 61 (2020) 052107](https://doi.org/10.1063/5.0008034), Proposition 5.1) on
  the minimum time with a drift in the block-diagonal subalgebra; and the change of coordinates of Boscain, Chambrion
  and Gauthier and the moving frame of Brody, Gibbons and Meier.
* The remark on the relation to the sources: the essentially bounded controls of Albertini and D'Alessandro
  (Section 2.2) and Theorem 4.1 of Alabdulsada ([arXiv:2606.21922v2](https://arxiv.org/abs/2606.21922v2)) on the Zermelo problem.

### Reading of the source
* The matrix reading of the quaternions, under which `k` and `p` are the diagonal and the off-diagonal matrices, as
  `K` and `P` in (5), (6) of D'Alessandro, Sheller and Zhu with blocks of size one (remark on notation).
* That the sources write the system with the drift and the controls on the left, while the note multiplies on the
  right (remark on the relation to the sources).
* That in all these texts the drift lies in the block-diagonal subalgebra, or the control is unrestricted (remark on
  the sources).
* That Proposition 5.1 of D'Alessandro, Sheller and Zhu ([J. Math. Phys. 61 (2020) 052107](https://doi.org/10.1063/5.0008034)), quoted in the remark on the
  sources (the minimum time to reach `U_f` is the smallest `t` with `t = t_min(e^{-Ât} U_f)`), is the minimum-time form of
  the relation `R(t) = e^{At} R_U(t)`.
* The record of the search: no question about a drift with a component in `p` in the form treated here was found in the
  sources read, and the formulation is ours (remark on the sources); no exact value of the minimum time of block-diagonal
  final conditions on `SU(3)` and `SU(N)` for a drift with a component in `P` was found in the sources read (Section 4).

### Scope
* Part 2 for every drift with `A_k ≠ 0` and `A_p ≠ 0` is the next question.
* Part 2 with `‖A_p‖ < 1` is the next question.
* Groups other than `SU(2)` are the next question.
* Minimum times beyond `π / ρ` and the full synthesis are the next question.
* Measurable controls are the next question; the theorem uses continuous controls.

### Argued in the note
* The remark on the relation to the sources: the drift of `thm:moving` has `A_k ≠ 0` and `‖A_p‖ = 1`, the bound of the
  controls.
