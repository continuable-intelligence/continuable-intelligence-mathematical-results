# The minimum time of reset dynamics between two quantum states

This Lean project accompanies the note "The minimum time of reset dynamics between two quantum states" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ResetSpeedLimit.lean`. The definitions and the statements are in
`ResetSpeedLimit/Statement.lean`. The theorems are `ResetSpeedLimit.main`, of type
`ResetSpeedLimit.Statement`, and `ResetSpeedLimit.main_hamiltonian`, of type
`ResetSpeedLimit.StatementHamiltonian`.

## Formal scope

`IsState ρ` is a positive semidefinite matrix of trace one over any finite index type. A channel is a map which is
completely positive in the sense of mathlib and preserves the trace. `IsTrajectory κ S T ρ r` says that `κ • (S - r)`
is integrable on `[0, T]` and that `r` is its primitive with `r 0 = ρ`; a trajectory solves `r' = κ (S - r)` almost
everywhere. `Reachable T ρ σ` is the existence of a Borel rate with values in `[0, 1]`, a Borel family of channels and a
trajectory from `ρ` to `σ` with source `Φ_t (r t)`. `Statement` is the conjunction of the clauses of `thm:main`, and
`StatementHamiltonian` of those of `thm:ham`, for every pair of states.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ResetSpeedLimit.main`, `ResetSpeedLimit.reachable_iff`, `ResetSpeedLimit.necessity_source`, `ResetSpeedLimit.necessity_positive`, `ResetSpeedLimit.sufficiency` |
| `thm:ham` | `ResetSpeedLimit.main_hamiltonian`, `ResetSpeedLimit.reachableHamiltonian_iff`, `ResetSpeedLimit.necessity_hamiltonian`, `ResetSpeedLimit.states_hamiltonian`, `ResetSpeedLimit.sufficiency_hamiltonian` |
| `lem:pos` | `ResetSpeedLimit.posSemidef_of_hermitian`, `ResetSpeedLimit.halve_bound` |
| `lem:eig` | `ResetSpeedLimit.exists_unitary_iff`, `ResetSpeedLimit.mul_eigenvalues₀_le`, `ResetSpeedLimit.exists_unitary` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, states, channels, positive trace-preserving maps, rates | `ResetSpeedLimit.IsState`, `ResetSpeedLimit.IsChannel`, `ResetSpeedLimit.isChannel_iff_kraus`, `ResetSpeedLimit.IsPositiveTP`, `ResetSpeedLimit.IsRate` |
| Section 1, trajectories and their regularity | `ResetSpeedLimit.IsTrajectory`, `ResetSpeedLimit.isTrajectory_iff`, `ResetSpeedLimit.IsPrimitive.ac`, `ResetSpeedLimit.IsTrajectory.continuousOn`, `ResetSpeedLimit.IsTrajectory.ae_hasDerivAt` |
| Section 1, reachability, minimum time, `D_max` | `ResetSpeedLimit.Reachable`, `ResetSpeedLimit.minTime`, `ResetSpeedLimit.Dmax`, `ResetSpeedLimit.Dmax_le_iff`, `ResetSpeedLimit.Dmax_nonneg` |
| Section 2, prescribed rates | `ResetSpeedLimit.prescribed_rate_iff` |
| Section 2, the minimum time is attained by one constant channel | `ResetSpeedLimit.minTime_attained_constant` |
| Section 2, two different pure states | `ResetSpeedLimit.Dmax_pure_eq_top`, `ResetSpeedLimit.not_reachable_pure` |
| Section 2, trajectories with a Hamiltonian and the spectral quantity | `ResetSpeedLimit.IsHamiltonianTrajectory`, `ResetSpeedLimit.ReachableHamiltonian`, `ResetSpeedLimit.infTimeHamiltonian`, `ResetSpeedLimit.spectralDmax`, `ResetSpeedLimit.spectralDmax_le_iff`, `ResetSpeedLimit.spectralDmax_nonneg` |
| Section 2, equal spectra, time zero | `ResetSpeedLimit.spectralDmax_eq_zero_iff`, `ResetSpeedLimit.reachableHamiltonian_zero_iff` |
| Section 3, primitives, the decay of the quadratic form | `ResetSpeedLimit.IsPrimitive`, `ResetSpeedLimit.quad_decay`, `ResetSpeedLimit.scalar_decay` |
| Section 3, the adjoint of a positive trace-preserving map, states along a trajectory | `ResetSpeedLimit.IsPositiveTP.map_conjTranspose`, `ResetSpeedLimit.isState_of_positiveTP` |
| Section 3, the replacement trajectory | `ResetSpeedLimit.exists_replacement`, `ResetSpeedLimit.replacement_trajectory`, `ResetSpeedLimit.isChannel_replacement` |
| Section 4, the propagator, the rotating frame, the generator of a unitary | `ResetSpeedLimit.exists_propagator`, `ResetSpeedLimit.propagator_unitary`, `ResetSpeedLimit.frame_forward`, `ResetSpeedLimit.frame_backward`, `ResetSpeedLimit.exists_generator`, `ResetSpeedLimit.isPositiveTP_conj` |

`ResetSpeedLimit.Model` (module `Witness`) is a qubit model of every hypothesis of both statements.

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark on the literature (Section 5): the statements of Campaioli, Pollock and Modi;
  the attainable bounds announced by Mai and Yu (abstracts only); the bounds of Larsen, Albash, Magann and Arenz;
  the collision models of Sparaciari et al.; Theorem 8 at `α = ∞` and Corollary 8.1 of Fernández de Bobadilla,
  Hontarenko, Müller-Rigat and Życzkowski (arXiv:2609.38382v1), the classical case; the lower bound of Gu; the
  replacement path in the proof of Theorem 4.3 of Cai, Govindarajan and Junge; the norms treated by Prośniak and
  Życzkowski.
* arXiv:2612.31474v1 (18 December 2026), "On Lindblad dynamics under normalized generators", by Fernández de
  Bobadilla, Hontarenko, Müller-Rigat and Życzkowski (the same four authors as arXiv:2609.38382v1), an unrefereed
  preprint: its Example "Replacer dynamics", Eqs. (7)-(8) and footnote 1, gives the max-relative-entropy minimum time
  only for unit-strength (`κ = 1`) time-independent replacer Lindbladians with invertible target `σ` (or a
  support-qualified reading). It postdates the 11 December 2026 record and precedes the 24 December 2026 snapshot;
  Theorems 1 and 2 add the finite-time reachability criterion for arbitrary channels and rates and the free-Hamiltonian
  theorem; no priority claim is made.

### Reading of the source
* The readings in the remark on the literature: that the normalisations of the cited speed limits do not fix a
  rate in `L_t = κ_t (Φ_t - id)`; that with `τ = 1` the classical generators are `κ (P - id)` with `P` stochastic
  and `0 ≤ κ ≤ 1`, so that the classical result is the diagonal case of `thm:main`(a), (b), stated there for all
  pairs and proved for interior states; the words of the classical authors on the quantum counterpart; and that
  the announced paper on Lindblad dynamics was not available at the time of the record.
* The quantum question with this normalisation was not found in the sources cited in the note (search of
  11 December 2026); its classical case is arXiv:2609.38382v1 (cited there), and the formulation is ours.
  The 18 December 2026 preprint arXiv:2612.31474v1 postdates that search and is noted above.

### Scope
* Other normalisations of the generator, general Lindblad generators, bounds on the norm of the Hamiltonian, and
  infinite dimension are the next questions.
* Whether the class of dynamics is a proper subclass of the Lindblad dynamics is a further question.
