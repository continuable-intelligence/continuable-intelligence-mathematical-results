# Tightness of the isoholonomic inequality for mixed states

This Lean project accompanies a note on the isoholonomic inequality for isospectral cyclic mixed
states.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `IsoholonomicMixed.lean`. The main theorem is `IsoholonomicMixed.main`, of type
`IsoholonomicMixed.Statement`; the definitions and the statement are in
`IsoholonomicMixed/Statement.lean`.

## Formal scope

For `l ≥ 2` no question asking when the mixed-state bound is tight was found in the sources read
([arXiv:2506.10215v4](https://arxiv.org/abs/2506.10215v4) proves tightness for `N ≥ 2n`); the formulation is ours. For `l = 1` the question of
[arXiv:2404.05844](https://arxiv.org/abs/2404.05844), Section IV, was answered earlier (see "Cited from the literature" below).

States on `ℂ^N` with distinct positive eigenvalues `p_j` of multiplicities `m_j`, `n = ∑ m_j`, are
`state p E = ∑ p_j E_j E_jᴴ` with mutually orthogonal orthonormal frames. `IsHorizontalLoop` is a
continuously differentiable closed curve of such states on `[0, T]` with its horizontal lift
(`F_jᴴ F_j' = 0` for every `j`), `length` is the length of the lift, `boundSq` is the square of the
isoholonomic bound `∑ p_j ∑_a θ_ja (2π - θ_ja)`. `Attained p T E Γ` says that a loop starting at the
frames `E` has the block holonomy `Γ` and the length equal to the bound. For all distinct positive
`p_j`, all multiplicities, all `N`, all initial frames and all `T > 0`, `Statement` says:

1. the isoholonomic inequality holds for every loop;
2. for a block-unitary `Γ`, the bound is attained iff there is an orthogonal projection `R` of `ℂ^N`
   with `exp(-2πi E_jᴴ R E_j) = Γ_j` for all `j`, iff there is a Hermitian `0 ≤ S ≤ 1` of order `n` with
   `n + rank (S - S²) ≤ N` and `exp(-2πi S_jj) = Γ_j` for the diagonal blocks;
3. the bound is attained for every block-unitary `Γ` iff `N ≥ n + max m_j`;
4. for `N = n` and all `m_j = 1` the bound is attained iff `∏ Γ_j = 1`.

Main declarations:

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `IsoholonomicMixed.Statement`, `IsoholonomicMixed.main`, `IsoholonomicMixed.loop_analysis`, `IsoholonomicMixed.strong_of_attained`, `IsoholonomicMixed.projection_of_spectral`, `IsoholonomicMixed.projection_of_threshold`, `IsoholonomicMixed.threshold_of_strong`, `IsoholonomicMixed.fullrank_iff`, `IsoholonomicMixed.isoBoundSq_diagonal` |
| `cor:special` | `IsoholonomicMixed.attained_of_two_mul_rank`, `IsoholonomicMixed.attained_of_simple`, `IsoholonomicMixed.threshold_one_block`, `IsoholonomicMixed.not_attained_full_rank` |
| `lem:column` | `IsoholonomicMixed.angle_le_sub`, `IsoholonomicMixed.semicircle`, `IsoholonomicMixed.column_bound`, `IsoholonomicMixed.column_equality` |
| `lem:system` | `IsoholonomicMixed.system_bound`, `IsoholonomicMixed.system_equality`, `IsoholonomicMixed.modes_criterion`, `IsoholonomicMixed.conj_criterion` |
| `lem:loops` | `IsoholonomicMixed.attained_of_projection`, `IsoholonomicMixed.exp_projection`, `IsoholonomicMixed.spectralLog_isUnitLog`, `IsoholonomicMixed.isoBoundSq_eq` |
| `lem:carpenter` | `IsoholonomicMixed.carpenter`, `IsoholonomicMixed.exists_grouped_projection` |

Further checks: `IsoholonomicMixed.exists_frames` (frame families exist for `N ≥ n`),
`IsoholonomicMixed.constant_loop` and `IsoholonomicMixed.attained_one` (the constant curve),
`IsoholonomicMixed.statement_witness` (the hypotheses are satisfiable), `IsoholonomicMixed.state_posSemidef`,
`IsoholonomicMixed.state_trace`, `IsoholonomicMixed.isoBoundSq_one`.

**Shared Lean code.** `IsoholonomicMixed/Spectrum.lean` adapts the spectral angle, unit-interval logarithm and associated matrix arguments in `Isoholonomic/Frames/IsoholonomicSpectrum.lean` from the [minimum-length project](../../isoholonomic-exact-minimum/).

## Outside the Lean project

### Cited from the literature
* The isoholonomic inequality, its sharpness for `N ≥ 2n` and the existence of horizontal lifts, from Sönnerborn
  ([arXiv:2506.10215](https://arxiv.org/abs/2506.10215)), and the case `l = 1` in [arXiv:2404.05844](https://arxiv.org/abs/2404.05844), in the remark after Corollary 2.
* The answer for `l = 1` (`N - n ≥ rank (Γ - 1)`), with
  the exact least length, the two-mode form of the curves of equality and their Gram matrices, from the note "The shortest loop
  with prescribed holonomy" (github.com/headllesslulu/shortest-holonomy-loops, 8 November 2026) and from our earlier work [E]
  ("The exact isoholonomic minimum in finite dimension"), proved in its own Lean project (`exactMinimumStatement`,
  `bound_attained_iff_any_interval`), in the remark after Corollary 2 and in the paragraph "Further questions"; the two-mode
  form and the Gram matrices are from the note of 8 November 2026.

### Reading of the source
* That (2) and (3) of Theorem 1 were not found in the literature for `l ≥ 2`, and that in versions 1 to 3 of [arXiv:2506.10215](https://arxiv.org/abs/2506.10215)
  the announcement of the tightness result speaks of the holonomy group while the proof there and version 4 speak of the gauge
  group, in the remark after Corollary 2.

### Scope
* Existence and uniqueness of horizontal lifts of curves of states are the next step of the formalization (in Lean a curve is
  given with its lift).
* Curves that are only piecewise continuously differentiable or absolutely continuous are the next step of the formalization.
* The minimal length when the bound is not attained is the next question.
* Which block unitaries are holonomies at all when `N = n` is a further question.

### Argued in the note
* That Lemma 6 (an orthogonal projection with a prescribed diagonal `0 ≤ d_i ≤ 1` of integer sum) is a case of the theorem
  of Schur and Horn (remark after Corollary 2); the note proves Lemma 6 directly, and no text of Schur or Horn is cited.
* The form `N ≥ 2n - k` (`k` the multiplicity of the eigenvalue 1) of the answer for `l = 1`, equivalent to the condition
  `N - n ≥ rank (Γ - 1)` quoted from the note of 8 November 2026, since `rank (Γ - 1) = n - k`.
* That Corollary 2(b) is known (remark after Corollary 2): it follows at once from the answer for `l = 1` of the note of
  8 November 2026 and of our earlier note [E] ("The exact isoholonomic minimum in finite dimension"), since `rank (Γ - 1) ≤ n` with equality for `Γ = -1`.
* The least length for `l = 2`, `N = n`, multiplicities `(N - 1, 1)`: argued in Section 4.2 of our earlier note [E], outside
  its Lean project, quoted in the paragraph "Further questions".
