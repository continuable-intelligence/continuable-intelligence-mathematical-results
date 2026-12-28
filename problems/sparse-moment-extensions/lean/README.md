# Sparse homogeneous moment extensions

This Lean project accompanies [the mathematical note](../sparse-moment-extensions.pdf).

## Build

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In this directory, run:

```sh
lake exe cache get
lake build
```

The project uses Lean 4.33.1 and the dependency revisions in `lake-manifest.json`.
First-time setup requires network access. Running `lake exe cache get` before
the build can download available precompiled Mathlib files.

The entry point is `SparseMomentExtension.lean`.

## Formal scope

The main results are in the `SparseMomentExtension` namespace.

| Note | Lean declarations |
| --- | --- |
| Restriction duality and equality of closures | `restriction_closure_dual`, `equal_restriction_closures` |
| Robinson nonnegativity and zero cases | `robinson_sorted`, `robinson_nonneg`, `robinson_zero` |
| Failure of positive representability | `testingForm_zero`, `exposing_integral`, `testing_integral`, `no_sparse_measure` |
| Prefix and tail atoms in the algebraic locus | `joined_mem_closure`, `tailOnly_mem_closure`, `closure_subset_algebraicPrefix` |
| Octic moment matrix and Gram pairing | `certificate_entry`, `pivot_positive`, `functional_gram`, `exact_sparse_gap` |
| Sextic boundary limit and zero-row contradiction | `sexticPrefix_scaling`, `sextic_boundary_limit`, `sextic_boundary_no_moment_completion` |
| Sparse moment cone from sphere evaluations and from positive measures | `isClosed_hull_of_compact_normalized`, `formEvaluation_mem_sphere_cone`, `integral_mem_finite_positive_conic_hull`, `sparse_positiveMeasures_subset_momentImage`, `sparse_homogeneous_moment_extension_exact` |
| The face lattice is a direct summand | `active_lexBlock_difference_tied`, `active_lexBlock_zero_surplus_edge`, `edgeLattice_eq_componentSum_kernel`, `rowSynthesis_split_of_unitTriangular`, `exposed_difference_lattice_split` |
| Real projective limits and density in the prefix variety | `support_closed_under_binomial`, `nonzero_parameters_of_binomial_and_split`, `mem_closure_projectiveGenerators_of_face_parameters`, `lex_realProjectiveCone_eq_closure` |
| Section identity on the retained span | `gram_section_eq_of_projective_density`, `lex_exact_projective_section`, `restriction_duals_of_exact_section` |
| Inclusion and equality of closures at every cutoff | [`lex_sparse_restriction_closures`](SparseMomentExtension/LexRestriction.lean#L106) |
| No common zero forces the full prefix and gives equality | [`all_degree_of_no_common_zero`](SparseMomentExtension/LastPure.lean#L67), [`all_products_of_all_degree`](SparseMomentExtension/LastPure.lean#L134), [`lex_sparse_restriction_eq_of_no_common_zero`](SparseMomentExtension/LastPure.lean#L163) |
| Finite atomic representations on the unit sphere at every cutoff | `sparseMoment_exists_sphere_atoms` |
| Full prefix, positive minimum δ of the retained square sum h, sphere mass bound L(h)/δ and closedness | `retainedSquareSum_mem_span`, `retainedSquareSum_pos`, `retainedSquareSum_min_pos`, `exists_retainedSquareSum_coords`, [`sparse_mass_le`](SparseMomentExtension/MassBound.lean#L89), [`isClosed_sparseMomentImage_of_no_common_zero`](SparseMomentExtension/MassBound.lean#L134) |

The general theorem [`sparse_homogeneous_moment_extension_exact`](SparseMomentExtension/ExactExtension.lean#L16)
establishes the positive-measure characterization, inclusion and equality of closures
at every lexicographic cutoff of positive degree. The proof includes real density in
the complex projective prefix variety and the section identity on the retained span.

Only the final pure power is nonzero at the last coordinate unit vector.
Thus every shorter prefix has a common zero there. The full prefix contains
all pure powers, so it has no common zero on the unit sphere.
Every monomial of degree 2d then occurs as a retained product.
The section identity gives Cᵢ = P, so Mᵢ = Eᵢ follows immediately.
A separate argument for the mass bound and closedness uses the positive minimum
of the retained square sum, available only at this full cutoff.

The same restriction cones appear in [`ternary_octic_level_seven_exact`](SparseMomentExtension/ExactExtension.lean#L33),
which gives strict inclusion with rational data, and [`ternary_sextic_level_four_exact`](SparseMomentExtension/ExactExtension.lean#L46),
which gives nonclosedness of both images.

## Outside the Lean project

### Cited from the literature
- The Richter–Tchakaloff theorem, in the form of di Dio and Schmüdgen, gives a finite atomic measure on the retained function space (Section 1.1, first paragraph).
- The mass-bound argument is the standard positive-test criterion for truncated moment cones of Nie (Section 1.1, last paragraph).

### Reading of the source
- Open Problem 4 of Goel, Hess and Kuhlmann asks how the duals of their intermediate cones relate to sparse homogeneous moments; the cones C_i, the prefix varieties V_i and the restriction images M_i and E_i are read from their Section 3.2 (Section 1, first paragraph, and Section 1.1).
- The section identity is equation (7) in Goel, Hess and Kuhlmann, Open Problems, and Theorem 3.1 in Goel, Hess and Kuhlmann, A Refinement of Hilbert's 1888 Theorem (Section 1.1 and Section 1.2).
- The form F(x, y, z) = R(x², y², z²) is the Robinson sextic of Robinson and of Choi, Lam and Reznick (Section 1.3, paragraph "No representing measure").
