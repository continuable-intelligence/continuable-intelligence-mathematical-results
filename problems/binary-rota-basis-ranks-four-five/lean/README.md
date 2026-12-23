# Rota's basis conjecture over the field with two elements: binary matroids, ranks up to four, and a reduction of rank five

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `RotaBinary.lean`, which imports every module. The bridge is `RotaBinary.main_bridge : BridgeStatement` (`RotaBinary/BridgeMain.lean`), with `BridgeStatement` the equivalence `Statement ↔ VectorStatement`; the vector form in dimension four is `RotaBinary.vectorStatementAt_four : VectorStatementAt 4` (`RotaBinary/EsLaw.lean`); the reductions of dimension five are `RotaBinary.vectorStatementAt_five_of_noFullFlat` (`RotaBinary/FullFlat.lean`) and `RotaBinary.vectorStatementAt_five_of_occupancy` (`RotaBinary/OccupancySplit.lean`). The coupling law `CouplingStatement` (`RotaBinary/CouplingReduction.lean`) is refuted by `RotaBinary.not_couplingStatement : ¬ CouplingStatement` (`RotaBinary/RepeatedBasisFrame.lean`). The numbering below is that of the note.

## Formal scope

* `IsBinary M`: the matroid `M` is represented by a labelling of its elements by vectors of `Fin m → ZMod 2`: a set is independent iff it lies in the ground set and its labels are linearly independent.
* `IsRotaGrid M B g`: row `i` of the `n × n` grid `g` maps `Fin n` bijectively onto `B i`, and every column is a basis of `M`.
* `Statement`: for every binary matroid `M` of rank `n` and `n` pairwise disjoint bases, a grid `IsRotaGrid M B g` exists (Chow's Conjecture 1 for binary matroids).
* `VectorStatementAt n`: for every `n` bases `B i` of `Fin n → ZMod 2` there are permutations `σ i` with every column `fun i => B i (σ i j)` linearly independent; `VectorStatement` is this for every `n`.
* `columnNormal A σ c`: for a frame `A` of `n` bases of `Fin (n + 1) → ZMod 2` and a placement `σ`, the normal of column `c`, whose coordinate `j` is the determinant of the column with `e j` appended.
* `R2' n`: every frame of `n` bases of `𝔽₂ⁿ⁺¹` has a placement whose column normals are linearly independent.
* `AdmissibleAt A i0 a b`: two distinct nonzero forms vanish on the flat `F_ab (A i0)` (the span of the vectors of row `i0` other than `a`, `b`) and every row has two distinct vectors, one in each kernel; `AdmissibleOccupied A`: some such flat holds a vector of another row.
* `NoFullFlatStatement`: every frame of four bases of `𝔽₂⁵` without a full flat (a subspace of finrank three holding three vectors of three rows and two of the fourth) has a placement with independent column normals.
* `DoublyOccupiedStatement`: every frame without a full flat that has a flat `F_ab (A i0)` holding at least two vectors of each of two other rows has such a placement; `SinglyOccupiedStatement`: every admissible occupied frame in which, at every flat, at most one of any two other rows has two vectors in the flat has an invertible `g` and a placement with `(g *ᵥ A i (σ i c)) c = 0` and independent columns.
* `cofactorSum A a`: the sum over the placements with `σ i i = a i` of the product of the signs times the determinant of the normal matrix (Ercan's identity (3) over `ZMod 2`).
* `ChowAt k n`: Chow's `C(k)` at rank `n` for vector matroids over `ZMod 2`.
* `CouplingStatement`: for every `n ≥ 4`, every frame `A` of `n` bases of `𝔽₂ⁿ⁺¹` and every flat `F_ab (A i0)` that holds a vector of another row and satisfies `AdmissibleAt A i0 a b`, there are an invertible `g` with two distinct rows vanishing on the flat and a placement `σ` with `(g *ᵥ A i (σ i c)) c = 0` and independent columns. `CouplingStatementAt n` is the same at one `n`.
* `pairTransvectionBasis o a b`: the basis `e_t + [t ∉ {o, a, b}] (e_a + e_b)` of `𝔽₂ᴺ`, the image of the standard basis under the involution `v ↦ v + (∑_{s ∉ {o, a, b}} v s) (e_a + e_b)`.
* `repeatedBasisFrame i0 o a b`: row `i0` the standard basis, every other row `pairTransvectionBasis o a b`.

Statements:

* Theorem 1. `main_bridge`.
* Theorem 2. `exists_matching_of_normals` (the last basis) and `vectorStatementAt_of_r2' : R2' n → VectorStatementAt (n + 1)`.
* Proposition 3. `linearIndependent_columnNormal_iff_coord`, `linearIndependent_columnNormal_iff`, `linearIndependent_columnNormal_of_mulVec`, `exists_columnNormal_of_perm_rows`, `det_columnNormal_flat_general`, `flat_coord_good`.
* Theorem 4. `r2'_two`, `r2'_three`, `vectorStatementAt_of_le_two`, `vectorStatementAt_three`, `vectorStatementAt_four`, `vectorStatement_iff_five_le : VectorStatement ↔ ∀ n, 5 ≤ n → VectorStatementAt n`.
* Proposition 5. `pivotN`, `exists_light`, `exists_light_pair_of_three_rows`, `exists_admissible_flat`, `admissibleOccupied_of_lt`, `admissibleOccupied_of_five_le`.
* Theorem 6. `fullP_good`, `fullPXq_full`, `r2'_four_of_noFullFlat`, `vectorStatementAt_five_of_noFullFlat`, `noFullFlatStatement_of_occupancy`, `vectorStatementAt_five_of_occupancy`.
* Proposition 7. `columnRado`, `jointXY_nu_ne_zero_iff`, `derY_free_iff`, `cons_single_indep_iff_restrict`, `restrict_indep_iff_not_mem_span`, `exists_zero_transversal_iff_hall`, `twoZero_placement_iff`, `twoZero_placement_or_obstruction`, `transvectCoord_all_one_iff`, `coord_all_one_iff`, `not_transvect_zero_placement_of_mem`, `not_zero_placement_of_mem_sum`, `psiD_columnNormal_indep`, `jlaw_psi_good`, `card_le_card_zeros_of_placement`, `zeroTransversal_step`, `zeroTransversal_sum_diff`, `zeroTransversal_eq_or_odd_diff`, `zeroTransversal_at_most_two`.
* Theorem 8. `cofactorSum_coord_eq_zero`, `cofactorSum_blind`, `vectorStatementAt_of_chowAt`, `chowAt_two_two`, `not_chowAt_two_three`, `xiFrame_not_xpart`, `derYPhi_not_yStep`, `fullPX_phiAF_col_dep`, `jlaw_lift_no`, `jlaw_lift_no_distinct`, `cycleFrame_no_pivot_placement`, `cycleFrame_local_not_sufficient`, `cycleFrame_pivot_choice`.
* Lemma 9. `card_le_card_of_column`.
* Theorem 10. `repeatedBasisFrame_indep`, `repeatedBasisFrame_occupied`, `repeatedBasisFrame_admissibleAt`, `repeatedBasisFrame_no_coupling`, `not_couplingStatementAt : 4 ≤ n → ¬ CouplingStatementAt n`, `not_couplingStatement : ¬ CouplingStatement`. The implications `r2'_of_coupling`, `vectorStatement_of_coupling` and `statement_of_coupling : CouplingStatement → Statement` are checked; their hypothesis is false by Theorem 10.

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `RotaBinary.main_bridge`, `RotaBinary.BridgeStatement`, `RotaBinary.Statement`, `RotaBinary.IsBinary`, `RotaBinary.IsRotaGrid`, `RotaBinary.VectorStatement` |
| Theorem 2 | `RotaBinary.exists_matching_of_normals`, `RotaBinary.vectorStatementAt_of_r2'`, `RotaBinary.columnNormal`, `RotaBinary.R2'`, `RotaBinary.VectorStatementAt` |
| Proposition 3 | `RotaBinary.linearIndependent_columnNormal_iff_coord`, `RotaBinary.linearIndependent_columnNormal_iff`, `RotaBinary.linearIndependent_columnNormal_of_mulVec`, `RotaBinary.exists_columnNormal_of_perm_rows`, `RotaBinary.det_columnNormal_flat_general`, `RotaBinary.flat_coord_good` |
| Theorem 4 | `RotaBinary.r2'_two`, `RotaBinary.r2'_three`, `RotaBinary.vectorStatementAt_of_le_two`, `RotaBinary.vectorStatementAt_three`, `RotaBinary.vectorStatementAt_four`, `RotaBinary.vectorStatement_iff_five_le` |
| Proposition 5 | `RotaBinary.pivotN`, `RotaBinary.exists_light`, `RotaBinary.exists_light_pair_of_three_rows`, `RotaBinary.AdmissibleAt`, `RotaBinary.AdmissibleOccupied`, `RotaBinary.exists_admissible_flat`, `RotaBinary.admissibleOccupied_of_lt`, `RotaBinary.admissibleOccupied_of_five_le` |
| Theorem 6 | `RotaBinary.fullP_good`, `RotaBinary.fullPXq_full`, `RotaBinary.NoFullFlatStatement`, `RotaBinary.r2'_four_of_noFullFlat`, `RotaBinary.vectorStatementAt_five_of_noFullFlat`, `RotaBinary.DoublyOccupiedStatement`, `RotaBinary.SinglyOccupiedStatement`, `RotaBinary.noFullFlatStatement_of_occupancy`, `RotaBinary.vectorStatementAt_five_of_occupancy` |
| Proposition 7 | `RotaBinary.columnRado`, `RotaBinary.jointXY_nu_ne_zero_iff`, `RotaBinary.derY_free_iff`, `RotaBinary.cons_single_indep_iff_restrict`, `RotaBinary.restrict_indep_iff_not_mem_span`, `RotaBinary.exists_zero_transversal_iff_hall`, `RotaBinary.twoZero_placement_iff`, `RotaBinary.twoZero_placement_or_obstruction`, `RotaBinary.transvectCoord_all_one_iff`, `RotaBinary.coord_all_one_iff`, `RotaBinary.not_transvect_zero_placement_of_mem`, `RotaBinary.not_zero_placement_of_mem_sum`, `RotaBinary.psiD_columnNormal_indep`, `RotaBinary.jlaw_psi_good`, `RotaBinary.card_le_card_zeros_of_placement`, `RotaBinary.zeroTransversal_step`, `RotaBinary.zeroTransversal_sum_diff`, `RotaBinary.zeroTransversal_eq_or_odd_diff`, `RotaBinary.zeroTransversal_at_most_two` |
| Theorem 8 | `RotaBinary.cofactorSum`, `RotaBinary.cofactorSum_coord_eq_zero`, `RotaBinary.cofactorSum_blind`, `RotaBinary.ChowAt`, `RotaBinary.vectorStatementAt_of_chowAt`, `RotaBinary.chowAt_two_two`, `RotaBinary.not_chowAt_two_three`, `RotaBinary.xiFrame_not_xpart`, `RotaBinary.derYPhi_not_yStep`, `RotaBinary.fullPX_phiAF_col_dep`, `RotaBinary.jlaw_lift_no`, `RotaBinary.jlaw_lift_no_distinct`, `RotaBinary.cycleFrame_no_pivot_placement`, `RotaBinary.cycleFrame_local_not_sufficient`, `RotaBinary.cycleFrame_pivot_choice` |
| Lemma 9 | `RotaBinary.card_le_card_of_column` |
| Theorem 10 | `RotaBinary.pairTransvectionBasis`, `RotaBinary.repeatedBasisFrame`, `RotaBinary.repeatedBasisFrame_indep`, `RotaBinary.repeatedBasisFrame_occupied`, `RotaBinary.repeatedBasisFrame_admissibleAt`, `RotaBinary.repeatedBasisFrame_no_coupling`, `RotaBinary.CouplingStatementAt`, `RotaBinary.CouplingStatement`, `RotaBinary.not_couplingStatementAt`, `RotaBinary.not_couplingStatement`, `RotaBinary.statement_of_coupling` |
