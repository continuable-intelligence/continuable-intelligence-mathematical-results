import RotaBinary.EsPivot
import RotaBinary.EsAssembly
import RotaBinary.RankThree

/-!
# The sparse-edge case closed, and `R2' 3`

* `edgeSparse_rows`: sparse edges are kept by a permutation of the rows.
* **`r2'_three_of_es`**: every frame of three bases of `𝔽₂⁴` with sparse edges has a
  placement with independent column normals. The pivot law `es_pivot` gives an edge
  `span (A 0 k, A 0 l)` of row 0 holding a vector `A j m` of row `j ≠ 0`; row `j` is moved to
  position 1; the vector, nonzero, is an endpoint or the diagonal of the edge, and
  `r2'_three_of_es_pivot` closes it.
* **`r2'_three : R2' 3`**: the occupation law splits every frame into the shared-plane
  stratum (`r2'_three_of_sharedPlane`), the mixed-plane stratum without shared plane
  (`r2'_three_of_mixed`) and the sparse-edge stratum (`r2'_three_of_es`).
* **`vectorStatementAt_four`**: binary Rota at rank four, by `vectorStatementAt_of_r2'`.
* `vectorStatement_iff_five_le`: the target reduces to ranks at least five.

## decide sites

Inequalities of fixed indices of Fin 3 and Fin 4 only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- Sparse edges are kept by a permutation of the rows. -/
theorem edgeSparse_rows (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2) (π : Equiv.Perm (Fin 3))
    (h : EdgeSparse A) : EdgeSparse (fun r => A (π r)) := by
  intro i k l hkl j m j' m' hji hj'i hor hmem
  refine h (π i) k l hkl (π j) m (π j') m' (π.injective.ne hji) (π.injective.ne hj'i) ?_ hmem
  rcases hor with h1 | h1
  · exact Or.inl (π.injective.ne h1)
  · exact Or.inr h1

/-- **Sparse edges.** Every frame of three bases with sparse edges has a placement with independent
column normals. -/
theorem r2'_three_of_es (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hE : EdgeSparse A) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨k, l, hkl, j, hj, m, hm⟩ := es_pivot A hA hE
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm3_zero_one 0 j (Ne.symm hj)
  apply r2'_three_of_flat_rows A π
  have hA' : ∀ r, LinearIndependent (ZMod 2) ((fun r => A (π r)) r) := fun r => hA (π r)
  have hE' : EdgeSparse (fun r => A (π r)) := edgeSparse_rows A π hE
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hm
  have hs0 : Equiv.swap (0 : Fin 4) m 0 = m := Equiv.swap_apply_left 0 m
  rcases zmod_two_cases s with hs | hs <;> rcases zmod_two_cases t with ht | ht
  · exact absurd (by rw [← hst, hs, ht]; simp) ((hA j).ne_zero m)
  · obtain ⟨α, -, ha1⟩ := exists_perm_zero_one k l hkl
    refine r2'_three_of_es_pivot (fun r => A (π r)) hA' hE' α (Equiv.swap 0 m) (Or.inl ?_)
    show A (π 1) (Equiv.swap 0 m 0) = A (π 0) (α 1)
    rw [hs0, ha1, hπ0, hπ1, ← hst, hs, ht]
    simp
  · obtain ⟨α, -, ha1⟩ := exists_perm_zero_one l k hkl.symm
    refine r2'_three_of_es_pivot (fun r => A (π r)) hA' hE' α (Equiv.swap 0 m) (Or.inl ?_)
    show A (π 1) (Equiv.swap 0 m 0) = A (π 0) (α 1)
    rw [hs0, ha1, hπ0, hπ1, ← hst, hs, ht]
    simp
  · obtain ⟨α, ha0, ha1⟩ := exists_perm_zero_one k l hkl
    refine r2'_three_of_es_pivot (fun r => A (π r)) hA' hE' α (Equiv.swap 0 m) (Or.inr ?_)
    show A (π 1) (Equiv.swap 0 m 0) = A (π 0) (α 0) + A (π 0) (α 1)
    rw [hs0, ha0, ha1, hπ0, hπ1, ← hst, hs, ht]
    simp

/-- **`R2' 3`**: every three bases of `𝔽₂⁴` have a placement with independent
column normals. -/
theorem r2'_three : R2' 3 := by
  intro A hA
  rcases occupation_law A hA with hS | hM | hE
  · exact r2'_three_of_sharedPlane A hA hS
  · by_cases hS : SharedPlane A
    · exact r2'_three_of_sharedPlane A hA hS
    · exact r2'_three_of_mixed A hA hS hM
  · exact r2'_three_of_es A hA hE

/-- **Binary Rota at rank four**: every four bases of `𝔽₂⁴` form a grid with independent columns.
Rank four is known (by a computer search); this proof is the argument through `R2'`. -/
theorem vectorStatementAt_four : VectorStatementAt 4 := vectorStatementAt_of_r2' r2'_three

/-- The target reduces to ranks at least five. -/
theorem vectorStatement_iff_five_le :
    VectorStatement ↔ ∀ n, 5 ≤ n → VectorStatementAt n := by
  rw [vectorStatement_iff_four_le]
  refine ⟨fun h n hn => h n (by omega), fun h n hn => ?_⟩
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl : n = 4 := by omega
    exact vectorStatementAt_four
  · exact h n h5

end RotaBinary
