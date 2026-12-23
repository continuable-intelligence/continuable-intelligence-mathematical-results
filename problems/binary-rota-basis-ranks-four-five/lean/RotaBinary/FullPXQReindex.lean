import RotaBinary.SplitFour

/-!
# The full-flat law with a short row, the reindexing law

Independence of the column normals does not see a reindexing of the rows or of the slots inside
a row: a placement `σ` of the frame `(i, k) ↦ A (e i) (π i k)` is the placement
`i ↦ (σ i).trans (π i)` of the frame `i ↦ A (e i)`, with the same columns, and the order of
the rows is removed by `exists_columnNormal_of_perm_rows`.

* **`fullPXq_reindex`**: a good placement of the reindexed frame gives a good placement of `A`.

## decide sites

None. No `fin_cases`.
-/

set_option autoImplicit false

namespace RotaBinary

/-- (The reindexing law) **Reindexing rows and slots.** Column independence and column spans do not
see a permutation `e` of the rows or permutations `π i` of the slots of each row. -/
theorem fullPXq_reindex {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (e : Equiv.Perm (Fin n)) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (h : ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      LinearIndependent (ZMod 2) (columnNormal (fun i k => A (e i) (π i k)) σ)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, hσ⟩ := h
  exact exists_columnNormal_of_perm_rows A e ⟨fun i => (σ i).trans (π i), hσ⟩

end RotaBinary
