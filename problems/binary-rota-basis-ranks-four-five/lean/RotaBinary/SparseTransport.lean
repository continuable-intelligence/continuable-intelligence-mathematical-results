import RotaBinary.SparsePatterns

/-!
# The class group does not act on the sparse-edge hypotheses

The proposed quotient lets g in GL_2(F_2) act by diag(I_2, g) on coordinates 2, 3
of rows 1 and 2, with a reindexing inside the rows, and asks that `ESHyp` be kept. This module
decides the negative case of that transport in the kernel.

* `transv23`: diag(I_2, g) for the transvection g = [[1, 1], [0, 1]] on coordinates 2, 3,
  v -> (v 0, v 1, v 2 + v 3, v 3); an involution (`transv23_transv23`), so an element of
  GL_4(F_2).
* `esB`, `esC`: one fixed frame in the coordinates of the pivot row.
* `esFrame_hyp`: `ESHyp esB esC`.
* **`esTransport_no`**: `ESHyp esB esC`, and for every reindexing beta, gamma of the rows the
  transported rows fail `ESHyp`. The reason: row 0 stays the coordinate basis, while the
  transvection moves the plane span (e 0, e 2 + e 3), which holds the vectors esB 1 = e 2 + e 3 and
  esC 1 = e 0 + e 2 + e 3, onto the edge span (e 0, e 3) of row 0, so the sparse-edge condition of
  the transported frame fails at that edge.

## decide sites

`coordRow_eq`, `esFrame_hyp`, `not_esHyp_transv` and `esB_transv_offP`: `decide` on the one
fixed frame `![coordRow, esB, esC]` and on fixed vectors of it (constant size, independent of any
parameter).
-/

set_option autoImplicit false

namespace RotaBinary

/-- diag(I_2, g) for the transvection g = [[1, 1], [0, 1]] on coordinates 2, 3. -/
def transv23 (v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := ![v 0, v 1, v 2 + v 3, v 3]

/-- The transvection is an involution, hence invertible. -/
theorem transv23_transv23 (v : Fin 4 → ZMod 2) : transv23 (transv23 v) = v := by
  funext k
  fin_cases k <;> simp [transv23, add_assoc, CharTwo.add_self_eq_zero]

/-- Row 1 of the fixed frame (B 0 in P). -/
def esB : Fin 4 → Fin 4 → ZMod 2 := ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 1, 1]]

/-- Row 2 of the fixed frame. -/
def esC : Fin 4 → Fin 4 → ZMod 2 := ![![0, 1, 1, 0], ![1, 0, 1, 1], ![1, 0, 0, 1], ![1, 1, 1, 0]]

/-- The coordinate row as a fixed matrix. -/
theorem coordRow_eq :
    coordRow = ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  funext k j
  fin_cases k <;> fin_cases j <;> rfl

/-- The fixed frame satisfies the hypotheses of the sparse-edge Y-lemma (`decide` on the fixed
frame). -/
theorem esFrame_hyp : ESHyp esB esC := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    decide
  · rw [Fintype.linearIndependent_iff]
    decide
  · rw [coordRow_eq]
    unfold EdgeSparse
    simp only [mem_span_pair_zmod_two]
    decide

/-- The transported rows fail `ESHyp`: two labelled vectors on the edge span (e 0, e 3) of row 0. -/
theorem not_esHyp_transv : ¬ ESHyp (transv23 ∘ esB) (transv23 ∘ esC) := by
  intro h
  have hE := h.2.2.2.2.2.2
  rw [coordRow_eq] at hE
  refine hE 0 0 3 (by decide) 1 1 2 1 (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
  · rw [mem_span_pair_zmod_two]
    exact ⟨0, 1, by decide⟩
  · rw [mem_span_pair_zmod_two]
    exact ⟨1, 1, by decide⟩

/-- Only the first vector of the transported row 1 lies in P (`decide` on the fixed row). -/
theorem esB_transv_offP :
    ∀ k : Fin 4, transv23 (esB k) 2 = 0 → transv23 (esB k) 3 = 0 → k = 0 := by
  decide

/-- **Negative case of the sparse-edge transport.** The fixed frame satisfies `ESHyp`, and after
diag(I_2, g) with the transvection g no reindexing of the rows satisfies `ESHyp`. -/
theorem esTransport_no :
    ESHyp esB esC ∧ ∀ β γ : Equiv.Perm (Fin 4),
      ¬ ESHyp (transv23 ∘ esB ∘ β) (transv23 ∘ esC ∘ γ) := by
  refine ⟨esFrame_hyp, fun β γ h => ?_⟩
  have hβ : β 0 = 0 := esB_transv_offP (β 0) h.2.2.1 h.2.2.2.1
  have hβ' : β⁻¹ 0 = 0 := by
    rw [Equiv.Perm.inv_eq_iff_eq, hβ]
  have h' := esHyp_comp _ _ β⁻¹ γ⁻¹ hβ' h
  have eB : (transv23 ∘ esB ∘ β) ∘ ⇑β⁻¹ = transv23 ∘ esB := by
    funext k
    simp
  have eC : (transv23 ∘ esC ∘ γ) ∘ ⇑γ⁻¹ = transv23 ∘ esC := by
    funext k
    simp
  rw [eB, eC] at h'
  exact not_esHyp_transv h'

end RotaBinary
