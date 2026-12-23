import BorderedHornSix.Main

/-!
# Extras: the copositive borders, and the border `vtx` as a graph matrix

Consequences of the decomposition and the explicit level-one certificate.

* `borderPoly`, `mem_parrilo_one_of_mem_borderPoly`, `copositive_iff_mem_borderPoly`,
  `copositive_iff_mem_parrilo_one`: for the bordered Horn matrices, copositivity, the linear
  inequalities `-1 ≤ bⱼ`, `0 ≤ bⱼ + bⱼ₊₂` (indices mod 5) and membership in `K_6^{(1)}` are the same
  condition. The proof of the middle implication is that of `main_explicit` with the inequalities
  in place of copositivity (rotate a least entry to `0`, `dec_min_zero`, rotate back).
* `perm_mem_parrilo_one`: `main_explicit` up to a simultaneous permutation of rows and columns.
* `vtx_eq_horn_col`: the border `vtx` is the column `2` of the Horn matrix.
* `vtxGraph`, `borderedHorn_vtx_eq_graphMatrix`, `vtxGraph_indepNum`: `borderedHorn vtx` is the
  graph matrix `2 (A_G + I) - J` of the graph `G` formed by the 5-cycle `i ~ i + 1` on `0, …, 4`
  and the vertex `5` joined to `1, 2, 3`, and `α(G) = 2`. The `decide` calls read the fixed
  `6 × 6` adjacency table (triples of `Fin 6`; a table of constant size, not a family growing with a
  parameter).
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

/-! ### The polyhedron of copositive borders -/

/-- The borders `b` with `-1 ≤ bⱼ` and `0 ≤ bⱼ + bⱼ₊₂` for every `j` (indices mod 5). -/
def borderPoly : Set (Fin 5 → ℝ) := {b | ∀ j, -1 ≤ b j ∧ 0 ≤ b j + b (j + 2)}

/-- Every border of the polyhedron gives a member of `K_6^{(1)}`. -/
theorem mem_parrilo_one_of_mem_borderPoly {b : Fin 5 → ℝ} (hb : b ∈ borderPoly) :
    borderedHorn b ∈ parrilo 6 1 := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
  have hrot : borderedHorn (fun j => b (j + i)) ∈ parrilo 6 1 := by
    refine dec_min_zero (fun j => (hb (j + i)).1) (fun j => ?_) (fun j => ?_)
    · rw [add_right_comm]; exact (hb (j + i)).2
    · rw [zero_add]; exact hi _ (Finset.mem_univ _)
  have := borderedHorn_rot_mem_parrilo (-i) hrot
  simpa using this

/-- The copositive bordered Horn matrices are those with border in the polyhedron. -/
theorem copositive_iff_mem_borderPoly (b : Fin 5 → ℝ) :
    borderedHorn b ∈ copositive 6 ↔ b ∈ borderPoly :=
  ⟨fun h j => nec h j,
    fun hb => parrilo_subset_copositive 6 1 (mem_parrilo_one_of_mem_borderPoly hb)⟩

/-- On the bordered Horn family, `COP_6` and `K_6^{(1)}` coincide. -/
theorem copositive_iff_mem_parrilo_one (b : Fin 5 → ℝ) :
    borderedHorn b ∈ copositive 6 ↔ borderedHorn b ∈ parrilo 6 1 :=
  ⟨main_explicit b, fun h => parrilo_subset_copositive 6 1 h⟩

/-- The family up to a simultaneous permutation of rows and columns: a copositive matrix
`P M_b Pᵀ` lies in `K_6^{(1)}`. -/
theorem perm_mem_parrilo_one (e : Equiv.Perm (Fin 6)) (b : Fin 5 → ℝ)
    (h : (borderedHorn b).submatrix e e ∈ copositive 6) :
    (borderedHorn b).submatrix e e ∈ parrilo 6 1 := by
  have h' := copositive_submatrix e.symm h
  simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h'
  exact parrilo_submatrix e (main_explicit b h')

/-! ### The border `vtx` -/

/-- The border `vtx` is the column `2` of the Horn matrix. -/
theorem vtx_eq_horn_col : vtx = fun i => horn i 2 := by
  funext i
  fin_cases i <;> simp [vtx, horn]

/-- Adjacency table of the graph `G`: the 5-cycle `i ~ i + 1` on `0, …, 4`, and `5 ~ 1, 2, 3`. -/
def vtxAdj : Fin 6 → Fin 6 → Bool :=
  ![![false, true, false, false, true, false],
    ![true, false, true, false, false, true],
    ![false, true, false, true, false, true],
    ![false, false, true, false, true, true],
    ![true, false, false, true, false, false],
    ![false, true, true, true, false, false]]

/-- The graph `G` on six vertices. -/
def vtxGraph : SimpleGraph (Fin 6) where
  Adj i j := vtxAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel vtxGraph.Adj := fun i j => inferInstanceAs (Decidable (vtxAdj i j = true))

/-- `borderedHorn vtx` is the graph matrix `2 (A_G + I) - J` of `G`. -/
theorem borderedHorn_vtx_eq_graphMatrix :
    borderedHorn vtx = (2 : ℝ) • (vtxGraph.adjMatrix ℝ + 1) - Matrix.of fun _ _ => (1 : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [borderedHorn, vtx, SimpleGraph.adjMatrix_apply, vtxGraph, vtxAdj] <;>
    norm_num

/-- Among three distinct vertices of `G` two are adjacent (fixed table). -/
theorem vtxAdj_triple : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
    vtxAdj a b = true ∨ vtxAdj a c = true ∨ vtxAdj b c = true := by
  decide

/-- `G` has no independent set of three vertices. -/
theorem vtxGraph_indepSetFree_three : vtxGraph.IndepSetFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
  have hp := (SimpleGraph.isIndepSet_iff _).1 ht.isIndepSet
  rcases vtxAdj_triple a b c hab hac hbc with h | h | h
  · exact hp (by simp) (by simp) hab h
  · exact hp (by simp) (by simp) hac h
  · exact hp (by simp) (by simp) hbc h

/-- `{0, 2}` is an independent set of `G`. -/
theorem vtxGraph_isNIndepSet_two : vtxGraph.IsNIndepSet 2 {0, 2} := by
  decide

/-- The stability number of `G` is `2`. -/
theorem vtxGraph_indepNum : vtxGraph.indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := vtxGraph.exists_isNIndepSet_indepNum
    by_contra hle
    have hlt := not_le.mp hle
    have h3 : 3 ≤ s.card := by rw [hs.card_eq]; omega
    obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq h3
    refine vtxGraph_indepSetFree_three u ⟨(SimpleGraph.isIndepSet_iff _).2 ?_, hcard⟩
    exact ((SimpleGraph.isIndepSet_iff _).1 hs.isIndepSet).mono (Finset.coe_subset.2 hu)
  · have h := vtxGraph_isNIndepSet_two
    rw [← h.card_eq]
    exact h.isIndepSet.card_le_indepNum

end BorderedHornSix
