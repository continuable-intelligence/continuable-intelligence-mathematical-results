import RotaBinary.AlphabetFrame

/-!
# Frames over the alphabet with repeated labels

**The remainder without injectivity.** The row `J - I` of `alphabetFrame b` differs as a set from
every alphabet row, and two alphabet rows with different labels differ as sets
(`alphabetFrame_rows_ne_of_frameLabel_ne`). When no label is held by three rows, among any three
rows two differ as sets (`false_of_three_frameLabels`), so the fourth clause of the remainder holds;
the clauses of the common three-space and of the flag use only the rows `0` and `1` and the parity
law. Hence every alphabet frame with no three equal labels lies in the remainder after the chain law
(`chainRemainderSix_alphabetFrame_of_le_two`).

**The orbits of the repeated labels.** A repeated label is moved to the rows `1, 2` by a permutation
of the rows (`exists_columnNormal_alphabetFrame_comp`), and a permutation of the coordinates moves
the other labels (`exists_columnNormal_alphabetFrame_map`). The label pattern `(o, o, x, y)` with
`x, y ≠ o` falls into five orbits: `(e, e, uJ_s, uJ_t)` with `s = t` or `s ≠ t` (the frames
`(e, e, J - I, uJ_s, uJ_t)` after a renumbering of the rows, `allOnesRowAt_frame_placed`), and the
three frames `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)`, `(J - I, uJ_0, uJ_0, uJ_1, uJ_1)` and
`(J - I, uJ_0, uJ_0, e, uJ_1)`; the pattern `(uJ_s, uJ_s, e, e)` is `(e, e, uJ_s, uJ_s)` after a
renumbering of the rows.

**The column-type law.** In a placement whose normals are the edge vectors of a rooted spanning
tree, a column with the edge `{x, y}` and the vector `J - e_r` of `J - I` holds either `J` and the
units off `{x, y, r}` or the units off `{x, y}`; the root column holds `J - e_ρ` and four units off
`ρ`.
The unit `e_t` then appears `6 - deg t - [t ∈ E] - [t ∈ {ρ, s*}]` times, `E` the indices of `J - I`
in the columns with `J`, `s*` the unit missing from the root column; equal rows take a 2-regular
bipartite graph between columns and vectors, split along its even cycles. Each of the three frames
is placed by this law (`doubleOnesFrame_placed`, `twoPairOnesFrame_placed`,
`doubleOnesUnitFrame_placed`), so every alphabet frame with no three equal labels is placed
(`exists_columnNormal_alphabetFrame_of_le_two`), and with three equal labels it lies outside the
remainder, so every alphabet frame is placed (`alphabetFrame_placed`).

## decide sites

The fixed labels: `doubleLabels_le_two`, `twoPairLabels_le_two`, `doubleUnitLabels_le_two`. The
fixed placements: `doubleOnesPlacement`, `twoPairOnesPlacement`, `doubleOnesUnitPlacement` (inverse
laws of fifteen fixed permutations), `spiderParent_depth`, `doubleStarParent_depth`,
`doubleOnes_orth`, `twoPairOnes_orth`, `doubleOnesUnit_orth`, `doubleOnesLeftInverse_spec`,
`twoPairOnesLeftInverse_spec`, `doubleOnesUnitLeftInverse_spec`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset Submodule

/-- The label of a row of `alphabetFrame b`: `none` for the row `J - I`, `some (b j)` for the row
`j + 1`. -/
def frameLabel (b : Fin 4 → Option (Fin 6)) : Fin 5 → Option (Option (Fin 6)) :=
  vecCons none fun j => some (b j)

/-- **Rows with different labels differ as sets.** -/
theorem alphabetFrame_rows_ne_of_frameLabel_ne (b : Fin 4 → Option (Fin 6)) {i j : Fin 5}
    (h : frameLabel b i ≠ frameLabel b j) :
    ∃ k, ∀ k', alphabetFrame b i k ≠ alphabetFrame b j k' := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd rfl h
    | succ j =>
      refine ⟨0, fun k' => ?_⟩
      rw [alphabetFrame_zero, alphabetFrame_succ, alphabetBasis_eq_unitOrOnes]
      exact complementBasis_ne_unitOrOnes _ _
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨0, fun k' => ?_⟩
      rw [alphabetFrame_zero, alphabetFrame_succ, alphabetBasis_eq_unitOrOnes]
      exact (complementBasis_ne_unitOrOnes _ _).symm
    | succ j =>
      have hb' : b i ≠ b j := fun e => h (by simp [frameLabel, e])
      obtain ⟨k, hk⟩ := alphabetBasis_rows_ne hb'
      exact ⟨k, fun k' => by rw [alphabetFrame_succ, alphabetFrame_succ]; exact hk k'⟩

/-- **No label is held by three rows**: three distinct indices with one label contradict the bound
two. -/
theorem false_of_three_labels (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) {x y z : Fin 4} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hy : b y = b x) (hz : b z = b x) : False := by
  have hsub : ({x, y, z} : Finset (Fin 4)) ⊆ univ.filter fun j => b j = b x := by
    intro j hj
    rw [mem_filter]
    refine ⟨mem_univ j, ?_⟩
    rcases mem_insert.1 hj with h | hj
    · rw [h]
    rcases mem_insert.1 hj with h | hj
    · rw [h]
      exact hy
    rw [mem_singleton.1 hj]
    exact hz
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hxy, hxz]), card_insert_of_notMem (by simp [hyz]),
    card_singleton] at h1
  have h2 := hb3 (b x)
  omega

/-- **Three rows of the frame with one label contradict the bound two.** -/
theorem false_of_three_frameLabels (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) {x y z : Fin 5} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hy : frameLabel b y = frameLabel b x)
    (hz : frameLabel b z = frameLabel b x) : False := by
  cases x using Fin.cases with
  | zero =>
    cases y using Fin.cases with
    | zero => exact hxy rfl
    | succ y => simp [frameLabel] at hy
  | succ x =>
    cases y using Fin.cases with
    | zero => simp [frameLabel] at hy
    | succ y =>
      cases z using Fin.cases with
      | zero => simp [frameLabel] at hz
      | succ z =>
        simp only [frameLabel, cons_val_succ, Option.some.injEq] at hy hz
        exact false_of_three_labels b hb3 (fun h => hxy (by rw [h])) (fun h => hxz (by rw [h]))
          (fun h => hyz (by rw [h])) hy hz

/-- **An alphabet frame with no three equal labels lies in the remainder of `R2' 5`
.** -/
theorem remainderSix_alphabetFrame_of_le_two (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) : RemainderSix (alphabetFrame b) := by
  have hker : ∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 →
      LinearMap.ker (Matrix.mulVecLin P) = ⊥ := fun P hP =>
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  refine ⟨fun i => ?_, fun P hP π hW => ?_, fun e P hP π hW => ?_, fun e c π h => ?_⟩
  · cases i using Fin.cases with
    | zero => exact linearIndependent_complementBasis ⟨3, rfl⟩
    | succ j => exact linearIndependent_alphabetBasis (b j)
  · have hli := linearIndependent_snoc_complementBasis_unitOrOnes (k := 3) (by norm_num)
      (fun t => π 0 (Fin.castAdd 3 t)) ((π 0).injective.comp (Fin.castAdd_injective 3 3))
      (alphabetKind (b 0) (π 1 (Fin.castAdd 3 0)))
    refine false_of_independent_support (Fin.castAdd 3 : Fin 3 → Fin 6) _
      (hli.map' (Matrix.mulVecLin P) (hker P hP)) fun i y hy => ?_
    have hy3 : 3 ≤ (y : ℕ) := by
      by_contra hlt
      exact hy ⟨y, by omega⟩ (Fin.ext rfl)
    have hys : y = Fin.natAdd 3 (⟨(y : ℕ) - 3, by omega⟩ : Fin 3) := Fin.ext (by simp; omega)
    rw [hys]
    induction i using Fin.lastCases with
    | last =>
      simp only [Function.comp_apply, Fin.snoc_last, Matrix.mulVecLin_apply]
      rw [← alphabetBasis_eq_unitOrOnes]
      exact hW 1 0 _
    | cast t =>
      simp only [Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVecLin_apply]
      exact hW 0 t _
  · have hli := linearIndependent_snoc_complementBasis_unitOrOnes (k := 2) (by norm_num)
      (fun t => π 0 (e.symm (0, t))) (fun t t' htt => by simpa using htt)
      (alphabetKind (b 0) (π 1 (e.symm (0, 0))))
    refine false_of_independent_support (fun t : Fin 2 => e.symm (0, t)) _
      (hli.map' (Matrix.mulVecLin P) (hker P hP)) fun i y hy => ?_
    have hlev : (0 : Fin 3) < (e y).1 := by
      by_contra hle
      have h0 : (e y).1 = 0 := Fin.le_zero_iff.1 (not_lt.1 hle)
      exact hy (e y).2 (by rw [← h0, Prod.mk.eta, Equiv.symm_apply_apply])
    induction i using Fin.lastCases with
    | last =>
      simp only [Function.comp_apply, Fin.snoc_last, Matrix.mulVecLin_apply]
      rw [← alphabetBasis_eq_unitOrOnes]
      exact hW 1 0 0 y hlev
    | cast t =>
      simp only [Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVecLin_apply]
      exact hW 0 0 t y hlev
  · have hcard : 2 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 hcard
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    have key : ∀ i j, i ∈ ((univ : Finset (Fin 2)).image e)ᶜ →
        j ∈ ((univ : Finset (Fin 2)).image e)ᶜ → frameLabel b i = frameLabel b j := by
      intro i j hi hj
      by_contra hne
      exact false_of_rows_eq_of_ne_range _ (alphabetFrame_rows_ne_of_frameLabel_ne b hne) c π
        (h i (hout i hi)) (h j (hout j hj))
    exact false_of_three_frameLabels b hb3 hxy hxz hyz (key y x hy hx) (key z x hz hx)

/-- **An alphabet frame with no three equal labels lies in the remainder after the chain law.** -/
theorem chainRemainderSix_alphabetFrame_of_le_two (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) : ChainRemainderSix (alphabetFrame b) :=
  ⟨remainderSix_alphabetFrame_of_le_two b hb3, not_codimTwoChain_alphabetFrame b hb3⟩

/-- Five vectors with a left inverse are independent. -/
theorem linearIndependent_of_mulVec_eq_ite (v : Fin 5 → Fin 6 → ZMod 2)
    (L : Matrix (Fin 5) (Fin 6) (ZMod 2)) (h : ∀ i j, (L *ᵥ v i) j = if i = j then 1 else 0) :
    LinearIndependent (ZMod 2) v := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin L) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact h i j

/-- The tree of the normals of `doubleOnesFrame`: the spider with centre `0` and legs `3`, `1 - 4`,
`2 - 5`, rooted at `3`; vertex `c` is the lower end of the edge of column `c`. -/
def spiderParent : Fin 6 → Option (Fin 6) :=
  ![some 3, some 0, some 0, none, some 1, some 2]

/-- The depth of a vertex in the tree `spiderParent`. -/
def spiderDepth : Fin 6 → ℕ := ![1, 2, 2, 0, 3, 3]

/-- The parent lies one level higher (decide site). -/
theorem spiderParent_depth : ∀ x y : Fin 6,
    spiderParent x = some y → spiderDepth y < spiderDepth x := by
  decide

/-- The tree of the normals of `twoPairOnesFrame` and `doubleOnesUnitFrame`: the double star with
centres `0`, `1`, leaves `2`, `3` at `0` and `4`, `5` at `1`, rooted at `2`. -/
def doubleStarParent : Fin 6 → Option (Fin 6) :=
  ![some 2, some 0, none, some 0, some 1, some 1]

/-- The depth of a vertex in the tree `doubleStarParent`. -/
def doubleStarDepth : Fin 6 → ℕ := ![1, 2, 0, 2, 3, 3]

/-- The parent lies one level higher (decide site). -/
theorem doubleStarParent_depth : ∀ x y : Fin 6,
    doubleStarParent x = some y → doubleStarDepth y < doubleStarDepth x := by
  decide

/-- The frame `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)`. -/
def doubleOnesFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, allOnesRowAt 0, allOnesRowAt 0, allOnesRowAt 1, allOnesRowAt 2]

/-- The labels of `doubleOnesFrame`. -/
def doubleLabels : Fin 4 → Option (Fin 6) := ![some 0, some 0, some 1, some 2]

theorem doubleOnesFrame_eq : doubleOnesFrame = alphabetFrame doubleLabels := by
  funext i
  fin_cases i <;> rfl

/-- No label of `doubleOnesFrame` is held by three rows (decide site). -/
theorem doubleLabels_le_two : ∀ o, (univ.filter fun j => doubleLabels j = o).card ≤ 2 := by
  decide

/-- The placement of `doubleOnesFrame`: row `i` puts its vector `σ i c` into column `c`. -/
def doubleOnesPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![2, 5, 4, 3, 0, 1], ![1, 0, 3, 5, 2, 4], ![4, 2, 5, 1, 3, 0],
    ![1, 3, 4, 2, 5, 0], ![5, 4, 1, 0, 2, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![4, 5, 0, 3, 2, 1], ![1, 0, 4, 2, 5, 3], ![5, 3, 1, 4, 0, 2],
    ![5, 0, 3, 1, 2, 4], ![3, 2, 4, 5, 1, 0]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every entry of column `c` is killed by the edge vector of the vertex `c` (decide site). -/
theorem doubleOnes_orth : ∀ (i : Fin 5) (c : Fin 6),
    ∑ j, edgeVec (some c) (spiderParent c) j *
      doubleOnesFrame i (doubleOnesPlacement i c) j = 0 := by
  decide

/-- A left inverse of column `c` of the placement of `doubleOnesFrame`. -/
def doubleOnesLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0],
      ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0]],
    ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 1, 0],
      ![0, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 1, 0]],
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0]],
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem doubleOnesLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (doubleOnesLeftInverse c *ᵥ doubleOnesFrame i (doubleOnesPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

/-- **The frame `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)` is placed** with the normals of a rooted
spider. -/
theorem doubleOnesFrame_placed :
    LinearIndependent (ZMod 2) (columnNormal doubleOnesFrame doubleOnesPlacement) :=
  linearIndependent_columnNormal_of_forest _ _ spiderParent spiderDepth
    spiderParent_depth 1
    (fun c => linearIndependent_of_mulVec_eq_ite _ (doubleOnesLeftInverse c)
      (doubleOnesLeftInverse_spec c))
    fun i c => doubleOnes_orth i c

/-- The frame `(J - I, uJ_0, uJ_0, uJ_1, uJ_1)`. -/
def twoPairOnesFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, allOnesRowAt 0, allOnesRowAt 0, allOnesRowAt 1, allOnesRowAt 1]

/-- The labels of `twoPairOnesFrame`. -/
def twoPairLabels : Fin 4 → Option (Fin 6) := ![some 0, some 0, some 1, some 1]

theorem twoPairOnesFrame_eq : twoPairOnesFrame = alphabetFrame twoPairLabels := by
  funext i
  fin_cases i <;> rfl

/-- No label of `twoPairOnesFrame` is held by three rows (decide site). -/
theorem twoPairLabels_le_two : ∀ o, (univ.filter fun j => twoPairLabels j = o).card ≤ 2 := by
  decide

/-- The placement of `twoPairOnesFrame`: row `i` puts its vector `σ i c` into column `c`. -/
def twoPairOnesPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![1, 5, 2, 4, 0, 3], ![0, 3, 1, 5, 2, 4], ![3, 0, 4, 1, 5, 2],
    ![4, 2, 5, 1, 3, 0], ![5, 4, 0, 2, 1, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![4, 0, 2, 5, 3, 1], ![0, 2, 4, 1, 5, 3], ![1, 3, 5, 0, 2, 4],
    ![5, 3, 1, 4, 0, 2], ![2, 4, 3, 5, 1, 0]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every entry of column `c` is killed by the edge vector of the vertex `c` (decide site). -/
theorem twoPairOnes_orth : ∀ (i : Fin 5) (c : Fin 6),
    ∑ j, edgeVec (some c) (doubleStarParent c) j *
      twoPairOnesFrame i (twoPairOnesPlacement i c) j = 0 := by
  decide

/-- A left inverse of column `c` of the placement of `twoPairOnesFrame`. -/
def twoPairOnesLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
      ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1],
      ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0],
      ![0, 0, 0, 1, 0, 1], ![1, 0, 0, 1, 0, 0]],
    ![![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0]],
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 1],
      ![0, 1, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0],
      ![1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem twoPairOnesLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (twoPairOnesLeftInverse c *ᵥ twoPairOnesFrame i (twoPairOnesPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

/-- **The frame `(J - I, uJ_0, uJ_0, uJ_1, uJ_1)` is placed** with the normals of a rooted
double star. -/
theorem twoPairOnesFrame_placed :
    LinearIndependent (ZMod 2) (columnNormal twoPairOnesFrame twoPairOnesPlacement) :=
  linearIndependent_columnNormal_of_forest _ _ doubleStarParent doubleStarDepth
    doubleStarParent_depth 1
    (fun c => linearIndependent_of_mulVec_eq_ite _ (twoPairOnesLeftInverse c)
      (twoPairOnesLeftInverse_spec c))
    fun i c => twoPairOnes_orth i c

/-- The frame `(J - I, uJ_0, uJ_0, e, uJ_1)`. -/
def doubleOnesUnitFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, allOnesRowAt 0, allOnesRowAt 0, fun k => Pi.single k 1, allOnesRowAt 1]

/-- The labels of `doubleOnesUnitFrame`. -/
def doubleUnitLabels : Fin 4 → Option (Fin 6) := ![some 0, some 0, none, some 1]

theorem doubleOnesUnitFrame_eq : doubleOnesUnitFrame = alphabetFrame doubleUnitLabels := by
  funext i
  fin_cases i <;> rfl

/-- No label of `doubleOnesUnitFrame` is held by three rows (decide site). -/
theorem doubleUnitLabels_le_two : ∀ o, (univ.filter fun j => doubleUnitLabels j = o).card ≤ 2 := by
  decide

/-- The placement of `doubleOnesUnitFrame`: row `i` puts its vector `σ i c` into column `c`. -/
def doubleOnesUnitPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![1, 5, 2, 4, 0, 3], ![3, 4, 5, 1, 0, 2], ![4, 0, 1, 2, 5, 3],
    ![1, 2, 0, 5, 3, 4], ![5, 3, 4, 1, 2, 0]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![4, 0, 2, 5, 3, 1], ![4, 3, 5, 0, 1, 2], ![1, 2, 3, 5, 0, 4],
    ![2, 0, 1, 4, 5, 3], ![5, 3, 4, 1, 2, 0]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every entry of column `c` is killed by the edge vector of the vertex `c` (decide site). -/
theorem doubleOnesUnit_orth : ∀ (i : Fin 5) (c : Fin 6),
    ∑ j, edgeVec (some c) (doubleStarParent c) j *
      doubleOnesUnitFrame i (doubleOnesUnitPlacement i c) j = 0 := by
  decide

/-- A left inverse of column `c` of the placement of `doubleOnesUnitFrame`. -/
def doubleOnesUnitLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0],
      ![0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0]],
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1], ![0, 1, 0, 1, 0, 0],
      ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0]],
    ![![1, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
      ![1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]],
    ![![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1],
      ![0, 1, 0, 1, 0, 0], ![0, 1, 1, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem doubleOnesUnitLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (doubleOnesUnitLeftInverse c *ᵥ doubleOnesUnitFrame i (doubleOnesUnitPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

/-- **The frame `(J - I, uJ_0, uJ_0, e, uJ_1)` is placed** with the normals of a rooted
double star. -/
theorem doubleOnesUnitFrame_placed :
    LinearIndependent (ZMod 2) (columnNormal doubleOnesUnitFrame doubleOnesUnitPlacement) :=
  linearIndependent_columnNormal_of_forest _ _ doubleStarParent doubleStarDepth
    doubleStarParent_depth 1
    (fun c => linearIndependent_of_mulVec_eq_ite _ (doubleOnesUnitLeftInverse c)
      (doubleOnesUnitLeftInverse_spec c))
    fun i c => doubleOnesUnit_orth i c

/-- **A permutation of the rows `1, ..., 4` acts on the labels**: a placement of the frame with the
labels `c` places the frame with the labels `b` when `b ∘ τ = c`. -/
theorem exists_columnNormal_alphabetFrame_comp (b c : Fin 4 → Option (Fin 6))
    (τ : Equiv.Perm (Fin 4)) (hc : ∀ m, b (τ m) = c m)
    (h : ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame c) σ)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame b) σ) := by
  apply exists_columnNormal_of_perm_rows _ (Equiv.Perm.decomposeFin.symm (0, τ))
  have hrow : (fun i => alphabetFrame b (Equiv.Perm.decomposeFin.symm (0, τ) i)) =
      alphabetFrame c := by
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [Equiv.Perm.decomposeFin_symm_apply_zero]
      rfl
    | succ j =>
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        alphabetFrame_succ, alphabetFrame_succ, hc]
  rw [hrow]
  exact h

/-- **The frames `(J - I, e, e, uJ_s, uJ_t)` are placed**: they are the frames
`(e, e, J - I, uJ_s, uJ_t)` with the rows renumbered. -/
theorem exists_columnNormal_alphabetFrame_none_none (s t : Fin 6) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (alphabetFrame ![none, none, some s, some t]) σ) := by
  apply exists_columnNormal_of_perm_rows _ (Equiv.swap 0 1 * Equiv.swap 1 2)
  have hrow : (fun i => alphabetFrame ![none, none, some s, some t]
      ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) i)) =
      twoWindowFrame complementBasis (allOnesRowAt s) (allOnesRowAt t) := by
    funext i
    fin_cases i <;> rfl
  rw [hrow]
  exact allOnesRowAt_frame_placed s t

/-- **The orbit of `(J - I, uJ_0, uJ_0, uJ_1, uJ_2)`.** -/
theorem exists_columnNormal_alphabetFrame_double (s t u : Fin 6) (hst : s ≠ t) (hsu : s ≠ u)
    (htu : t ≠ u) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (alphabetFrame ![some s, some s, some t, some u]) σ) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin 3 => (Fin.castLE (by norm_num : 3 ≤ 6) j : Fin 6)) ![s, t, u]
    (Fin.castLE_injective (by norm_num : 3 ≤ 6))
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all)
  have e0 : π 0 = s := hπ 0
  have e1 : π 1 = t := hπ 1
  have e2 : π 2 = u := hπ 2
  have heq : (![some s, some s, some t, some u] : Fin 4 → Option (Fin 6)) =
      fun m => (doubleLabels m).map π := by
    rw [← e0, ← e1, ← e2]
    funext m
    fin_cases m <;> rfl
  rw [heq]
  apply exists_columnNormal_alphabetFrame_map
  rw [← doubleOnesFrame_eq]
  exact ⟨doubleOnesPlacement, doubleOnesFrame_placed⟩

/-- **The orbit of `(J - I, uJ_0, uJ_0, uJ_1, uJ_1)`.** -/
theorem exists_columnNormal_alphabetFrame_twoPair (s t : Fin 6) (hst : s ≠ t) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (alphabetFrame ![some s, some s, some t, some t]) σ) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin 2 => (Fin.castLE (by norm_num : 2 ≤ 6) j : Fin 6)) ![s, t]
    (Fin.castLE_injective (by norm_num : 2 ≤ 6))
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all)
  have e0 : π 0 = s := hπ 0
  have e1 : π 1 = t := hπ 1
  have heq : (![some s, some s, some t, some t] : Fin 4 → Option (Fin 6)) =
      fun m => (twoPairLabels m).map π := by
    rw [← e0, ← e1]
    funext m
    fin_cases m <;> rfl
  rw [heq]
  apply exists_columnNormal_alphabetFrame_map
  rw [← twoPairOnesFrame_eq]
  exact ⟨twoPairOnesPlacement, twoPairOnesFrame_placed⟩

/-- **The orbit of `(J - I, uJ_0, uJ_0, e, uJ_1)`.** -/
theorem exists_columnNormal_alphabetFrame_doubleUnit (s u : Fin 6) (hsu : s ≠ u) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (alphabetFrame ![some s, some s, none, some u]) σ) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin 2 => (Fin.castLE (by norm_num : 2 ≤ 6) j : Fin 6)) ![s, u]
    (Fin.castLE_injective (by norm_num : 2 ≤ 6))
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all)
  have e0 : π 0 = s := hπ 0
  have e1 : π 1 = u := hπ 1
  have heq : (![some s, some s, none, some u] : Fin 4 → Option (Fin 6)) =
      fun m => (doubleUnitLabels m).map π := by
    rw [← e0, ← e1]
    funext m
    fin_cases m <;> rfl
  rw [heq]
  apply exists_columnNormal_alphabetFrame_map
  rw [← doubleOnesUnitFrame_eq]
  exact ⟨doubleOnesUnitPlacement, doubleOnesUnitFrame_placed⟩

/-- **The law of orbits for a repeated label**: the labels `(o, o, x, y)` with `x, y ≠ o` give a
placed frame. -/
theorem exists_columnNormal_alphabetFrame_pair (o x y : Option (Fin 6)) (hx : x ≠ o)
    (hy : y ≠ o) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (alphabetFrame ![o, o, x, y]) σ) := by
  rcases o with _ | s
  · obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    exact exists_columnNormal_alphabetFrame_none_none t u
  · rcases x with _ | t <;> rcases y with _ | u
    · exact exists_columnNormal_alphabetFrame_comp _ ![none, none, some s, some s]
        (Equiv.swap 0 2 * Equiv.swap 1 3) (fun m => by fin_cases m <;> rfl)
        (exists_columnNormal_alphabetFrame_none_none s s)
    · exact exists_columnNormal_alphabetFrame_doubleUnit s u (fun h => hy (by rw [h]))
    · exact exists_columnNormal_alphabetFrame_comp _ ![some s, some s, none, some t]
        (Equiv.swap 2 3) (fun m => by fin_cases m <;> rfl)
        (exists_columnNormal_alphabetFrame_doubleUnit s t (fun h => hx (by rw [h])))
    · by_cases htu : t = u
      · subst htu
        exact exists_columnNormal_alphabetFrame_twoPair s t (fun h => hx (by rw [h]))
      · exact exists_columnNormal_alphabetFrame_double s t u (fun h => hx (by rw [h]))
          (fun h => hy (by rw [h])) htu

/-- **Every alphabet frame with no three equal labels is placed.** -/
theorem exists_columnNormal_alphabetFrame_of_le_two (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame b) σ) := by
  by_cases hinj : Function.Injective b
  · exact exists_columnNormal_alphabetFrame b hinj
  obtain ⟨m, m', hbm, hmm'⟩ : ∃ m m', b m = b m' ∧ m ≠ m' := by
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨m, m', h, hne⟩ := hinj
    exact ⟨m, m', h, hne⟩
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair
    (fun j : Fin 2 => (Fin.castLE (by norm_num : 2 ≤ 4) j : Fin 4)) ![m, m']
    (Fin.castLE_injective (by norm_num : 2 ≤ 4))
    (by intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all)
  have e0 : τ 0 = m := hτ 0
  have e1 : τ 1 = m' := hτ 1
  have hne : ∀ x y : Fin 4, x ≠ y → τ x ≠ τ y := fun x y h e => h (τ.injective e)
  have h10 : b (τ 1) = b (τ 0) := by rw [e0, e1, hbm]
  refine exists_columnNormal_alphabetFrame_comp b ![b m, b m, b (τ 2), b (τ 3)] τ
    (fun j => ?_) (exists_columnNormal_alphabetFrame_pair (b m) (b (τ 2)) (b (τ 3)) ?_ ?_)
  · fin_cases j
    · exact congrArg b e0
    · exact h10.trans (congrArg b e0)
    · rfl
    · rfl
  · intro h
    exact false_of_three_labels b hb3 (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide)) h10 (h.trans (congrArg b e0).symm)
  · intro h
    exact false_of_three_labels b hb3 (hne 0 1 (by decide)) (hne 0 3 (by decide))
      (hne 1 3 (by decide)) h10 (h.trans (congrArg b e0).symm)

/-- **The alphabet with no three equal labels**: every frame `(J - I, B_1, ..., B_4)` with `B_i`
from `{e, uJ_0, ..., uJ_5}` and no three `B_i` equal lies in the remainder after the chain law and
is placed. -/
theorem alphabetFrame_chainRemainderSix_placed_of_le_two (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) :
    ChainRemainderSix (alphabetFrame b) ∧ ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame b) σ) :=
  ⟨chainRemainderSix_alphabetFrame_of_le_two b hb3,
    exists_columnNormal_alphabetFrame_of_le_two b hb3⟩

/-- **The three repeated-label frames are members of the remainder after the chain law** with two
equal rows. -/
theorem repeatedLabelFrames_chainRemainderSix :
    ChainRemainderSix doubleOnesFrame ∧ ChainRemainderSix twoPairOnesFrame ∧
      ChainRemainderSix doubleOnesUnitFrame ∧
      doubleOnesFrame 1 = doubleOnesFrame 2 ∧ twoPairOnesFrame 1 = twoPairOnesFrame 2 ∧
      doubleOnesUnitFrame 1 = doubleOnesUnitFrame 2 := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [doubleOnesFrame_eq]
    exact chainRemainderSix_alphabetFrame_of_le_two _ doubleLabels_le_two
  · rw [twoPairOnesFrame_eq]
    exact chainRemainderSix_alphabetFrame_of_le_two _ twoPairLabels_le_two
  · rw [doubleOnesUnitFrame_eq]
    exact chainRemainderSix_alphabetFrame_of_le_two _ doubleUnitLabels_le_two

/-- **Every alphabet frame is placed**: with no three equal labels by the law of orbits, with three
equal labels outside the remainder of `R2' 5`. -/
theorem alphabetFrame_placed (b : Fin 4 → Option (Fin 6)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame b) σ) := by
  by_cases hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2
  · exact exists_columnNormal_alphabetFrame_of_le_two b hb3
  push Not at hb3
  obtain ⟨o, ho⟩ := hb3
  have hs : (univ.filter fun j => ¬ b j = o).card ≤ 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (fun j => b j = o)
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨m4, hm4⟩ : ∃ m4 : Fin 4, ∀ j, j ≠ m4 → b j = o := by
    rcases (univ.filter fun j => ¬ b j = o).eq_empty_or_nonempty with he | ⟨m4, hm4⟩
    · refine ⟨0, fun j _ => ?_⟩
      by_contra hj
      have hmem : j ∈ univ.filter fun j => ¬ b j = o := mem_filter.2 ⟨mem_univ _, hj⟩
      rw [he] at hmem
      exact notMem_empty _ hmem
    · refine ⟨m4, fun j hj => ?_⟩
      by_contra hbj
      exact hj (card_le_one.1 hs j (mem_filter.2 ⟨mem_univ _, hbj⟩) m4 hm4)
  refine exists_columnNormal_of_not_remainderSix _ (fun i => ?_) fun h => ?_
  · cases i using Fin.cases with
    | zero => exact linearIndependent_complementBasis ⟨3, rfl⟩
    | succ j => exact linearIndependent_alphabetBasis (b j)
  · refine h.2.2.2 ![0, m4.succ] (alphabetBasis o) (fun _ => 1) fun i hi t => ?_
    cases i using Fin.cases with
    | zero => exact (hi 0 rfl).elim
    | succ j =>
      have hj : j ≠ m4 := fun e => hi 1 (by subst e; rfl)
      rw [alphabetFrame_succ, hm4 j hj]
      rfl

end RotaBinary
