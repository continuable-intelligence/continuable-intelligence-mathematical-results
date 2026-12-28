import RotaBinary.ColumnExchange

/-!
# A chain at the complement row in the equality case of the window count

**The equality case.** For an invertible `Φ` over `F_2` in which every coordinate is a
common zero of some window, the ones of a column of `Φ` and the consecutive zero pairs of
that column add up to `6 - runs`, so the column count reads
`Σ |row| + Σ |window zeros| ≤ 30`, with equality iff every column has one cyclic run of
zeros. When a frame carries one vector `v` of weight two to four beside alphabet rows, the
window of `v` loses one forced common zero and the counts of the rows `J - I` and `B_j`
reach exactly `30`. Then every window holds exactly the units of its common zeros, so the
rows of `Φ` containing a coordinate `t` form a cyclic interval of length `5 - mult t`,
`mult t` the number of companion rows carrying `e_t`.

**The forms of the chain.** For the frame `(J - I, e, uJ_0, uJ_1, uJ_2[0 → e_1 + e_2 + e_5])`
at its row `0` the interval lengths are `3, 2, 2, 1, 1, 1`, and the law gives the rows
`{0, 4}, {0, 1}, {1, 2}, {2, 5}, {3}, {0}` (`thirdTypeForm`): the path `4 - 0 - 1 - 2 - 5`,
the isolated vertex `3`, the vertex `0` once more. Its windows have the common zeros
`{2, 3, 5}, {3, 4, 5}, {0, 3, 4}, {0, 1, 4}, {1, 2, 4, 5}, {1, 2, 3, 5}`, the windows
`0, 1, 2` hold `J`, and the vector `v` sits in window `3` beside `e_1, e_4, e_0`
(`chainWitness_thirdTypeFrame`).

**Window replacement law** (`ChainWitness.replace_window`). The vector of one companion row
in one window may be replaced by any vector of that window independent of the other
companions there; the forms and the orders stay. In window `3` the admissible vectors are
those with `v_2 = v_5 = 1` and `v_3 = 0`; with `v_0 = 0` the row `uJ_2[0 → v]` is a basis.
So every frame `(J - I, e, uJ_0, uJ_1, uJ_2[0 → v])` with `v` in `e_2 + e_5 + span {e_1, e_4}`
has a chain at row `0` (`chainWitness_thirdFamilyFrame`, `thirdFamilyFrame_mem_chain`):
one vector of weight two, two of weight three, one of weight four. In particular
`thirdTypeFrame` lies in the remainder of `R2' 5` and outside the remainder
after the chain law (`not_chainRemainderSix_thirdTypeFrame`).

## decide sites

`thirdTypeForm_mul_inv_apply` (one product of two fixed matrices), the inverse laws of five
fixed permutations, `thirdTypeChain_kernel` (the fixed companions against the fixed forms),
`thirdTypeChainLeftInverse_spec` (six fixed left inverses),
`thirdTypeChain_window_three_coord` (three fixed vectors at one coordinate),
`thirdFamilyFrame_two_five` (two fixed vectors), the equality `(1 : ZMod 2) + 1 = 0`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The forms of the chain: rows `{0, 4}, {0, 1}, {1, 2}, {2, 5}, {3}, {0}`. -/
def thirdTypeForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0]]

/-- The inverse of the forms. -/
def thirdTypeFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1], ![0, 1, 1, 1, 0, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem thirdTypeForm_mul_inv_apply : ∀ i j : Fin 6,
    (thirdTypeForm * thirdTypeFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem thirdTypeForm_mul_inv : thirdTypeForm * thirdTypeFormInv = 1 :=
  Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact thirdTypeForm_mul_inv_apply i j

theorem thirdTypeForm_det : thirdTypeForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse thirdTypeForm_mul_inv

/-- The orders of the chain at row `0`: row `i` puts its vector `thirdTypeOrder i c` into window
`c`; row `0` is free. -/
def thirdTypeOrder (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![0, 1, 2, 3, 4, 5], ![2, 3, 0, 1, 4, 5], ![0, 5, 3, 4, 1, 2],
    ![5, 1, 4, 0, 2, 3], ![3, 4, 2, 0, 5, 1]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![0, 1, 2, 3, 4, 5], ![2, 3, 0, 1, 4, 5], ![0, 4, 5, 2, 3, 1],
    ![3, 1, 4, 5, 2, 0], ![3, 5, 2, 0, 1, 4]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector lies in its window (decide site). -/
theorem thirdTypeChain_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 0 →
    (thirdTypeForm *ᵥ thirdTypeFrame i (thirdTypeOrder i c)) c = 0 ∧
      (thirdTypeForm *ᵥ thirdTypeFrame i (thirdTypeOrder i c)) (c + 1) = 0 := by
  decide

/-- A left inverse of the companions of window `c`, rows `1, 2, 3, 4` in this order. -/
def thirdTypeChainLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0]],
    ![![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0]],
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0]],
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of window `c` (decide site). -/
theorem thirdTypeChainLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (thirdTypeChainLeftInverse c *ᵥ thirdTypeFrame ((0 : Fin 5).succAbove j)
      (thirdTypeOrder ((0 : Fin 5).succAbove j) c)) i = if j = i then 1 else 0 := by
  decide

theorem thirdTypeChain_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 0} =>
      thirdTypeFrame i.1 (thirdTypeOrder i.1 c) := by
  rw [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 5))]
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (thirdTypeChainLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, finSuccAboveEquiv_apply]
  rw [Matrix.one_apply]
  exact thirdTypeChainLeftInverse_spec c j i

/-- **The frame `(J - I, e, uJ_0, uJ_1, uJ_2[0 → e_1 + e_2 + e_5])` has a chain at row `0`**,
with the forms `thirdTypeForm` of the equality case. -/
theorem chainWitness_thirdTypeFrame :
    ChainWitness thirdTypeFrame 0 thirdTypeForm thirdTypeOrder :=
  ⟨thirdTypeForm_det, thirdTypeChain_kernel, thirdTypeChain_column_indep⟩

/-- **Window replacement law**: the vector of the companion row `j` in the window `c0` may be
replaced by any vector of that window independent of the other companions there. -/
theorem ChainWitness.replace_window {n : ℕ} {A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2}
    {i0 : Fin n} {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    {σ0 : Fin n → Equiv.Perm (Fin (n + 1))} (h : ChainWitness A i0 Φ σ0) (j : Fin n)
    (c0 : Fin (n + 1)) (hrow : ∀ i, i ≠ j → A' i = A i)
    (hother : ∀ k, k ≠ σ0 j c0 → A' j k = A j k)
    (hker : (Φ *ᵥ A' j (σ0 j c0)) c0 = 0 ∧ (Φ *ᵥ A' j (σ0 j c0)) (c0 + 1) = 0)
    (hind : LinearIndependent (ZMod 2) fun i : {i // i ≠ i0} => A' i.1 (σ0 i.1 c0)) :
    ChainWitness A' i0 Φ σ0 := by
  obtain ⟨hΦ, hk, hi⟩ := h
  refine ⟨hΦ, fun c i hi0 => ?_, fun c => ?_⟩
  · by_cases hij : i = j
    · subst hij
      by_cases hc : c = c0
      · subst hc
        exact hker
      · rw [hother _ fun e => hc ((σ0 i).injective e)]
        exact hk c i hi0
    · rw [hrow i hij]
      exact hk c i hi0
  · by_cases hc : c = c0
    · subst hc
      exact hind
    · have e : (fun i : {i // i ≠ i0} => A' i.1 (σ0 i.1 c)) =
          fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c) := by
        funext i
        by_cases hij : i.1 = j
        · rw [hij, hother _ fun e => hc ((σ0 j).injective e)]
        · rw [hrow i.1 hij]
      rw [e]
      exact hi c

/-- The row `uJ_2` with `e_0` replaced by `v`. -/
def thirdFamilyRow (v : Fin 6 → ZMod 2) : Fin 6 → Fin 6 → ZMod 2 :=
  Function.update (allOnesRowAt 2) 0 v

/-- The frame `(J - I, e, uJ_0, uJ_1, uJ_2[0 → v])`: `thirdTypeFrame` with row `4` replaced. -/
def thirdFamilyFrame (v : Fin 6 → ZMod 2) : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  Function.update thirdTypeFrame 4 (thirdFamilyRow v)

theorem thirdFamilyFrame_thirdTypeVector : thirdFamilyFrame thirdTypeVector = thirdTypeFrame :=
  Function.update_eq_self 4 thirdTypeFrame

theorem thirdFamilyFrame_of_ne_four (v : Fin 6 → ZMod 2) (i : Fin 5) (hi : i ≠ 4) :
    thirdFamilyFrame v i = thirdTypeFrame i :=
  Function.update_of_ne hi _ _

theorem thirdFamilyFrame_four (v : Fin 6 → ZMod 2) : thirdFamilyFrame v 4 = thirdFamilyRow v :=
  Function.update_self _ _ _

theorem thirdTypeForm_mulVec_three (v : Fin 6 → ZMod 2) :
    (thirdTypeForm *ᵥ v) 3 = v 2 + v 5 := by
  simp [thirdTypeForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem thirdTypeForm_mulVec_four (v : Fin 6 → ZMod 2) : (thirdTypeForm *ᵥ v) 4 = v 3 := by
  simp [thirdTypeForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The companions of window `3` in the rows `1, 2, 3` vanish at the coordinate `2` (decide
site). -/
theorem thirdTypeChain_window_three_coord : ∀ i : Fin 5, i ≠ 4 →
    thirdTypeFrame i (thirdTypeOrder i 3) 2 = 0 ∨ i = 0 := by
  decide

/-- **The coset family has the same chain**: for every `v` with `v_2 = v_5 = 1` and `v_3 = 0`
the frame `(J - I, e, uJ_0, uJ_1, uJ_2[0 → v])` has a chain at row `0` with the forms
`thirdTypeForm`. -/
theorem chainWitness_thirdFamilyFrame (v : Fin 6 → ZMod 2) (h2 : v 2 = 1) (h3 : v 3 = 0)
    (h5 : v 5 = 1) : ChainWitness (thirdFamilyFrame v) 0 thirdTypeForm thirdTypeOrder := by
  have hσ : thirdTypeOrder 4 3 = 0 := rfl
  have hv : thirdFamilyFrame v 4 (thirdTypeOrder 4 3) = v := by
    rw [hσ, thirdFamilyFrame_four, thirdFamilyRow, Function.update_self]
  refine chainWitness_thirdTypeFrame.replace_window 4 3
    (fun i hi => thirdFamilyFrame_of_ne_four v i hi) (fun k hk => ?_) ?_ ?_
  · rw [hσ] at hk
    have h4 : thirdTypeFrame 4 = thirdTypeRow := rfl
    rw [thirdFamilyFrame_four, thirdFamilyRow, Function.update_of_ne hk, h4, thirdTypeRow,
      Function.update_of_ne hk]
  · rw [hv]
    have h34 : (3 : Fin 6) + 1 = 4 := rfl
    rw [h34, thirdTypeForm_mulVec_three, thirdTypeForm_mulVec_four, h2, h5, h3]
    exact ⟨by decide, rfl⟩
  · have e : (fun i : {i : Fin 5 // i ≠ 0} => thirdFamilyFrame v i.1 (thirdTypeOrder i.1 3)) =
        Function.update (fun i : {i : Fin 5 // i ≠ 0} => thirdTypeFrame i.1 (thirdTypeOrder i.1 3))
          ⟨4, by decide⟩ v := by
      funext i
      by_cases hi : i = ⟨4, by decide⟩
      · subst hi
        rw [Function.update_self]
        exact hv
      · rw [Function.update_of_ne hi]
        have hi4 : i.1 ≠ 4 := fun e => hi (Subtype.ext e)
        rw [thirdFamilyFrame_of_ne_four v i.1 hi4]
    rw [e]
    refine linearIndependent_update_of_linearMap _ (thirdTypeChain_column_indep 3) _ v
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 => ZMod 2) 2) (fun i hi => ?_) ?_
    · have hi4 : i.1 ≠ 4 := fun e => hi (Subtype.ext e)
      rcases thirdTypeChain_window_three_coord i.1 hi4 with h | h
      · rw [LinearMap.proj_apply]
        exact h
      · exact absurd h i.2
    · rw [LinearMap.proj_apply, h2]
      exact one_ne_zero

/-- **The row with `v` in place of `e_0` is a basis** when `v_0 = 0` and `v_2 = 1`. -/
theorem linearIndependent_thirdFamilyRow (v : Fin 6 → ZMod 2) (h0 : v 0 = 0) (h2 : v 2 = 1) :
    LinearIndependent (ZMod 2) (thirdFamilyRow v) := by
  refine linearIndependent_update_of_linearMap (allOnesRowAt 2) (linearIndependent_allOnesRowAt 2)
    0 v (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 => ZMod 2) 0 +
      LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 => ZMod 2) 2) (fun k hk => ?_) ?_
  · simp only [LinearMap.add_apply, LinearMap.proj_apply]
    exact allOnesRowAt_two_add_apply k hk
  · simp only [LinearMap.add_apply, LinearMap.proj_apply]
    rw [h0, h2, zero_add]
    exact one_ne_zero

/-- **The coset family leaves the remainder after the chain law**: for every `v` with `v_0 = 0`,
`v_2 = v_5 = 1`, `v_3 = 0` the five rows of `(J - I, e, uJ_0, uJ_1, uJ_2[0 → v])` are bases and the
frame has a chain at row `0`. -/
theorem thirdFamilyFrame_mem_chain (v : Fin 6 → ZMod 2) (h0 : v 0 = 0) (h2 : v 2 = 1)
    (h3 : v 3 = 0) (h5 : v 5 = 1) :
    (∀ i, LinearIndependent (ZMod 2) (thirdFamilyFrame v i)) ∧
      CodimTwoChain (thirdFamilyFrame v) 0 ∧ ¬ ChainRemainderSix (thirdFamilyFrame v) := by
  have hc := (chainWitness_thirdFamilyFrame v h2 h3 h5).codimTwoChain
  refine ⟨fun i => ?_, hc, fun h => h.2 0 hc⟩
  by_cases hi : i = 4
  · rw [hi, thirdFamilyFrame_four]
    exact linearIndependent_thirdFamilyRow v h0 h2
  · rw [thirdFamilyFrame_of_ne_four v i hi]
    exact remainderSix_thirdTypeFrame.1 i

/-- The vectors `e_2 + e_5` and `e_1 + e_2 + e_4 + e_5` meet the conditions of the family (decide
site). -/
theorem thirdFamilyFrame_two_five :
    ((Pi.single 2 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 0 = 0 ∧
      (Pi.single 2 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 2 = 1 ∧
      (Pi.single 2 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 3 = 0 ∧
      (Pi.single 2 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 5 = 1) ∧
    ((Pi.single 1 1 + Pi.single 2 1 + Pi.single 4 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 0 = 0 ∧
      (Pi.single 1 1 + Pi.single 2 1 + Pi.single 4 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 2 = 1 ∧
      (Pi.single 1 1 + Pi.single 2 1 + Pi.single 4 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 3 = 0 ∧
      (Pi.single 1 1 + Pi.single 2 1 + Pi.single 4 1 + Pi.single 5 1 : Fin 6 → ZMod 2) 5 = 1) := by
  decide

/-- **The frame with one vector of weight three leaves the remainder after the chain law**: it lies
in the remainder of `R2' 5` and has a chain at row `0`. -/
theorem codimTwoChain_thirdTypeFrame_zero : CodimTwoChain thirdTypeFrame 0 :=
  chainWitness_thirdTypeFrame.codimTwoChain

theorem not_chainRemainderSix_thirdTypeFrame :
    RemainderSix thirdTypeFrame ∧ ¬ ChainRemainderSix thirdTypeFrame :=
  ⟨remainderSix_thirdTypeFrame, fun h => h.2 0 codimTwoChain_thirdTypeFrame_zero⟩

end RotaBinary
