import RotaBinary.AllOnesPairPlaced
import RotaBinary.ComplementRowPairWindow

/-!
# Exchange of one entry by its column, and the frame `(e, e, J - I, T, uJ_0)`

**Cofactor exchange law.** The normal of a family `v 0, …, v (n - 1)` of `𝔽₂ⁿ⁺¹` is its cofactor
vector (`normal`). Replacing `v i` by `∑ k, c k • v k` with `c i = 1` leaves it unchanged
(`normal_update_add_sum`, by `Matrix.det_updateRow_sum`). Hence a placement `σ` of a frame `A`
keeps its column normals when one entry `A i (σ i c0)` is replaced by such a combination of the
entries of its column `c0` (`columnNormal_eq_of_entry_exchange`).

**The frame `(e, e, J - I, T, uJ_0)`** with `T = transvectionRow` (`e_0` replaced by `e_0 + e_1`)
and `uJ_0 = allOnesRow` differs from `(e, e, J - I, uJ_0, uJ_0)` in one vector. The placement of the
latter (`allOnesFramePlacement`) puts that vector into the column with normal `e_0 + e_1` beside
`e_2, e_3, J - e_5, e_4`, where `e_0 + e_1 = (J - e_5) + e_2 + e_3 + e_4`; exchanging the vectors
`J - e_5` and `J - e_4` of the complement row between the columns `0` and `1` repairs both columns
and keeps the normals `e_0 + e_1, e_0 + e_2, e_2 + e_3, e_0 + e_4, e_4 + e_5, e_0`
(`transvectionAllOnesFrame_placed`).

**A family.** Let `unitExchangeRow s w` be the coordinate basis with `e_s` replaced by `w`. For
`w 0 = w 1 = 1` the vector `w` is `e_0 + e_1` plus a combination of `e_2, e_3, e_4` when
`w 5 = 0`, and `J` plus such a combination when `w 5 = 1`; these are entries of the column `0` in
both placements, so the cofactor law places `(e, e, J - I, unitExchangeRow 0 w, uJ_0)`
(`unitExchangeFrame_zero_placed`). A permutation of the coordinates moves it to every frame
`(e, e, J - I, unitExchangeRow s w, uJ_s)` with `w s = 1` and a second coordinate of `w` equal to
`1` (`unitExchangeFrame_placed`).

## decide sites

`transvectionAllOnesPlacement` (inverse laws of five fixed permutations),
`transvectionAllOnesNormal_spec` (thirty entries against the fixed normals),
`transvectionAllOnesLeftInverse_spec` (fixed left inverses of the six columns), the ten fixed
entries of the column `0` in `unitExchangeFrame_zero_placed`, and the inequalities
`(1 : Fin 6) ≠ 0`, `(0 : Fin 6) ≠ 1` in `unitExchangeFrame_placed`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Cofactor exchange law.** Replacing `v i` by a combination of the family with coefficient `1`
at `i` leaves the normal unchanged. -/
theorem normal_update_add_sum {n : ℕ} (v : Fin n → Fin (n + 1) → ZMod 2) (i : Fin n)
    (c : Fin n → ZMod 2) (hc : c i = 1) :
    normal (Function.update v i (∑ k, c k • v k)) = normal v := by
  funext j
  unfold normal
  set M := snocRows v (Pi.single j 1) with hM
  set c' : Fin (n + 1) → ZMod 2 := Fin.snoc (α := fun _ => ZMod 2) c 0 with hc'
  have hsum : ∑ k, c' k • M k = ∑ k, c k • v k := by
    rw [Fin.sum_univ_castSucc]
    simp only [hc', Fin.snoc_last, zero_smul, add_zero, Fin.snoc_castSucc]
    refine Finset.sum_congr rfl fun k _ => ?_
    change c k • Fin.snoc (α := fun _ => Fin (n + 1) → ZMod 2) v (Pi.single j 1) k.castSucc = _
    rw [Fin.snoc_castSucc]
  have e : snocRows (Function.update v i (∑ k, c k • v k)) (Pi.single j 1) =
      M.updateRow (Fin.castSucc i) (∑ k, c' k • M k) := by
    rw [hsum]
    ext r s
    simp only [snocRows, hM, Matrix.updateRow_apply, Matrix.of_apply, Fin.snoc_update,
      Function.update_apply]
    split_ifs <;> rfl
  rw [e, Matrix.det_updateRow_sum, hc', Fin.snoc_castSucc, hc, one_smul]

/-- **Exchange of one entry by its column.** If `A'` differs from `A` only in the entry
`A i (σ i c0)`, replaced by a combination of the entries of the column `c0` with coefficient `1`
at the row `i`, the placement `σ` has the same column normals for both frames. -/
theorem columnNormal_eq_of_entry_exchange {n : ℕ}
    (A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (i : Fin n) (c0 : Fin (n + 1)) (a : Fin n → ZMod 2) (ha : a i = 1)
    (hrow : ∀ j, j ≠ i → A' j = A j) (hslot : ∀ k, k ≠ σ i c0 → A' i k = A i k)
    (hnew : A' i (σ i c0) = ∑ j, a j • A j (σ j c0)) :
    columnNormal A' σ = columnNormal A σ := by
  funext c
  unfold columnNormal
  by_cases hc : c = c0
  · subst hc
    have e : (fun j => A' j (σ j c)) =
        Function.update (fun j => A j (σ j c)) i (∑ j, a j • A j (σ j c)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hnew
      · rw [Function.update_of_ne hj, hrow j hj]
    rw [e, normal_update_add_sum _ i a ha]
  · have e : (fun j => A' j (σ j c)) = fun j => A j (σ j c) := by
      funext j
      by_cases hj : j = i
      · subst hj
        exact hslot _ fun h => hc ((σ j).injective h)
      · rw [hrow j hj]
    rw [e]

/-- The placement of the frame `(e, e, J - I, transvectionRow, allOnesRow)`: row `i` puts its
vector `σ i c` into column `c`. -/
def transvectionAllOnesPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![2, 5, 0, 1, 3, 4], ![3, 4, 1, 5, 0, 2], ![4, 5, 1, 3, 2, 0], ![0, 3, 4, 2, 1, 5],
    ![4, 1, 5, 0, 2, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![2, 3, 0, 4, 5, 1], ![4, 2, 5, 0, 1, 3], ![5, 2, 4, 3, 0, 1], ![0, 4, 3, 1, 2, 5],
    ![3, 1, 4, 5, 0, 2]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every entry of column `c` is orthogonal to the normal `c` of `allOnesFrameNormal` (decide
site). -/
theorem transvectionAllOnesNormal_spec : ∀ (i : Fin 5) (c : Fin 6),
    (allOnesFrameNormal *ᵥ twoWindowFrame complementBasis transvectionRow allOnesRow i
      (transvectionAllOnesPlacement i c)) c = 0 := by
  decide

/-- A left inverse of column `c` of the placement: row `i` reads the coefficient of the entry of
row `i`. -/
def transvectionAllOnesLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0], ![0, 1, 1, 0, 0, 0]],
    ![![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 1]],
    ![![0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 1, 0],
      ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 0, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0]],
    ![![0, 1, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem transvectionAllOnesLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (transvectionAllOnesLeftInverse c *ᵥ twoWindowFrame complementBasis transvectionRow allOnesRow i
      (transvectionAllOnesPlacement i c)) j = if i = j then 1 else 0 := by
  decide

theorem transvectionAllOnesPlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i =>
      twoWindowFrame complementBasis transvectionRow allOnesRow i
        (transvectionAllOnesPlacement i c) :=
  linearIndependent_of_leftInverse _ (transvectionAllOnesLeftInverse c)
    (transvectionAllOnesLeftInverse_spec c)

/-- **The frame `(e, e, J - I, transvectionRow, allOnesRow)` is placed**: independent column
normals for the placement `transvectionAllOnesPlacement`. -/
theorem transvectionAllOnesFrame_placed :
    LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis transvectionRow allOnesRow)
        transvectionAllOnesPlacement) :=
  (linearIndependent_columnNormal_iff_coord _ _).2
    ⟨transvectionAllOnesPlacement_column_indep, allOnesFrameNormal, allOnesFrameNormal_det,
      transvectionAllOnesNormal_spec⟩

/-- **The member of the remainder with two different rows `3, 4` is placed**: the frame
`(e, e, J - I, transvectionRow, allOnesRow)` lies in the remainder of `R2' 5`, its
rows `3` and `4` are different as sets, and it is placed. -/
theorem transvectionAllOnesFrame_remainder_placed :
    RemainderSix (twoWindowFrame complementBasis transvectionRow allOnesRow) ∧
      (∃ k, ∀ k', transvectionRow k ≠ allOnesRow k') ∧
      LinearIndependent (ZMod 2)
        (columnNormal (twoWindowFrame complementBasis transvectionRow allOnesRow)
          transvectionAllOnesPlacement) :=
  ⟨transvectionAllOnesFrame_remainder_not_pairWindow.1,
    transvectionAllOnesFrame_remainder_not_pairWindow.2.1, transvectionAllOnesFrame_placed⟩

/-- The coordinate basis of `𝔽₂⁶` with `e_s` replaced by `w`. -/
def unitExchangeRow (s : Fin 6) (w : Fin 6 → ZMod 2) : Fin 6 → Fin 6 → ZMod 2 :=
  Function.update (fun t => Pi.single t 1) s w

theorem unitExchangeRow_of_ne {s k : Fin 6} (hk : k ≠ s) (w : Fin 6 → ZMod 2) :
    unitExchangeRow s w k = Pi.single k 1 := by
  rw [unitExchangeRow, Function.update_of_ne hk]

/-- The rows other than `3` of `(e, e, U, V, B)` do not depend on `V`. -/
theorem twoWindowFrame_of_ne_three (U V V' B : Fin 6 → Fin 6 → ZMod 2) {i : Fin 5} (hi : i ≠ 3) :
    twoWindowFrame U V B i = twoWindowFrame U V' B i := by
  have h3 : (i : ℕ) ≠ 3 := fun h => hi (Fin.ext h)
  unfold twoWindowFrame
  simp only [if_neg h3]

/-- **The family at `s = 0`.** For `w 0 = w 1 = 1` the frame
`(e, e, J - I, unitExchangeRow 0 w, allOnesRow)` is placed: by `transvectionAllOnesPlacement` when
`w 5 = 0` and by `allOnesFramePlacement` when `w 5 = 1`. -/
theorem unitExchangeFrame_zero_placed (w : Fin 6 → ZMod 2) (h0 : w 0 = 1) (h1 : w 1 = 1) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis (unitExchangeRow 0 w) allOnesRow) σ) := by
  by_cases h5 : w 5 = 0
  · have e0 : twoWindowFrame complementBasis transvectionRow allOnesRow 0
        (transvectionAllOnesPlacement 0 0) = Pi.single 2 1 := by decide
    have e1 : twoWindowFrame complementBasis transvectionRow allOnesRow 1
        (transvectionAllOnesPlacement 1 0) = Pi.single 3 1 := by decide
    have e2 : twoWindowFrame complementBasis transvectionRow allOnesRow 2
        (transvectionAllOnesPlacement 2 0) = complementBasis 4 := by decide
    have e3 : twoWindowFrame complementBasis transvectionRow allOnesRow 3
        (transvectionAllOnesPlacement 3 0) = Pi.single 0 1 + Pi.single 1 1 := by decide
    have e4 : twoWindowFrame complementBasis transvectionRow allOnesRow 4
        (transvectionAllOnesPlacement 4 0) = Pi.single 4 1 := by decide
    have p3 : transvectionAllOnesPlacement 3 0 = 0 := rfl
    refine ⟨transvectionAllOnesPlacement, ?_⟩
    rw [columnNormal_eq_of_entry_exchange
      (twoWindowFrame complementBasis transvectionRow allOnesRow) _ transvectionAllOnesPlacement 3 0
      ![w 2, w 3, 0, 1, w 4] rfl
      (fun j hj => twoWindowFrame_of_ne_three _ _ _ _ hj) (fun k hk => ?_) ?_]
    · exact transvectionAllOnesFrame_placed
    · rw [Fin.sum_univ_five, e0, e1, e2, e3, e4, p3, twoWindowFrame_three, unitExchangeRow,
        Function.update_self]
      funext x
      fin_cases x <;> simp [h0, h1, h5]
    · rw [p3] at hk
      rw [twoWindowFrame_three, twoWindowFrame_three, unitExchangeRow_of_ne hk]
      funext x
      simp [transvectionRow, Pi.single_apply, hk]
  · have h5' : w 5 = 1 := zmod_two_eq_one_of_ne_zero _ h5
    have e0 : twoWindowFrame complementBasis allOnesRow allOnesRow 0
        (allOnesFramePlacement 0 0) = Pi.single 2 1 := by decide
    have e1 : twoWindowFrame complementBasis allOnesRow allOnesRow 1
        (allOnesFramePlacement 1 0) = Pi.single 3 1 := by decide
    have e2 : twoWindowFrame complementBasis allOnesRow allOnesRow 2
        (allOnesFramePlacement 2 0) = complementBasis 5 := by decide
    have e3 : twoWindowFrame complementBasis allOnesRow allOnesRow 3
        (allOnesFramePlacement 3 0) = fun _ => 1 := by decide
    have e4 : twoWindowFrame complementBasis allOnesRow allOnesRow 4
        (allOnesFramePlacement 4 0) = Pi.single 4 1 := by decide
    have p3 : allOnesFramePlacement 3 0 = 0 := rfl
    refine ⟨allOnesFramePlacement, ?_⟩
    rw [columnNormal_eq_of_entry_exchange (twoWindowFrame complementBasis allOnesRow allOnesRow)
      _ allOnesFramePlacement 3 0 ![w 2 - 1, w 3 - 1, 0, 1, w 4 - 1] rfl
      (fun j hj => twoWindowFrame_of_ne_three _ _ _ _ hj) (fun k hk => ?_) ?_]
    · exact allOnesFrame_placed
    · rw [Fin.sum_univ_five, e0, e1, e2, e3, e4, p3, twoWindowFrame_three, unitExchangeRow,
        Function.update_self]
      funext x
      fin_cases x <;> simp [h0, h1, h5']
    · rw [p3] at hk
      rw [twoWindowFrame_three, twoWindowFrame_three, unitExchangeRow_of_ne hk,
        allOnesRow_of_ne hk]

/-- A permutation `π` of the coordinates carries `(e, e, J - I, unitExchangeRow s (w ∘ π), uJ_s)`
to `(e, e, J - I, unitExchangeRow (π s) w, uJ_(π s))`, every row reordered by `π`. -/
theorem twoWindowFrame_unitExchangeRow_relabel (π : Equiv.Perm (Fin 6)) (s : Fin 6)
    (w : Fin 6 → ZMod 2) (i : Fin 5) (k x : Fin 6) :
    twoWindowFrame complementBasis (unitExchangeRow (π s) w) (allOnesRowAt (π s)) i (π k) x =
      twoWindowFrame complementBasis (unitExchangeRow s (w ∘ π)) (allOnesRowAt s) i k
        (π.symm x) := by
  have hsingle : ∀ k : Fin 6, (Pi.single (π k) (1 : ZMod 2) : Fin 6 → ZMod 2) x =
      (Pi.single k (1 : ZMod 2) : Fin 6 → ZMod 2) (π.symm x) := by
    intro k
    simp only [Pi.single_apply, Equiv.symm_apply_eq]
  have hcomp : complementBasis (π k) x = complementBasis k (π.symm x) := by
    simp only [complementBasis, Equiv.symm_apply_eq]
  have hones : allOnesRowAt (π s) (π k) x = allOnesRowAt s k (π.symm x) := by
    by_cases hks : k = s
    · simp [allOnesRowAt, hks]
    · have hks' : π k ≠ π s := fun h => hks (π.injective h)
      simp only [allOnesRowAt, if_neg hks, if_neg hks']
      exact hsingle k
  have hexch : unitExchangeRow (π s) w (π k) x = unitExchangeRow s (w ∘ π) k (π.symm x) := by
    by_cases hks : k = s
    · subst hks
      simp [unitExchangeRow]
    · have hks' : π k ≠ π s := fun h => hks (π.injective h)
      rw [unitExchangeRow_of_ne hks', unitExchangeRow_of_ne hks]
      exact hsingle k
  fin_cases i
  · simp only [twoWindowFrame]
    exact hsingle k
  · simp only [twoWindowFrame]
    exact hsingle k
  · simp only [twoWindowFrame]
    exact hcomp
  · simp only [twoWindowFrame]
    exact hexch
  · simp only [twoWindowFrame]
    exact hones

/-- **The family.** For every coordinate `s` and every `w` with `w s = 1` and a second coordinate
equal to `1`, the frame `(e, e, J - I, unitExchangeRow s w, uJ_s)` is placed. -/
theorem unitExchangeFrame_placed (s : Fin 6) (w : Fin 6 → ZMod 2) (hs : w s = 1)
    (hw : ∃ t, t ≠ s ∧ w t = 1) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis (unitExchangeRow s w) (allOnesRowAt s)) σ) := by
  obtain ⟨t, hts, ht⟩ := hw
  have hne : Equiv.swap (0 : Fin 6) s 1 ≠ s := by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact absurd h1 (by decide)
    · rw [← h2]
      decide
    · exact h2
  set π : Equiv.Perm (Fin 6) := (Equiv.swap 0 s).trans (Equiv.swap (Equiv.swap 0 s 1) t)
    with hπ
  have hπ0 : π 0 = s := by
    rw [hπ, Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hne) (Ne.symm hts)
  have hπ1 : π 1 = t := by
    rw [hπ, Equiv.trans_apply, Equiv.swap_apply_left]
  have hr := twoWindowFrame_unitExchangeRow_relabel π 0 w
  rw [hπ0] at hr
  refine exists_columnNormal_of_relabel _ _ π (fun _ => π) hr ?_
  rw [allOnesRowAt_zero]
  refine unitExchangeFrame_zero_placed (w ∘ π) ?_ ?_
  · rw [Function.comp_apply, hπ0, hs]
  · rw [Function.comp_apply, hπ1, ht]

end RotaBinary
