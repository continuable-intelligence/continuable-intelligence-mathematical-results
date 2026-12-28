import RotaBinary.TwoReplacedExchange

/-!
# Two replaced coordinate vectors at places off the labels beside `e`

**The class.** Labels `b` with `none` among them and places `s ≠ s'` off the labels: the frame
`twoReplacedFrame b s s' v v'` is `(J - I, e, uJ_x, uJ_y, replaceTwoAt s s' v v')` up to the
order of its rows, with the basis condition `v_s v'_s' + v_s' v'_s = 1` (`LabelsOffFrame`).

**Transport laws.** A permutation of the coordinates carries placements (`twoPlaced_map`). The row
`replaceTwoAt s s' v v'` is a set of vectors, so the exchange of `(s, v)` with `(s', v')`
(`twoPlaced_comm`) and the exchange of the places `s, s'` (`twoPlaced_swap`) keep placements; so
does a renumbering of the rows (`twoPlaced_of_rows`).

**Double exchange in the parent.** In the forest placement of `(J - I, e, uJ_0, uJ_1, uJ_2)` the row
`uJ_t` holds `J` in one column and `e_k` in another. Exchanging both (the double exchange law) gives
the row `replaceTwoAt t k w w'` beside `(J - I, e, uJ_x, uJ_y)`; it is placed when each column
accepts its vector, that is, its edge vector kills the vector and the row of its left inverse reads
`1` on it (`twoPlaced_complementUnit_rowZero`, `_rowOne`, `_rowTwo`). Eight of the nine column
pairs, carried by a permutation of the coordinates, give eight leaves (`twoPlaced_leaf_*`); each
leaf is four conditions on single values or on pairs of values of `w` and `w'`.

**The law.** In the normal form (labels `1, 2`, places `0, 3`, free coordinates `4, 5`) the basis
condition leaves two types on `{0, 3}`: restrictions `(1, 0)` and `(0, 1)` (`twoPlaced_split`), or
`(1, 1)` and a restriction with one `1` (`twoPlaced_full`). The values of the two vectors at the
labels and at the free coordinates choose a leaf, one `𝔽₂` value at a time; the symmetries
`4 ↔ 5`, `1 ↔ 2` and `0 ↔ 3` of the normal form fold the tree. The two branches without a leaf put
a coordinate vector among `v, v'`.

**Result** (`twoPlaced_of_labels_off`): for injective labels with `none` among them, places
`s ≠ s'` off the labels, the basis condition and `v, v'` no coordinate vectors, the frame is placed.
`twoPlaced_of_labels_off_alphabet` is the form with `v, v'` off the alphabet. The member
`labelsOffFixedFrame` lies in the remainder of `R2' 5`, has five pairwise distinct
rows and is placed. `R2' 5` holds exactly when every frame of the remainder after the
chain law outside the class is placed (`r2'_five_iff_not_labelsOffFrame`).

## decide sites

Fixed rows of the fixed left inverses of `(J - I, e, uJ_0, uJ_1, uJ_2)` (`*_row_*`), the six basis
patterns of a `2 × 2` block over `𝔽₂` (`zmodTwo_det_cases`), closed statements in `𝔽₂`, `Fin 5` and
`Fin 6` (fixed indices, fixed index vectors and their injectivity, fixed transpositions on fixed
indices), and the fixed member (its vectors against the alphabet, its labels, its left inverse and
its five rows).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The frame `twoReplacedFrame b s s' v v'` has a placement with linearly independent column
normals. -/
def TwoPlaced (b : Fin 3 → Option (Fin 6)) (s s' : Fin 6) (v v' : Fin 6 → ZMod 2) : Prop :=
  ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
    LinearIndependent (ZMod 2) (columnNormal (twoReplacedFrame b s s' v v') σ)

/-- Every value of `𝔽₂` is `0` or `1` (decide site). -/
theorem zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  zmodTwo_eq_or_eq 0 1 a (by decide)

theorem zmodTwo_ne_of_zero_one {a b : ZMod 2} (ha : a = 0) (hb : b = 1) : a ≠ b := by
  rw [ha, hb]
  decide

theorem zmodTwo_ne_of_one_zero {a b : ZMod 2} (ha : a = 1) (hb : b = 0) : a ≠ b := by
  rw [ha, hb]
  decide

/-- The basis condition of a `2 × 2` block over `𝔽₂` leaves six patterns (decide site). -/
theorem zmodTwo_det_cases : ∀ a b c d : ZMod 2, a * d + b * c = 1 →
    a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∨ a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0 ∨
      a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∨ a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1 ∨
        a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0 ∨ a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  decide

/-- A row `e_a` of a matrix reads `v_a`. -/
theorem mulVec_apply_of_row_eq_single {m : ℕ} (M : Matrix (Fin m) (Fin 6) (ZMod 2)) (j : Fin m)
    (a : Fin 6) (hM : ∀ x, M j x = (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2) x)
    (v : Fin 6 → ZMod 2) : (M *ᵥ v) j = v a := by
  simp only [Matrix.mulVec, dotProduct, hM, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The edge vector of a root `a` reads `v_a`. -/
theorem sum_edgeVec_none_mul (a : Fin 6) (v : Fin 6 → ZMod 2) :
    ∑ x, edgeVec (some a) none x * v x = v a := by
  simp [edgeVec]

/-- A vector off the coordinate vectors stays off them along a permutation of the coordinates. -/
theorem perm_comp_ne_single (π : Equiv.Perm (Fin 6)) {v : Fin 6 → ZMod 2}
    (hv : ∀ t, v ≠ Pi.single t 1) (t : Fin 6) : (fun x => v (π x)) ≠ Pi.single t 1 := by
  intro h
  refine hv (π t) (funext fun y => ?_)
  have hy := congrFun h (π.symm y)
  simp only [Equiv.apply_symm_apply] at hy
  rw [hy]
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-! ### Transport laws -/

/-- The row with two replaced coordinate vectors is a set: `(s, v)` and `(s', v')` exchange. -/
theorem replaceTwoAt_comm {s s' : Fin 6} (hs : s ≠ s') (v v' : Fin 6 → ZMod 2) :
    replaceTwoAt s' s v' v = replaceTwoAt s s' v v' := by
  funext k
  unfold replaceTwoAt
  by_cases h1 : k = s
  · subst h1
    simp [hs]
  · by_cases h2 : k = s'
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem twoReplacedFrame_comm (b : Fin 3 → Option (Fin 6)) {s s' : Fin 6} (hs : s ≠ s')
    (v v' : Fin 6 → ZMod 2) : twoReplacedFrame b s' s v' v = twoReplacedFrame b s s' v v' := by
  unfold twoReplacedFrame
  rw [replaceTwoAt_comm hs]

/-- **The exchange of `(s, v)` with `(s', v')` keeps placements.** -/
theorem twoPlaced_comm {b : Fin 3 → Option (Fin 6)} {s s' : Fin 6} (hs : s ≠ s')
    {v v' : Fin 6 → ZMod 2} (h : TwoPlaced b s' s v' v) : TwoPlaced b s s' v v' := by
  unfold TwoPlaced
  rw [← twoReplacedFrame_comm b hs v v']
  exact h

/-- The places `s, s'` of the replaced vectors exchange along the transposition `s ↔ s'`. -/
theorem replaceTwoAt_swap_apply {s s' : Fin 6} (hs : s ≠ s') (v v' : Fin 6 → ZMod 2)
    (k : Fin 6) : replaceTwoAt s s' v v' (Equiv.swap s s' k) = replaceTwoAt s' s v v' k := by
  unfold replaceTwoAt
  by_cases h1 : k = s
  · rw [h1, Equiv.swap_apply_left]
    simp [hs, Ne.symm hs]
  · by_cases h2 : k = s'
    · rw [h2, Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [h1, h2]

/-- **The exchange of the places `s, s'` keeps placements.** -/
theorem twoPlaced_swap {b : Fin 3 → Option (Fin 6)} {s s' : Fin 6} (hs : s ≠ s')
    {v v' : Fin 6 → ZMod 2} (h : TwoPlaced b s' s v v') : TwoPlaced b s s' v v' := by
  unfold TwoPlaced at *
  refine exists_columnNormal_of_relabel _ _ 1 (Function.update (fun _ => 1) 4 (Equiv.swap s s'))
    (fun i k j => ?_) h
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change replaceTwoAt s s' v v' (Equiv.swap s s' k) j = replaceTwoAt s' s v v' k j
    rw [replaceTwoAt_swap_apply hs]

/-- **A renumbering of the rows keeps placements.** -/
theorem twoPlaced_of_rows {b b' : Fin 3 → Option (Fin 6)} {s s' : Fin 6}
    {v v' : Fin 6 → ZMod 2} (τ : Equiv.Perm (Fin 5))
    (hτ : ∀ i, twoReplacedFrame b s s' v v' (τ i) = twoReplacedFrame b' s s' v v' i)
    (h : TwoPlaced b' s s' v v') : TwoPlaced b s s' v v' := by
  unfold TwoPlaced at *
  refine exists_columnNormal_of_perm_rows _ τ ?_
  rw [show (fun i => twoReplacedFrame b s s' v v' (τ i)) = twoReplacedFrame b' s s' v v' from
    funext hτ]
  exact h

/-- The two labels `x, y` beside `none` exchange. -/
theorem twoPlaced_swap_labels (x y : Fin 6) {s s' : Fin 6} {v v' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some y, some x] s s' v v') :
    TwoPlaced ![none, some x, some y] s s' v v' :=
  twoPlaced_of_rows (Equiv.swap 2 3) (fun i => by fin_cases i <;> rfl) h

/-- **Placements move along a permutation `π` of the coordinates.** -/
theorem twoPlaced_map (π : Equiv.Perm (Fin 6)) {b b' : Fin 3 → Option (Fin 6)}
    (hb : ∀ m, b' m = (b m).map π) {s s' t t' : Fin 6} (hs : π s = t) (hs' : π s' = t')
    {v v' : Fin 6 → ZMod 2} (h : TwoPlaced b s s' (fun x => v (π x)) (fun x => v' (π x))) :
    TwoPlaced b' t t' v v' := by
  subst hs hs'
  unfold TwoPlaced at *
  refine exists_columnNormal_of_relabel _ _ π (fun _ => π) (fun i k j => ?_) h
  fin_cases i
  · exact complementBasis_relabel_apply π k j
  · change alphabetBasis (b' 0) (π k) j = alphabetBasis (b 0) k (π.symm j)
    rw [hb 0]
    exact alphabetBasis_relabel_apply π (b 0) k j
  · change alphabetBasis (b' 1) (π k) j = alphabetBasis (b 1) k (π.symm j)
    rw [hb 1]
    exact alphabetBasis_relabel_apply π (b 1) k j
  · change alphabetBasis (b' 2) (π k) j = alphabetBasis (b 2) k (π.symm j)
    rw [hb 2]
    exact alphabetBasis_relabel_apply π (b 2) k j
  · exact replaceTwoAt_relabel_apply π s s' v v' k j

/-! ### Fixed rows of the left inverses of `(J - I, e, uJ_0, uJ_1, uJ_2)` -/

/-- Row `2` of the left inverse of column `5` is `e_4` (decide site). -/
theorem complementUnitLeftInverse_row_five_two : ∀ x, complementUnitLeftInverse 5 2 x =
    (Pi.single 4 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `2` of the left inverse of column `3` is `e_0 + e_4` (decide site). -/
theorem complementUnitLeftInverse_row_three_two : ∀ x, complementUnitLeftInverse 3 2 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 4 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `2` of the left inverse of column `2` is `e_1 + e_5` (decide site). -/
theorem complementUnitLeftInverse_row_two_two : ∀ x, complementUnitLeftInverse 2 2 x =
    (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 5 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `3` of the left inverse of column `0` is `e_5` (decide site). -/
theorem complementUnitLeftInverse_row_zero_three : ∀ x, complementUnitLeftInverse 0 3 x =
    (Pi.single 5 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `3` of the left inverse of column `5` is `e_2 + e_3` (decide site). -/
theorem complementUnitLeftInverse_row_five_three : ∀ x, complementUnitLeftInverse 5 3 x =
    (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `3` of the left inverse of column `2` is `e_1 + e_4` (decide site). -/
theorem complementUnitLeftInverse_row_two_three : ∀ x, complementUnitLeftInverse 2 3 x =
    (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 4 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `3` of the left inverse of column `4` is `e_2 + e_5` (decide site). -/
theorem complementUnitLeftInverse_row_four_three : ∀ x, complementUnitLeftInverse 4 3 x =
    (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 5 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `4` of the left inverse of column `2` is `e_0` (decide site). -/
theorem complementUnitLeftInverse_row_two_four : ∀ x, complementUnitLeftInverse 2 4 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `4` of the left inverse of column `4` is `e_2 + e_3` (decide site). -/
theorem complementUnitLeftInverse_row_four_four : ∀ x, complementUnitLeftInverse 4 4 x =
    (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `4` of the left inverse of column `0` is `e_0 + e_4` (decide site). -/
theorem complementUnitLeftInverse_row_zero_four : ∀ x, complementUnitLeftInverse 0 4 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 4 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-! ### Double exchange in the rows `uJ_0, uJ_1, uJ_2` of `(J - I, e, uJ_0, uJ_1, uJ_2)` -/

/-- **Row `uJ_0`**: `J` leaves column `5` (edge `{5, 2}`, row `e_4` of its left inverse) and `e_k`
leaves column `c`. -/
theorem twoPlaced_complementUnit_rowZero {k : Fin 6} (hk : k ≠ 0) (c : Fin 6)
    (hc : complementUnitPlacement 2 c = k) {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 4 = 1) (hwo' : ∑ x, edgeVec (some c) (complementUnitParent c) x * w' x = 0)
    (hwl' : (complementUnitLeftInverse c *ᵥ w') 2 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 k w w' := by
  have hwo : ∑ x, edgeVec (some 5) (complementUnitParent 5) x * w x = 0 := by
    rw [show complementUnitParent 5 = some 2 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  have hwl : (complementUnitLeftInverse 5 *ᵥ w) 2 = 1 := by
    rw [mulVec_apply_of_row_eq_single _ 2 4 complementUnitLeftInverse_row_five_two, h2]
  have hR : Function.update (Function.update (complementUnitFrame 2)
      (complementUnitPlacement 2 5) w) (complementUnitPlacement 2 c) w' =
      replaceTwoAt 0 k w w' := by
    rw [hc]
    exact replaceTwoAt_eq_update hk w w'
  unfold TwoPlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (2 : Fin 5) 3 * Equiv.swap 2 4) ?_
  have e : (fun i => twoReplacedFrame ![none, some 1, some 2] 0 k w w'
      ((Equiv.swap (2 : Fin 5) 3 * Equiv.swap 2 4 : Equiv.Perm (Fin 5)) i)) =
      Function.update complementUnitFrame 2 (Function.update (Function.update
        (complementUnitFrame 2) (complementUnitPlacement 2 5) w) (complementUnitPlacement 2 c)
        w') := by
    rw [hR]
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨complementUnitPlacement, linearIndependent_columnNormal_of_forest_exchange_two _ _
    complementUnitParent complementUnitDepth complementUnitParent_depth 1
    complementUnitLeftInverse complementUnitLeftInverse_spec
    (fun i c' => complementUnit_orth i c') 2 5 c w w' hwo hwl hwo' hwl'⟩

/-- **Row `uJ_1`**: `J` leaves column `0` (edge `{0, 1}`, row `e_5` of its left inverse) and `e_k`
leaves column `c`. -/
theorem twoPlaced_complementUnit_rowOne {k : Fin 6} (hk : k ≠ 1) (c : Fin 6)
    (hc : complementUnitPlacement 3 c = k) {w w' : Fin 6 → ZMod 2} (h1 : w 0 = w 1)
    (h2 : w 5 = 1) (hwo' : ∑ x, edgeVec (some c) (complementUnitParent c) x * w' x = 0)
    (hwl' : (complementUnitLeftInverse c *ᵥ w') 3 = 1) :
    TwoPlaced ![none, some 0, some 2] 1 k w w' := by
  have hwo : ∑ x, edgeVec (some 0) (complementUnitParent 0) x * w x = 0 := by
    rw [show complementUnitParent 0 = some 1 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  have hwl : (complementUnitLeftInverse 0 *ᵥ w) 3 = 1 := by
    rw [mulVec_apply_of_row_eq_single _ 3 5 complementUnitLeftInverse_row_zero_three, h2]
  have hR : Function.update (Function.update (complementUnitFrame 3)
      (complementUnitPlacement 3 0) w) (complementUnitPlacement 3 c) w' =
      replaceTwoAt 1 k w w' := by
    rw [hc]
    exact replaceTwoAt_eq_update hk w w'
  unfold TwoPlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (3 : Fin 5) 4) ?_
  have e : (fun i => twoReplacedFrame ![none, some 0, some 2] 1 k w w'
      (Equiv.swap (3 : Fin 5) 4 i)) =
      Function.update complementUnitFrame 3 (Function.update (Function.update
        (complementUnitFrame 3) (complementUnitPlacement 3 0) w) (complementUnitPlacement 3 c)
        w') := by
    rw [hR]
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨complementUnitPlacement, linearIndependent_columnNormal_of_forest_exchange_two _ _
    complementUnitParent complementUnitDepth complementUnitParent_depth 1
    complementUnitLeftInverse complementUnitLeftInverse_spec
    (fun i c' => complementUnit_orth i c') 3 0 c w w' hwo hwl hwo' hwl'⟩

/-- **Row `uJ_2`**: `J` leaves column `2` (edge `{2, 1}`, row `e_0` of its left inverse) and `e_k`
leaves column `c`. -/
theorem twoPlaced_complementUnit_rowTwo {k : Fin 6} (hk : k ≠ 2) (c : Fin 6)
    (hc : complementUnitPlacement 4 c = k) {w w' : Fin 6 → ZMod 2} (h1 : w 2 = w 1)
    (h2 : w 0 = 1) (hwo' : ∑ x, edgeVec (some c) (complementUnitParent c) x * w' x = 0)
    (hwl' : (complementUnitLeftInverse c *ᵥ w') 4 = 1) :
    TwoPlaced ![none, some 0, some 1] 2 k w w' := by
  have hwo : ∑ x, edgeVec (some 2) (complementUnitParent 2) x * w x = 0 := by
    rw [show complementUnitParent 2 = some 1 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  have hwl : (complementUnitLeftInverse 2 *ᵥ w) 4 = 1 := by
    rw [mulVec_apply_of_row_eq_single _ 4 0 complementUnitLeftInverse_row_two_four, h2]
  have hR : Function.update (Function.update (complementUnitFrame 4)
      (complementUnitPlacement 4 2) w) (complementUnitPlacement 4 c) w' =
      replaceTwoAt 2 k w w' := by
    rw [hc]
    exact replaceTwoAt_eq_update hk w w'
  have e : twoReplacedFrame ![none, some 0, some 1] 2 k w w' =
      Function.update complementUnitFrame 4 (Function.update (Function.update
        (complementUnitFrame 4) (complementUnitPlacement 4 2) w) (complementUnitPlacement 4 c)
        w') := by
    rw [hR]
    funext i
    fin_cases i <;> rfl
  unfold TwoPlaced
  rw [e]
  exact ⟨complementUnitPlacement, linearIndependent_columnNormal_of_forest_exchange_two _ _
    complementUnitParent complementUnitDepth complementUnitParent_depth 1
    complementUnitLeftInverse complementUnitLeftInverse_spec
    (fun i c' => complementUnit_orth i c') 4 2 c w w' hwo hwl hwo' hwl'⟩

/-- Row `uJ_0`, `e_3` in column `0` (edge `{0, 1}`, row `e_0 + e_3`). -/
theorem twoPlaced_complementUnit_zero_three {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 4 = 1) (h3 : w' 0 = w' 1) (h4 : w' 0 ≠ w' 3) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_complementUnit_rowZero (by decide) 0 rfl h1 h2
    (by
      rw [show complementUnitParent 0 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 2 0 3 complementUnitLeftInverse_zero_row]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_0`, `e_4` in the root column `3` (row `e_0 + e_4`). -/
theorem twoPlaced_complementUnit_zero_four {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 4 = 1) (h3 : w' 3 = 0) (h4 : w' 0 ≠ w' 4) :
    TwoPlaced ![none, some 1, some 2] 0 4 w w' :=
  twoPlaced_complementUnit_rowZero (by decide) 3 rfl h1 h2
    (by
      rw [show complementUnitParent 3 = none from rfl, sum_edgeVec_none_mul]
      exact h3)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 2 0 4 complementUnitLeftInverse_row_three_two]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_0`, `e_5` in column `2` (edge `{2, 1}`, row `e_1 + e_5`). -/
theorem twoPlaced_complementUnit_zero_five {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 4 = 1) (h3 : w' 2 = w' 1) (h4 : w' 1 ≠ w' 5) :
    TwoPlaced ![none, some 1, some 2] 0 5 w w' :=
  twoPlaced_complementUnit_rowZero (by decide) 2 rfl h1 h2
    (by
      rw [show complementUnitParent 2 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 2 1 5 complementUnitLeftInverse_row_two_two]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_1`, `e_3` in column `5` (edge `{5, 2}`, row `e_2 + e_3`). -/
theorem twoPlaced_complementUnit_one_three {w w' : Fin 6 → ZMod 2} (h1 : w 0 = w 1)
    (h2 : w 5 = 1) (h3 : w' 5 = w' 2) (h4 : w' 2 ≠ w' 3) :
    TwoPlaced ![none, some 0, some 2] 1 3 w w' :=
  twoPlaced_complementUnit_rowOne (by decide) 5 rfl h1 h2
    (by
      rw [show complementUnitParent 5 = some 2 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 3 2 3 complementUnitLeftInverse_row_five_three]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_1`, `e_4` in column `2` (edge `{2, 1}`, row `e_1 + e_4`). -/
theorem twoPlaced_complementUnit_one_four {w w' : Fin 6 → ZMod 2} (h1 : w 0 = w 1)
    (h2 : w 5 = 1) (h3 : w' 2 = w' 1) (h4 : w' 1 ≠ w' 4) :
    TwoPlaced ![none, some 0, some 2] 1 4 w w' :=
  twoPlaced_complementUnit_rowOne (by decide) 2 rfl h1 h2
    (by
      rw [show complementUnitParent 2 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 3 1 4 complementUnitLeftInverse_row_two_three]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_1`, `e_5` in column `4` (edge `{4, 2}`, row `e_2 + e_5`). -/
theorem twoPlaced_complementUnit_one_five {w w' : Fin 6 → ZMod 2} (h1 : w 0 = w 1)
    (h2 : w 5 = 1) (h3 : w' 4 = w' 2) (h4 : w' 2 ≠ w' 5) :
    TwoPlaced ![none, some 0, some 2] 1 5 w w' :=
  twoPlaced_complementUnit_rowOne (by decide) 4 rfl h1 h2
    (by
      rw [show complementUnitParent 4 = some 2 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 3 2 5 complementUnitLeftInverse_row_four_three]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_2`, `e_3` in column `4` (edge `{4, 2}`, row `e_2 + e_3`). -/
theorem twoPlaced_complementUnit_two_three {w w' : Fin 6 → ZMod 2} (h1 : w 2 = w 1)
    (h2 : w 0 = 1) (h3 : w' 4 = w' 2) (h4 : w' 2 ≠ w' 3) :
    TwoPlaced ![none, some 0, some 1] 2 3 w w' :=
  twoPlaced_complementUnit_rowTwo (by decide) 4 rfl h1 h2
    (by
      rw [show complementUnitParent 4 = some 2 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 4 2 3 complementUnitLeftInverse_row_four_four]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_2`, `e_4` in column `0` (edge `{0, 1}`, row `e_0 + e_4`). -/
theorem twoPlaced_complementUnit_two_four {w w' : Fin 6 → ZMod 2} (h1 : w 2 = w 1)
    (h2 : w 0 = 1) (h3 : w' 0 = w' 1) (h4 : w' 0 ≠ w' 4) :
    TwoPlaced ![none, some 0, some 1] 2 4 w w' :=
  twoPlaced_complementUnit_rowTwo (by decide) 0 rfl h1 h2
    (by
      rw [show complementUnitParent 0 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 4 0 4 complementUnitLeftInverse_row_zero_four]
      exact zmodTwo_add_eq_one _ _ h4)

/-! ### Eight leaves, carried by a permutation of the coordinates -/

/-- **Leaf of the row `uJ_0` with `e_3`.** -/
theorem twoPlaced_leaf_zero_three (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w N) (h2 : w N' = 1) (h3 : w' p = w' Y) (h4 : w' p ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 3, 2, 1, 5, 4] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e0 : π 0 = p := hπ 0
  have e3 : π 3 = q := hπ 1
  have e2 : π 2 = X := hπ 2
  have e1 : π 1 = Y := hπ 3
  have e5 : π 5 = N := hπ 4
  have e4 : π 4 = N' := hπ 5
  refine twoPlaced_swap_labels X Y (twoPlaced_map π (b := ![none, some 1, some 2])
    (fun m => ?_) e0 e3 (twoPlaced_complementUnit_zero_three (by simp only [e5, e2, h1])
      (by simp only [e4, h2]) (by simp only [e0, e1, h3]) ?_))
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e1, e2]
  · simp only [e0, e3]
    exact h4

/-- **Leaf of the row `uJ_0` with `e_4`.** -/
theorem twoPlaced_leaf_zero_four (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w N) (h2 : w q = 1) (h3 : w' N' = 0) (h4 : w' p ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 4, 2, 1, 5, 3] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e0 : π 0 = p := hπ 0
  have e4 : π 4 = q := hπ 1
  have e2 : π 2 = X := hπ 2
  have e1 : π 1 = Y := hπ 3
  have e5 : π 5 = N := hπ 4
  have e3 : π 3 = N' := hπ 5
  refine twoPlaced_swap_labels X Y (twoPlaced_map π (b := ![none, some 1, some 2])
    (fun m => ?_) e0 e4 (twoPlaced_complementUnit_zero_four (by simp only [e5, e2, h1])
      (by simp only [e4, h2]) (by simp only [e3, h3]) ?_))
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e1, e2]
  · simp only [e0, e4]
    exact h4

/-- **Leaf of the row `uJ_0` with `e_5`.** -/
theorem twoPlaced_leaf_zero_five (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w q) (h2 : w N = 1) (h3 : w' X = w' Y) (h4 : w' Y ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 5, 2, 1, 4, 3] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e0 : π 0 = p := hπ 0
  have e5 : π 5 = q := hπ 1
  have e2 : π 2 = X := hπ 2
  have e1 : π 1 = Y := hπ 3
  have e4 : π 4 = N := hπ 4
  refine twoPlaced_swap_labels X Y (twoPlaced_map π (b := ![none, some 1, some 2])
    (fun m => ?_) e0 e5 (twoPlaced_complementUnit_zero_five (by simp only [e5, e2, h1])
      (by simp only [e4, h2]) (by simp only [e2, e1, h3]) ?_))
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e1, e2]
  · simp only [e1, e5]
    exact h4

/-- **Leaf of the row `uJ_1` with `e_3`.** -/
theorem twoPlaced_leaf_one_three (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w p) (h2 : w N = 1) (h3 : w' Y = w' N) (h4 : w' Y ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 3, 0, 2, 5, 4] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e1 : π 1 = p := hπ 0
  have e3 : π 3 = q := hπ 1
  have e0 : π 0 = X := hπ 2
  have e2 : π 2 = Y := hπ 3
  have e5 : π 5 = N := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 2]) (fun m => ?_) e1 e3
    (twoPlaced_complementUnit_one_three (by simp only [e0, e1, h1]) (by simp only [e5, h2])
      (by simp only [e5, e2, h3]) ?_)
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e2]
  · simp only [e2, e3]
    exact h4

/-- **Leaf of the row `uJ_1` with `e_4`.** -/
theorem twoPlaced_leaf_one_four (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w p) (h2 : w N = 1) (h3 : w' p = w' Y) (h4 : w' p ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 4, 0, 2, 5, 3] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e1 : π 1 = p := hπ 0
  have e4 : π 4 = q := hπ 1
  have e0 : π 0 = X := hπ 2
  have e2 : π 2 = Y := hπ 3
  have e5 : π 5 = N := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 2]) (fun m => ?_) e1 e4
    (twoPlaced_complementUnit_one_four (by simp only [e0, e1, h1]) (by simp only [e5, h2])
      (by simp only [e2, e1, h3]) ?_)
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e2]
  · simp only [e1, e4]
    exact h4

/-- **Leaf of the row `uJ_1` with `e_5`.** -/
theorem twoPlaced_leaf_one_five (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w p) (h2 : w q = 1) (h3 : w' Y = w' N) (h4 : w' Y ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 5, 0, 2, 4, 3] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e1 : π 1 = p := hπ 0
  have e5 : π 5 = q := hπ 1
  have e0 : π 0 = X := hπ 2
  have e2 : π 2 = Y := hπ 3
  have e4 : π 4 = N := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 2]) (fun m => ?_) e1 e5
    (twoPlaced_complementUnit_one_five (by simp only [e0, e1, h1]) (by simp only [e5, h2])
      (by simp only [e4, e2, h3]) ?_)
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e2]
  · simp only [e2, e5]
    exact h4

/-- **Leaf of the row `uJ_2` with `e_3`.** -/
theorem twoPlaced_leaf_two_three (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w p) (h2 : w Y = 1) (h3 : w' p = w' N) (h4 : w' p ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![2, 3, 1, 0, 4, 5] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e2 : π 2 = p := hπ 0
  have e3 : π 3 = q := hπ 1
  have e1 : π 1 = X := hπ 2
  have e0 : π 0 = Y := hπ 3
  have e4 : π 4 = N := hπ 4
  refine twoPlaced_swap_labels X Y (twoPlaced_map π (b := ![none, some 0, some 1])
    (fun m => ?_) e2 e3 (twoPlaced_complementUnit_two_three (by simp only [e2, e1, h1])
      (by simp only [e0, h2]) (by simp only [e4, e2, h3]) ?_))
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]
  · simp only [e2, e3]
    exact h4

/-- **Leaf of the row `uJ_2` with `e_4`.** -/
theorem twoPlaced_leaf_two_four (p q X Y N N' : Fin 6)
    (hd : Function.Injective ![p, q, X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w p) (h2 : w Y = 1) (h3 : w' X = w' Y) (h4 : w' Y ≠ w' q) :
    TwoPlaced ![none, some X, some Y] p q w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![2, 4, 1, 0, 3, 5] : Fin 6 → Fin 6) ![p, q, X, Y, N, N'] (by decide) hd
  have e2 : π 2 = p := hπ 0
  have e4 : π 4 = q := hπ 1
  have e1 : π 1 = X := hπ 2
  have e0 : π 0 = Y := hπ 3
  refine twoPlaced_swap_labels X Y (twoPlaced_map π (b := ![none, some 0, some 1])
    (fun m => ?_) e2 e4 (twoPlaced_complementUnit_two_four (by simp only [e2, e1, h1])
      (by simp only [e0, h2]) (by simp only [e0, e1, h3]) ?_))
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]
  · simp only [e0, e4]
    exact h4

/-! ### The normal form: labels `1, 2`, places `0, 3`, free coordinates `4, 5` -/

/-- In the normal form the two vectors exchange. -/
theorem twoPlaced_normal_flip {w w' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some 1, some 2] 0 3 w' w) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_comm (by decide) (twoPlaced_swap (by decide) h)

/-- A leaf with labels `{1, 2}`, places `{0, 3}` and vectors `{A, B}` in any order places the normal
form. -/
theorem twoPlaced_normal_of_pair {X Y p q : Fin 6} {w w' A B : Fin 6 → ZMod 2}
    (hXY : X = 1 ∧ Y = 2 ∨ X = 2 ∧ Y = 1) (hpq : p = 0 ∧ q = 3 ∨ p = 3 ∧ q = 0)
    (hw : w = A ∧ w' = B ∨ w = B ∧ w' = A) (h : TwoPlaced ![none, some X, some Y] p q w w') :
    TwoPlaced ![none, some 1, some 2] 0 3 A B := by
  have hL : TwoPlaced ![none, some 1, some 2] p q w w' := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact twoPlaced_swap_labels 1 2 h
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hL
  · exact twoPlaced_normal_flip hL
  · exact twoPlaced_swap (by decide) hL
  · exact twoPlaced_comm (by decide) hL

/-- The symmetry `4 ↔ 5` of the normal form. -/
theorem twoPlaced_normal_of_swap_free {w w' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some 1, some 2] 0 3 (fun x => w (Equiv.swap 4 5 x))
      (fun x => w' (Equiv.swap 4 5 x))) : TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_map (Equiv.swap 4 5)
    (fun m => by rcases fin_three_cases m with rfl | rfl | rfl <;> decide) (by decide)
    (by decide) h

/-- The symmetry `0 ↔ 3` of the normal form. -/
theorem twoPlaced_normal_of_swap_ends {w w' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some 1, some 2] 0 3 (fun x => w (Equiv.swap 0 3 x))
      (fun x => w' (Equiv.swap 0 3 x))) : TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_swap (by decide) (twoPlaced_map (Equiv.swap 0 3)
    (fun m => by rcases fin_three_cases m with rfl | rfl | rfl <;> decide) (by decide)
    (by decide) h)

/-- The symmetry `1 ↔ 2` of the normal form. -/
theorem twoPlaced_normal_of_swap_labels {w w' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some 1, some 2] 0 3 (fun x => w (Equiv.swap 1 2 x))
      (fun x => w' (Equiv.swap 1 2 x))) : TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_swap_labels 1 2 (twoPlaced_map (Equiv.swap 1 2)
    (fun m => by rcases fin_three_cases m with rfl | rfl | rfl <;> decide) (by decide)
    (by decide) h)

/-! ### Type one: restrictions `(1, 0)` and `(0, 1)` on `{0, 3}` -/

theorem twoPlaced_split_ones_one {w w' : Fin 6 → ZMod 2} (h0' : w' 0 = 0) (h3' : w' 3 = 1)
    (h1 : w 1 = 1) (h4 : w 4 = 1) (h5 : w 5 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_zero_three 0 3 1 2 4 5 (by decide) (h1.trans h4.symm) h5
        (h0'.trans h2'.symm) (zmodTwo_ne_of_zero_one h0' h3'))
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_zero_three 3 0 1 2 4 5 (by decide) (h1.trans h4.symm) h5
        (h3'.trans h2'.symm) (zmodTwo_ne_of_one_zero h3' h0'))

theorem twoPlaced_split_ones_zero_zero {w w' : Fin 6 → ZMod 2} (h3 : w 3 = 0) (h0' : w' 0 = 0)
    (h3' : w' 3 = 1) (h1 : w 1 = 0) (h2 : w 2 = 0) (h4 : w 4 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 1) with h1' | h1'
  · rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
    · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_zero_five 0 3 1 2 4 5 (by decide) (h1.trans h3.symm) h4
          (h1'.trans h2'.symm) (zmodTwo_ne_of_zero_one h2' h3'))
    · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_one_four 3 0 1 2 4 5 (by decide) (h1.trans h3.symm) h4
          (h3'.trans h2'.symm) (zmodTwo_ne_of_one_zero h3' h0'))
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_one_four 3 0 2 1 4 5 (by decide) (h2.trans h3.symm) h4
        (h3'.trans h1'.symm) (zmodTwo_ne_of_one_zero h3' h0'))

theorem twoPlaced_split_ones {w w' : Fin 6 → ZMod 2} (h3 : w 3 = 0) (h0' : w' 0 = 0)
    (h3' : w' 3 = 1) (h4 : w 4 = 1) (h5 : w 5 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w 1) with h1 | h1
  · rcases zmodTwo_eq_zero_or_one (w 2) with h2 | h2
    · exact twoPlaced_split_ones_zero_zero h3 h0' h3' h1 h2 h4
    · exact twoPlaced_normal_of_swap_labels (twoPlaced_split_ones_one h0' h3' h2 h4 h5)
  · exact twoPlaced_split_ones_one h0' h3' h1 h4 h5

theorem twoPlaced_split_mixed_zero {w w' : Fin 6 → ZMod 2} (h0' : w' 0 = 0) (h3' : w' 3 = 1)
    (h1 : w 1 = 0) (h4 : w 4 = 1) (h5 : w 5 = 0) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_zero_three 0 3 1 2 5 4 (by decide) (h1.trans h5.symm) h4
        (h0'.trans h2'.symm) (zmodTwo_ne_of_zero_one h0' h3'))
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_zero_three 3 0 1 2 5 4 (by decide) (h1.trans h5.symm) h4
        (h3'.trans h2'.symm) (zmodTwo_ne_of_one_zero h3' h0'))

theorem twoPlaced_split_mixed_one_one {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h0' : w' 0 = 0)
    (h3' : w' 3 = 1) (h1 : w 1 = 1) (h2 : w 2 = 1) (h4 : w 4 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 1) with h1' | h1'
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_one_four 0 3 2 1 4 5 (by decide) (h2.trans h0.symm) h4
        (h0'.trans h1'.symm) (zmodTwo_ne_of_zero_one h0' h3'))
  · rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
    · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_one_four 0 3 1 2 4 5 (by decide) (h1.trans h0.symm) h4
          (h0'.trans h2'.symm) (zmodTwo_ne_of_zero_one h0' h3'))
    · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_zero_five 3 0 1 2 4 5 (by decide) (h1.trans h0.symm) h4
          (h1'.trans h2'.symm) (zmodTwo_ne_of_one_zero h2' h0'))

theorem twoPlaced_split_mixed {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h0' : w' 0 = 0)
    (h3' : w' 3 = 1) (h4 : w 4 = 1) (h5 : w 5 = 0) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w 1) with h1 | h1
  · exact twoPlaced_split_mixed_zero h0' h3' h1 h4 h5
  · rcases zmodTwo_eq_zero_or_one (w 2) with h2 | h2
    · exact twoPlaced_normal_of_swap_labels (twoPlaced_split_mixed_zero h0' h3' h2 h4 h5)
    · exact twoPlaced_split_mixed_one_one h0 h0' h3' h1 h2 h4

theorem twoPlaced_split_zeros_free {w w' : Fin 6 → ZMod 2} (h3 : w 3 = 0) (h0' : w' 0 = 0)
    (h3' : w' 3 = 1) (h1 : w 1 = 0) (h2 : w 2 = 1) (h4' : w' 4 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
    (twoPlaced_leaf_two_three 3 0 1 2 4 5 (by decide) (h1.trans h3.symm) h2
      (h3'.trans h4'.symm) (zmodTwo_ne_of_one_zero h3' h0'))

theorem twoPlaced_split_zeros_zero_one {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 0)
    (h0' : w' 0 = 0) (h3' : w' 3 = 1) (h1 : w 1 = 0) (h2 : w 2 = 1) (h5 : w 5 = 0) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 4) with h4' | h4'
  · rcases zmodTwo_eq_zero_or_one (w' 5) with h5' | h5'
    · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_zero_four 3 0 1 2 5 4 (by decide) (h1.trans h5.symm) h0 h4'
          (zmodTwo_ne_of_one_zero h3' h0'))
    · exact twoPlaced_normal_of_swap_free (twoPlaced_split_zeros_free h3 h0' h3' h1 h2 h5')
  · exact twoPlaced_split_zeros_free h3 h0' h3' h1 h2 h4'

theorem twoPlaced_split_zeros_one_one_zero {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1)
    (h0' : w' 0 = 0) (h3' : w' 3 = 1) (h1 : w 1 = 1) (h2 : w 2 = 1) (h4' : w' 4 = 0) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
    (twoPlaced_leaf_two_three 0 3 1 2 4 5 (by decide) (h1.trans h0.symm) h2
      (h0'.trans h4'.symm) (zmodTwo_ne_of_zero_one h0' h3'))

theorem twoPlaced_split_zeros_one_one {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 0)
    (h0' : w' 0 = 0) (h3' : w' 3 = 1) (h1 : w 1 = 1) (h2 : w 2 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 4) with h4' | h4'
  · exact twoPlaced_split_zeros_one_one_zero h0 h0' h3' h1 h2 h4'
  · rcases zmodTwo_eq_zero_or_one (w' 5) with h5' | h5'
    · exact twoPlaced_normal_of_swap_free
        (twoPlaced_split_zeros_one_one_zero h0 h0' h3' h1 h2 h5')
    · exact twoPlaced_normal_of_swap_ends (twoPlaced_normal_flip
        (twoPlaced_split_ones h0' h3 h0 h4' h5'))

theorem twoPlaced_split_zeros {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 0)
    (h0' : w' 0 = 0) (h3' : w' 3 = 1) (h4 : w 4 = 0) (h5 : w 5 = 0)
    (hnu : w ≠ Pi.single 0 1) : TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w 1) with h1 | h1 <;>
    rcases zmodTwo_eq_zero_or_one (w 2) with h2 | h2
  · exact absurd (funext fun x => by
      fin_cases x
      exacts [h0, h1, h2, h3, h4, h5]) hnu
  · exact twoPlaced_split_zeros_zero_one h0 h3 h0' h3' h1 h2 h5
  · exact twoPlaced_normal_of_swap_labels
      (twoPlaced_split_zeros_zero_one h0 h3 h0' h3' h2 h1 h5)
  · exact twoPlaced_split_zeros_one_one h0 h3 h0' h3' h1 h2

/-- **Type one**: `w` restricts to `(1, 0)` and `w'` to `(0, 1)` on `{0, 3}`, and `w ≠ e_0`. -/
theorem twoPlaced_split {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 0) (h0' : w' 0 = 0)
    (h3' : w' 3 = 1) (hnu : w ≠ Pi.single 0 1) : TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w 4) with h4 | h4 <;>
    rcases zmodTwo_eq_zero_or_one (w 5) with h5 | h5
  · exact twoPlaced_split_zeros h0 h3 h0' h3' h4 h5 hnu
  · exact twoPlaced_normal_of_swap_free (twoPlaced_split_mixed h0 h0' h3' h5 h4)
  · exact twoPlaced_split_mixed h0 h0' h3' h4 h5
  · exact twoPlaced_split_ones h3 h0' h3' h4 h5

/-! ### Type two: restrictions `(1, 1)` and `(1, 0)` on `{0, 3}` -/

theorem twoPlaced_full_one_one {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1)
    (h0' : w' 0 = 1) (h3' : w' 3 = 0) (h1 : w 1 = 1) (h2 : w 2 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 4) with h4' | h4'
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_two_three 3 0 1 2 4 5 (by decide) (h1.trans h3.symm) h2
        (h3'.trans h4'.symm) (zmodTwo_ne_of_zero_one h3' h0'))
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_two_three 0 3 1 2 4 5 (by decide) (h1.trans h0.symm) h2
        (h0'.trans h4'.symm) (zmodTwo_ne_of_one_zero h0' h3'))

theorem twoPlaced_full_one_zero_free {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1)
    (h0' : w' 0 = 1) (h3' : w' 3 = 0) (h1 : w 1 = 1) (h4 : w 4 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_one_four 3 0 1 2 4 5 (by decide) (h1.trans h3.symm) h4
        (h3'.trans h2'.symm) (zmodTwo_ne_of_zero_one h3' h0'))
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_one_four 0 3 1 2 4 5 (by decide) (h1.trans h0.symm) h4
        (h0'.trans h2'.symm) (zmodTwo_ne_of_one_zero h0' h3'))

theorem twoPlaced_full_one_zero_zero {w w' : Fin 6 → ZMod 2} (h3 : w 3 = 1) (h0' : w' 0 = 1)
    (h3' : w' 3 = 0) (h2 : w 2 = 0) (h5 : w 5 = 0) (h4' : w' 4 = 0) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
    (twoPlaced_leaf_zero_four 0 3 2 1 5 4 (by decide) (h2.trans h5.symm) h3 h4'
      (zmodTwo_ne_of_one_zero h0' h3'))

theorem twoPlaced_full_one_zero_one {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1)
    (h0' : w' 0 = 1) (h3' : w' 3 = 0) (h1 : w 1 = 1) (h2 : w 2 = 0) (h4 : w 4 = 0)
    (h4' : w' 4 = 1) : TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
  · rcases zmodTwo_eq_zero_or_one (w' 1) with h1' | h1'
    · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_one_three 3 0 1 2 4 5 (by decide) (h1'.trans h3'.symm) h4'
          (h2.trans h4.symm) (zmodTwo_ne_of_zero_one h2 h0))
    · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_one_three 0 3 1 2 4 5 (by decide) (h1'.trans h0'.symm) h4'
          (h2.trans h4.symm) (zmodTwo_ne_of_zero_one h2 h3))
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_one_five 0 3 1 2 4 5 (by decide) (h1.trans h0.symm) h3
        (h2'.trans h4'.symm) (zmodTwo_ne_of_one_zero h2' h3'))

theorem twoPlaced_full_one_zero_rest {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1)
    (h0' : w' 0 = 1) (h3' : w' 3 = 0) (h1 : w 1 = 1) (h2 : w 2 = 0) (h4 : w 4 = 0)
    (h5 : w 5 = 0) : TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 4) with h4' | h4'
  · exact twoPlaced_full_one_zero_zero h3 h0' h3' h2 h5 h4'
  · exact twoPlaced_full_one_zero_one h0 h3 h0' h3' h1 h2 h4 h4'

theorem twoPlaced_full_one_zero {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1)
    (h0' : w' 0 = 1) (h3' : w' 3 = 0) (h1 : w 1 = 1) (h2 : w 2 = 0) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w 4) with h4 | h4
  · rcases zmodTwo_eq_zero_or_one (w 5) with h5 | h5
    · exact twoPlaced_full_one_zero_rest h0 h3 h0' h3' h1 h2 h4 h5
    · exact twoPlaced_normal_of_swap_free (twoPlaced_full_one_zero_free h0 h3 h0' h3' h1 h5)
  · exact twoPlaced_full_one_zero_free h0 h3 h0' h3' h1 h4

theorem twoPlaced_full_zero_zero_one {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1)
    (h0' : w' 0 = 1) (h3' : w' 3 = 0) (h1 : w 1 = 0) (h2 : w 2 = 0) (h1' : w' 1 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
      (twoPlaced_leaf_two_four 3 0 2 1 4 5 (by decide) (h2'.trans h3'.symm) h1'
        (h2.trans h1.symm) (zmodTwo_ne_of_zero_one h1 h0))
  · exact twoPlaced_normal_of_pair (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
      (twoPlaced_leaf_two_four 0 3 2 1 4 5 (by decide) (h2'.trans h0'.symm) h1'
        (h2.trans h1.symm) (zmodTwo_ne_of_zero_one h1 h3))

theorem twoPlaced_full_zero_zero_free {w w' : Fin 6 → ZMod 2} (h3 : w 3 = 1) (h3' : w' 3 = 0)
    (h1 : w 1 = 0) (h2 : w 2 = 0) (h1' : w' 1 = 0) (h4' : w' 4 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' :=
  twoPlaced_normal_of_pair (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
    (twoPlaced_leaf_zero_five 0 3 1 2 4 5 (by decide) (h1'.trans h3'.symm) h4'
      (h1.trans h2.symm) (zmodTwo_ne_of_zero_one h2 h3))

theorem twoPlaced_full_zero_zero {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1)
    (h0' : w' 0 = 1) (h3' : w' 3 = 0) (h1 : w 1 = 0) (h2 : w 2 = 0)
    (hnu : w' ≠ Pi.single 0 1) : TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w' 1) with h1' | h1'
  · rcases zmodTwo_eq_zero_or_one (w' 2) with h2' | h2'
    · rcases zmodTwo_eq_zero_or_one (w' 4) with h4' | h4'
      · rcases zmodTwo_eq_zero_or_one (w' 5) with h5' | h5'
        · exact absurd (funext fun x => by
            fin_cases x
            exacts [h0', h1', h2', h3', h4', h5']) hnu
        · exact twoPlaced_normal_of_swap_free
            (twoPlaced_full_zero_zero_free h3 h3' h1 h2 h1' h5')
      · exact twoPlaced_full_zero_zero_free h3 h3' h1 h2 h1' h4'
    · exact twoPlaced_normal_of_swap_labels
        (twoPlaced_full_zero_zero_one h0 h3 h0' h3' h2 h1 h2')
  · exact twoPlaced_full_zero_zero_one h0 h3 h0' h3' h1 h2 h1'

/-- **Type two**: `w` restricts to `(1, 1)` and `w'` to `(1, 0)` on `{0, 3}`, and `w' ≠ e_0`. -/
theorem twoPlaced_full {w w' : Fin 6 → ZMod 2} (h0 : w 0 = 1) (h3 : w 3 = 1) (h0' : w' 0 = 1)
    (h3' : w' 3 = 0) (hnu : w' ≠ Pi.single 0 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 w w' := by
  rcases zmodTwo_eq_zero_or_one (w 1) with h1 | h1 <;>
    rcases zmodTwo_eq_zero_or_one (w 2) with h2 | h2
  · exact twoPlaced_full_zero_zero h0 h3 h0' h3' h1 h2 hnu
  · exact twoPlaced_normal_of_swap_labels (twoPlaced_full_one_zero h0 h3 h0' h3' h2 h1)
  · exact twoPlaced_full_one_zero h0 h3 h0' h3' h1 h2
  · exact twoPlaced_full_one_one h0 h3 h0' h3' h1 h2

/-- **The normal form is placed**: the basis condition on `{0, 3}` and `v, v'` no coordinate
vectors. -/
theorem twoPlaced_normal {v v' : Fin 6 → ZMod 2} (hdet : v 0 * v' 3 + v 3 * v' 0 = 1)
    (hv : ∀ t, v ≠ Pi.single t 1) (hv' : ∀ t, v' ≠ Pi.single t 1) :
    TwoPlaced ![none, some 1, some 2] 0 3 v v' := by
  rcases zmodTwo_det_cases _ _ _ _ hdet with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ |
    ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact twoPlaced_split a b c d (hv 0)
  · exact twoPlaced_normal_flip (twoPlaced_split c d a b (hv' 0))
  · exact twoPlaced_normal_flip (twoPlaced_full c d a b (hv 0))
  · exact twoPlaced_normal_of_swap_ends
      (twoPlaced_full b a d c (perm_comp_ne_single (Equiv.swap 0 3) hv' 0))
  · exact twoPlaced_full a b c d (hv' 0)
  · exact twoPlaced_normal_of_swap_ends (twoPlaced_normal_flip
      (twoPlaced_full d c b a (perm_comp_ne_single (Equiv.swap 0 3) hv 0)))

/-! ### The class -/

/-- **Labels `(none, x, y)`, places `s ≠ s'` off the labels.** -/
theorem twoPlaced_unit_labels_off {x y s s' : Fin 6} (hxy : x ≠ y) (hs : s ≠ s') (hsx : s ≠ x)
    (hsy : s ≠ y) (hs'x : s' ≠ x) (hs'y : s' ≠ y) {v v' : Fin 6 → ZMod 2}
    (hdet : v s * v' s' + v s' * v' s = 1) (hv : ∀ t, v ≠ Pi.single t 1)
    (hv' : ∀ t, v' ≠ Pi.single t 1) : TwoPlaced ![none, some x, some y] s s' v v' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (![0, 3, 1, 2] : Fin 4 → Fin 6)
    ![s, s', x, y] (by decide) (vecFour_injective hs hsx hsy hs'x hs'y hxy)
  have e0 : π 0 = s := hπ 0
  have e3 : π 3 = s' := hπ 1
  have e1 : π 1 = x := hπ 2
  have e2 : π 2 = y := hπ 3
  refine twoPlaced_map π (b := ![none, some 1, some 2]) (fun m => ?_) e0 e3
    (twoPlaced_normal ?_ (perm_comp_ne_single π hv) (perm_comp_ne_single π hv'))
  · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e1, e2]
  · simp only [e0, e3]
    exact hdet

/-- **Every double replacement at places off the labels beside `e` is placed**: injective labels
with `none` among them, places `s ≠ s'` off the labels, the basis condition
`v_s v'_s' + v_s' v'_s = 1` and `v, v'` no coordinate vectors. -/
theorem twoPlaced_of_labels_off (b : Fin 3 → Option (Fin 6)) (hb : Function.Injective b)
    (hN : ∃ m, b m = none) {s s' : Fin 6} (hs : s ≠ s') (hsb : ∀ m, b m ≠ some s)
    (hs'b : ∀ m, b m ≠ some s') {v v' : Fin 6 → ZMod 2}
    (hdet : v s * v' s' + v s' * v' s = 1) (hv : ∀ t, v ≠ Pi.single t 1)
    (hv' : ∀ t, v' ≠ Pi.single t 1) : TwoPlaced b s s' v v' := by
  have hP : ∀ m1 m2 : Fin 3, ∀ x y : Fin 6, b m1 = some x → b m2 = some y → m1 ≠ m2 →
      TwoPlaced ![none, some x, some y] s s' v v' := by
    intro m1 m2 x y hx hy h12
    have hxy : x ≠ y := by
      rintro rfl
      exact h12 (hb (hx.trans hy.symm))
    have hsx : s ≠ x := by
      rintro rfl
      exact hsb m1 hx
    have hsy : s ≠ y := by
      rintro rfl
      exact hsb m2 hy
    have hs'x : s' ≠ x := by
      rintro rfl
      exact hs'b m1 hx
    have hs'y : s' ≠ y := by
      rintro rfl
      exact hs'b m2 hy
    exact twoPlaced_unit_labels_off hxy hs hsx hsy hs'x hs'y hdet hv hv'
  obtain ⟨m, hm⟩ := hN
  have hne : ∀ m', m' ≠ m → ∃ x, b m' = some x := fun m' hm' =>
    Option.ne_none_iff_exists'.1 fun e => hm' (hb (e.trans hm.symm))
  rcases fin_three_cases m with rfl | rfl | rfl
  · obtain ⟨x, hx⟩ := hne 1 (by decide)
    obtain ⟨y, hy⟩ := hne 2 (by decide)
    have hb' : b = ![none, some x, some y] := by
      funext m'
      rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
    rw [hb']
    exact hP 1 2 x y hx hy (by decide)
  · obtain ⟨x, hx⟩ := hne 0 (by decide)
    obtain ⟨y, hy⟩ := hne 2 (by decide)
    have hb' : b = ![some x, none, some y] := by
      funext m'
      rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
    rw [hb']
    exact twoPlaced_of_rows (Equiv.swap 1 2) (fun i => by fin_cases i <;> rfl)
      (hP 0 2 x y hx hy (by decide))
  · obtain ⟨x, hx⟩ := hne 0 (by decide)
    obtain ⟨y, hy⟩ := hne 1 (by decide)
    have hb' : b = ![some x, some y, none] := by
      funext m'
      rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
    rw [hb']
    exact twoPlaced_of_rows (Equiv.swap 1 2 * Equiv.swap 1 3) (fun i => by fin_cases i <;> rfl)
      (hP 0 1 x y hx hy (by decide))

/-- **The class off the alphabet**: `v, v'` no alphabet vectors. -/
theorem twoPlaced_of_labels_off_alphabet (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) (hN : ∃ m, b m = none) {s s' : Fin 6} (hs : s ≠ s')
    (hsb : ∀ m, b m ≠ some s) (hs'b : ∀ m, b m ≠ some s') {v v' : Fin 6 → ZMod 2}
    (hdet : v s * v' s' + v s' * v' s = 1) (hv : ∀ o, v ≠ unitOrOnes o)
    (hv' : ∀ o, v' ≠ unitOrOnes o) : TwoPlaced b s s' v v' :=
  twoPlaced_of_labels_off b hb hN hs hsb hs'b hdet (fun t => hv (some t)) (fun t => hv' (some t))

/-- The frames of the class: `twoReplacedFrame b s s' v v'` with injective labels containing
`none`, places `s ≠ s'` off the labels, the basis condition and `v, v'` no coordinate vectors. -/
def LabelsOffFrame (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) : Prop :=
  ∃ (b : Fin 3 → Option (Fin 6)) (s s' : Fin 6) (v v' : Fin 6 → ZMod 2),
    Function.Injective b ∧ (∃ m, b m = none) ∧ s ≠ s' ∧ (∀ m, b m ≠ some s) ∧
      (∀ m, b m ≠ some s') ∧ v s * v' s' + v s' * v' s = 1 ∧ (∀ t, v ≠ Pi.single t 1) ∧
        (∀ t, v' ≠ Pi.single t 1) ∧ A = twoReplacedFrame b s s' v v'

theorem exists_columnNormal_of_labelsOffFrame {A : Fin 5 → Fin 6 → Fin 6 → ZMod 2}
    (hA : LabelsOffFrame A) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨b, s, s', v, v', hb, hN, hs, hsb, hs'b, hdet, hv, hv', rfl⟩ := hA
  exact twoPlaced_of_labels_off b hb hN hs hsb hs'b hdet hv hv'

/-- **`R2' 5` outside the class**: it holds exactly when every frame of the
remainder after the chain law that is no frame of the class is placed. -/
theorem r2'_five_iff_not_labelsOffFrame :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → ¬ LabelsOffFrame A →
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_chainRemainderSix]
  constructor
  · intro h A hA _
    exact h A hA
  · intro h A hA
    by_cases hc : LabelsOffFrame A
    · exact exists_columnNormal_of_labelsOffFrame hc
    · exact h A hA hc

/-! ### A member of the class off the alphabet -/

/-- The member with labels `(some 1, none, some 2)`, `v = e_0 + e_4` and `v' = e_3 + e_5`. -/
def labelsOffFixedFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  twoReplacedFrame ![some 1, none, some 2] 0 3 (Pi.single 0 1 + Pi.single 4 1)
    (Pi.single 3 1 + Pi.single 5 1)

/-- A left inverse of the replaced row of the fixed member. -/
def labelsOffFixedLeftInverse : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 1]]

/-- The left inverse reads the identity off the replaced row (decide site). -/
theorem labelsOffFixedLeftInverse_spec : ∀ i j : Fin 6,
    (labelsOffFixedLeftInverse *ᵥ labelsOffFixedFrame 4 i) j = if i = j then 1 else 0 := by
  decide

/-- The five rows of the fixed member are pairwise distinct as sets (decide site). -/
theorem labelsOffFixedFrame_rows_ne : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', labelsOffFixedFrame i k ≠ labelsOffFixedFrame j k' := by
  decide

theorem remainderSix_labelsOffFixedFrame : RemainderSix labelsOffFixedFrame := by
  refine ⟨fun i => ?_, fun P hP π => not_blockTriangular_of_complementPair _ 2 0 rfl rfl P hP π,
    fun e P hP π => not_graded_of_complementPair _ 2 0 rfl rfl e P hP π, fun e b π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact linearIndependent_alphabetBasis (some 1)
    · exact linearIndependent_alphabetBasis none
    · exact linearIndependent_alphabetBasis (some 2)
    · exact linearIndependent_of_leftInverse _ labelsOffFixedLeftInverse
        labelsOffFixedLeftInverse_spec
  · have hc : 1 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hc
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _ (labelsOffFixedFrame_rows_ne j1 j2 h12) b π
      (h j1 (hout j1 h1)) (h j2 (hout j2 h2))

/-- The fixed member is a frame of the class (decide sites: its labels, places and vectors). -/
theorem labelsOffFrame_labelsOffFixedFrame : LabelsOffFrame labelsOffFixedFrame :=
  ⟨![some 1, none, some 2], 0, 3, Pi.single 0 1 + Pi.single 4 1, Pi.single 3 1 + Pi.single 5 1,
    by decide, ⟨1, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- **A member of the class off the alphabet**: `v = e_0 + e_4` and `v' = e_3 + e_5` are no
alphabet vectors, the places `0, 3` are off the labels `1, 2`, and the frame lies in the remainder
of `R2' 5`, has five pairwise distinct rows and is placed (decide sites: the fixed
vectors against the alphabet). -/
theorem labelsOffFixedFrame_mem_remainder_placed :
    (∀ o, (Pi.single 0 1 + Pi.single 4 1 : Fin 6 → ZMod 2) ≠ unitOrOnes o) ∧
      (∀ o, (Pi.single 3 1 + Pi.single 5 1 : Fin 6 → ZMod 2) ≠ unitOrOnes o) ∧
      LabelsOffFrame labelsOffFixedFrame ∧ RemainderSix labelsOffFixedFrame ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', labelsOffFixedFrame i k ≠ labelsOffFixedFrame j k') ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal labelsOffFixedFrame σ) :=
  ⟨by decide, by decide, labelsOffFrame_labelsOffFixedFrame, remainderSix_labelsOffFixedFrame,
    labelsOffFixedFrame_rows_ne,
    exists_columnNormal_of_labelsOffFrame labelsOffFrame_labelsOffFixedFrame⟩

end RotaBinary
