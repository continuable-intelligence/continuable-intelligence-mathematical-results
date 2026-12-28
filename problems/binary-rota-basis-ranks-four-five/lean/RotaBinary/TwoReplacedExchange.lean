import RotaBinary.OnesExchangeCover

/-!
# Two replaced coordinate vectors beside three alphabet rows

The row `replaceTwoAt s s' v v'` is the coordinate basis with `e_s` replaced by `v` and `e_s'`
replaced by `v'`; the frame `twoReplacedFrame b s s' v v'` is
`(J - I, B_(b 0), B_(b 1), B_(b 2), replaceTwoAt s s' v v')`.

**Double exchange law** (`linearIndependent_columnNormal_of_forest_exchange_two`). In a forest
placement with column left inverses a column accepts a vector when its edge vector kills it and the
row of its left inverse reads `1` on it. Acceptance is a condition on one column and the normals
stay, so two vectors of one row exchanged in two columns are accepted when each single exchange is.

**The slice with `J`.** With `v = J` the row is `uJ_s` with `e_s'` replaced by `v'`
(`replaceTwoAt_allOnes_left`) and the basis condition reads `v'_s ≠ v'_s'`; the frame is a
one-exchange frame and is placed (`twoReplacedFrame_placed_of_allOnes_left`, and `_right` for
`v' = J`).

**A family off the alphabet.** In the placement of `(J - I, uJ_0, uJ_0, e, uJ_1)` the row `uJ_0`
puts `J` into column `4` and `e_k` into column `σ⁻¹ k`. Exchanging both gives the row
`replaceTwoAt 0 k v v'` beside `(J - I, uJ_0, e, uJ_1)`; so the frame with labels
`(some 0, none, some 1)` is placed when `v_0 = 1`, `v_1 = v_4` and the column of `e_k` accepts `v'`
(`twoReplacedFrame_placed_of_doubleOnesUnit`), and every permutation of the coordinates carries
this (`twoReplacedFrame_placed_of_relabel`). The member with `v = e_0 + e_2`, `v' = e_3 + e_5` and
`k = 3` lies in the remainder of `R2' 5`, has five pairwise distinct rows and is
placed (`twoReplacedFixedFrame_mem_remainder_placed`).

## decide sites

The value of the fixed placement `doubleOnesUnitPlacement 1` at `4`, the fixed row `1` of the
fixed left inverse of column `4`, the fixed member against the fixed edge vector and left inverse of
its column, the fixed left inverse of its fixed replaced row, its five fixed rows, and fixed vectors
of `(ZMod 2)^6` against the alphabet.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The coordinate basis with `e_s` replaced by `v` and `e_s'` replaced by `v'`. -/
def replaceTwoAt (s s' : Fin 6) (v v' : Fin 6 → ZMod 2) (k : Fin 6) : Fin 6 → ZMod 2 :=
  if k = s then v else if k = s' then v' else Pi.single k 1

/-- The frame `(J - I, B_(b 0), B_(b 1), B_(b 2), replaceTwoAt s s' v v')`. -/
def twoReplacedFrame (b : Fin 3 → Option (Fin 6)) (s s' : Fin 6) (v v' : Fin 6 → ZMod 2) :
    Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, alphabetBasis (b 0), alphabetBasis (b 1), alphabetBasis (b 2),
    replaceTwoAt s s' v v']

/-- **Double exchange law.** In a forest placement with column left inverses `M`, the vectors of
row `j` in the columns `c0` and `c1` may be replaced by vectors that these columns accept; the
placement and its normals stay. -/
theorem linearIndependent_columnNormal_of_forest_exchange_two {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (σ : Fin n → Equiv.Perm (Fin (n + 1)))
    (p : Fin (n + 1) → Option (Fin (n + 1))) (h : Fin (n + 1) → ℕ)
    (hp : ∀ x y, p x = some y → h y < h x) (τ : Equiv.Perm (Fin (n + 1)))
    (M : Fin (n + 1) → Matrix (Fin n) (Fin (n + 1)) (ZMod 2))
    (hM : ∀ c i j, (M c *ᵥ A i (σ i c)) j = if i = j then 1 else 0)
    (horth : ∀ i c, ∑ x, edgeVec (some (τ c)) (p (τ c)) x * A i (σ i c) x = 0)
    (j : Fin n) (c0 c1 : Fin (n + 1)) (v v' : Fin (n + 1) → ZMod 2)
    (hvo : ∑ x, edgeVec (some (τ c0)) (p (τ c0)) x * v x = 0) (hvl : (M c0 *ᵥ v) j = 1)
    (hvo' : ∑ x, edgeVec (some (τ c1)) (p (τ c1)) x * v' x = 0) (hvl' : (M c1 *ᵥ v') j = 1) :
    LinearIndependent (ZMod 2) (columnNormal (Function.update A j
      (Function.update (Function.update (A j) (σ j c0) v) (σ j c1) v')) σ) := by
  have key := linearIndependent_columnNormal_of_forest_replace A σ p h hp τ M hM horth j
    (Function.update (Function.update (A j) (σ j c0) v) (σ j c1) v') (σ j)
    (fun c => by
      by_cases h1 : c = c1
      · rw [h1, Function.update_self]
        exact hvo'
      · rw [Function.update_of_ne ((σ j).injective.ne h1)]
        by_cases h0 : c = c0
        · rw [h0, Function.update_self]
          exact hvo
        · rw [Function.update_of_ne ((σ j).injective.ne h0)]
          exact horth j c)
    (fun c => by
      by_cases h1 : c = c1
      · rw [h1, Function.update_self]
        exact hvl'
      · rw [Function.update_of_ne ((σ j).injective.ne h1)]
        by_cases h0 : c = c0
        · rw [h0, Function.update_self]
          exact hvl
        · rw [Function.update_of_ne ((σ j).injective.ne h0), hM c j j, if_pos rfl])
  rwa [Function.update_eq_self] at key

/-- **The column of `J`**: exchanging `J` at `s` and `e_k` in `uJ_s` gives the row with two
replaced coordinate vectors. -/
theorem replaceTwoAt_eq_update {s k : Fin 6} (hk : k ≠ s) (v v' : Fin 6 → ZMod 2) :
    Function.update (Function.update (allOnesRowAt s) s v) k v' = replaceTwoAt s k v v' := by
  funext m
  by_cases hmk : m = k
  · rw [hmk, Function.update_self]
    simp [replaceTwoAt, hk]
  · rw [Function.update_of_ne hmk]
    by_cases hms : m = s
    · rw [hms, Function.update_self]
      simp [replaceTwoAt]
    · rw [Function.update_of_ne hms, allOnesRowAt_of_ne hms]
      simp [replaceTwoAt, hms, hmk]

/-- With `v = J` the row is `uJ_s` with `e_s'` replaced by `v'`. -/
theorem replaceTwoAt_allOnes_left {s s' : Fin 6} (hs : s ≠ s') (v' : Fin 6 → ZMod 2) :
    replaceTwoAt s s' (fun _ => 1) v' = onesExchangeRow s s' v' := by
  funext m
  unfold onesExchangeRow
  by_cases hm' : m = s'
  · rw [hm', Function.update_self]
    simp [replaceTwoAt, Ne.symm hs]
  · rw [Function.update_of_ne hm']
    by_cases hm : m = s
    · rw [hm, allOnesRowAt_self]
      simp [replaceTwoAt]
    · rw [allOnesRowAt_of_ne hm]
      simp [replaceTwoAt, hm, hm']

/-- With `v' = J` the row is `uJ_s'` with `e_s` replaced by `v`. -/
theorem replaceTwoAt_allOnes_right {s s' : Fin 6} (hs : s ≠ s') (v : Fin 6 → ZMod 2) :
    replaceTwoAt s s' v (fun _ => 1) = onesExchangeRow s' s v := by
  funext m
  unfold onesExchangeRow
  by_cases hm : m = s
  · rw [hm, Function.update_self]
    simp [replaceTwoAt]
  · rw [Function.update_of_ne hm]
    by_cases hm' : m = s'
    · rw [hm', allOnesRowAt_self]
      simp [replaceTwoAt, Ne.symm hs]
    · rw [allOnesRowAt_of_ne hm']
      simp [replaceTwoAt, hm, hm']

theorem twoReplacedFrame_allOnes_left (b : Fin 3 → Option (Fin 6)) {s s' : Fin 6} (hs : s ≠ s')
    (v' : Fin 6 → ZMod 2) :
    twoReplacedFrame b s s' (fun _ => 1) v' = onesExchangeFrame b s s' v' := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change replaceTwoAt s s' (fun _ => 1) v' = onesExchangeRow s s' v'
    exact replaceTwoAt_allOnes_left hs v'

theorem twoReplacedFrame_allOnes_right (b : Fin 3 → Option (Fin 6)) {s s' : Fin 6} (hs : s ≠ s')
    (v : Fin 6 → ZMod 2) :
    twoReplacedFrame b s s' v (fun _ => 1) = onesExchangeFrame b s' s v := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change replaceTwoAt s s' v (fun _ => 1) = onesExchangeRow s' s v
    exact replaceTwoAt_allOnes_right hs v

/-- **The slice `v = J` is placed**: the basis condition `v'_s ≠ v'_s'` makes it a one-exchange
frame. -/
theorem twoReplacedFrame_placed_of_allOnes_left (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s s' : Fin 6} (hs : s ≠ s') (v' : Fin 6 → ZMod 2)
    (hv' : v' s ≠ v' s') :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (twoReplacedFrame b s s' (fun _ => 1) v') σ) := by
  rw [twoReplacedFrame_allOnes_left b hs v']
  exact exists_columnNormal_onesExchangeFrame b hb s s' v' hv'

/-- **The slice `v' = J` is placed**: the basis condition `v_s ≠ v_s'` makes it a one-exchange
frame. -/
theorem twoReplacedFrame_placed_of_allOnes_right (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s s' : Fin 6} (hs : s ≠ s') (v : Fin 6 → ZMod 2)
    (hv : v s ≠ v s') :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (twoReplacedFrame b s s' v (fun _ => 1)) σ) := by
  rw [twoReplacedFrame_allOnes_right b hs v]
  exact exists_columnNormal_onesExchangeFrame b hb s' s v (Ne.symm hv)

/-- Row `1` puts `J` into column `4` (decide site). -/
theorem doubleOnesUnitPlacement_one_four : doubleOnesUnitPlacement 1 4 = 0 := by
  decide

/-- Row `1` of the left inverse of column `4` is `e_0` (decide site). -/
theorem doubleOnesUnitLeftInverse_four_row : ∀ x, doubleOnesUnitLeftInverse 4 1 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

theorem doubleOnesUnitLeftInverse_four_mulVec (v : Fin 6 → ZMod 2) :
    (doubleOnesUnitLeftInverse 4 *ᵥ v) 1 = v 0 := by
  simp only [Matrix.mulVec, dotProduct, doubleOnesUnitLeftInverse_four_row, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The renumbering of the rows that puts the exchanged row of the parent last. -/
def twoReplacedRowOrder : Equiv.Perm (Fin 5) where
  toFun i := (![0, 4, 1, 2, 3] : Fin 5 → Fin 5) i
  invFun i := (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- **A family off the alphabet**: the frame with labels `(some 0, none, some 1)` and the row
`replaceTwoAt 0 k v v'` is placed when `v_0 = 1`, `v_1 = v_4` and the column of `e_k` in the
placement of `(J - I, uJ_0, uJ_0, e, uJ_1)` accepts `v'`. -/
theorem twoReplacedFrame_placed_of_doubleOnesUnit {k : Fin 6} (hk : k ≠ 0)
    {v v' : Fin 6 → ZMod 2} (hv0 : v 0 = 1) (hv14 : v 1 = v 4)
    (hvo : ∑ x, edgeVec (some ((doubleOnesUnitPlacement 1).symm k))
      (doubleStarParent ((doubleOnesUnitPlacement 1).symm k)) x * v' x = 0)
    (hvl : (doubleOnesUnitLeftInverse ((doubleOnesUnitPlacement 1).symm k) *ᵥ v') 1 = 1) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoReplacedFrame ![some 0, none, some 1] 0 k v v') σ) := by
  have hvo4 : ∑ x, edgeVec (some 4) (doubleStarParent 4) x * v x = 0 := by
    change ∑ x, edgeVec (some 4) (some 1) x * v x = 0
    rw [sum_edgeVec_some_mul, hv14]
    exact CharTwo.add_self_eq_zero _
  have hvl4 : (doubleOnesUnitLeftInverse 4 *ᵥ v) 1 = 1 := by
    rw [doubleOnesUnitLeftInverse_four_mulVec, hv0]
  have hpl := linearIndependent_columnNormal_of_forest_exchange_two _ _ doubleStarParent
    doubleStarDepth doubleStarParent_depth 1 doubleOnesUnitLeftInverse
    doubleOnesUnitLeftInverse_spec (fun i c => doubleOnesUnit_orth i c) 1 4
    ((doubleOnesUnitPlacement 1).symm k) v v' hvo4 hvl4 hvo hvl
  have hR : Function.update (Function.update (doubleOnesUnitFrame 1) (doubleOnesUnitPlacement 1 4)
      v) (doubleOnesUnitPlacement 1 ((doubleOnesUnitPlacement 1).symm k)) v' =
      replaceTwoAt 0 k v v' := by
    rw [doubleOnesUnitPlacement_one_four, Equiv.apply_symm_apply]
    exact replaceTwoAt_eq_update hk v v'
  have hA : Function.update doubleOnesUnitFrame 1 (replaceTwoAt 0 k v v') =
      fun i => twoReplacedFrame ![some 0, none, some 1] 0 k v v' (twoReplacedRowOrder i) := by
    funext i
    by_cases hi : i = 1
    · rw [hi, Function.update_self]
      rfl
    · rw [Function.update_of_ne hi]
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · rfl
      · rfl
      · rfl
  rw [hR, hA] at hpl
  exact exists_columnNormal_of_perm_rows _ twoReplacedRowOrder ⟨_, hpl⟩

theorem complementBasis_relabel_apply (π : Equiv.Perm (Fin 6)) (t j : Fin 6) :
    complementBasis (π t) j = complementBasis t (π.symm j) := by
  simp only [complementBasis, Equiv.symm_apply_eq]

theorem alphabetBasis_relabel_apply (π : Equiv.Perm (Fin 6)) (o : Option (Fin 6)) (t j : Fin 6) :
    alphabetBasis (o.map π) (π t) j = alphabetBasis o t (π.symm j) := by
  have h := congrFun (congrFun (relabelRow_alphabetBasis π o) (π t)) j
  simp only [relabelRow, Equiv.symm_apply_apply] at h
  exact h.symm

/-- The row with two replaced coordinate vectors moves along a permutation of the coordinates. -/
theorem replaceTwoAt_relabel_apply (π : Equiv.Perm (Fin 6)) (s s' : Fin 6)
    (v v' : Fin 6 → ZMod 2) (t j : Fin 6) :
    replaceTwoAt (π s) (π s') v v' (π t) j =
      replaceTwoAt s s' (fun x => v (π x)) (fun x => v' (π x)) t (π.symm j) := by
  unfold replaceTwoAt
  by_cases h1 : t = s
  · subst h1
    rw [if_pos rfl, if_pos rfl]
    exact (congrArg v (Equiv.apply_symm_apply π j)).symm
  · by_cases h2 : t = s'
    · subst h2
      rw [if_neg (fun e => h1 (π.injective e)), if_pos rfl, if_neg h1, if_pos rfl]
      exact (congrArg v' (Equiv.apply_symm_apply π j)).symm
    · rw [if_neg (fun e => h1 (π.injective e)), if_neg (fun e => h2 (π.injective e)), if_neg h1,
        if_neg h2]
      simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- **The family moves along the coordinates**: for every permutation `π`, the frame with labels
`(some (π 0), none, some (π 1))` and the row `replaceTwoAt (π 0) (π k) v v'` is placed when
`v ∘ π` and `v' ∘ π` satisfy the conditions of `twoReplacedFrame_placed_of_doubleOnesUnit`. -/
theorem twoReplacedFrame_placed_of_relabel (π : Equiv.Perm (Fin 6)) {k : Fin 6} (hk : k ≠ 0)
    {v v' : Fin 6 → ZMod 2} (hv0 : v (π 0) = 1) (hv14 : v (π 1) = v (π 4))
    (hvo : ∑ x, edgeVec (some ((doubleOnesUnitPlacement 1).symm k))
      (doubleStarParent ((doubleOnesUnitPlacement 1).symm k)) x * v' (π x) = 0)
    (hvl : (doubleOnesUnitLeftInverse ((doubleOnesUnitPlacement 1).symm k) *ᵥ
      fun x => v' (π x)) 1 = 1) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoReplacedFrame ![some (π 0), none, some (π 1)] (π 0) (π k) v v') σ) := by
  refine exists_columnNormal_of_relabel
    (twoReplacedFrame ![some 0, none, some 1] 0 k (fun x => v (π x)) (fun x => v' (π x))) _ π
    (fun _ => π) (fun i t j => ?_)
    (twoReplacedFrame_placed_of_doubleOnesUnit (v := fun x => v (π x))
      (v' := fun x => v' (π x)) hk hv0 hv14 hvo hvl)
  fin_cases i
  · exact complementBasis_relabel_apply π t j
  · exact alphabetBasis_relabel_apply π (some 0) t j
  · exact alphabetBasis_relabel_apply π none t j
  · exact alphabetBasis_relabel_apply π (some 1) t j
  · exact replaceTwoAt_relabel_apply π 0 k v v' t j

/-- The member with `v = e_0 + e_2` and `v' = e_3 + e_5`. -/
def twoReplacedFixedFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  twoReplacedFrame ![some 0, none, some 1] 0 3 (Pi.single 0 1 + Pi.single 2 1)
    (Pi.single 3 1 + Pi.single 5 1)

/-- A left inverse of the replaced row of the fixed member. -/
def twoReplacedFixedLeftInverse : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 1]]

/-- The left inverse reads the identity off the replaced row (decide site). -/
theorem twoReplacedFixedLeftInverse_spec : ∀ i j : Fin 6,
    (twoReplacedFixedLeftInverse *ᵥ twoReplacedFixedFrame 4 i) j = if i = j then 1 else 0 := by
  decide

/-- The five rows of the fixed member are pairwise distinct as sets (decide site). -/
theorem twoReplacedFixedFrame_rows_ne : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', twoReplacedFixedFrame i k ≠ twoReplacedFixedFrame j k' := by
  decide

theorem remainderSix_twoReplacedFixedFrame : RemainderSix twoReplacedFixedFrame := by
  refine ⟨fun i => ?_, fun P hP π => not_blockTriangular_of_complementPair _ 2 0 rfl rfl P hP π,
    fun e P hP π => not_graded_of_complementPair _ 2 0 rfl rfl e P hP π, fun e b π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact linearIndependent_alphabetBasis (some 0)
    · exact linearIndependent_alphabetBasis none
    · exact linearIndependent_alphabetBasis (some 1)
    · exact linearIndependent_of_leftInverse _ twoReplacedFixedLeftInverse
        twoReplacedFixedLeftInverse_spec
  · have hc : 1 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hc
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _ (twoReplacedFixedFrame_rows_ne j1 j2 h12) b π
      (h j1 (hout j1 h1)) (h j2 (hout j2 h2))

/-- **A member of the family off the alphabet**: `v = e_0 + e_2` and `v' = e_3 + e_5` are no
alphabet vectors, and the frame lies in the remainder of `R2' 5`, has five pairwise
distinct rows and is placed (decide sites: the fixed vectors against the alphabet, the conditions
of the fixed column `0`). -/
theorem twoReplacedFixedFrame_mem_remainder_placed :
    (∀ o, (Pi.single 0 1 + Pi.single 2 1 : Fin 6 → ZMod 2) ≠ unitOrOnes o) ∧
      (∀ o, (Pi.single 3 1 + Pi.single 5 1 : Fin 6 → ZMod 2) ≠ unitOrOnes o) ∧
      RemainderSix twoReplacedFixedFrame ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', twoReplacedFixedFrame i k ≠ twoReplacedFixedFrame j k') ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal twoReplacedFixedFrame σ) :=
  ⟨by decide, by decide, remainderSix_twoReplacedFixedFrame, twoReplacedFixedFrame_rows_ne,
    twoReplacedFrame_placed_of_doubleOnesUnit (by decide) (by decide) (by decide) (by decide)
      (by decide)⟩

end RotaBinary
