import RotaBinary.TransvectionWindowChain
import RotaBinary.ComplementUnitFrame

/-!
# Window partners: a chain survives a sum inside one window

A **chain witness** (`ChainWitness`) is the data of `CodimTwoChain`: an invertible `Φ` and orders
`σ0` with every companion column independent and inside the window of `Φ`.

**Window-partner law** (`ChainWitness.add_partner`). If the companion rows `j ≠ j'` put the
vectors `u` and `w` into one window `c0`, the frame with `u` replaced by `u + w` in row `j`
has the same chain witness: `u + w` lies in the window, and column `c0` changes by an
elementary operation (`linearIndependent_add_partner`).

Over `𝔽₂` with `u = e_s` and `w = J - e_s` the sum is `J`: a chain whose window holds `e_s` beside
the complement vector `J - e_s` stays a chain when `e_s` is replaced by `J` in its row. The chain of
`(e, e, J - I, T)` with the forms `transvectionForm` holds `e_4` beside `J - e_4` in window `2`
and `e_5` beside `J - e_5` in window `3`. So the frame `(uJ_4, uJ_5, J - I, T, B)` has a chain
at row `4` for every basis `B` (`codimTwoChain_partnerTransvectionFrame`). With `B = e` the frame
has five pairwise distinct rows and one vector of weight two, `e_0 + e_1`, and lies in the
remainder of `R2' 5`; it lies outside the remainder after the chain law and is placed
(`partnerTransvectionFrame_mem_remainder_placed`).

**The neighbour of the placed member.** The member `(J - I, e, uJ_0, uJ_1, uJ_2)` of the remainder
after the chain law (`complementUnitFrame`) with its last row replaced by the transvection row,
`(J - I, e, uJ_0, uJ_1, T)` (`transvectionUnitFrame`), has five distinct rows and lies in the
remainder of `R2' 5`, but has a chain at row `3`, with the forms
`{0, 5}, {0, 1}, {0, 1, 2}, {2, 3}, {3, 4}, {4, 5}` (`transvectionUnitFrame_mem_remainder_placed`).

## decide sites

`transvectionChainOrder_partner` (four values of fixed permutations), `allOnesRowAt_self_apply`
(the fixed rows `uJ_s` at `s`, entry by entry), `partnerTransvectionFrame_rows_ne` (five fixed
rows); for `transvectionUnitFrame`: `transvectionUnitForm_mul_inv_apply` (one product of two fixed
matrices), the inverse laws of five fixed permutations, `transvectionUnit_kernel` (the fixed
companions against the fixed forms), `transvectionUnitLeftInverse_spec` (six fixed left inverses),
`transvectionUnitFrame_rows_ne` (five fixed rows).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Chain witness**: the data of a cyclic chain of codimension two at the row `i0`, with the
forms `Φ` and the orders `σ0` named. -/
def ChainWitness {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n)
    (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (σ0 : Fin n → Equiv.Perm (Fin (n + 1))) :
    Prop :=
  Φ.det ≠ 0 ∧
    (∀ c i, i ≠ i0 → (Φ *ᵥ A i (σ0 i c)) c = 0 ∧ (Φ *ᵥ A i (σ0 i c)) (c + 1) = 0) ∧
    ∀ c, LinearIndependent (ZMod 2) fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c)

theorem ChainWitness.codimTwoChain {n : ℕ} {A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2}
    {i0 : Fin n} {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    {σ0 : Fin n → Equiv.Perm (Fin (n + 1))} (h : ChainWitness A i0 Φ σ0) :
    CodimTwoChain A i0 :=
  ⟨Φ, σ0, h⟩

/-- **Elementary operation on a family**: adding the member `j'` to the member `j ≠ j'` keeps
linear independence. -/
theorem linearIndependent_add_partner {ι K V : Type*} [Finite ι] [DecidableEq ι] [Ring K]
    [AddCommGroup V] [Module K V] (f g : ι → V) {j j' : ι} (hjj : j ≠ j')
    (hg : ∀ i, g i = if i = j then f j + f j' else f i) (hf : LinearIndependent K f) :
    LinearIndependent K g := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  set d : ι → K := fun i => c i + if i = j' then c j else 0 with hd
  have h1 : ∀ i, c i • g i = c i • f i + if i = j then c j • f j' else 0 := by
    intro i
    rw [hg i]
    split_ifs with h
    · rw [h, smul_add]
    · rw [add_zero]
  have h2 : ∀ i, d i • f i = c i • f i + if i = j' then c j • f j' else 0 := by
    intro i
    simp only [hd]
    split_ifs with h
    · rw [h, add_smul]
    · rw [add_zero, add_zero]
  have hsum : ∑ i, d i • f i = 0 := by
    rw [← hc, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_congr rfl fun i _ => h1 i,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
  have hd0 := hf d hsum
  have hcj : c j = 0 := by
    have h := hd0 j
    simpa [hd, hjj] using h
  intro i
  by_cases hi : i = j'
  · have h := hd0 i
    simpa [hd, hi, hcj] using h
  · have h := hd0 i
    simpa [hd, hi] using h

/-- **Window-partner law**: if the companion rows `j ≠ j'` put their vectors into the window `c0`,
the frame with the vector of row `j` there replaced by the sum of the two has the same chain
witness. -/
theorem ChainWitness.add_partner {n : ℕ} {A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2}
    {i0 : Fin n} {Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    {σ0 : Fin n → Equiv.Perm (Fin (n + 1))} (h : ChainWitness A i0 Φ σ0) {j j' : Fin n}
    (hj : j ≠ i0) (hj' : j' ≠ i0) (hjj : j ≠ j') (c0 : Fin (n + 1))
    (hrow : ∀ i, i ≠ j → A' i = A i) (hother : ∀ k, k ≠ σ0 j c0 → A' j k = A j k)
    (hnew : A' j (σ0 j c0) = A j (σ0 j c0) + A j' (σ0 j' c0)) :
    ChainWitness A' i0 Φ σ0 := by
  obtain ⟨hΦ, hker, hind⟩ := h
  refine ⟨hΦ, fun c i hi => ?_, fun c => ?_⟩
  · by_cases hij : i = j
    · subst hij
      by_cases hc : c = c0
      · subst hc
        have h1 := hker c i hi
        have h2 := hker c j' hj'
        rw [hnew, Matrix.mulVec_add]
        exact ⟨by rw [Pi.add_apply, h1.1, h2.1, add_zero],
          by rw [Pi.add_apply, h1.2, h2.2, add_zero]⟩
      · rw [hother _ fun e => hc ((σ0 i).injective e)]
        exact hker c i hi
    · rw [hrow i hij]
      exact hker c i hi
  · by_cases hc : c = c0
    · subst hc
      refine linearIndependent_add_partner (fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c)) _
        (j := ⟨j, hj⟩) (j' := ⟨j', hj'⟩) (fun e => hjj (congrArg Subtype.val e)) (fun i => ?_)
        (hind c)
      by_cases hij : i = ⟨j, hj⟩
      · rw [if_pos hij, hij]
        exact hnew
      · rw [if_neg hij]
        have hij' : i.1 ≠ j := fun e => hij (Subtype.ext e)
        simp only [hrow _ hij']
    · have he : (fun i : {i // i ≠ i0} => A' i.1 (σ0 i.1 c)) = fun i => A i.1 (σ0 i.1 c) := by
        funext i
        by_cases hij : i.1 = j
        · rw [hij, hother _ fun e => hc ((σ0 j).injective e)]
        · rw [hrow _ hij]
      rw [he]
      exact hind c

/-- The orders of the chain of `(e, e, J - I, T)`: the four matchings, row `4` free. -/
def transvectionChainOrder : Fin 5 → Equiv.Perm (Fin 6) :=
  ![transvectionMatching 0, transvectionMatching 1, transvectionMatching 2,
    transvectionMatching 3, 1]

/-- The frame `(e, e, J - I, T, B)`. -/
def coordTransvectionFrame (B : Fin 6 → Fin 6 → ZMod 2) : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![fun t => Pi.single t 1, fun t => Pi.single t 1, complementBasis, transvectionRow, B]

/-- The chain of `(e, e, J - I, T)` with its forms and orders named. -/
theorem chainWitness_coordTransvectionFrame (B : Fin 6 → Fin 6 → ZMod 2) :
    ChainWitness (coordTransvectionFrame B) 4 transvectionForm transvectionChainOrder := by
  refine ⟨transvectionForm_det, fun c i hi => ?_, fun c => ?_⟩
  · have hk := transvectionMatching_kernel c
    unfold doubleZero at hk
    fin_cases i
    · exact hk.1
    · exact hk.2.1
    · exact hk.2.2.1
    · exact hk.2.2.2
    · exact absurd rfl hi
  · rw [← linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))]
    convert transvectionColumn_indep c using 1
    funext j
    fin_cases j <;> rfl

/-- Four values of the orders: `e_4` and `J - e_4` in window `2`, `e_5` and `J - e_5` in
window `3` (decide site). -/
theorem transvectionChainOrder_partner :
    transvectionChainOrder 0 2 = 4 ∧ transvectionChainOrder 2 2 = 4 ∧
      transvectionChainOrder 1 3 = 5 ∧ transvectionChainOrder 2 3 = 5 := by
  decide

/-- The vector `J` of the row `uJ_s` is `e_s + (J - e_s)`, entry by entry (decide site). -/
theorem allOnesRowAt_self_apply : ∀ s d : Fin 6,
    allOnesRowAt s s d = ((Pi.single s 1 : Fin 6 → ZMod 2) + complementBasis s) d := by
  decide

theorem allOnesRowAt_self_eq (s : Fin 6) :
    allOnesRowAt s s = (Pi.single s 1 : Fin 6 → ZMod 2) + complementBasis s :=
  funext (allOnesRowAt_self_apply s)

/-- The frame `(uJ_4, e, J - I, T, B)`. -/
def halfPartnerTransvectionFrame (B : Fin 6 → Fin 6 → ZMod 2) :
    Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis, transvectionRow, B]

/-- The frame `(uJ_4, uJ_5, J - I, T, B)`. -/
def partnerTransvectionFrame (B : Fin 6 → Fin 6 → ZMod 2) : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![allOnesRowAt 4, allOnesRowAt 5, complementBasis, transvectionRow, B]

theorem chainWitness_halfPartnerTransvectionFrame (B : Fin 6 → Fin 6 → ZMod 2) :
    ChainWitness (halfPartnerTransvectionFrame B) 4 transvectionForm transvectionChainOrder := by
  obtain ⟨h02, h22, -, -⟩ := transvectionChainOrder_partner
  refine (chainWitness_coordTransvectionFrame B).add_partner (j := 0) (j' := 2) (by decide)
    (by decide) (by decide) 2 (fun i hi => ?_) (fun k hk => ?_) ?_
  · fin_cases i
    · exact absurd rfl hi
    all_goals rfl
  · rw [h02] at hk
    exact allOnesRowAt_of_ne hk
  · change allOnesRowAt 4 (transvectionChainOrder 0 2) =
      Pi.single (transvectionChainOrder 0 2) 1 + complementBasis (transvectionChainOrder 2 2)
    rw [h02, h22]
    exact allOnesRowAt_self_eq 4

theorem chainWitness_partnerTransvectionFrame (B : Fin 6 → Fin 6 → ZMod 2) :
    ChainWitness (partnerTransvectionFrame B) 4 transvectionForm transvectionChainOrder := by
  obtain ⟨-, -, h13, h23⟩ := transvectionChainOrder_partner
  refine (chainWitness_halfPartnerTransvectionFrame B).add_partner (j := 1) (j' := 2)
    (by decide) (by decide) (by decide) 3 (fun i hi => ?_) (fun k hk => ?_) ?_
  · fin_cases i
    · rfl
    · exact absurd rfl hi
    all_goals rfl
  · rw [h13] at hk
    exact allOnesRowAt_of_ne hk
  · change allOnesRowAt 5 (transvectionChainOrder 1 3) =
      Pi.single (transvectionChainOrder 1 3) 1 + complementBasis (transvectionChainOrder 2 3)
    rw [h13, h23]
    exact allOnesRowAt_self_eq 5

/-- **Window partners give a chain**: the frame `(uJ_4, uJ_5, J - I, T, B)` has a chain at row `4`
for every row `4`. -/
theorem codimTwoChain_partnerTransvectionFrame (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (partnerTransvectionFrame B) 4 :=
  (chainWitness_partnerTransvectionFrame B).codimTwoChain

/-- The five rows `uJ_4, uJ_5, J - I, T, e` are pairwise distinct as sets (decide site). -/
theorem partnerTransvectionFrame_rows_ne : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', partnerTransvectionFrame (fun t => Pi.single t 1) i k ≠
      partnerTransvectionFrame (fun t => Pi.single t 1) j k' := by
  decide

/-- The frame `(uJ_4, uJ_5, J - I, T, e)` lies in the remainder of `R2' 5`: it has the
rows `e` and `J - I` and five pairwise distinct rows. -/
theorem remainderSix_partnerTransvectionFrame :
    RemainderSix (partnerTransvectionFrame fun t => Pi.single t 1) := by
  have hT : LinearIndependent (ZMod 2) transvectionRow := by
    have h := transvectionFrame_indep 4
    rwa [doubleComplementFrame_four] at h
  refine ⟨fun i => ?_, fun P hP π => not_blockTriangular_of_complementPair _ 4 2 rfl rfl P hP π,
    fun e P hP π => not_graded_of_complementPair _ 4 2 rfl rfl e P hP π, fun e b π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_allOnesRowAt 4
    · exact linearIndependent_allOnesRowAt 5
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact hT
    · exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)
  · have hc : 1 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hc
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _ (partnerTransvectionFrame_rows_ne j1 j2 h12) b π
      (h j1 (hout j1 h1)) (h j2 (hout j2 h2))

/-- **A member of the remainder with five distinct rows and one vector of weight two, outside the
remainder after the chain law, placed**: the frame `(uJ_4, uJ_5, J - I, T, e)`. -/
theorem partnerTransvectionFrame_mem_remainder_placed :
    RemainderSix (partnerTransvectionFrame fun t => Pi.single t 1) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', partnerTransvectionFrame (fun t => Pi.single t 1) i k ≠
        partnerTransvectionFrame (fun t => Pi.single t 1) j k') ∧
      ¬ ChainRemainderSix (partnerTransvectionFrame fun t => Pi.single t 1) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
        (columnNormal (partnerTransvectionFrame fun t => Pi.single t 1) σ) :=
  ⟨remainderSix_partnerTransvectionFrame, partnerTransvectionFrame_rows_ne,
    fun h => h.2 4 (codimTwoChain_partnerTransvectionFrame _),
    exists_columnNormal_of_codimTwoChain _ 4 (codimTwoChain_partnerTransvectionFrame _)
      (remainderSix_partnerTransvectionFrame.1 4)⟩


/-- The frame `(J - I, e, uJ_0, uJ_1, T)`: the member `(J - I, e, uJ_0, uJ_1, uJ_2)` of the
remainder after the chain law with its last row replaced by the transvection row. -/
def transvectionUnitFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, fun t => Pi.single t 1, allOnesRowAt 0, allOnesRowAt 1, transvectionRow]

/-- The forms of its chain at row `3`: rows `{0, 5}, {0, 1}, {0, 1, 2}, {2, 3}, {3, 4}, {4, 5}`. -/
def transvectionUnitForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1]]

/-- The inverse of the forms. -/
def transvectionUnitFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1, 1], ![1, 0, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 0],
    ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem transvectionUnitForm_mul_inv_apply : ∀ i j : Fin 6,
    (transvectionUnitForm * transvectionUnitFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem transvectionUnitForm_det : transvectionUnitForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact transvectionUnitForm_mul_inv_apply i j)

/-- The orders of the chain: row `i` puts its vector `transvectionUnitOrder i c` into window
`c`; row `3` is free. -/
def transvectionUnitOrder (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![4, 2, 1, 5, 0, 3], ![3, 4, 5, 0, 1, 2], ![2, 3, 4, 5, 0, 1],
    ![0, 1, 2, 3, 4, 5], ![4, 5, 0, 1, 2, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![4, 2, 1, 5, 0, 3], ![3, 4, 5, 0, 1, 2], ![4, 5, 0, 1, 2, 3],
    ![0, 1, 2, 3, 4, 5], ![2, 3, 4, 5, 0, 1]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector lies in its window (decide site). -/
theorem transvectionUnit_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 3 →
    (transvectionUnitForm *ᵥ transvectionUnitFrame i (transvectionUnitOrder i c)) c = 0 ∧
      (transvectionUnitForm *ᵥ transvectionUnitFrame i (transvectionUnitOrder i c)) (c + 1) =
        0 := by
  decide

/-- A left inverse of the companions of window `c`, rows `0, 1, 2, 4` in this order. -/
def transvectionUnitLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]],
    ![![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 0], ![1, 0, 0, 1, 0, 0]],
    ![![0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0]],
    ![![1, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]],
    ![![1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of window `c` (decide site). -/
theorem transvectionUnitLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (transvectionUnitLeftInverse c *ᵥ transvectionUnitFrame ((3 : Fin 5).succAbove j)
      (transvectionUnitOrder ((3 : Fin 5).succAbove j) c)) i = if j = i then 1 else 0 := by
  decide

theorem transvectionUnit_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 3} =>
      transvectionUnitFrame i.1 (transvectionUnitOrder i.1 c) := by
  rw [← linearIndependent_equiv (finSuccAboveEquiv (3 : Fin 5))]
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (transvectionUnitLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, finSuccAboveEquiv_apply]
  rw [Matrix.one_apply]
  exact transvectionUnitLeftInverse_spec c j i

/-- **The neighbour of the placed member has a chain** at row `3`; its window `4` holds `J - e_0`
beside `J`. -/
theorem chainWitness_transvectionUnitFrame :
    ChainWitness transvectionUnitFrame 3 transvectionUnitForm transvectionUnitOrder :=
  ⟨transvectionUnitForm_det, transvectionUnit_kernel, transvectionUnit_column_indep⟩

/-- The five rows `J - I, e, uJ_0, uJ_1, T` are pairwise distinct as sets (decide site). -/
theorem transvectionUnitFrame_rows_ne : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', transvectionUnitFrame i k ≠ transvectionUnitFrame j k' := by
  decide

theorem remainderSix_transvectionUnitFrame : RemainderSix transvectionUnitFrame := by
  have hT : LinearIndependent (ZMod 2) transvectionRow := by
    have h := transvectionFrame_indep 4
    rwa [doubleComplementFrame_four] at h
  refine ⟨fun i => ?_, fun P hP π => not_blockTriangular_of_complementPair _ 1 0 rfl rfl P hP π,
    fun e P hP π => not_graded_of_complementPair _ 1 0 rfl rfl e P hP π, fun e b π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)
    · exact linearIndependent_allOnesRowAt 0
    · exact linearIndependent_allOnesRowAt 1
    · exact hT
  · have hc : 1 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hc
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _ (transvectionUnitFrame_rows_ne j1 j2 h12) b π
      (h j1 (hout j1 h1)) (h j2 (hout j2 h2))

/-- **One row off the alphabet leaves the remainder after the chain law**: the frame
`(J - I, e, uJ_0, uJ_1, T)` has five distinct rows, lies in the remainder of `R2' 5`
, has a chain at row `3`, and is placed. -/
theorem transvectionUnitFrame_mem_remainder_placed :
    RemainderSix transvectionUnitFrame ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', transvectionUnitFrame i k ≠ transvectionUnitFrame j k') ∧
      ¬ ChainRemainderSix transvectionUnitFrame ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
        (columnNormal transvectionUnitFrame σ) :=
  ⟨remainderSix_transvectionUnitFrame, transvectionUnitFrame_rows_ne,
    fun h => h.2 3 chainWitness_transvectionUnitFrame.codimTwoChain,
    exists_columnNormal_of_codimTwoChain _ 3 chainWitness_transvectionUnitFrame.codimTwoChain
      (remainderSix_transvectionUnitFrame.1 3)⟩

end RotaBinary
