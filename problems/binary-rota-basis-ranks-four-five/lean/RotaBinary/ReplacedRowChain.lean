import RotaBinary.TransvectionAlphabetChain
import RotaBinary.OnesExchangeCover

/-!
# One replaced coordinate vector of weight three to five beside three alphabet rows

The row `replaceAt s v` is the coordinate basis with `e_s` replaced by `v`; it is a basis when
`v s = 1` (`linearIndependent_replaceAt`). With `v = e_s + e_b` it is the transvection row
`transvectionAt s b`, with `v = J` the alphabet row `uJ_s`. The frame `replacedRowFrame b s v` is
`(J - I, B_(b 0), B_(b 1), B_(b 2), replaceAt s v)` with `B_none = e`, `B_(some x) = uJ_x`.
Every vector `v` with `v s = 1` of weight three, four or five is `e_s + e_t + e_u`, `J + e_t + e_u`
or `J + e_t` with `s, t, u` distinct.

**Cover law.** Three distinct labels hold at most one label `some s`, so two of them avoid it
(`exists_pair_ne_label`). Relative to `(s, v)` such a label is `none`, inside (`some x`,
`v x = 1`) or outside (`some x`, `v x = 0`). For each class of the pair one fixed frame
`(B_o1, B_o2, J - I, replaceAt 0 v0, e)` has a chain at its row `4`; a permutation of the
coordinates and a renumbering of the rows carry it to the frame
(`codimTwoChain_replacedRowFrame_of_pair`), the third label row being free.

**Representatives.** Ten come from the chain of `(e, e, J - I, T)` with the forms
`transvectionForm`: its window `0` holds `e_3`, `e_4` and `J - e_0` beside `e_0 + e_1`, and the
window-partner law adds them to `e_0 + e_1` (`ChainWitness.add_replaceAt`). Four are new fixed
certificates; their forms are a cyclic sequence of pairs with one entry added, the equality case of
the count of window zeros and form weights.

So every frame of the class with `|v| = 3, 4, 5` has a chain, lies in the remainder of `R2' 5`
with five pairwise distinct rows, lies outside the remainder after the chain law and is
placed (`replacedRowFrame_three_mem_remainder_placed` and its analogues for four and five).

## decide sites

The inverse laws of fixed permutations, four products of fixed form matrices with their inverses,
the fixed companions against the fixed forms (`*_kernel`), the fixed left inverses
(`*LeftInverse_spec`), the order values and partner vectors of the window `0` of the chain of
`(e, e, J - I, T)`, sums of fixed vectors of `(ZMod 2)^6`, injectivity of fixed tuples.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The coordinate basis with `e_s` replaced by `v`. -/
def replaceAt (s : Fin 6) (v : Fin 6 → ZMod 2) (k : Fin 6) : Fin 6 → ZMod 2 :=
  if k = s then v else Pi.single k 1

theorem transvectionAt_eq_replaceAt (a b : Fin 6) :
    transvectionAt a b = replaceAt a (Pi.single a 1 + Pi.single b 1) :=
  rfl

theorem replaceAt_self (s : Fin 6) (v : Fin 6 → ZMod 2) : replaceAt s v s = v := by
  rw [replaceAt, if_pos rfl]

theorem replaceAt_of_ne {s k : Fin 6} (v : Fin 6 → ZMod 2) (hk : k ≠ s) :
    replaceAt s v k = Pi.single k 1 := by
  rw [replaceAt, if_neg hk]

/-- The replaced row moves along a permutation of the coordinates. -/
theorem relabelRow_replaceAt (π : Equiv.Perm (Fin 6)) (s : Fin 6) (v : Fin 6 → ZMod 2) :
    relabelRow π (replaceAt s v) = replaceAt (π s) fun j => v (π.symm j) := by
  funext k j
  simp only [relabelRow, replaceAt]
  by_cases hk : k = π s
  · have hk' : π.symm k = s := by rw [hk, Equiv.symm_apply_apply]
    rw [if_pos hk', if_pos hk]
  · have hk' : π.symm k ≠ s := fun e => hk (by rw [← e, Equiv.apply_symm_apply])
    rw [if_neg hk', if_neg hk]
    simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]

theorem single_symm_apply (π : Equiv.Perm (Fin 6)) (x j : Fin 6) :
    (Pi.single x 1 : Fin 6 → ZMod 2) (π.symm j) = (Pi.single (π x) 1 : Fin 6 → ZMod 2) j := by
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- **The replaced row is a basis** when the new vector has `1` at the place `s`. -/
theorem linearIndependent_replaceAt {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1) :
    LinearIndependent (ZMod 2) (replaceAt s v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ d, ∑ k, g k * replaceAt s v k d = 0 := by
    intro d
    have h := congrFun hg d
    simpa [Finset.sum_apply] using h
  have hs : g s = 0 := by
    have h := hcoord s
    rw [Finset.sum_eq_single s (fun k _ hk => by
      rw [replaceAt_of_ne v hk, Pi.single_eq_of_ne (Ne.symm hk), mul_zero])
      (fun h => absurd (Finset.mem_univ s) h), replaceAt_self, hv, mul_one] at h
    exact h
  intro k
  by_cases hk : k = s
  · rw [hk]
    exact hs
  · have h := hcoord k
    rw [Finset.sum_eq_single k (fun k' _ hk' => by
      by_cases hk's : k' = s
      · rw [hk's, hs, zero_mul]
      · rw [replaceAt_of_ne v hk's, Pi.single_eq_of_ne (Ne.symm hk'), mul_zero])
      (fun h => absurd (Finset.mem_univ k) h), replaceAt_of_ne v hk, Pi.single_eq_same,
      mul_one] at h
    exact h

/-- The frame `(J - I, B_(b 0), B_(b 1), B_(b 2), replaceAt s v)`. -/
def replacedRowFrame (b : Fin 3 → Option (Fin 6)) (s : Fin 6) (v : Fin 6 → ZMod 2) :
    Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, alphabetBasis (b 0), alphabetBasis (b 1), alphabetBasis (b 2),
    replaceAt s v]

theorem replacedRowFrame_labelRow (b : Fin 3 → Option (Fin 6)) (s : Fin 6)
    (v : Fin 6 → ZMod 2) (m : Fin 3) :
    replacedRowFrame b s v (transvectionLabelRow m) = alphabetBasis (b m) := by
  fin_cases m <;> rfl

theorem replacedRowFrame_eq_of_ne_four (b : Fin 3 → Option (Fin 6)) (s : Fin 6)
    (v : Fin 6 → ZMod 2) {i : Fin 5} (hi : i ≠ 4) :
    replacedRowFrame b s v i = transvectionAlphabetFrame b 0 1 i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hi

/-- **Transport of a chain with a free row.** If the rows `0, 1, 2, 3` of `G` are `B_o1`, `B_o2`,
`J - I` and `replaceAt 0 v0`, `π` carries `0` to `s` and `v0` to `v`, and two labels of
`b` are the images of `o1`, `o2`, then a chain of `G` at row `4` gives a chain of the frame. -/
theorem codimTwoChain_replacedRowFrame_of_pair (b : Fin 3 → Option (Fin 6)) (s : Fin 6)
    (v : Fin 6 → ZMod 2) (G : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (hG : CodimTwoChain G 4)
    (o1 o2 : Option (Fin 6)) (v0 : Fin 6 → ZMod 2) (hG0 : G 0 = alphabetBasis o1)
    (hG1 : G 1 = alphabetBasis o2) (hG2 : G 2 = complementBasis) (hG3 : G 3 = replaceAt 0 v0)
    (π : Equiv.Perm (Fin 6)) (hπ : π 0 = s) (hv : ∀ j, v0 (π.symm j) = v j) {j1 j2 : Fin 3}
    (hj : j1 ≠ j2) (h1 : b j1 = o1.map π) (h2 : b j2 = o2.map π) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s v) i0 := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 5), 1, 2, 3]
    ![transvectionLabelRow j1, transvectionLabelRow j2, 0, 4] (by decide)
    (vecFour_injective (transvectionLabelRow_injective.ne hj) (transvectionLabelRow_ne_zero j1)
      (transvectionLabelRow_ne_four j1) (transvectionLabelRow_ne_zero j2)
      (transvectionLabelRow_ne_four j2) (by decide))
  have hτ0 : τ 0 = transvectionLabelRow j1 := hτ 0
  have hτ1 : τ 1 = transvectionLabelRow j2 := hτ 1
  have hτ2 : τ 2 = 0 := hτ 2
  have hτ3 : τ 3 = 4 := hτ 3
  refine ⟨τ 4, codimTwoChain_of_relabelRow G _ 4 τ π (forall_ne_four_of_rows ?_ ?_ ?_ ?_) hG⟩
  · rw [hτ0, replacedRowFrame_labelRow, h1, hG0, relabelRow_alphabetBasis]
  · rw [hτ1, replacedRowFrame_labelRow, h2, hG1, relabelRow_alphabetBasis]
  · rw [hτ2, hG2]
    exact (relabelRow_complementBasis π).symm
  · rw [hτ3, hG3, relabelRow_replaceAt, hπ]
    exact congrArg (replaceAt s) (funext hv).symm

/-- **Window-partner law for the replaced row**: a vector `w` of a companion row in the window `c0`
of the replaced vector is added to it, and the chain survives. -/
theorem ChainWitness.add_replaceAt {r0 r1 r2 B : Fin 6 → Fin 6 → ZMod 2}
    {Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)} {σ0 : Fin 5 → Equiv.Perm (Fin 6)} {s c0 : Fin 6}
    {v : Fin 6 → ZMod 2} (h : ChainWitness ![r0, r1, r2, replaceAt s v, B] 4 Φ σ0)
    (hs : σ0 3 c0 = s) {j' : Fin 5} (hj3 : j' ≠ 3) (hj4 : j' ≠ 4) {w : Fin 6 → ZMod 2}
    (hw : ![r0, r1, r2, replaceAt s v, B] j' (σ0 j' c0) = w) :
    ChainWitness ![r0, r1, r2, replaceAt s (v + w), B] 4 Φ σ0 := by
  refine h.add_partner (j := 3) (by decide) hj4 (Ne.symm hj3) c0 (fun i hi => ?_)
    (fun k hk => ?_) ?_
  · fin_cases i
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi
    · rfl
  · rw [hs] at hk
    change replaceAt s (v + w) k = replaceAt s v k
    rw [replaceAt_of_ne _ hk, replaceAt_of_ne _ hk]
  · rw [hw]
    change replaceAt s (v + w) (σ0 3 c0) = replaceAt s v (σ0 3 c0) + w
    rw [hs, replaceAt_self, replaceAt_self]

/-- The chain of `(uJ_4, e, J - I, T, e)` with `T` written as a replaced row. -/
theorem chainWitness_halfPartner_replaceAt :
    ChainWitness ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_halfPartnerTransvectionFrame fun t => Pi.single t 1
  rw [halfPartnerTransvectionFrame, ← transvectionAt_zero_one] at h
  exact h

/-- The chain of `(uJ_4, uJ_5, J - I, T, e)` with `T` written as a replaced row. -/
theorem chainWitness_partner_replaceAt :
    ChainWitness ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_partnerTransvectionFrame fun t => Pi.single t 1
  rw [partnerTransvectionFrame, ← transvectionAt_zero_one] at h
  exact h

/-- The replaced vector sits in window `0` (decide site). -/
theorem transvectionChainOrder_three_zero : transvectionChainOrder 3 0 = 0 := by
  decide

/-- The partners in window `0`: `e_3` in row `0`, `e_4` in row `1`, `J - e_0` in row `2` (decide
sites). -/
theorem allOnesRowAt_four_window_zero :
    allOnesRowAt 4 (transvectionChainOrder 0 0) = Pi.single 3 1 := by
  funext d
  revert d
  decide

theorem single_window_zero :
    (fun t => (Pi.single t 1 : Fin 6 → ZMod 2)) (transvectionChainOrder 1 0) = Pi.single 4 1 := by
  funext d
  revert d
  decide

theorem allOnesRowAt_five_window_zero :
    allOnesRowAt 5 (transvectionChainOrder 1 0) = Pi.single 4 1 := by
  funext d
  revert d
  decide

theorem complementBasis_window_zero :
    complementBasis (transvectionChainOrder 2 0) = complementBasis (0 : Fin 6) := by
  decide

theorem sum_four_eq_inner_out :
    (Pi.single 0 1 + Pi.single 1 1 + Pi.single 3 1 + Pi.single 4 1 : Fin 6 → ZMod 2) =
      (fun _ => 1) + Pi.single 2 1 + Pi.single 5 1 := by
  funext d
  revert d
  decide

theorem sum_complement_eq_one :
    (Pi.single 0 1 + Pi.single 1 1 + complementBasis (0 : Fin 6) : Fin 6 → ZMod 2) =
      (fun _ => 1) + Pi.single 1 1 := by
  funext d
  revert d
  decide

theorem sum_complement_four :
    (Pi.single 0 1 + Pi.single 1 1 + complementBasis (0 : Fin 6) + Pi.single 4 1 :
      Fin 6 → ZMod 2) = (fun _ => 1) + Pi.single 1 1 + Pi.single 4 1 := by
  funext d
  revert d
  decide

theorem sum_complement_three :
    (Pi.single 0 1 + Pi.single 1 1 + complementBasis (0 : Fin 6) + Pi.single 3 1 :
      Fin 6 → ZMod 2) = (fun _ => 1) + Pi.single 1 1 + Pi.single 3 1 := by
  funext d
  revert d
  decide

/-- `(uJ_4, e, J - I, replaceAt 0 (e_0 + e_1 + e_3), e)`: one partner. -/
theorem chainWitness_half_three :
    ChainWitness ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + Pi.single 3 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder :=
  chainWitness_halfPartner_replaceAt.add_replaceAt transvectionChainOrder_three_zero
    (j' := 0) (by decide) (by decide) allOnesRowAt_four_window_zero

/-- `(uJ_4, e, J - I, replaceAt 0 (e_0 + e_1 + e_4), e)`: one partner. -/
theorem chainWitness_half_four :
    ChainWitness ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + Pi.single 4 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder :=
  chainWitness_halfPartner_replaceAt.add_replaceAt transvectionChainOrder_three_zero
    (j' := 1) (by decide) (by decide) single_window_zero

/-- `(uJ_4, e, J - I, replaceAt 0 (J + e_2 + e_5), e)`: two partners. -/
theorem chainWitness_half_inner_out :
    ChainWitness ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 ((fun _ => 1) + Pi.single 2 1 + Pi.single 5 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_half_three.add_replaceAt transvectionChainOrder_three_zero
    (j' := 1) (by decide) (by decide) single_window_zero
  rwa [sum_four_eq_inner_out] at h

theorem chainWitness_half_complement_raw :
    ChainWitness ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + complementBasis (0 : Fin 6)),
      fun t => Pi.single t 1] 4 transvectionForm transvectionChainOrder :=
  chainWitness_halfPartner_replaceAt.add_replaceAt transvectionChainOrder_three_zero
    (j' := 2) (by decide) (by decide) complementBasis_window_zero

/-- `(uJ_4, e, J - I, replaceAt 0 (J + e_1), e)`: the partner `J - e_0`. -/
theorem chainWitness_half_one :
    ChainWitness ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 ((fun _ => 1) + Pi.single 1 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_half_complement_raw
  rwa [sum_complement_eq_one] at h

/-- `(uJ_4, e, J - I, replaceAt 0 (J + e_1 + e_4), e)`: two partners. -/
theorem chainWitness_half_one_four :
    ChainWitness ![allOnesRowAt 4, fun t => Pi.single t 1, complementBasis,
      replaceAt 0 ((fun _ => 1) + Pi.single 1 1 + Pi.single 4 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_half_complement_raw.add_replaceAt transvectionChainOrder_three_zero
    (j' := 1) (by decide) (by decide) single_window_zero
  rwa [sum_complement_four] at h

/-- `(uJ_4, uJ_5, J - I, replaceAt 0 (e_0 + e_1 + e_3), e)`: one partner. -/
theorem chainWitness_partner_three :
    ChainWitness ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + Pi.single 3 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder :=
  chainWitness_partner_replaceAt.add_replaceAt transvectionChainOrder_three_zero
    (j' := 0) (by decide) (by decide) allOnesRowAt_four_window_zero

/-- `(uJ_4, uJ_5, J - I, replaceAt 0 (e_0 + e_1 + e_4), e)`: one partner. -/
theorem chainWitness_partner_four :
    ChainWitness ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + Pi.single 4 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder :=
  chainWitness_partner_replaceAt.add_replaceAt transvectionChainOrder_three_zero
    (j' := 1) (by decide) (by decide) allOnesRowAt_five_window_zero

/-- `(uJ_4, uJ_5, J - I, replaceAt 0 (J + e_2 + e_5), e)`: two partners. -/
theorem chainWitness_partner_inner_out :
    ChainWitness ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
      replaceAt 0 ((fun _ => 1) + Pi.single 2 1 + Pi.single 5 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_partner_three.add_replaceAt transvectionChainOrder_three_zero
    (j' := 1) (by decide) (by decide) allOnesRowAt_five_window_zero
  rwa [sum_four_eq_inner_out] at h

theorem chainWitness_partner_complement_raw :
    ChainWitness ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
      replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + complementBasis (0 : Fin 6)),
      fun t => Pi.single t 1] 4 transvectionForm transvectionChainOrder :=
  chainWitness_partner_replaceAt.add_replaceAt transvectionChainOrder_three_zero
    (j' := 2) (by decide) (by decide) complementBasis_window_zero

/-- `(uJ_4, uJ_5, J - I, replaceAt 0 (J + e_1), e)`: the partner `J - e_0`. -/
theorem chainWitness_partner_one :
    ChainWitness ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
      replaceAt 0 ((fun _ => 1) + Pi.single 1 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_partner_complement_raw
  rwa [sum_complement_eq_one] at h

/-- `(uJ_4, uJ_5, J - I, replaceAt 0 (J + e_1 + e_3), e)`: two partners. -/
theorem chainWitness_partner_one_three :
    ChainWitness ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
      replaceAt 0 ((fun _ => 1) + Pi.single 1 1 + Pi.single 3 1), fun t => Pi.single t 1] 4
      transvectionForm transvectionChainOrder := by
  have h := chainWitness_partner_complement_raw.add_replaceAt transvectionChainOrder_three_zero
    (j' := 0) (by decide) (by decide) allOnesRowAt_four_window_zero
  rwa [sum_complement_three] at h

/-! ### Four fixed certificates -/

/-- The frame `(uJ_1, uJ_2, J - I, replaceAt 0 (e_0 + e_1 + e_2), e)`. -/
def threeInnerFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![allOnesRowAt 1, allOnesRowAt 2, complementBasis,
    replaceAt 0 (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1), fun t => Pi.single t 1]

/-- The forms of its chain, rows {3, 4}, {0, 1, 3}, {0, 1}, {0, 2}, {2, 5}, {4, 5}. -/
def threeInnerForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 1, 1, 0],
    ![1, 1, 0, 1, 0, 0],
    ![1, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1],
    ![0, 0, 0, 0, 1, 1]]

/-- The inverse of the forms. -/
def threeInnerFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1, 1],
    ![1, 1, 0, 1, 1, 1],
    ![1, 1, 1, 0, 1, 1],
    ![0, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem threeInnerForm_mul_inv_apply : ∀ i j : Fin 6,
    (threeInnerForm * threeInnerFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem threeInnerForm_det : threeInnerForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact threeInnerForm_mul_inv_apply i j)

/-- The orders of the chain: row `i` puts its vector `threeInnerOrder i c` into window `c`; row
`4` is free. -/
def threeInnerOrder (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![2, 5, 4, 3, 1, 0], ![5, 4, 3, 1, 0, 2], ![0, 3, 5, 4, 1, 2],
    ![0, 2, 5, 4, 3, 1], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![5, 4, 0, 3, 2, 1], ![4, 3, 5, 2, 1, 0], ![0, 4, 5, 1, 3, 2],
    ![0, 5, 1, 4, 3, 2], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector lies in its window (decide site). -/
theorem threeInner_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 4 →
    (threeInnerForm *ᵥ threeInnerFrame i (threeInnerOrder i c)) c = 0 ∧
      (threeInnerForm *ᵥ threeInnerFrame i (threeInnerOrder i c)) (c + 1) = 0 := by
  decide

/-- A left inverse of the companions of window `c`, rows `0, 1, 2, 3` in this order. -/
def threeInnerLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 1, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0]],
    ![![1, 0, 0, 0, 1, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0]],
    ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0]],
    ![![1, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of window `c` (decide site). -/
theorem threeInnerLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (threeInnerLeftInverse c *ᵥ threeInnerFrame ((4 : Fin 5).succAbove j)
      (threeInnerOrder ((4 : Fin 5).succAbove j) c)) i = if j = i then 1 else 0 := by
  decide

theorem threeInner_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 4} =>
      threeInnerFrame i.1 (threeInnerOrder i.1 c) := by
  rw [← linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))]
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (threeInnerLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, finSuccAboveEquiv_apply]
  rw [Matrix.one_apply]
  exact threeInnerLeftInverse_spec c j i

/-- **The frame `(uJ_1, uJ_2, J - I, replaceAt 0 (e_0 + e_1 + e_2), e)` has a chain at row `4`.** -/
theorem chainWitness_threeInnerFrame :
    ChainWitness threeInnerFrame 4 threeInnerForm threeInnerOrder :=
  ⟨threeInnerForm_det, threeInner_kernel, threeInner_column_indep⟩

/-- The frame `(uJ_4, uJ_5, J - I, replaceAt 0 (J + e_4 + e_5), e)`. -/
def fourOuterFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![allOnesRowAt 4, allOnesRowAt 5, complementBasis,
    replaceAt 0 ((fun _ => 1) + Pi.single 4 1 + Pi.single 5 1), fun t => Pi.single t 1]

/-- The forms of its chain, rows {1, 2}, {0, 1, 4}, {0, 4}, {0, 3}, {3, 5}, {2, 5}. -/
def fourOuterForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 0],
    ![1, 1, 0, 0, 1, 0],
    ![1, 0, 0, 0, 1, 0],
    ![1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 0, 1]]

/-- The inverse of the forms. -/
def fourOuterFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1],
    ![1, 1, 0, 1, 1, 1],
    ![1, 1, 1, 0, 0, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem fourOuterForm_mul_inv_apply : ∀ i j : Fin 6,
    (fourOuterForm * fourOuterFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem fourOuterForm_det : fourOuterForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact fourOuterForm_mul_inv_apply i j)

/-- The orders of the chain: row `i` puts its vector `fourOuterOrder i c` into window `c`; row
`4` is free. -/
def fourOuterOrder (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![5, 3, 1, 2, 4, 0], ![3, 2, 5, 1, 0, 4], ![0, 1, 5, 2, 4, 3],
    ![0, 5, 2, 4, 1, 3], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![5, 2, 3, 1, 4, 0], ![4, 3, 1, 0, 5, 2], ![0, 1, 3, 5, 4, 2],
    ![0, 4, 2, 5, 3, 1], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector lies in its window (decide site). -/
theorem fourOuter_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 4 →
    (fourOuterForm *ᵥ fourOuterFrame i (fourOuterOrder i c)) c = 0 ∧
      (fourOuterForm *ᵥ fourOuterFrame i (fourOuterOrder i c)) (c + 1) = 0 := by
  decide

/-- A left inverse of the companions of window `c`, rows `0, 1, 2, 3` in this order. -/
def fourOuterLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 1, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1]],
    ![![1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 0]],
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of window `c` (decide site). -/
theorem fourOuterLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (fourOuterLeftInverse c *ᵥ fourOuterFrame ((4 : Fin 5).succAbove j)
      (fourOuterOrder ((4 : Fin 5).succAbove j) c)) i = if j = i then 1 else 0 := by
  decide

theorem fourOuter_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 4} =>
      fourOuterFrame i.1 (fourOuterOrder i.1 c) := by
  rw [← linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))]
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (fourOuterLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, finSuccAboveEquiv_apply]
  rw [Matrix.one_apply]
  exact fourOuterLeftInverse_spec c j i

/-- **The frame `(uJ_4, uJ_5, J - I, replaceAt 0 (J + e_4 + e_5), e)` has a chain at row `4`.** -/
theorem chainWitness_fourOuterFrame :
    ChainWitness fourOuterFrame 4 fourOuterForm fourOuterOrder :=
  ⟨fourOuterForm_det, fourOuter_kernel, fourOuter_column_indep⟩

/-- The frame `(e, uJ_5, J - I, replaceAt 0 (J + e_5), e)`. -/
def fiveUnitOuterFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![fun t => Pi.single t 1, allOnesRowAt 5, complementBasis,
    replaceAt 0 ((fun _ => 1) + Pi.single 5 1), fun t => Pi.single t 1]

/-- The forms of its chain, rows {1, 4}, {0, 1, 5}, {0, 5}, {0, 2}, {2, 3}, {3, 4}. -/
def fiveUnitOuterForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 1, 0],
    ![1, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 1],
    ![1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 1, 1, 0]]

/-- The inverse of the forms. -/
def fiveUnitOuterFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1],
    ![1, 1, 1, 0, 0, 1],
    ![1, 1, 1, 0, 0, 0],
    ![1, 1, 0, 1, 1, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem fiveUnitOuterForm_mul_inv_apply : ∀ i j : Fin 6,
    (fiveUnitOuterForm * fiveUnitOuterFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem fiveUnitOuterForm_det : fiveUnitOuterForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact fiveUnitOuterForm_mul_inv_apply i j)

/-- The orders of the chain: row `i` puts its vector `fiveUnitOuterOrder i c` into window `c`; row
`4` is free. -/
def fiveUnitOuterOrder (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![2, 3, 1, 4, 0, 5], ![3, 2, 4, 1, 5, 0], ![0, 1, 3, 4, 5, 2],
    ![0, 4, 3, 5, 1, 2], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![4, 2, 0, 1, 3, 5], ![5, 3, 1, 0, 2, 4], ![0, 1, 5, 2, 3, 4],
    ![0, 4, 5, 2, 1, 3], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector lies in its window (decide site). -/
theorem fiveUnitOuter_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 4 →
    (fiveUnitOuterForm *ᵥ fiveUnitOuterFrame i (fiveUnitOuterOrder i c)) c = 0 ∧
      (fiveUnitOuterForm *ᵥ fiveUnitOuterFrame i (fiveUnitOuterOrder i c)) (c + 1) = 0 := by
  decide

/-- A left inverse of the companions of window `c`, rows `0, 1, 2, 3` in this order. -/
def fiveUnitOuterLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0]],
    ![![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1]],
    ![![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1], ![0, 1, 1, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of window `c` (decide site). -/
theorem fiveUnitOuterLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (fiveUnitOuterLeftInverse c *ᵥ fiveUnitOuterFrame ((4 : Fin 5).succAbove j)
      (fiveUnitOuterOrder ((4 : Fin 5).succAbove j) c)) i = if j = i then 1 else 0 := by
  decide

theorem fiveUnitOuter_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 4} =>
      fiveUnitOuterFrame i.1 (fiveUnitOuterOrder i.1 c) := by
  rw [← linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))]
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (fiveUnitOuterLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, finSuccAboveEquiv_apply]
  rw [Matrix.one_apply]
  exact fiveUnitOuterLeftInverse_spec c j i

/-- **The frame `(e, uJ_5, J - I, replaceAt 0 (J + e_5), e)` has a chain at row `4`.** -/
theorem chainWitness_fiveUnitOuterFrame :
    ChainWitness fiveUnitOuterFrame 4 fiveUnitOuterForm fiveUnitOuterOrder :=
  ⟨fiveUnitOuterForm_det, fiveUnitOuter_kernel, fiveUnitOuter_column_indep⟩

/-- The frame `(uJ_1, uJ_5, J - I, replaceAt 0 (J + e_5), e)`. -/
def fiveInnerOuterFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![allOnesRowAt 1, allOnesRowAt 5, complementBasis,
    replaceAt 0 ((fun _ => 1) + Pi.single 5 1), fun t => Pi.single t 1]

/-- The forms of its chain, rows {0, 2}, {1, 2, 5}, {1, 5}, {1, 3}, {3, 4}, {0, 4}. -/
def fiveInnerOuterForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1],
    ![0, 1, 0, 0, 0, 1],
    ![0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 1, 1, 0],
    ![1, 0, 0, 0, 1, 0]]

/-- The inverse of the forms. -/
def fiveInnerOuterFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0, 0],
    ![1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1],
    ![1, 1, 1, 0, 0, 1],
    ![1, 1, 0, 1, 1, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem fiveInnerOuterForm_mul_inv_apply : ∀ i j : Fin 6,
    (fiveInnerOuterForm * fiveInnerOuterFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem fiveInnerOuterForm_det : fiveInnerOuterForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact fiveInnerOuterForm_mul_inv_apply i j)

/-- The orders of the chain: row `i` puts its vector `fiveInnerOuterOrder i c` into window `c`; row
`4` is free. -/
def fiveInnerOuterOrder (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![3, 0, 4, 1, 2, 5], ![4, 3, 0, 2, 5, 1], ![1, 2, 4, 0, 5, 3],
    ![0, 4, 2, 5, 1, 3], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![1, 3, 4, 0, 2, 5], ![2, 5, 3, 1, 0, 4], ![3, 0, 1, 5, 2, 4],
    ![0, 4, 2, 5, 1, 3], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector lies in its window (decide site). -/
theorem fiveInnerOuter_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 4 →
    (fiveInnerOuterForm *ᵥ fiveInnerOuterFrame i (fiveInnerOuterOrder i c)) c = 0 ∧
      (fiveInnerOuterForm *ᵥ fiveInnerOuterFrame i (fiveInnerOuterOrder i c)) (c + 1) = 0 := by
  decide

/-- A left inverse of the companions of window `c`, rows `0, 1, 2, 3` in this order. -/
def fiveInnerOuterLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]],
    ![![1, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1]],
    ![![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 1], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of window `c` (decide site). -/
theorem fiveInnerOuterLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (fiveInnerOuterLeftInverse c *ᵥ fiveInnerOuterFrame ((4 : Fin 5).succAbove j)
      (fiveInnerOuterOrder ((4 : Fin 5).succAbove j) c)) i = if j = i then 1 else 0 := by
  decide

theorem fiveInnerOuter_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 4} =>
      fiveInnerOuterFrame i.1 (fiveInnerOuterOrder i.1 c) := by
  rw [← linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))]
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (fiveInnerOuterLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, finSuccAboveEquiv_apply]
  rw [Matrix.one_apply]
  exact fiveInnerOuterLeftInverse_spec c j i

/-- **The frame `(uJ_1, uJ_5, J - I, replaceAt 0 (J + e_5), e)` has a chain at row `4`.** -/
theorem chainWitness_fiveInnerOuterFrame :
    ChainWitness fiveInnerOuterFrame 4 fiveInnerOuterForm fiveInnerOuterOrder :=
  ⟨fiveInnerOuterForm_det, fiveInnerOuter_kernel, fiveInnerOuter_column_indep⟩

/-! ### Class lemmas: one chain certificate per class of the two labels -/

section Classes

variable (b : Fin 3 → Option (Fin 6))

/-- `|v| = 3`, labels `some t` (inside `v`) and `none`. -/
theorem codimTwoChain_replacedRowFrame_three_inner_unit {s t u : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = some t)
    (h2 : b j2 = none) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      (Pi.single s 1 + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 4, 1] ![s, t, u]
    (by decide) (vecThree_injective hst hsu htu)
  have hπ0 : π 0 = s := hπ 0
  have hπ4 : π 4 = t := hπ 1
  have hπ1 : π 1 = u := hπ 2
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _ chainWitness_half_four.codimTwoChain
    (some 4) none (Pi.single 0 1 + Pi.single 1 1 + Pi.single 4 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ0, hπ4, hπ1]; ring) hj
    (h1.trans (congrArg some hπ4.symm)) h2

/-- `|v| = 3`, labels `some x` (outside `v`) and `none`. -/
theorem codimTwoChain_replacedRowFrame_three_outer_unit {s t u x : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) (hxs : x ≠ s) (hxt : x ≠ t) (hxu : x ≠ u) {j1 j2 : Fin 3}
    (hj : j1 ≠ j2) (h1 : b j1 = some x) (h2 : b j2 = none) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      (Pi.single s 1 + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 3, 4] ![s, t, u, x]
    (by decide) (vecFour_injective hst hsu hxs.symm htu hxt.symm hxu.symm)
  have hπ0 : π 0 = s := hπ 0
  have hπ1 : π 1 = t := hπ 1
  have hπ3 : π 3 = u := hπ 2
  have hπ4 : π 4 = x := hπ 3
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _ chainWitness_half_three.codimTwoChain
    (some 4) none (Pi.single 0 1 + Pi.single 1 1 + Pi.single 3 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ0, hπ1, hπ3]) hj
    (h1.trans (congrArg some hπ4.symm)) h2

/-- `|v| = 3`, labels `some t` and `some u`, both inside `v`. -/
theorem codimTwoChain_replacedRowFrame_three_inner_inner {s t u : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = some t)
    (h2 : b j2 = some u) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      (Pi.single s 1 + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 2] ![s, t, u]
    (by decide) (vecThree_injective hst hsu htu)
  have hπ0 : π 0 = s := hπ 0
  have hπ1 : π 1 = t := hπ 1
  have hπ2 : π 2 = u := hπ 2
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_threeInnerFrame.codimTwoChain (some 1) (some 2)
    (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ0, hπ1, hπ2]) hj
    (h1.trans (congrArg some hπ1.symm)) (h2.trans (congrArg some hπ2.symm))

/-- `|v| = 3`, labels `some t` (inside) and `some y` (outside). -/
theorem codimTwoChain_replacedRowFrame_three_inner_outer {s t u y : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) (hys : y ≠ s) (hyt : y ≠ t) (hyu : y ≠ u) {j1 j2 : Fin 3}
    (hj : j1 ≠ j2) (h1 : b j1 = some t) (h2 : b j2 = some y) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      (Pi.single s 1 + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 4, 1, 5] ![s, t, u, y]
    (by decide) (vecFour_injective hst hsu hys.symm htu hyt.symm hyu.symm)
  have hπ0 : π 0 = s := hπ 0
  have hπ4 : π 4 = t := hπ 1
  have hπ1 : π 1 = u := hπ 2
  have hπ5 : π 5 = y := hπ 3
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _ chainWitness_partner_four.codimTwoChain
    (some 4) (some 5) (Pi.single 0 1 + Pi.single 1 1 + Pi.single 4 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ0, hπ4, hπ1]; ring) hj
    (h1.trans (congrArg some hπ4.symm)) (h2.trans (congrArg some hπ5.symm))

/-- `|v| = 3`, labels `some x` and `some y`, both outside `v`. -/
theorem codimTwoChain_replacedRowFrame_three_outer_outer {s t u x y : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) (hxs : x ≠ s) (hxt : x ≠ t) (hxu : x ≠ u) (hys : y ≠ s)
    (hyt : y ≠ t) (hyu : y ≠ u) (hxy : x ≠ y) {j1 j2 : Fin 3} (hj : j1 ≠ j2)
    (h1 : b j1 = some x) (h2 : b j2 = some y) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      (Pi.single s 1 + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 3, 4, 5]
    ![s, t, u, x, y] (by decide)
    (vecFive_injective hst hsu hxs.symm hys.symm htu hxt.symm hyt.symm hxu.symm hyu.symm hxy)
  have hπ0 : π 0 = s := hπ 0
  have hπ1 : π 1 = t := hπ 1
  have hπ3 : π 3 = u := hπ 2
  have hπ4 : π 4 = x := hπ 3
  have hπ5 : π 5 = y := hπ 4
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _ chainWitness_partner_three.codimTwoChain
    (some 4) (some 5) (Pi.single 0 1 + Pi.single 1 1 + Pi.single 3 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ0, hπ1, hπ3]) hj
    (h1.trans (congrArg some hπ4.symm)) (h2.trans (congrArg some hπ5.symm))

/-- `|v| = 4`, labels `some x` (inside `v`) and `none`. -/
theorem codimTwoChain_replacedRowFrame_four_inner_unit {s t u x : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) (hxs : x ≠ s) (hxt : x ≠ t) (hxu : x ≠ u) {j1 j2 : Fin 3}
    (hj : j1 ≠ j2) (h1 : b j1 = some x) (h2 : b j2 = none) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      ((fun _ => 1) + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 2, 5, 4] ![s, t, u, x]
    (by decide) (vecFour_injective hst hsu hxs.symm htu hxt.symm hxu.symm)
  have hπ0 : π 0 = s := hπ 0
  have hπ2 : π 2 = t := hπ 1
  have hπ5 : π 5 = u := hπ 2
  have hπ4 : π 4 = x := hπ 3
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_half_inner_out.codimTwoChain (some 4) none
    ((fun _ => 1) + Pi.single 2 1 + Pi.single 5 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ2, hπ5]) hj
    (h1.trans (congrArg some hπ4.symm)) h2

/-- `|v| = 4`, labels `some t` (outside `v`) and `none`. -/
theorem codimTwoChain_replacedRowFrame_four_outer_unit {s t u : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = some t)
    (h2 : b j2 = none) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      ((fun _ => 1) + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 4, 1] ![s, t, u]
    (by decide) (vecThree_injective hst hsu htu)
  have hπ0 : π 0 = s := hπ 0
  have hπ4 : π 4 = t := hπ 1
  have hπ1 : π 1 = u := hπ 2
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_half_one_four.codimTwoChain (some 4) none
    ((fun _ => 1) + Pi.single 1 1 + Pi.single 4 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ4, hπ1]; ring) hj
    (h1.trans (congrArg some hπ4.symm)) h2

/-- `|v| = 4`, labels `some x` and `some y`, both inside `v`. -/
theorem codimTwoChain_replacedRowFrame_four_inner_inner {s t u x y : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) (hxs : x ≠ s) (hxt : x ≠ t) (hxu : x ≠ u) (hys : y ≠ s)
    (hyt : y ≠ t) (hyu : y ≠ u) (hxy : x ≠ y) {j1 j2 : Fin 3} (hj : j1 ≠ j2)
    (h1 : b j1 = some x) (h2 : b j2 = some y) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      ((fun _ => 1) + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 3, 4, 5]
    ![s, t, u, x, y] (by decide)
    (vecFive_injective hst hsu hxs.symm hys.symm htu hxt.symm hyt.symm hxu.symm hyu.symm hxy)
  have hπ0 : π 0 = s := hπ 0
  have hπ1 : π 1 = t := hπ 1
  have hπ3 : π 3 = u := hπ 2
  have hπ4 : π 4 = x := hπ 3
  have hπ5 : π 5 = y := hπ 4
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_partner_one_three.codimTwoChain (some 4) (some 5)
    ((fun _ => 1) + Pi.single 1 1 + Pi.single 3 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ1, hπ3]) hj
    (h1.trans (congrArg some hπ4.symm)) (h2.trans (congrArg some hπ5.symm))

/-- `|v| = 4`, labels `some x` (inside) and `some t` (outside). -/
theorem codimTwoChain_replacedRowFrame_four_inner_outer {s t u x : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) (hxs : x ≠ s) (hxt : x ≠ t) (hxu : x ≠ u) {j1 j2 : Fin 3}
    (hj : j1 ≠ j2) (h1 : b j1 = some x) (h2 : b j2 = some t) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      ((fun _ => 1) + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 5, 2, 4] ![s, t, u, x]
    (by decide) (vecFour_injective hst hsu hxs.symm htu hxt.symm hxu.symm)
  have hπ0 : π 0 = s := hπ 0
  have hπ5 : π 5 = t := hπ 1
  have hπ2 : π 2 = u := hπ 2
  have hπ4 : π 4 = x := hπ 3
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_partner_inner_out.codimTwoChain (some 4) (some 5)
    ((fun _ => 1) + Pi.single 2 1 + Pi.single 5 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ5, hπ2]; ring) hj
    (h1.trans (congrArg some hπ4.symm)) (h2.trans (congrArg some hπ5.symm))

/-- `|v| = 4`, labels `some t` and `some u`, both outside `v`. -/
theorem codimTwoChain_replacedRowFrame_four_outer_outer {s t u : Fin 6} (hst : s ≠ t)
    (hsu : s ≠ u) (htu : t ≠ u) {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = some t)
    (h2 : b j2 = some u) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      ((fun _ => 1) + Pi.single t 1 + Pi.single u 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 4, 5] ![s, t, u]
    (by decide) (vecThree_injective hst hsu htu)
  have hπ0 : π 0 = s := hπ 0
  have hπ4 : π 4 = t := hπ 1
  have hπ5 : π 5 = u := hπ 2
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_fourOuterFrame.codimTwoChain (some 4) (some 5)
    ((fun _ => 1) + Pi.single 4 1 + Pi.single 5 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ4, hπ5]) hj
    (h1.trans (congrArg some hπ4.symm)) (h2.trans (congrArg some hπ5.symm))

/-- `|v| = 5`, labels `some x` (inside `v`) and `none`. -/
theorem codimTwoChain_replacedRowFrame_five_inner_unit {s t x : Fin 6} (hst : s ≠ t)
    (hxs : x ≠ s) (hxt : x ≠ t) {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = some x)
    (h2 : b j2 = none) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s ((fun _ => 1) + Pi.single t 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 4] ![s, t, x]
    (by decide) (vecThree_injective hst hxs.symm hxt.symm)
  have hπ0 : π 0 = s := hπ 0
  have hπ1 : π 1 = t := hπ 1
  have hπ4 : π 4 = x := hπ 2
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _ chainWitness_half_one.codimTwoChain
    (some 4) none ((fun _ => 1) + Pi.single 1 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ1]) hj
    (h1.trans (congrArg some hπ4.symm)) h2

/-- `|v| = 5`, labels `none` and `some t` (outside `v`). -/
theorem codimTwoChain_replacedRowFrame_five_unit_outer {s t : Fin 6} (hst : s ≠ t)
    {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = none) (h2 : b j2 = some t) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s ((fun _ => 1) + Pi.single t 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 5] ![s, t]
    (by decide) (vecTwo_injective hst)
  have hπ0 : π 0 = s := hπ 0
  have hπ5 : π 5 = t := hπ 1
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_fiveUnitOuterFrame.codimTwoChain none (some 5)
    ((fun _ => 1) + Pi.single 5 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ5]) hj
    h1 (h2.trans (congrArg some hπ5.symm))

/-- `|v| = 5`, labels `some x` and `some y`, both inside `v`. -/
theorem codimTwoChain_replacedRowFrame_five_inner_inner {s t x y : Fin 6} (hst : s ≠ t)
    (hxs : x ≠ s) (hxt : x ≠ t) (hys : y ≠ s) (hyt : y ≠ t) (hxy : x ≠ y) {j1 j2 : Fin 3}
    (hj : j1 ≠ j2) (h1 : b j1 = some x) (h2 : b j2 = some y) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s ((fun _ => 1) + Pi.single t 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 4, 5] ![s, t, x, y]
    (by decide) (vecFour_injective hst hxs.symm hys.symm hxt.symm hyt.symm hxy)
  have hπ0 : π 0 = s := hπ 0
  have hπ1 : π 1 = t := hπ 1
  have hπ4 : π 4 = x := hπ 2
  have hπ5 : π 5 = y := hπ 3
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _ chainWitness_partner_one.codimTwoChain
    (some 4) (some 5) ((fun _ => 1) + Pi.single 1 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ1]) hj
    (h1.trans (congrArg some hπ4.symm)) (h2.trans (congrArg some hπ5.symm))

/-- `|v| = 5`, labels `some x` (inside) and `some t` (outside). -/
theorem codimTwoChain_replacedRowFrame_five_inner_outer {s t x : Fin 6} (hst : s ≠ t)
    (hxs : x ≠ s) (hxt : x ≠ t) {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = some x)
    (h2 : b j2 = some t) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s ((fun _ => 1) + Pi.single t 1)) i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 5, 1] ![s, t, x]
    (by decide) (vecThree_injective hst hxs.symm hxt.symm)
  have hπ0 : π 0 = s := hπ 0
  have hπ5 : π 5 = t := hπ 1
  have hπ1 : π 1 = x := hπ 2
  exact codimTwoChain_replacedRowFrame_of_pair b s _ _
    chainWitness_fiveInnerOuterFrame.codimTwoChain (some 1) (some 5)
    ((fun _ => 1) + Pi.single 5 1) rfl rfl rfl rfl π hπ0
    (fun j => by simp only [Pi.add_apply, single_symm_apply, hπ5]) hj
    (h1.trans (congrArg some hπ1.symm)) (h2.trans (congrArg some hπ5.symm))

end Classes

/-- **Cover law**: of three distinct labels two avoid any given label `some s`. -/
theorem exists_pair_ne_label {b : Fin 3 → Option (Fin 6)} (hb : Function.Injective b)
    (s : Fin 6) : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ b j1 ≠ some s ∧ b j2 ≠ some s := by
  by_cases h0 : b 0 = some s
  · refine ⟨1, 2, by decide, fun e => ?_, fun e => ?_⟩
    · exact absurd (hb (e.trans h0.symm)) (by decide)
    · exact absurd (hb (e.trans h0.symm)) (by decide)
  by_cases h1 : b 1 = some s
  · exact ⟨0, 2, by decide, h0, fun e => absurd (hb (e.trans h1.symm)) (by decide)⟩
  · exact ⟨0, 1, by decide, h0, h1⟩

/-- **Every frame with a replaced row of weight three beside three distinct alphabet rows has a
chain.** -/
theorem exists_codimTwoChain_replacedRowFrame_three (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s t u : Fin 6} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      (Pi.single s 1 + Pi.single t 1 + Pi.single u 1)) i0 := by
  have hswap : (Pi.single s 1 + Pi.single u 1 + Pi.single t 1 : Fin 6 → ZMod 2) =
      Pi.single s 1 + Pi.single t 1 + Pi.single u 1 := add_right_comm _ _ _
  obtain ⟨j1, j2, hj, h1s, h2s⟩ := exists_pair_ne_label hb s
  have hN : ∀ {j0 j' : Fin 3}, j0 ≠ j' → b j0 = none → b j' ≠ some s →
      ∃ i0, CodimTwoChain (replacedRowFrame b s
        (Pi.single s 1 + Pi.single t 1 + Pi.single u 1)) i0 := by
    intro j0 j' hj0 h0 h's
    rcases h' : b j' with _ | y
    · exact absurd (hb (h0.trans h'.symm)) hj0
    have hys : y ≠ s := fun e => h's (by rw [h', e])
    by_cases hyt : y = t
    · exact codimTwoChain_replacedRowFrame_three_inner_unit b hst hsu htu hj0.symm
        (by rw [h', hyt]) h0
    by_cases hyu : y = u
    · rw [← hswap]
      exact codimTwoChain_replacedRowFrame_three_inner_unit b hsu hst htu.symm hj0.symm
        (by rw [h', hyu]) h0
    exact codimTwoChain_replacedRowFrame_three_outer_unit b hst hsu htu hys hyt hyu hj0.symm h' h0
  rcases h1 : b j1 with _ | x
  · exact hN hj h1 h2s
  rcases h2 : b j2 with _ | y
  · exact hN hj.symm h2 h1s
  have hxs : x ≠ s := fun e => h1s (by rw [h1, e])
  have hys : y ≠ s := fun e => h2s (by rw [h2, e])
  have hxy : x ≠ y := fun e => hj (hb (by rw [h1, h2, e]))
  by_cases hxt : x = t
  · by_cases hyu : y = u
    · exact codimTwoChain_replacedRowFrame_three_inner_inner b hst hsu htu hj
        (by rw [h1, hxt]) (by rw [h2, hyu])
    · exact codimTwoChain_replacedRowFrame_three_inner_outer b hst hsu htu hys
        (fun e => hxy (hxt.trans e.symm)) hyu hj (by rw [h1, hxt]) h2
  by_cases hxu : x = u
  · by_cases hyt : y = t
    · exact codimTwoChain_replacedRowFrame_three_inner_inner b hst hsu htu hj.symm
        (by rw [h2, hyt]) (by rw [h1, hxu])
    · rw [← hswap]
      exact codimTwoChain_replacedRowFrame_three_inner_outer b hsu hst htu.symm hys
        (fun e => hxy (hxu.trans e.symm)) hyt hj (by rw [h1, hxu]) h2
  by_cases hyt : y = t
  · exact codimTwoChain_replacedRowFrame_three_inner_outer b hst hsu htu hxs hxt hxu hj.symm
      (by rw [h2, hyt]) h1
  by_cases hyu : y = u
  · rw [← hswap]
    exact codimTwoChain_replacedRowFrame_three_inner_outer b hsu hst htu.symm hxs hxu hxt
      hj.symm (by rw [h2, hyu]) h1
  exact codimTwoChain_replacedRowFrame_three_outer_outer b hst hsu htu hxs hxt hxu hys hyt hyu
    hxy hj h1 h2

/-- **Every frame with a replaced row of weight four beside three distinct alphabet rows has a
chain.** -/
theorem exists_codimTwoChain_replacedRowFrame_four (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s t u : Fin 6} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s
      ((fun _ => 1) + Pi.single t 1 + Pi.single u 1)) i0 := by
  have hswap : ((fun _ => 1) + Pi.single u 1 + Pi.single t 1 : Fin 6 → ZMod 2) =
      (fun _ => 1) + Pi.single t 1 + Pi.single u 1 := add_right_comm _ _ _
  obtain ⟨j1, j2, hj, h1s, h2s⟩ := exists_pair_ne_label hb s
  have hN : ∀ {j0 j' : Fin 3}, j0 ≠ j' → b j0 = none → b j' ≠ some s →
      ∃ i0, CodimTwoChain (replacedRowFrame b s
        ((fun _ => 1) + Pi.single t 1 + Pi.single u 1)) i0 := by
    intro j0 j' hj0 h0 h's
    rcases h' : b j' with _ | y
    · exact absurd (hb (h0.trans h'.symm)) hj0
    have hys : y ≠ s := fun e => h's (by rw [h', e])
    by_cases hyt : y = t
    · exact codimTwoChain_replacedRowFrame_four_outer_unit b hst hsu htu hj0.symm
        (by rw [h', hyt]) h0
    by_cases hyu : y = u
    · rw [← hswap]
      exact codimTwoChain_replacedRowFrame_four_outer_unit b hsu hst htu.symm hj0.symm
        (by rw [h', hyu]) h0
    exact codimTwoChain_replacedRowFrame_four_inner_unit b hst hsu htu hys hyt hyu hj0.symm h' h0
  rcases h1 : b j1 with _ | x
  · exact hN hj h1 h2s
  rcases h2 : b j2 with _ | y
  · exact hN hj.symm h2 h1s
  have hxs : x ≠ s := fun e => h1s (by rw [h1, e])
  have hys : y ≠ s := fun e => h2s (by rw [h2, e])
  have hxy : x ≠ y := fun e => hj (hb (by rw [h1, h2, e]))
  by_cases hxt : x = t
  · by_cases hyu : y = u
    · exact codimTwoChain_replacedRowFrame_four_outer_outer b hst hsu htu hj
        (by rw [h1, hxt]) (by rw [h2, hyu])
    · exact codimTwoChain_replacedRowFrame_four_inner_outer b hst hsu htu hys
        (fun e => hxy (hxt.trans e.symm)) hyu hj.symm h2 (by rw [h1, hxt])
  by_cases hxu : x = u
  · by_cases hyt : y = t
    · exact codimTwoChain_replacedRowFrame_four_outer_outer b hst hsu htu hj.symm
        (by rw [h2, hyt]) (by rw [h1, hxu])
    · rw [← hswap]
      exact codimTwoChain_replacedRowFrame_four_inner_outer b hsu hst htu.symm hys
        (fun e => hxy (hxu.trans e.symm)) hyt hj.symm h2 (by rw [h1, hxu])
  by_cases hyt : y = t
  · exact codimTwoChain_replacedRowFrame_four_inner_outer b hst hsu htu hxs hxt hxu hj h1
      (by rw [h2, hyt])
  by_cases hyu : y = u
  · rw [← hswap]
    exact codimTwoChain_replacedRowFrame_four_inner_outer b hsu hst htu.symm hxs hxu hxt hj h1
      (by rw [h2, hyu])
  exact codimTwoChain_replacedRowFrame_four_inner_inner b hst hsu htu hxs hxt hxu hys hyt hyu
    hxy hj h1 h2

/-- **Every frame with a replaced row of weight five beside three distinct alphabet rows has a
chain.** -/
theorem exists_codimTwoChain_replacedRowFrame_five (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s t : Fin 6} (hst : s ≠ t) :
    ∃ i0, CodimTwoChain (replacedRowFrame b s ((fun _ => 1) + Pi.single t 1)) i0 := by
  obtain ⟨j1, j2, hj, h1s, h2s⟩ := exists_pair_ne_label hb s
  have hN : ∀ {j0 j' : Fin 3}, j0 ≠ j' → b j0 = none → b j' ≠ some s →
      ∃ i0, CodimTwoChain (replacedRowFrame b s ((fun _ => 1) + Pi.single t 1)) i0 := by
    intro j0 j' hj0 h0 h's
    rcases h' : b j' with _ | y
    · exact absurd (hb (h0.trans h'.symm)) hj0
    have hys : y ≠ s := fun e => h's (by rw [h', e])
    by_cases hyt : y = t
    · exact codimTwoChain_replacedRowFrame_five_unit_outer b hst hj0 h0 (by rw [h', hyt])
    exact codimTwoChain_replacedRowFrame_five_inner_unit b hst hys hyt hj0.symm h' h0
  rcases h1 : b j1 with _ | x
  · exact hN hj h1 h2s
  rcases h2 : b j2 with _ | y
  · exact hN hj.symm h2 h1s
  have hxs : x ≠ s := fun e => h1s (by rw [h1, e])
  have hys : y ≠ s := fun e => h2s (by rw [h2, e])
  have hxy : x ≠ y := fun e => hj (hb (by rw [h1, h2, e]))
  by_cases hxt : x = t
  · exact codimTwoChain_replacedRowFrame_five_inner_outer b hst hys
      (fun e => hxy (hxt.trans e.symm)) hj.symm h2 (by rw [h1, hxt])
  by_cases hyt : y = t
  · exact codimTwoChain_replacedRowFrame_five_inner_outer b hst hxs hxt hj h1 (by rw [h2, hyt])
  exact codimTwoChain_replacedRowFrame_five_inner_inner b hst hxs hxt hys hyt hxy hj h1 h2

/-! ### Membership: remainder, distinct rows, placement -/

theorem replacedRowFrame_rows_ne_of_ne_four (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) (s : Fin 6) (v : Fin 6 → ZMod 2) :
    ∀ i j : Fin 5, i ≠ j → i ≠ 4 → j ≠ 4 →
      ∃ k, ∀ k', replacedRowFrame b s v i k ≠ replacedRowFrame b s v j k' := by
  intro i j hij hi hj
  rw [replacedRowFrame_eq_of_ne_four b s v hi, replacedRowFrame_eq_of_ne_four b s v hj]
  exact transvectionAlphabetFrame_rows_ne_of_ne_four b hb 0 1 i j hij hi hj

/-- A coordinate vector is no vector of `J - I`. -/
theorem single_ne_complementBasis (k k' : Fin 6) :
    (Pi.single k 1 : Fin 6 → ZMod 2) ≠ complementBasis k' := fun h =>
  complementBasis_ne_unitOrOnes k' (some k) h.symm

/-- A vector with `1` at `s`, a second `1` and a `0` is no vector of the alphabet. -/
theorem ne_unitOrOnes_of_apply {v : Fin 6 → ZMod 2} {s d1 d0 : Fin 6} (hv : v s = 1)
    (hd1s : d1 ≠ s) (hd1 : v d1 = 1) (hd0 : v d0 = 0) (o : Option (Fin 6)) :
    v ≠ unitOrOnes o := by
  intro h
  rcases o with _ | k
  · have h1 := congrFun h d0
    rw [hd0] at h1
    simp [unitOrOnes] at h1
  · by_cases hk : k = s
    · have h1 := congrFun h d1
      rw [hd1, hk] at h1
      simp [unitOrOnes, hd1s] at h1
    · have h1 := congrFun h s
      rw [hv] at h1
      simp [unitOrOnes, Ne.symm hk] at h1

/-- **The five rows of the frame are pairwise distinct as sets** when the replaced vector has `1`
at `s` and is no vector of the alphabet. -/
theorem replacedRowFrame_rows_ne (b : Fin 3 → Option (Fin 6)) (hb : Function.Injective b)
    {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1) (hv1 : ∀ o, v ≠ unitOrOnes o) :
    ∀ i j : Fin 5, i ≠ j →
      ∃ k, ∀ k', replacedRowFrame b s v i k ≠ replacedRowFrame b s v j k' := by
  intro i j hij
  by_cases hi : i = 4
  · subst hi
    have hj : j ≠ 4 := fun e => hij e.symm
    rcases eq_zero_or_eq_transvectionLabelRow j hj with rfl | ⟨m, rfl⟩
    · obtain ⟨k, hks, -⟩ := exists_ne_ne s s
      refine ⟨k, fun k' => ?_⟩
      change replaceAt s v k ≠ complementBasis k'
      rw [replaceAt_of_ne v hks]
      exact single_ne_complementBasis k k'
    · refine ⟨s, fun k' => ?_⟩
      change replaceAt s v s ≠ replacedRowFrame b s v (transvectionLabelRow m) k'
      rw [replaceAt_self, replacedRowFrame_labelRow, alphabetBasis_eq_unitOrOnes]
      exact hv1 _
  by_cases hj : j = 4
  · subst hj
    rcases eq_zero_or_eq_transvectionLabelRow i hi with rfl | ⟨m, rfl⟩
    · refine ⟨s, fun k' => ?_⟩
      change complementBasis s ≠ replaceAt s v k'
      by_cases hk : k' = s
      · rw [hk, replaceAt_self]
        intro h
        have h1 := congrFun h s
        rw [hv] at h1
        simp [complementBasis] at h1
      · rw [replaceAt_of_ne v hk]
        exact fun h => single_ne_complementBasis k' s h.symm
    · rcases hbm : b m with _ | x
      · refine ⟨s, fun k' => ?_⟩
        rw [replacedRowFrame_labelRow, hbm]
        change (Pi.single s 1 : Fin 6 → ZMod 2) ≠ replaceAt s v k'
        by_cases hk : k' = s
        · rw [hk, replaceAt_self]
          exact fun h => hv1 (some s) h.symm
        · rw [replaceAt_of_ne v hk]
          intro h
          have h1 := congrFun h s
          simp [Ne.symm hk] at h1
      · refine ⟨x, fun k' => ?_⟩
        rw [replacedRowFrame_labelRow, hbm]
        change allOnesRowAt x x ≠ replaceAt s v k'
        rw [allOnesRowAt_self]
        by_cases hk : k' = s
        · rw [hk, replaceAt_self]
          exact fun h => hv1 none h.symm
        · rw [replaceAt_of_ne v hk]
          obtain ⟨d, hdk, -⟩ := exists_ne_ne k' k'
          intro h
          have h1 := congrFun h d
          simp [hdk] at h1
  exact replacedRowFrame_rows_ne_of_ne_four b hb s v i j hij hi hj

/-- **Every frame with a replaced row `replaceAt s v`, `v s = 1`, lies in the remainder of `R2' 5`
.** -/
theorem remainderSix_replacedRowFrame (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1) :
    RemainderSix (replacedRowFrame b s v) := by
  have hker : ∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 →
      LinearMap.ker (Matrix.mulVecLin P) = ⊥ := fun P hP =>
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  refine ⟨fun i => ?_, fun P hP π hW => ?_, fun e P hP π hW => ?_, fun e c π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact linearIndependent_alphabetBasis (b 0)
    · exact linearIndependent_alphabetBasis (b 1)
    · exact linearIndependent_alphabetBasis (b 2)
    · exact linearIndependent_replaceAt hv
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
  · have hcard : 1 < (((univ : Finset (Fin 2)).image e)ᶜ.erase 4).card := by
      have h1 := pred_card_le_card_erase (s := ((univ : Finset (Fin 2)).image e)ᶜ) (a := 4)
      rw [card_compl, Fintype.card_fin] at h1
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hcard
    obtain ⟨hj14, hj1⟩ := mem_erase.1 h1
    obtain ⟨hj24, hj2⟩ := mem_erase.1 h2
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _
      (replacedRowFrame_rows_ne_of_ne_four b hb s v j1 j2 h12 hj14 hj24) c π
      (h j1 (hout j1 hj1)) (h j2 (hout j2 hj2))

/-- A frame of the class with a chain lies in the remainder, has five pairwise distinct rows, lies
outside the remainder after the chain law and is placed. -/
theorem replacedRowFrame_mem_remainder_placed_of_chain (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s : Fin 6} {v : Fin 6 → ZMod 2} (hv : v s = 1)
    (hv1 : ∀ o, v ≠ unitOrOnes o) (hc : ∃ i0, CodimTwoChain (replacedRowFrame b s v) i0) :
    RemainderSix (replacedRowFrame b s v) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', replacedRowFrame b s v i k ≠ replacedRowFrame b s v j k') ∧
      (∃ i0, CodimTwoChain (replacedRowFrame b s v) i0) ∧
      ¬ ChainRemainderSix (replacedRowFrame b s v) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (replacedRowFrame b s v) σ) := by
  obtain ⟨i0, hi0⟩ := hc
  have hR := remainderSix_replacedRowFrame b hb hv
  exact ⟨hR, replacedRowFrame_rows_ne b hb hv hv1, ⟨i0, hi0⟩, fun h => h.2 i0 hi0,
    exists_columnNormal_of_codimTwoChain _ i0 hi0 (hR.1 i0)⟩

theorem one_add_one_eq_zero_two : (1 : ZMod 2) + 1 = 0 := by
  decide

/-- **Weight three**: every frame `(J - I, B_1, B_2, B_3, replaceAt s (e_s + e_t + e_u))` with
pairwise distinct `B_i` from `{e, uJ_0, ..., uJ_5}` and `s, t, u` distinct lies in the remainder of
`R2' 5`, has five pairwise distinct rows and a chain, lies outside the remainder
after the chain law, and is placed. -/
theorem replacedRowFrame_three_mem_remainder_placed (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s t u : Fin 6} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    let v : Fin 6 → ZMod 2 := Pi.single s 1 + Pi.single t 1 + Pi.single u 1
    RemainderSix (replacedRowFrame b s v) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', replacedRowFrame b s v i k ≠ replacedRowFrame b s v j k') ∧
      (∃ i0, CodimTwoChain (replacedRowFrame b s v) i0) ∧
      ¬ ChainRemainderSix (replacedRowFrame b s v) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (replacedRowFrame b s v) σ) := by
  intro v
  obtain ⟨d, hds, hdt, hdu⟩ := exists_ne_ne_ne s t u
  have hv : v s = 1 := by simp [v, hst, hsu]
  have hvt : v t = 1 := by simp [v, hst.symm, htu]
  have hvd : v d = 0 := by simp [v, hds, hdt, hdu]
  exact replacedRowFrame_mem_remainder_placed_of_chain b hb hv
    (ne_unitOrOnes_of_apply hv hst.symm hvt hvd)
    (exists_codimTwoChain_replacedRowFrame_three b hb hst hsu htu)

/-- **Weight four**: every frame `(J - I, B_1, B_2, B_3, replaceAt s (J + e_t + e_u))` with pairwise
distinct `B_i` from `{e, uJ_0, ..., uJ_5}` and `s, t, u` distinct lies in the remainder, has five
pairwise distinct rows and a chain, lies outside the remainder after the chain law, and is
placed. -/
theorem replacedRowFrame_four_mem_remainder_placed (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s t u : Fin 6} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    let v : Fin 6 → ZMod 2 := (fun _ => 1) + Pi.single t 1 + Pi.single u 1
    RemainderSix (replacedRowFrame b s v) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', replacedRowFrame b s v i k ≠ replacedRowFrame b s v j k') ∧
      (∃ i0, CodimTwoChain (replacedRowFrame b s v) i0) ∧
      ¬ ChainRemainderSix (replacedRowFrame b s v) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (replacedRowFrame b s v) σ) := by
  intro v
  obtain ⟨d, hds, hdt, hdu⟩ := exists_ne_ne_ne s t u
  have hv : v s = 1 := by simp [v, hst, hsu]
  have hvd : v d = 1 := by simp [v, hdt, hdu]
  have hvt : v t = 0 := by simp [v, htu, one_add_one_eq_zero_two]
  exact replacedRowFrame_mem_remainder_placed_of_chain b hb hv
    (ne_unitOrOnes_of_apply hv hds hvd hvt)
    (exists_codimTwoChain_replacedRowFrame_four b hb hst hsu htu)

/-- **Weight five**: every frame `(J - I, B_1, B_2, B_3, replaceAt s (J + e_t))` with pairwise
distinct `B_i` from `{e, uJ_0, ..., uJ_5}` and `s ≠ t` lies in the remainder, has five pairwise
distinct rows and a chain, lies outside the remainder after the chain law, and is placed. -/
theorem replacedRowFrame_five_mem_remainder_placed (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {s t : Fin 6} (hst : s ≠ t) :
    let v : Fin 6 → ZMod 2 := (fun _ => 1) + Pi.single t 1
    RemainderSix (replacedRowFrame b s v) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', replacedRowFrame b s v i k ≠ replacedRowFrame b s v j k') ∧
      (∃ i0, CodimTwoChain (replacedRowFrame b s v) i0) ∧
      ¬ ChainRemainderSix (replacedRowFrame b s v) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (replacedRowFrame b s v) σ) := by
  intro v
  obtain ⟨d, hds, hdt, -⟩ := exists_ne_ne_ne s t t
  have hv : v s = 1 := by simp [v, hst]
  have hvd : v d = 1 := by simp [v, hdt]
  have hvt : v t = 0 := by simp [v, one_add_one_eq_zero_two]
  exact replacedRowFrame_mem_remainder_placed_of_chain b hb hv
    (ne_unitOrOnes_of_apply hv hds hvd hvt)
    (exists_codimTwoChain_replacedRowFrame_five b hb hst)

end RotaBinary
