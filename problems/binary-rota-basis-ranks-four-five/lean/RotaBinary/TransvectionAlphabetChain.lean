import RotaBinary.WindowPartnerChain
import RotaBinary.AlphabetFrame

/-!
# One transvection row beside three alphabet rows: every frame has a chain

The frame `transvectionAlphabetFrame b a a'` is `(J - I, B_(b 0), B_(b 1), B_(b 2), T_(a a'))`,
with `B_none = e`, `B_(some s) = uJ_s` and `T_(a a')` the coordinate basis with `e_a` replaced by
`e_a + e_(a')` (`transvectionAt`).

**Transport.** A chain at a row uses only the other rows (`codimTwoChain_of_eq_off_row`), and a
chain moves along a permutation `π` of the coordinates and a renumbering `τ` of the rows
(`codimTwoChain_of_relabelRow`): the permutation matrix is absorbed by the forms and `π` by the
orders. Under `π` the rows `J - I`, `B_o` and `T_(a a')` go to `J - I`, `B_(π o)` and
`T_(π a, π a')`.

**Four chains with a free row cover the class.** With the label classes `none`, `some a`,
`some a'` and the rest:
* labels `none` and `some a`: the chain of `(J - I, e, uJ_0, -, T)` at its free row
  (`chainWitness_transvectionUnitFrame`);
* labels `some a` and `some y`, `y` outside `{a, a'}`: the chain of `(uJ_0, uJ_3, J - I, T, -)`
  with the forms `transvectionForm` (`chainWitness_coverTransvectionFrame`);
* labels `none` and `some x`, `x` outside `{a, a'}`: the window-partner chain of
  `(uJ_4, e, J - I, T, -)`;
* two labels outside `{a, a'}`: the window-partner chain of `(uJ_4, uJ_5, J - I, T, -)`.

If no pair occurs, three distinct labels lie in a set of two (`false_of_labels_mem_pair`). So every
frame of the class has a chain (`exists_codimTwoChain_transvectionAlphabetFrame`), lies in the
remainder of `R2' 5` (`remainderSix_transvectionAlphabetFrame`: rows `0` and `1`
by the parity law, three rows of one basis excluded by distinct rows), has five pairwise distinct
rows (`transvectionAlphabetFrame_rows_ne`), lies outside the remainder after the chain law and is
placed (`transvectionAlphabetFrame_mem_remainder_placed`).

## decide sites

`transvectionAt_zero_one_apply` (two fixed rows entry by entry), the inverse laws of five fixed
permutations, `coverTransvection_kernel` (the fixed companions against the fixed forms),
`coverTransvectionLeftInverse_spec` (six fixed left inverses), injectivity of four fixed tuples.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The coordinate basis with `e_a` replaced by `e_a + e_b`. -/
def transvectionAt (a b k : Fin 6) : Fin 6 → ZMod 2 :=
  if k = a then Pi.single a 1 + Pi.single b 1 else Pi.single k 1

/-- The transvection row is `transvectionAt 0 1`, entry by entry (decide site). -/
theorem transvectionAt_zero_one_apply :
    ∀ k d : Fin 6, transvectionAt 0 1 k d = transvectionRow k d := by
  decide

theorem transvectionAt_zero_one : transvectionAt 0 1 = transvectionRow :=
  funext fun k => funext (transvectionAt_zero_one_apply k)

/-- The row `R` carried by the coordinate permutation `π`: the vector at the place `π k` is the
vector `R k` with its coordinates moved by `π`. -/
def relabelRow (π : Equiv.Perm (Fin 6)) (R : Fin 6 → Fin 6 → ZMod 2) : Fin 6 → Fin 6 → ZMod 2 :=
  fun k j => R (π.symm k) (π.symm j)

theorem relabelRow_complementBasis (π : Equiv.Perm (Fin 6)) :
    relabelRow π complementBasis = complementBasis := by
  funext k j
  simp only [relabelRow, complementBasis, Equiv.apply_eq_iff_eq]

theorem relabelRow_alphabetBasis (π : Equiv.Perm (Fin 6)) (o : Option (Fin 6)) :
    relabelRow π (alphabetBasis o) = alphabetBasis (o.map π) := by
  funext k j
  have h := alphabetFrame_relabel π (fun _ => o) (0 : Fin 4).succ (π.symm k) j
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

theorem relabelRow_allOnesRowAt (π : Equiv.Perm (Fin 6)) {u s : Fin 6} (h : π u = s) :
    relabelRow π (allOnesRowAt u) = alphabetBasis (some s) := by
  rw [← h]
  exact relabelRow_alphabetBasis π (some u)

theorem relabelRow_transvectionAt (π : Equiv.Perm (Fin 6)) (a b : Fin 6) :
    relabelRow π (transvectionAt a b) = transvectionAt (π a) (π b) := by
  funext k j
  simp only [relabelRow, transvectionAt]
  by_cases hk : k = π a
  · have hk' : π.symm k = a := by rw [hk, Equiv.symm_apply_apply]
    rw [if_pos hk', if_pos hk]
    simp only [Pi.add_apply, Pi.single_apply, Equiv.symm_apply_eq]
  · have hk' : π.symm k ≠ a := fun e => hk (by rw [← e, Equiv.apply_symm_apply])
    rw [if_neg hk', if_neg hk]
    simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]

theorem relabelRow_transvectionRow (π : Equiv.Perm (Fin 6)) {a a' : Fin 6} (h0 : π 0 = a)
    (h1 : π 1 = a') : relabelRow π transvectionRow = transvectionAt a a' := by
  rw [← transvectionAt_zero_one, relabelRow_transvectionAt, h0, h1]

theorem linearIndependent_relabelRow (π : Equiv.Perm (Fin 6)) {R : Fin 6 → Fin 6 → ZMod 2}
    (hR : LinearIndependent (ZMod 2) R) : LinearIndependent (ZMod 2) (relabelRow π R) := by
  have h1 := (hR.comp π.symm π.symm.injective).map'
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm).toLinearMap (LinearEquiv.ker _)
  have e : relabelRow π R =
      ⇑(LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm).toLinearMap ∘ R ∘ ⇑π.symm := by
    funext k j
    simp [relabelRow, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rw [e]
  exact h1

/-- A chain at `i0` uses only the rows other than `i0`. -/
theorem codimTwoChain_of_eq_off_row {n : ℕ} {A A' : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2}
    {i0 : Fin n} (h : ∀ i, i ≠ i0 → A' i = A i) (hA : CodimTwoChain A i0) :
    CodimTwoChain A' i0 := by
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := hA
  refine ⟨Φ, σ0, hΦ, fun c i hi => ?_, fun c => ?_⟩
  · rw [h i hi]
    exact hker c i hi
  · have e : (fun i : {i // i ≠ i0} => A' i.1 (σ0 i.1 c)) = fun i => A i.1 (σ0 i.1 c) :=
      funext fun i => by rw [h i.1 i.2]
    rw [e]
    exact hind c

/-- The permutation matrix that reads the coordinate `π x` at the place `x`. -/
theorem exists_permMatrix_mulVec (π : Equiv.Perm (Fin 6)) :
    ∃ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 ∧ ∀ v x, (P *ᵥ v) x = v (π x) := by
  refine ⟨(1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).submatrix π id, ?_, fun v x => ?_⟩
  · rw [det_permute, det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
  · simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- **Chains move along permutations of the coordinates and renumberings of the rows.** If every
row `τ i` of `A'` with `i ≠ i0` is the row `i` of `G` carried by `π`, a chain of `G` at `i0` gives
a chain of `A'` at `τ i0`. -/
theorem codimTwoChain_of_relabelRow (G A' : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i0 : Fin 5)
    (τ : Equiv.Perm (Fin 5)) (π : Equiv.Perm (Fin 6))
    (h : ∀ i, i ≠ i0 → A' (τ i) = relabelRow π (G i)) (hG : CodimTwoChain G i0) :
    CodimTwoChain A' (τ i0) := by
  obtain ⟨P, hP, hPv⟩ := exists_permMatrix_mulVec π
  refine codimTwoChain_of_perm_rows A' τ i0 (codimTwoChain_of_mulVec _ i0 P hP
    (codimTwoChain_of_reindex _ i0 (fun _ => π)
      (codimTwoChain_of_eq_off_row (A := G) (fun i hi => ?_) hG)))
  funext k x
  change (P *ᵥ A' (τ i) (π k)) x = G i k x
  rw [hPv, h i hi]
  simp only [relabelRow, Equiv.symm_apply_apply]

/-- The frame `(uJ_0, uJ_3, J - I, T, uJ_1)`. -/
def coverTransvectionFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![allOnesRowAt 0, allOnesRowAt 3, complementBasis, transvectionRow, allOnesRowAt 1]

/-- The orders of its chain at row `4`: row `i` puts its vector `coverTransvectionOrder i c` into
window `c`; row `4` is free. -/
def coverTransvectionOrder (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![3, 4, 5, 2, 1, 0], ![4, 5, 2, 1, 3, 0], ![1, 2, 4, 5, 0, 3],
    ![0, 3, 4, 5, 2, 1], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![5, 4, 3, 0, 1, 2], ![5, 3, 2, 4, 0, 1], ![4, 0, 1, 5, 2, 3],
    ![0, 5, 4, 1, 2, 3], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector lies in its window (decide site). -/
theorem coverTransvection_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 4 →
    (transvectionForm *ᵥ coverTransvectionFrame i (coverTransvectionOrder i c)) c = 0 ∧
      (transvectionForm *ᵥ coverTransvectionFrame i (coverTransvectionOrder i c)) (c + 1) =
        0 := by
  decide

/-- A left inverse of the companions of window `c`, rows `0, 1, 2, 3` in this order. -/
def coverTransvectionLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0]],
    ![![1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0]],
    ![![1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 0]],
    ![![0, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 1, 1, 0, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of window `c` (decide site). -/
theorem coverTransvectionLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (coverTransvectionLeftInverse c *ᵥ coverTransvectionFrame ((4 : Fin 5).succAbove j)
      (coverTransvectionOrder ((4 : Fin 5).succAbove j) c)) i = if j = i then 1 else 0 := by
  decide

theorem coverTransvection_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 4} =>
      coverTransvectionFrame i.1 (coverTransvectionOrder i.1 c) := by
  rw [← linearIndependent_equiv (finSuccAboveEquiv (4 : Fin 5))]
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (coverTransvectionLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply, finSuccAboveEquiv_apply]
  rw [Matrix.one_apply]
  exact coverTransvectionLeftInverse_spec c j i

/-- **The frame `(uJ_0, uJ_3, J - I, T, uJ_1)` has a chain at row `4`**, with the forms
`transvectionForm`; its windows `4` and `5` hold `J` from `uJ_3` and from `uJ_0`. -/
theorem chainWitness_coverTransvectionFrame :
    ChainWitness coverTransvectionFrame 4 transvectionForm coverTransvectionOrder :=
  ⟨transvectionForm_det, coverTransvection_kernel, coverTransvection_column_indep⟩

/-- The frame `(J - I, B_(b 0), B_(b 1), B_(b 2), T_(a a'))`. -/
def transvectionAlphabetFrame (b : Fin 3 → Option (Fin 6)) (a a' : Fin 6) :
    Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, alphabetBasis (b 0), alphabetBasis (b 1), alphabetBasis (b 2),
    transvectionAt a a']

/-- The row of the label `m`. -/
def transvectionLabelRow (m : Fin 3) : Fin 5 :=
  ⟨m.val + 1, by have := m.isLt; omega⟩

theorem transvectionAlphabetFrame_labelRow (b : Fin 3 → Option (Fin 6)) (a a' : Fin 6)
    (m : Fin 3) :
    transvectionAlphabetFrame b a a' (transvectionLabelRow m) = alphabetBasis (b m) := by
  fin_cases m <;> rfl

theorem transvectionLabelRow_ne_zero (m : Fin 3) : transvectionLabelRow m ≠ 0 := by
  intro h
  have h1 := congrArg Fin.val h
  simp [transvectionLabelRow] at h1

theorem transvectionLabelRow_ne_four (m : Fin 3) : transvectionLabelRow m ≠ 4 := by
  intro h
  have h1 := congrArg Fin.val h
  have := m.isLt
  simp [transvectionLabelRow] at h1
  omega

theorem transvectionLabelRow_injective : Function.Injective transvectionLabelRow := by
  intro m m' h
  have h1 := congrArg Fin.val h
  simp only [transvectionLabelRow] at h1
  exact Fin.ext (by omega)

theorem vecTwo_injective {α : Type*} {w x : α} (h01 : w ≠ x) : Function.Injective ![w, x] := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp_all [h01.symm]

theorem vecThree_injective {α : Type*} {w x y : α} (h01 : w ≠ x) (h02 : w ≠ y) (h12 : x ≠ y) :
    Function.Injective ![w, x, y] := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;> simp_all [h01.symm, h02.symm, h12.symm]

theorem vecFour_injective {α : Type*} {w x y z : α} (h01 : w ≠ x) (h02 : w ≠ y) (h03 : w ≠ z)
    (h12 : x ≠ y) (h13 : x ≠ z) (h23 : y ≠ z) : Function.Injective ![w, x, y, z] := by
  intro p q hpq
  fin_cases p <;> fin_cases q <;>
    simp_all [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

theorem forall_ne_three_of_rows {p : Fin 5 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h4 : p 4) :
    ∀ i, i ≠ 3 → p i := by
  intro i hi
  fin_cases i
  exacts [h0, h1, h2, absurd rfl hi, h4]

theorem forall_ne_four_of_rows {p : Fin 5 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) :
    ∀ i, i ≠ 4 → p i := by
  intro i hi
  fin_cases i
  exacts [h0, h1, h2, h3, absurd rfl hi]

/-- Labels `none` and `some a`: the chain of `(J - I, e, uJ_0, -, T)` carried by `π`. -/
theorem codimTwoChain_transvectionAlphabetFrame_unit (b : Fin 3 → Option (Fin 6)) {a a' : Fin 6}
    (ha : a ≠ a') {j0 j1 : Fin 3} (hj : j0 ≠ j1) (h0 : b j0 = none) (h1 : b j1 = some a) :
    ∃ i0, CodimTwoChain (transvectionAlphabetFrame b a a') i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1] ![a, a'] (by decide)
    (vecTwo_injective ha)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 5), 1, 2, 4]
    ![0, transvectionLabelRow j0, transvectionLabelRow j1, 4] (by decide)
    (vecFour_injective (transvectionLabelRow_ne_zero j0).symm
      (transvectionLabelRow_ne_zero j1).symm (by decide)
      (transvectionLabelRow_injective.ne hj) (transvectionLabelRow_ne_four j0)
      (transvectionLabelRow_ne_four j1))
  have hπ0 : π 0 = a := hπ 0
  have hπ1 : π 1 = a' := hπ 1
  have hτ0 : τ 0 = 0 := hτ 0
  have hτ1 : τ 1 = transvectionLabelRow j0 := hτ 1
  have hτ2 : τ 2 = transvectionLabelRow j1 := hτ 2
  have hτ4 : τ 4 = 4 := hτ 3
  refine ⟨τ 3, codimTwoChain_of_relabelRow transvectionUnitFrame _ 3 τ π
    (forall_ne_three_of_rows ?_ ?_ ?_ ?_) chainWitness_transvectionUnitFrame.codimTwoChain⟩
  · rw [hτ0]
    exact (relabelRow_complementBasis π).symm
  · rw [hτ1, transvectionAlphabetFrame_labelRow, h0]
    exact (relabelRow_alphabetBasis π none).symm
  · rw [hτ2, transvectionAlphabetFrame_labelRow, h1]
    exact (relabelRow_allOnesRowAt π hπ0).symm
  · rw [hτ4]
    exact (relabelRow_transvectionRow π hπ0 hπ1).symm

/-- Labels `some a` and `some y` with `y` outside `{a, a'}`: the chain of
`(uJ_0, uJ_3, J - I, T, -)` carried by `π`. -/
theorem codimTwoChain_transvectionAlphabetFrame_cover (b : Fin 3 → Option (Fin 6))
    {a a' y : Fin 6} (ha : a ≠ a') (hya : y ≠ a) (hya' : y ≠ a') {j1 j2 : Fin 3} (hj : j1 ≠ j2)
    (h1 : b j1 = some a) (h2 : b j2 = some y) :
    ∃ i0, CodimTwoChain (transvectionAlphabetFrame b a a') i0 := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 3] ![a, a', y]
    (by decide) (vecThree_injective ha (Ne.symm hya) (Ne.symm hya'))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 5), 1, 2, 3]
    ![transvectionLabelRow j1, transvectionLabelRow j2, 0, 4] (by decide)
    (vecFour_injective (transvectionLabelRow_injective.ne hj) (transvectionLabelRow_ne_zero j1)
      (transvectionLabelRow_ne_four j1) (transvectionLabelRow_ne_zero j2)
      (transvectionLabelRow_ne_four j2) (by decide))
  have hπ0 : π 0 = a := hπ 0
  have hπ1 : π 1 = a' := hπ 1
  have hπ3 : π 3 = y := hπ 2
  have hτ0 : τ 0 = transvectionLabelRow j1 := hτ 0
  have hτ1 : τ 1 = transvectionLabelRow j2 := hτ 1
  have hτ2 : τ 2 = 0 := hτ 2
  have hτ3 : τ 3 = 4 := hτ 3
  refine ⟨τ 4, codimTwoChain_of_relabelRow coverTransvectionFrame _ 4 τ π
    (forall_ne_four_of_rows ?_ ?_ ?_ ?_) chainWitness_coverTransvectionFrame.codimTwoChain⟩
  · rw [hτ0, transvectionAlphabetFrame_labelRow, h1]
    exact (relabelRow_allOnesRowAt π hπ0).symm
  · rw [hτ1, transvectionAlphabetFrame_labelRow, h2]
    exact (relabelRow_allOnesRowAt π hπ3).symm
  · rw [hτ2]
    exact (relabelRow_complementBasis π).symm
  · rw [hτ3]
    exact (relabelRow_transvectionRow π hπ0 hπ1).symm

/-- Labels `none` and `some x` with `x` outside `{a, a'}`: the window-partner chain of
`(uJ_4, e, J - I, T, -)` carried by `π`. -/
theorem codimTwoChain_transvectionAlphabetFrame_half (b : Fin 3 → Option (Fin 6))
    {a a' x : Fin 6} (ha : a ≠ a') (hxa : x ≠ a) (hxa' : x ≠ a') {j0 j2 : Fin 3}
    (h0 : b j0 = none) (h2 : b j2 = some x) :
    ∃ i0, CodimTwoChain (transvectionAlphabetFrame b a a') i0 := by
  have hj : j2 ≠ j0 := fun e => by rw [e, h0] at h2; cases h2
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 4] ![a, a', x]
    (by decide) (vecThree_injective ha (Ne.symm hxa) (Ne.symm hxa'))
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 5), 1, 2, 3]
    ![transvectionLabelRow j2, transvectionLabelRow j0, 0, 4] (by decide)
    (vecFour_injective (transvectionLabelRow_injective.ne hj) (transvectionLabelRow_ne_zero j2)
      (transvectionLabelRow_ne_four j2) (transvectionLabelRow_ne_zero j0)
      (transvectionLabelRow_ne_four j0) (by decide))
  have hπ0 : π 0 = a := hπ 0
  have hπ1 : π 1 = a' := hπ 1
  have hπ4 : π 4 = x := hπ 2
  have hτ0 : τ 0 = transvectionLabelRow j2 := hτ 0
  have hτ1 : τ 1 = transvectionLabelRow j0 := hτ 1
  have hτ2 : τ 2 = 0 := hτ 2
  have hτ3 : τ 3 = 4 := hτ 3
  refine ⟨τ 4, codimTwoChain_of_relabelRow (halfPartnerTransvectionFrame fun t => Pi.single t 1)
    _ 4 τ π (forall_ne_four_of_rows ?_ ?_ ?_ ?_)
    (chainWitness_halfPartnerTransvectionFrame _).codimTwoChain⟩
  · rw [hτ0, transvectionAlphabetFrame_labelRow, h2]
    exact (relabelRow_allOnesRowAt π hπ4).symm
  · rw [hτ1, transvectionAlphabetFrame_labelRow, h0]
    exact (relabelRow_alphabetBasis π none).symm
  · rw [hτ2]
    exact (relabelRow_complementBasis π).symm
  · rw [hτ3]
    exact (relabelRow_transvectionRow π hπ0 hπ1).symm

/-- Two labels `some x`, `some y` outside `{a, a'}`: the window-partner chain of
`(uJ_4, uJ_5, J - I, T, -)` carried by `π`. -/
theorem codimTwoChain_transvectionAlphabetFrame_partner (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {a a' x y : Fin 6} (ha : a ≠ a') (hxa : x ≠ a) (hxa' : x ≠ a')
    (hya : y ≠ a) (hya' : y ≠ a') {j1 j2 : Fin 3} (hj : j1 ≠ j2) (h1 : b j1 = some x)
    (h2 : b j2 = some y) :
    ∃ i0, CodimTwoChain (transvectionAlphabetFrame b a a') i0 := by
  have hxy : x ≠ y := fun e => hj (hb (by rw [h1, h2, e]))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1, 4, 5] ![a, a', x, y]
    (by decide) (vecFour_injective ha (Ne.symm hxa) (Ne.symm hya) (Ne.symm hxa')
      (Ne.symm hya') hxy)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 5), 1, 2, 3]
    ![transvectionLabelRow j1, transvectionLabelRow j2, 0, 4] (by decide)
    (vecFour_injective (transvectionLabelRow_injective.ne hj) (transvectionLabelRow_ne_zero j1)
      (transvectionLabelRow_ne_four j1) (transvectionLabelRow_ne_zero j2)
      (transvectionLabelRow_ne_four j2) (by decide))
  have hπ0 : π 0 = a := hπ 0
  have hπ1 : π 1 = a' := hπ 1
  have hπ4 : π 4 = x := hπ 2
  have hπ5 : π 5 = y := hπ 3
  have hτ0 : τ 0 = transvectionLabelRow j1 := hτ 0
  have hτ1 : τ 1 = transvectionLabelRow j2 := hτ 1
  have hτ2 : τ 2 = 0 := hτ 2
  have hτ3 : τ 3 = 4 := hτ 3
  refine ⟨τ 4, codimTwoChain_of_relabelRow (partnerTransvectionFrame fun t => Pi.single t 1)
    _ 4 τ π (forall_ne_four_of_rows ?_ ?_ ?_ ?_) (codimTwoChain_partnerTransvectionFrame _)⟩
  · rw [hτ0, transvectionAlphabetFrame_labelRow, h1]
    exact (relabelRow_allOnesRowAt π hπ4).symm
  · rw [hτ1, transvectionAlphabetFrame_labelRow, h2]
    exact (relabelRow_allOnesRowAt π hπ5).symm
  · rw [hτ2]
    exact (relabelRow_complementBasis π).symm
  · rw [hτ3]
    exact (relabelRow_transvectionRow π hπ0 hπ1).symm

/-- Three distinct labels never lie in a set of two. -/
theorem false_of_labels_mem_pair {b : Fin 3 → Option (Fin 6)} (hb : Function.Injective b)
    (p q : Option (Fin 6)) (h : ∀ j, b j = p ∨ b j = q) : False := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
    first
    | exact h01 (hb (h0.trans h1.symm))
    | exact h02 (hb (h0.trans h2.symm))
    | exact h12 (hb (h1.trans h2.symm))

/-- **Every frame with one transvection row beside three distinct alphabet rows has a chain.** -/
theorem exists_codimTwoChain_transvectionAlphabetFrame (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {a a' : Fin 6} (ha : a ≠ a') :
    ∃ i0, CodimTwoChain (transvectionAlphabetFrame b a a') i0 := by
  by_cases hU : ∃ j0 j1, b j0 = none ∧ b j1 = some a
  · obtain ⟨j0, j1, h0, h1⟩ := hU
    have hj : j0 ≠ j1 := fun e => by rw [e, h1] at h0; cases h0
    exact codimTwoChain_transvectionAlphabetFrame_unit b ha hj h0 h1
  by_cases hC : ∃ j1 j2 y, b j1 = some a ∧ b j2 = some y ∧ y ≠ a ∧ y ≠ a'
  · obtain ⟨j1, j2, y, h1, h2, hya, hya'⟩ := hC
    have hj : j1 ≠ j2 := fun e => hya (Option.some_injective _ (by rw [← h2, ← e, h1]))
    exact codimTwoChain_transvectionAlphabetFrame_cover b ha hya hya' hj h1 h2
  by_cases hA : ∃ j0 j2 x, b j0 = none ∧ b j2 = some x ∧ x ≠ a ∧ x ≠ a'
  · obtain ⟨j0, j2, x, h0, h2, hxa, hxa'⟩ := hA
    exact codimTwoChain_transvectionAlphabetFrame_half b ha hxa hxa' h0 h2
  by_cases hB : ∃ j1 j2 x y, j1 ≠ j2 ∧ b j1 = some x ∧ b j2 = some y ∧ x ≠ a ∧ x ≠ a' ∧
      y ≠ a ∧ y ≠ a'
  · obtain ⟨j1, j2, x, y, hj, h1, h2, hxa, hxa', hya, hya'⟩ := hB
    exact codimTwoChain_transvectionAlphabetFrame_partner b hb ha hxa hxa' hya hya' hj h1 h2
  exfalso
  by_cases hO : ∃ i x, b i = some x ∧ x ≠ a ∧ x ≠ a'
  · obtain ⟨i, x, hi, hxa, hxa'⟩ := hO
    refine false_of_labels_mem_pair hb (some x) (some a') fun j => ?_
    by_cases hji : j = i
    · left
      rw [hji, hi]
    · right
      rcases hj : b j with _ | y
      · exact (hA ⟨j, i, x, hj, hi, hxa, hxa'⟩).elim
      · by_cases hya : y = a
        · exact (hC ⟨j, i, x, by rw [hj, hya], hi, hxa, hxa'⟩).elim
        · by_cases hya' : y = a'
          · rw [hya']
          · exact (hB ⟨j, i, y, x, hji, hj, hi, hya, hya', hxa, hxa'⟩).elim
  · have hmem : ∀ j, b j = none ∨ b j = some a ∨ b j = some a' := by
      intro j
      rcases hj : b j with _ | y
      · exact Or.inl rfl
      · by_cases hya : y = a
        · exact Or.inr (Or.inl (by rw [hya]))
        · by_cases hya' : y = a'
          · exact Or.inr (Or.inr (by rw [hya']))
          · exact (hO ⟨j, y, hj, hya, hya'⟩).elim
    by_cases hn : ∃ j0, b j0 = none
    · obtain ⟨j0, h0⟩ := hn
      refine false_of_labels_mem_pair hb none (some a') fun j => ?_
      rcases hmem j with h | h | h
      · exact Or.inl h
      · exact (hU ⟨j0, j, h0, h⟩).elim
      · exact Or.inr h
    · refine false_of_labels_mem_pair hb (some a) (some a') fun j => ?_
      rcases hmem j with h | h | h
      · exact (hn ⟨j, h⟩).elim
      · exact Or.inl h
      · exact Or.inr h

theorem linearIndependent_transvectionAt {a a' : Fin 6} (ha : a ≠ a') :
    LinearIndependent (ZMod 2) (transvectionAt a a') := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![(0 : Fin 6), 1] ![a, a'] (by decide)
    (vecTwo_injective ha)
  have hT : LinearIndependent (ZMod 2) transvectionRow := by
    have h := transvectionFrame_indep 4
    rwa [doubleComplementFrame_four] at h
  have hπ0 : π 0 = a := hπ 0
  have hπ1 : π 1 = a' := hπ 1
  rw [← relabelRow_transvectionRow π hπ0 hπ1]
  exact linearIndependent_relabelRow π hT

/-- A row other than `4` is row `0` or the row of a label. -/
theorem eq_zero_or_eq_transvectionLabelRow (i : Fin 5) (hi : i ≠ 4) :
    i = 0 ∨ ∃ m, i = transvectionLabelRow m := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact absurd rfl hi

/-- The rows `0, ..., 3` of the frame are pairwise distinct as sets. -/
theorem transvectionAlphabetFrame_rows_ne_of_ne_four (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) (a a' : Fin 6) :
    ∀ i j : Fin 5, i ≠ j → i ≠ 4 → j ≠ 4 →
      ∃ k, ∀ k', transvectionAlphabetFrame b a a' i k ≠ transvectionAlphabetFrame b a a' j k' := by
  intro i j hij hi hj
  rcases eq_zero_or_eq_transvectionLabelRow i hi with rfl | ⟨m, rfl⟩ <;>
    rcases eq_zero_or_eq_transvectionLabelRow j hj with rfl | ⟨m', rfl⟩
  · exact absurd rfl hij
  · refine ⟨0, fun k' => ?_⟩
    rw [transvectionAlphabetFrame_labelRow, alphabetBasis_eq_unitOrOnes]
    exact complementBasis_ne_unitOrOnes _ _
  · refine ⟨0, fun k' => ?_⟩
    rw [transvectionAlphabetFrame_labelRow, alphabetBasis_eq_unitOrOnes]
    exact (complementBasis_ne_unitOrOnes _ _).symm
  · have hm : m ≠ m' := fun e => hij (by rw [e])
    obtain ⟨k, hk⟩ := alphabetBasis_rows_ne (hb.ne hm)
    refine ⟨k, fun k' => ?_⟩
    rw [transvectionAlphabetFrame_labelRow, transvectionAlphabetFrame_labelRow]
    exact hk k'

theorem exists_ne_ne_ne (x y z : Fin 6) : ∃ d : Fin 6, d ≠ x ∧ d ≠ y ∧ d ≠ z := by
  by_contra hno
  push Not at hno
  have hsub : (univ : Finset (Fin 6)) ⊆ {x, y, z} := by
    intro d _
    by_cases hx : d = x
    · simp [hx]
    · by_cases hy : d = y
      · simp [hy]
      · simp [hno d hx hy]
  have h1 := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : ({x, y, z} : Finset (Fin 6)).card ≤ 3 := card_le_three
  omega

theorem transvectionAt_apply_eq_zero {a a' k d : Fin 6} (hda : d ≠ a) (hda' : d ≠ a')
    (hdk : d ≠ k) : transvectionAt a a' k d = 0 := by
  by_cases hk : k = a
  · rw [hk]
    simp [transvectionAt, hda, hda']
  · simp [transvectionAt, hk, hdk]

/-- The vector `e_a + e_(a')` is no vector of `J - I`. -/
theorem transvectionAt_ne_complementBasis {a a' : Fin 6} (k' : Fin 6) :
    transvectionAt a a' a ≠ complementBasis k' := by
  intro h
  obtain ⟨d, hda, hda', hdk⟩ := exists_ne_ne_ne a a' k'
  have h1 := congrFun h d
  simp [complementBasis, hdk, transvectionAt_apply_eq_zero hda hda' hda] at h1

/-- The vector `e_a + e_(a')` is no vector of the alphabet. -/
theorem transvectionAt_ne_unitOrOnes {a a' : Fin 6} (ha : a ≠ a') (o : Option (Fin 6)) :
    transvectionAt a a' a ≠ unitOrOnes o := by
  intro h
  rcases o with _ | t
  · obtain ⟨d, hda, hda'⟩ := exists_ne_ne a a'
    have h1 := congrFun h d
    simp [transvectionAt, unitOrOnes, hda, hda'] at h1
  · by_cases ht : t = a
    · have h1 := congrFun h a'
      simp [transvectionAt, unitOrOnes, ht, Ne.symm ha] at h1
    · have h1 := congrFun h a
      simp [transvectionAt, unitOrOnes, ha, Ne.symm ht] at h1

/-- The vector `J - e_a` is no vector of `T_(a a')`. -/
theorem complementBasis_ne_transvectionAt {a a' : Fin 6} (k' : Fin 6) :
    complementBasis a ≠ transvectionAt a a' k' := by
  intro h
  obtain ⟨d, hda, hda', hdk⟩ := exists_ne_ne_ne a a' k'
  have h1 := congrFun h d
  simp [complementBasis, hda, transvectionAt_apply_eq_zero hda hda' hdk] at h1

/-- The vector `e_a` is no vector of `T_(a a')`. -/
theorem single_ne_transvectionAt {a a' : Fin 6} (ha : a ≠ a') (k' : Fin 6) :
    (Pi.single a 1 : Fin 6 → ZMod 2) ≠ transvectionAt a a' k' := by
  intro h
  by_cases hk : k' = a
  · have h1 := congrFun h a'
    rw [hk] at h1
    simp [transvectionAt, Ne.symm ha] at h1
  · have h1 := congrFun h a
    simp [transvectionAt, hk, Ne.symm hk] at h1

/-- The vector `J` is no vector of `T_(a a')`. -/
theorem allOnesRowAt_self_ne_transvectionAt {a a' : Fin 6} (s k' : Fin 6) :
    allOnesRowAt s s ≠ transvectionAt a a' k' := by
  intro h
  obtain ⟨d, hda, hda', hdk⟩ := exists_ne_ne_ne a a' k'
  have h1 := congrFun h d
  simp [allOnesRowAt_self, transvectionAt_apply_eq_zero hda hda' hdk] at h1

/-- **The five rows of the frame are pairwise distinct as sets.** -/
theorem transvectionAlphabetFrame_rows_ne (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {a a' : Fin 6} (ha : a ≠ a') :
    ∀ i j : Fin 5, i ≠ j →
      ∃ k, ∀ k', transvectionAlphabetFrame b a a' i k ≠ transvectionAlphabetFrame b a a' j k' := by
  intro i j hij
  by_cases hi : i = 4
  · subst hi
    have hj : j ≠ 4 := fun e => hij e.symm
    refine ⟨a, fun k' => ?_⟩
    rcases eq_zero_or_eq_transvectionLabelRow j hj with rfl | ⟨m, rfl⟩
    · exact transvectionAt_ne_complementBasis k'
    · rw [transvectionAlphabetFrame_labelRow, alphabetBasis_eq_unitOrOnes]
      exact transvectionAt_ne_unitOrOnes ha _
  by_cases hj : j = 4
  · subst hj
    rcases eq_zero_or_eq_transvectionLabelRow i hi with rfl | ⟨m, rfl⟩
    · exact ⟨a, fun k' => complementBasis_ne_transvectionAt k'⟩
    · rcases hbm : b m with _ | s
      · refine ⟨a, fun k' => ?_⟩
        rw [transvectionAlphabetFrame_labelRow, hbm]
        exact single_ne_transvectionAt ha k'
      · refine ⟨s, fun k' => ?_⟩
        rw [transvectionAlphabetFrame_labelRow, hbm]
        exact allOnesRowAt_self_ne_transvectionAt s k'
  exact transvectionAlphabetFrame_rows_ne_of_ne_four b hb a a' i j hij hi hj

/-- **Every frame of the class lies in the remainder of `R2' 5`.** -/
theorem remainderSix_transvectionAlphabetFrame (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {a a' : Fin 6} (ha : a ≠ a') :
    RemainderSix (transvectionAlphabetFrame b a a') := by
  have hker : ∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 →
      LinearMap.ker (Matrix.mulVecLin P) = ⊥ := fun P hP =>
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  refine ⟨fun i => ?_, fun P hP π hW => ?_, fun e P hP π hW => ?_, fun e c π h => ?_⟩
  · fin_cases i
    · exact linearIndependent_complementBasis ⟨3, rfl⟩
    · exact linearIndependent_alphabetBasis (b 0)
    · exact linearIndependent_alphabetBasis (b 1)
    · exact linearIndependent_alphabetBasis (b 2)
    · exact linearIndependent_transvectionAt ha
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
      (transvectionAlphabetFrame_rows_ne_of_ne_four b hb a a' j1 j2 h12 hj14 hj24) c π
      (h j1 (hout j1 hj1)) (h j2 (hout j2 hj2))

/-- **The transvection row on the whole class**: every frame `(J - I, B_1, B_2, B_3, T_(a a'))` with
pairwise distinct `B_i` from `{e, uJ_0, ..., uJ_5}` and `a ≠ a'` lies in the remainder of `R2' 5`
, has five pairwise distinct rows and a chain, lies outside the remainder after the
chain law, and is placed. -/
theorem transvectionAlphabetFrame_mem_remainder_placed (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) {a a' : Fin 6} (ha : a ≠ a') :
    RemainderSix (transvectionAlphabetFrame b a a') ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k',
        transvectionAlphabetFrame b a a' i k ≠ transvectionAlphabetFrame b a a' j k') ∧
      (∃ i0, CodimTwoChain (transvectionAlphabetFrame b a a') i0) ∧
      ¬ ChainRemainderSix (transvectionAlphabetFrame b a a') ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (transvectionAlphabetFrame b a a') σ) := by
  obtain ⟨i0, hi0⟩ := exists_codimTwoChain_transvectionAlphabetFrame b hb ha
  have hR := remainderSix_transvectionAlphabetFrame b hb ha
  exact ⟨hR, transvectionAlphabetFrame_rows_ne b hb ha, ⟨i0, hi0⟩, fun h => h.2 i0 hi0,
    exists_columnNormal_of_codimTwoChain _ i0 hi0 (hR.1 i0)⟩

end RotaBinary
