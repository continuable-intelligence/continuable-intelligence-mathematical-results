import RotaBinary.OnesExchangeCover
import RotaBinary.AllOnesFramePlaced

/-!
# The orbit of the one-exchange frames is placed

**The orbit.** `OnesExchangeOrbit A` says that a change of coordinates `P` with `det P ≠ 0`, a
renumbering `τ` of the rows and orders `π` inside the rows carry `A` to a frame
`onesExchangeFrame b t k v = (J - I, B_(b 0), B_(b 1), B_(b 2), uJ_t[k → v])` with injective labels
`b` and `v_t ≠ v_k`.

**Transport law** (`exists_columnNormal_of_mulVec_eq_onesExchangeFrame`): a placement `σ` of the
frame (`exists_columnNormal_onesExchangeFrame`) places the moved frame `P *ᵥ A (τ i) (π i ·)`; the
change of coordinates keeps it (`linearIndependent_columnNormal_of_mulVec`), the orders are absorbed
by the placement (`columnNormal_reorder`), the renumbering of the rows by
`exists_columnNormal_of_perm_rows`.

**Orbit invariant** (`meetingTriple_of_onesExchangeOrbit`): three rows that pairwise share a vector,
none of them inside another as a set of vectors (`MeetingTriple`). The rows `B_(b 0)`, `B_(b 1)`,
`B_(b 2)` have it, and an invertible `P`, `τ` and `π` carry it back. The frame
`(e, e, J - I, uJ_0, uJ_0)` has no such triple: its row `J - I` shares no vector with another row,
and its other four rows are two sets (`not_meetingTriple_allOnesFrame`).

**Result.** Every member of the orbit is placed; the orbit meets the remainder after the chain law
(`exists_chainRemainderSix_onesExchangeOrbit`); the remainder has a placed member outside the orbit
(`exists_chainRemainderSix_not_onesExchangeOrbit`); `R2' 5` is the placement of the
remainder outside the orbit (`r2'_five_iff_outside_onesExchangeOrbit`).

## decide sites

The inequalities of fixed indices `(3 : Fin 6) ≠ 2`, `(0 : Fin 3) ≠ 1`, `(0 : Fin 3) ≠ 2`,
`(1 : Fin 3) ≠ 2`, of the fixed labels `none`, `some 0`, `some 1`, and the fixed values of `e_3` at
`2` and `3` in `onesExchangeOrbit_complementUnitFrame`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The orbit of the frames `(J - I, B_(b 0), B_(b 1), B_(b 2), uJ_t[k → v])` with injective labels
and `v_t ≠ v_k` under a change of coordinates `P`, a renumbering `τ` of the rows and orders `π`
inside the rows. -/
def OnesExchangeOrbit (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) : Prop :=
  ∃ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 ∧
    ∃ (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)) (b : Fin 3 → Option (Fin 6)),
      Function.Injective b ∧ ∃ (t k : Fin 6) (v : Fin 6 → ZMod 2), v t ≠ v k ∧
        ∀ i k', P *ᵥ A (τ i) (π i k') = onesExchangeFrame b t k v i k'

/-- **Orders inside the rows** are absorbed by the placement. -/
theorem columnNormal_reorder {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (π σ : Fin n → Equiv.Perm (Fin (n + 1))) :
    columnNormal (fun i k => A i (π i k)) σ = columnNormal A fun i => (σ i).trans (π i) :=
  rfl

/-- **Transport law**: a frame carried by an invertible `P`, a renumbering `τ` of the rows and
orders `π` inside the rows to a one-exchange frame with injective labels and `v_t ≠ v_k` is
placed. -/
theorem exists_columnNormal_of_mulVec_eq_onesExchangeFrame
    (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0)
    (τ : Equiv.Perm (Fin 5)) (π : Fin 5 → Equiv.Perm (Fin 6)) (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) (t k : Fin 6) (v : Fin 6 → ZMod 2) (hv : v t ≠ v k)
    (hA : ∀ i k', P *ᵥ A (τ i) (π i k') = onesExchangeFrame b t k v i k') :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, hσ⟩ := exists_columnNormal_onesExchangeFrame b hb t k v hv
  have hframe : (fun i k' => P *ᵥ A (τ i) (π i k')) = onesExchangeFrame b t k v :=
    funext fun i => funext fun k' => hA i k'
  have hmoved : LinearIndependent (ZMod 2)
      (columnNormal (fun i k' => P *ᵥ A (τ i) (π i k')) σ) := by
    rw [hframe]
    exact hσ
  have hre : LinearIndependent (ZMod 2) (columnNormal (fun i k' => A (τ i) (π i k')) σ) :=
    linearIndependent_columnNormal_of_mulVec (fun i k' => A (τ i) (π i k')) σ P hP hmoved
  refine exists_columnNormal_of_perm_rows A τ ⟨fun i => (σ i).trans (π i), ?_⟩
  rw [← columnNormal_reorder (fun i => A (τ i)) π σ]
  exact hre

/-- **Every member of the orbit is placed.** -/
theorem exists_columnNormal_of_onesExchangeOrbit (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (h : OnesExchangeOrbit A) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨P, hP, τ, π, b, hb, t, k, v, hv, hA⟩ := h
  exact exists_columnNormal_of_mulVec_eq_onesExchangeFrame A P hP τ π b hb t k v hv hA

/-- The frame `(J - I, e, uJ_0, uJ_1, uJ_2)` is the one-exchange frame with labels
`(none, some 0, some 1)`, `t = 2`, `k = 3` and `v = e_3`. -/
theorem complementUnitFrame_eq_onesExchangeFrame :
    complementUnitFrame = onesExchangeFrame ![none, some 0, some 1] 2 3 (Pi.single 3 1) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · have h3 : allOnesRowAt 2 3 = Pi.single 3 1 := allOnesRowAt_of_ne (by decide)
    change allOnesRowAt 2 = Function.update (allOnesRowAt 2) 3 (Pi.single 3 1)
    rw [← h3, Function.update_eq_self]

/-- **The orbit is not empty**: it holds `(J - I, e, uJ_0, uJ_1, uJ_2)` with `P = 1`. -/
theorem onesExchangeOrbit_complementUnitFrame : OnesExchangeOrbit complementUnitFrame := by
  refine ⟨1, by rw [det_one]; exact one_ne_zero, 1, fun _ => 1, ![none, some 0, some 1],
    vecThree_injective (by decide) (by decide) (by decide), 2, 3, Pi.single 3 1, by decide, ?_⟩
  intro i k'
  rw [one_mulVec, complementUnitFrame_eq_onesExchangeFrame]
  rfl

/-- **The orbit meets the remainder after the chain law.** -/
theorem exists_chainRemainderSix_onesExchangeOrbit :
    ∃ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A ∧ OnesExchangeOrbit A :=
  ⟨complementUnitFrame, chainRemainderSix_complementUnitFrame,
    onesExchangeOrbit_complementUnitFrame⟩

/-- Rows `i` and `j` share a vector. -/
def RowsMeet (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i j : Fin 5) : Prop :=
  ∃ k k', A i k = A j k'

/-- Row `i` holds a vector that row `j` does not hold. -/
def RowNotIn (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i j : Fin 5) : Prop :=
  ∃ k, ∀ k', A i k ≠ A j k'

/-- Three rows that pairwise share a vector, none of them inside another as a set of vectors. -/
def MeetingTriple (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) : Prop :=
  ∃ i j l : Fin 5, RowsMeet A i j ∧ RowsMeet A i l ∧ RowsMeet A j l ∧
    RowNotIn A i j ∧ RowNotIn A i l ∧ RowNotIn A j l

/-- An invertible matrix is injective on vectors. -/
theorem eq_of_mulVec_eq_of_det_ne_zero {P : Matrix (Fin 6) (Fin 6) (ZMod 2)} (hP : P.det ≠ 0)
    {x y : Fin 6 → ZMod 2} (h : P *ᵥ x = P *ᵥ y) : x = y := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  have e : ∀ z : Fin 6 → ZMod 2, P⁻¹ *ᵥ (P *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [← e x, ← e y, h]

theorem rowsMeet_of_mulVec {A B : Fin 5 → Fin 6 → Fin 6 → ZMod 2}
    {P : Matrix (Fin 6) (Fin 6) (ZMod 2)} (hP : P.det ≠ 0) {τ : Equiv.Perm (Fin 5)}
    {π : Fin 5 → Equiv.Perm (Fin 6)} (hA : ∀ i k', P *ᵥ A (τ i) (π i k') = B i k')
    {i j : Fin 5} (h : RowsMeet B i j) : RowsMeet A (τ i) (τ j) := by
  obtain ⟨k, k', e⟩ := h
  exact ⟨π i k, π j k', eq_of_mulVec_eq_of_det_ne_zero hP (by rw [hA, hA, e])⟩

theorem rowNotIn_of_mulVec {A B : Fin 5 → Fin 6 → Fin 6 → ZMod 2}
    {P : Matrix (Fin 6) (Fin 6) (ZMod 2)} {τ : Equiv.Perm (Fin 5)}
    {π : Fin 5 → Equiv.Perm (Fin 6)} (hA : ∀ i k', P *ᵥ A (τ i) (π i k') = B i k')
    {i j : Fin 5} (h : RowNotIn B i j) : RowNotIn A (τ i) (τ j) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨π i k, fun m e => hk ((π j).symm m) ?_⟩
  rw [← hA, ← hA, Equiv.apply_symm_apply, e]

/-- **The invariant moves back along the orbit.** -/
theorem meetingTriple_of_mulVec {A B : Fin 5 → Fin 6 → Fin 6 → ZMod 2}
    {P : Matrix (Fin 6) (Fin 6) (ZMod 2)} (hP : P.det ≠ 0) {τ : Equiv.Perm (Fin 5)}
    {π : Fin 5 → Equiv.Perm (Fin 6)} (hA : ∀ i k', P *ᵥ A (τ i) (π i k') = B i k')
    (h : MeetingTriple B) : MeetingTriple A := by
  obtain ⟨i, j, l, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨τ i, τ j, τ l, rowsMeet_of_mulVec hP hA h1, rowsMeet_of_mulVec hP hA h2,
    rowsMeet_of_mulVec hP hA h3, rowNotIn_of_mulVec hA h4, rowNotIn_of_mulVec hA h5,
    rowNotIn_of_mulVec hA h6⟩

/-- Two bases of the alphabet share a unit vector off both labels. -/
theorem alphabetBasis_rowsMeet (o o' : Option (Fin 6)) :
    ∃ k k', alphabetBasis o k = alphabetBasis o' k' := by
  obtain ⟨d, hd, hd'⟩ := exists_ne_ne (o.getD 0) (o'.getD 0)
  have h : o ≠ some d := by
    rintro rfl
    exact hd rfl
  have h' : o' ≠ some d := by
    rintro rfl
    exact hd' rfl
  exact ⟨d, d, by rw [alphabetBasis_self_of_ne o d h, alphabetBasis_self_of_ne o' d h']⟩

theorem single_ne_ones (m : Fin 6) : (Pi.single m 1 : Fin 6 → ZMod 2) ≠ fun _ => 1 := by
  obtain ⟨d, hd, -⟩ := exists_ne_ne m m
  intro e
  have h := congrFun e d
  simp [hd] at h

theorem single_ne_single {m m' : Fin 6} (h : m ≠ m') :
    (Pi.single m 1 : Fin 6 → ZMod 2) ≠ Pi.single m' 1 := by
  intro e
  have h1 := congrFun e m
  simp [h] at h1

/-- For two labels `o ≠ o'` the basis `B_o` holds the vector omitted by `B_o'`. -/
theorem alphabetBasis_rowNotIn {o o' : Option (Fin 6)} (h : o ≠ o') :
    ∃ k, ∀ k', alphabetBasis o k ≠ alphabetBasis o' k' := by
  rcases o' with _ | s
  · obtain ⟨s, rfl⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨s, fun k' e => single_ne_ones k' (e.symm.trans (allOnesRowAt_self s))⟩
  · refine ⟨s, fun k' e => ?_⟩
    rw [alphabetBasis_self_of_ne o s h] at e
    by_cases hk : k' = s
    · subst hk
      exact single_ne_ones k' (e.trans (allOnesRowAt_self k'))
    · exact single_ne_single (Ne.symm hk) (e.trans (allOnesRowAt_of_ne hk))

/-- **Every one-exchange frame with injective labels has a meeting triple**, its rows
`1, 2, 3`. -/
theorem meetingTriple_onesExchangeFrame (b : Fin 3 → Option (Fin 6)) (hb : Function.Injective b)
    (t k : Fin 6) (v : Fin 6 → ZMod 2) : MeetingTriple (onesExchangeFrame b t k v) :=
  ⟨1, 2, 3, alphabetBasis_rowsMeet (b 0) (b 1), alphabetBasis_rowsMeet (b 0) (b 2),
    alphabetBasis_rowsMeet (b 1) (b 2),
    alphabetBasis_rowNotIn (o := b 0) (o' := b 1) (hb.ne (by decide)),
    alphabetBasis_rowNotIn (o := b 0) (o' := b 2) (hb.ne (by decide)),
    alphabetBasis_rowNotIn (o := b 1) (o' := b 2) (hb.ne (by decide))⟩

/-- **Orbit invariant**: every member of the orbit has a meeting triple. -/
theorem meetingTriple_of_onesExchangeOrbit {A : Fin 5 → Fin 6 → Fin 6 → ZMod 2}
    (h : OnesExchangeOrbit A) : MeetingTriple A := by
  obtain ⟨P, hP, τ, π, b, hb, t, k, v, -, hA⟩ := h
  exact meetingTriple_of_mulVec hP hA (meetingTriple_onesExchangeFrame b hb t k v)

/-- Off the row `2` the frame `(e, e, J - I, uJ_0, uJ_0)` holds the coordinate basis on the rows
`0, 1` and `uJ_0` on the rows `3, 4`. -/
theorem allOnesFrame_row_of_ne {i : Fin 5} (hi : i ≠ 2) :
    twoWindowFrame complementBasis allOnesRow allOnesRow i =
      if (i : ℕ) < 2 then fun t => Pi.single t 1 else allOnesRow := by
  have hi' : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e)
  unfold twoWindowFrame
  split_ifs <;> rfl

/-- Off the row `2` every vector of `(e, e, J - I, uJ_0, uJ_0)` is `J` or a unit vector. -/
theorem allOnesFrame_vec_of_ne {i : Fin 5} (hi : i ≠ 2) (k : Fin 6) :
    twoWindowFrame complementBasis allOnesRow allOnesRow i k = (fun _ => 1) ∨
      ∃ m, twoWindowFrame complementBasis allOnesRow allOnesRow i k = Pi.single m 1 := by
  rw [allOnesFrame_row_of_ne hi]
  split_ifs
  · exact Or.inr ⟨k, rfl⟩
  · unfold allOnesRow
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩

theorem complementBasis_ne_ones (k : Fin 6) : complementBasis k ≠ fun _ => 1 := by
  intro e
  have h := congrFun e k
  simp [complementBasis] at h

theorem complementBasis_ne_single (k m : Fin 6) : complementBasis k ≠ Pi.single m 1 := by
  obtain ⟨d, hdk, hdm⟩ := exists_ne_ne k m
  intro e
  have h := congrFun e d
  simp [complementBasis, hdk, hdm] at h

/-- The row `J - I` of `(e, e, J - I, uJ_0, uJ_0)` shares no vector with another row. -/
theorem allOnesFrame_not_rowsMeet_two {j : Fin 5} (hj : j ≠ 2) :
    ¬ RowsMeet (twoWindowFrame complementBasis allOnesRow allOnesRow) 2 j := by
  rintro ⟨k, k', e⟩
  rw [twoWindowFrame_two] at e
  rcases allOnesFrame_vec_of_ne hj k' with h | ⟨m, h⟩
  · exact complementBasis_ne_ones k (e.trans h)
  · exact complementBasis_ne_single k m (e.trans h)

theorem allOnesFrame_not_rowsMeet_to_two {j : Fin 5} (hj : j ≠ 2) :
    ¬ RowsMeet (twoWindowFrame complementBasis allOnesRow allOnesRow) j 2 := by
  rintro ⟨k, k', e⟩
  exact allOnesFrame_not_rowsMeet_two hj ⟨k', k, e.symm⟩

theorem not_rowNotIn_of_eq {A : Fin 5 → Fin 6 → Fin 6 → ZMod 2} {i j : Fin 5} (h : A i = A j) :
    ¬ RowNotIn A i j := by
  rintro ⟨k, hk⟩
  exact hk k (by rw [h])

/-- **The frame `(e, e, J - I, uJ_0, uJ_0)` has no meeting triple.** -/
theorem not_meetingTriple_allOnesFrame :
    ¬ MeetingTriple (twoWindowFrame complementBasis allOnesRow allOnesRow) := by
  rintro ⟨i, j, l, hij, hil, -, nij, nil, njl⟩
  have hne : ∀ x y : Fin 5,
      RowNotIn (twoWindowFrame complementBasis allOnesRow allOnesRow) x y →
      RowsMeet (twoWindowFrame complementBasis allOnesRow allOnesRow) x y → x ≠ 2 ∧ y ≠ 2 := by
    intro x y hn hm
    constructor
    · rintro rfl
      have hy : y ≠ 2 := by
        rintro rfl
        exact not_rowNotIn_of_eq rfl hn
      exact allOnesFrame_not_rowsMeet_two hy hm
    · rintro rfl
      have hx : x ≠ 2 := by
        rintro rfl
        exact not_rowNotIn_of_eq rfl hn
      exact allOnesFrame_not_rowsMeet_to_two hx hm
  obtain ⟨hi, hj⟩ := hne i j nij hij
  obtain ⟨-, hl⟩ := hne i l nil hil
  have key : ∀ x y : Fin 5, x ≠ 2 → y ≠ 2 → ((x : ℕ) < 2 ↔ (y : ℕ) < 2) →
      twoWindowFrame complementBasis allOnesRow allOnesRow x =
        twoWindowFrame complementBasis allOnesRow allOnesRow y := by
    intro x y hx hy hxy
    rw [allOnesFrame_row_of_ne hx, allOnesFrame_row_of_ne hy]
    by_cases h2 : (x : ℕ) < 2
    · rw [if_pos h2, if_pos (hxy.1 h2)]
    · rw [if_neg h2, if_neg (mt hxy.2 h2)]
  by_cases a : (i : ℕ) < 2 <;> by_cases b : (j : ℕ) < 2 <;> by_cases c : (l : ℕ) < 2 <;>
    first
    | exact not_rowNotIn_of_eq (key i j hi hj (by tauto)) nij
    | exact not_rowNotIn_of_eq (key i l hi hl (by tauto)) nil
    | exact not_rowNotIn_of_eq (key j l hj hl (by tauto)) njl

/-- **The frame `(e, e, J - I, uJ_0, uJ_0)` lies outside the orbit.** -/
theorem not_onesExchangeOrbit_allOnesFrame :
    ¬ OnesExchangeOrbit (twoWindowFrame complementBasis allOnesRow allOnesRow) := fun h =>
  not_meetingTriple_allOnesFrame (meetingTriple_of_onesExchangeOrbit h)

/-- **The remainder after the chain law has a placed member outside the orbit.** -/
theorem exists_chainRemainderSix_not_onesExchangeOrbit :
    ∃ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A ∧ ¬ OnesExchangeOrbit A ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) :=
  ⟨_, chainRemainderSix_allOnesFrame, not_onesExchangeOrbit_allOnesFrame, _, allOnesFrame_placed⟩

/-- **`R2' 5` is the placement of the remainder outside the orbit.** -/
theorem r2'_five_iff_outside_onesExchangeOrbit :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A →
      ¬ OnesExchangeOrbit A →
        ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_chainRemainderSix]
  constructor
  · intro h A hA _
    exact h A hA
  · intro h A hA
    by_cases hO : OnesExchangeOrbit A
    · exact exists_columnNormal_of_onesExchangeOrbit A hO
    · exact h A hA hO

end RotaBinary
