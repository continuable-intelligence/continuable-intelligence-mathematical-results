import DepolarizingThreshold.ErasureOneUse

/-! One more use of the generators `2` and `3` of the separable step at `p = 10/41`, with the three
slots.

Five generators carry the slots `S1`, `T2`, `-S3`: the half-erasure tables `(e₁, e₂, 2 e₃)` and the
slots `(stepSlotOne i, stepSlotTwo i, stepSlotThree i)` of the four generators of `separableStep`
(`closureOne`, `closureTwo`, `closureThree`). A functional of the three slots (`SlotFunctional`:
integer rows `rowOne`, `rowTwo`, `rowThree`) whose forms are nonnegative on the atoms `S1 - S3`,
`S1`, `S3` of `SideP` times `FlagP`, on the atoms `T2` of `SideQ` times `FlagQ` (through the
exchanges of both sites, `sum_siteGamma_mul_rowForm_flagGamma`), on every qubit table of
`SideP ∩ SideQ` times each of the five generators, and negative on the left sides of the generator
`g`, excludes the identities of the three slots of `g` for one more use of `D_p`
(`SlotFunctional.false_of_slots`). Two fixed functionals do this for the generators `2` and `3`
(`slotFunctionalTwo_certified`, `slotFunctionalThree_certified`). So no
`ValuedRecursionCertificate` at `p = 10/41` whose generators have their three slots among the five
has a generator with the slots of the generator `2` or `3`
(`ValuedRecursionCertificate.not_slots_stepSlot_two`,
`ValuedRecursionCertificate.not_slots_stepSlot_three`).

Tactic marks: `decide +kernel`: 2 sites (`slotFunctionalTwo_certified`,
`slotFunctionalThree_certified`, one fixed object each: the sign of the value, the coefficient
tables of the three atom certificates, the exchanged table of the row `T2`, the five qubit forms
and their certificates); `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-! ### The slot `T2` of the generators as integer tables -/

/-- The slots `T2` of the five generators: `e₂` and the slots of `separableStep`. -/
def closureTwo : Fin 5 → Fin 33 → ℝ :=
  Matrix.vecCons eTwo stepSlotTwo

/-- The slot `T2` of the generator `i`, times `46656 stepScale`. -/
def slotTwoInt (i : Fin 4) (h : Fin 33) : ℤ :=
  ∑ k, stepDualInt i k * ((stepRatioTwo : ℤ) * (123 * dTwoZero k + 83 * dTwoOne k) * fTwo h -
    72 * sideTwoInt k h)

theorem stepSlotTwo_apply (i : Fin 4) (h : Fin 33) :
    stepSlotTwo i h = (slotTwoInt i h : ℝ) / (46656 * stepScale) := by
  have hR := stepRatioTwo_pos.ne'
  simp only [stepSlotTwo, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    stepSideTwo_apply, stepDual_eq, slotTwoInt, Int.cast_sum, Int.cast_mul, Int.cast_sub,
    Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stepScale_two]
  simp only [tableTwo, eTwo]
  field_simp
  ring

/-- The slot `T2` of the generator `l` of the five, times `46656 stepScale`. -/
def closureTwoInt (l : Fin 5) (h : Fin 33) : ℤ :=
  Matrix.vecCons (648 * (stepScale : ℤ) * fTwo h) (fun i => slotTwoInt i h) l

theorem closureTwo_apply (l : Fin 5) (h : Fin 33) :
    closureTwo l h = (closureTwoInt l h : ℝ) / (46656 * stepScale) := by
  refine Fin.cases ?_ (fun i => ?_) l
  · have hs : (stepScale : ℝ) ≠ 0 := stepScale_pos.ne'
    simp only [closureTwo, closureTwoInt, Matrix.cons_val_zero, eTwo]
    push_cast
    field_simp
    ring
  · simp only [closureTwo, closureTwoInt, Matrix.cons_val_succ, stepSlotTwo_apply]

/-! ### The atoms `T2` through the exchanges -/

/-- The coefficient table of a table of rows composed with the exchanges of both sites. -/
def swapTable (M : Fin 5 → Fin 33 → ℤ) (i : Fin 5) (j : Fin 33) : ℤ :=
  ∑ k, ∑ h, gammaD i k * M k h * gammaE j h

theorem sum_mul_sum_exchange (b : Fin 5 → ℝ) (c : Fin 33 → ℝ) (G : Fin 5 → Fin 5 → ℝ)
    (Y : Fin 5 → Fin 33 → ℝ) :
    ∑ k, (∑ i, b i * G i k) * ∑ j, c j * Y k j = ∑ i, ∑ j, (∑ k, G i k * Y k j) * b i * c j := by
  calc ∑ k, (∑ i, b i * G i k) * ∑ j, c j * Y k j
      = ∑ k, ∑ i, ∑ j, b i * G i k * (c j * Y k j) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, b i * G i k * (c j * Y k j) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, b i * G i k * (c j * Y k j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, (∑ k, G i k * Y k j) * b i * c j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring

theorem sum_siteGamma_mul_rowForm_flagGamma (M : Fin 5 → Fin 33 → ℤ) (b : Fin 5 → ℝ)
    (c : Fin 33 → ℝ) :
    ∑ k, siteGamma b k * rowForm (M k) (flagGamma c) =
      tableForm (fun i j => (swapTable M i j : ℝ)) b c := by
  have e1 : ∀ k, rowForm (M k) (flagGamma c) =
      ∑ j, c j * ∑ h, (M k h : ℝ) * (gammaE j h : ℝ) := by
    intro k
    rw [rowForm_apply]
    calc ∑ h, (M k h : ℝ) * flagGamma c h
        = ∑ h, ∑ j, c j * ((M k h : ℝ) * (gammaE j h : ℝ)) := by
          apply Finset.sum_congr rfl
          intro h _
          simp only [flagGamma, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ j, ∑ h, c j * ((M k h : ℝ) * (gammaE j h : ℝ)) := Finset.sum_comm
      _ = ∑ j, c j * ∑ h, (M k h : ℝ) * (gammaE j h : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
  have e2 : ∀ i j, (swapTable M i j : ℝ) =
      ∑ k, (gammaD i k : ℝ) * ∑ h, (M k h : ℝ) * (gammaE j h : ℝ) := by
    intro i j
    simp only [swapTable, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro h _
    ring
  simp only [e1, siteGamma_apply, tableForm, e2]
  exact sum_mul_sum_exchange b c (fun i k => (gammaD i k : ℝ))
    (fun k j => ∑ h, (M k h : ℝ) * (gammaE j h : ℝ))

/-- A table of rows whose exchanged table has a certificate has a nonnegative form on `SideQ`
times `FlagQ`. -/
theorem rowForm_nonneg_of_swapCertificate (M W : Fin 5 → Fin 33 → ℤ)
    (hW : ∀ i j, W i j = swapTable M i j) (P : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)))
    (S : List (ℕ × (Fin 13 → ℤ))) (d : ℕ) (hd : 0 < d)
    (hc : ∀ k h, symTable (fun k h => pairListCoef P k h + singleListCoef S k h) k h =
      d * symTable W k h)
    {t : Fin 5 → ℝ} {e : Fin 33 → ℝ} (ht : SideQ t) (he : FlagQ e) :
    0 ≤ ∑ k, t k * rowForm (M k) e := by
  obtain ⟨b, hb, rfl⟩ := ht
  obtain ⟨c, hc', rfl⟩ := he
  rw [sum_siteGamma_mul_rowForm_flagGamma]
  have e : (fun i j => (swapTable M i j : ℝ)) = fun i j => (W i j : ℝ) := by
    funext i j
    rw [hW]
  rw [e]
  exact tableForm_nonneg_of_certificate W P S d hd hc hb hc'

/-! ### Functionals of the three slots -/

/-- A functional of the three slots with the certificates of its forms: integer rows of the slots
`S1`, `T2`, `-S3` (qubit coordinate, label pair), the exchanged table of the row `T2`, weighted
pairs and label vectors with a scale for the atoms `S1 - S3`, `S3` and `T2`, and the forms on the
qubit tables of the five generators with the forms `p` of their certificates. -/
structure SlotFunctional where
  /-- The row of the slot `S1`. -/
  rowOne : Fin 5 → Fin 33 → ℤ
  /-- The row of the slot `T2`. -/
  rowTwo : Fin 5 → Fin 33 → ℤ
  /-- The row of the slot `-S3`. -/
  rowThree : Fin 5 → Fin 33 → ℤ
  /-- The exchanged table of the row `T2`. -/
  swap : Fin 5 → Fin 33 → ℤ
  /-- The weighted pairs of label vectors of the atom certificate of `S1 - S3`. -/
  atomPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ))
  /-- The weighted label vectors of the atom certificate of `S1 - S3`. -/
  atomSingles : List (ℕ × (Fin 13 → ℤ))
  /-- The scale of the atom certificate of `S1 - S3`. -/
  atomScale : ℕ
  /-- The weighted pairs of label vectors of the atom certificate of `S3`. -/
  negPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ))
  /-- The weighted label vectors of the atom certificate of `S3`. -/
  negSingles : List (ℕ × (Fin 13 → ℤ))
  /-- The scale of the atom certificate of `S3`. -/
  negScale : ℕ
  /-- The weighted pairs of label vectors of the atom certificate of `T2`. -/
  swapPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ))
  /-- The weighted label vectors of the atom certificate of `T2`. -/
  swapSingles : List (ℕ × (Fin 13 → ℤ))
  /-- The scale of the atom certificate of `T2`. -/
  swapScale : ℕ
  /-- The forms on the qubit tables of the five generators, times
  `46656 stepScale · 648 · 121032`. -/
  sideForm : Fin 5 → Fin 5 → ℤ
  /-- The forms `p` of the qubit certificates of the five generators. -/
  side : Fin 5 → Fin 4 → ℤ

namespace SlotFunctional

variable (F : SlotFunctional)

/-- The row of the atoms of `S1 - S3`: the sum of the rows of `S1` and `-S3`. -/
def atom (k : Fin 5) (h : Fin 33) : ℤ :=
  F.rowOne k h + F.rowThree k h

/-- The row of the atoms of `S3`: minus the row of `-S3`. -/
def neg (k : Fin 5) (h : Fin 33) : ℤ :=
  -F.rowThree k h

/-- The functional at the qubit coordinate `k` on the generator `l` of the five, times
`46656 stepScale · 648 · 121032`. -/
def sideTable (l k : Fin 5) : ℤ :=
  ∑ h, ((9 * F.rowOne k h * closureOneInt l h + F.rowTwo k h * closureTwoInt l h) *
      (648 * 121032) + F.rowThree k h * closureThreeInt l h * (46656 * stepScale))

/-- The functional on the left sides of the generator `g`, times
`2214 · 60516 · 46656 stepScale · 648 · 121032`. -/
def value (g : Fin 4) : ℤ :=
  ∑ k, ∑ h, ((123 * dOneZero k + 83 * dOneOne k) * F.rowOne k h * slotOneInt g h *
      (9 * 60516 * (648 * 121032)) +
    (123 * dTwoZero k + 83 * dTwoOne k) * F.rowTwo k h * slotTwoInt g h *
      (60516 * (648 * 121032)) +
    (15129 * dThreeZZ k + 10209 * dThreeZO k + 6889 * dThreeOO k) * F.rowThree k h *
      slotThreeInt g h * (2214 * (46656 * stepScale)))

/-- The fixed checks of a functional at the generator `g`: the value is negative, the three atom
certificates hold, the exchanged table is that of the row `T2`, the forms on the five generators
are those of the rows, and each has its certificate on `SideP ∩ SideQ`. -/
abbrev Certified (g : Fin 4) : Prop :=
  F.value g < 0 ∧ 0 < F.atomScale ∧ 0 < F.negScale ∧ 0 < F.swapScale ∧
    (∀ k h, symTable (fun k h => pairListCoef F.atomPairs k h +
      singleListCoef F.atomSingles k h) k h = (F.atomScale : ℤ) * symTable F.atom k h) ∧
    (∀ k h, symTable (fun k h => pairListCoef F.negPairs k h +
      singleListCoef F.negSingles k h) k h = (F.negScale : ℤ) * symTable F.neg k h) ∧
    (∀ k h, symTable (fun k h => pairListCoef F.swapPairs k h +
      singleListCoef F.swapSingles k h) k h = (F.swapScale : ℤ) * symTable F.swap k h) ∧
    (∀ i j, F.swap i j = swapTable F.rowTwo i j) ∧
    (∀ l k, F.sideTable l k = F.sideForm l k) ∧
    ∀ l, SideCertificate (F.sideForm l) (F.side l) (46656 * stepScale * (648 * 121032))

theorem lhs_eq (g : Fin 4) :
    ∑ k, (tableOne (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowOne k) (stepSlotOne g) +
      tableTwo (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowTwo k) (stepSlotTwo g) +
      tableThree (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowThree k) (stepSlotThree g)) =
      (F.value g : ℝ) / (2214 * 60516 * (46656 * stepScale) * (648 * 121032)) := by
  have hs := stepScale_pos.ne'
  simp only [rowForm_apply, stepSlotOne_apply, stepSlotTwo_apply, stepSlotThree_apply, value,
    Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
  simp only [tableOne, tableTwo, tableThree]
  field_simp
  ring

theorem side_eq (l k : Fin 5) :
    rowForm (F.rowOne k) (closureOne l) + rowForm (F.rowTwo k) (closureTwo l) +
      rowForm (F.rowThree k) (closureThree l) =
      (F.sideTable l k : ℝ) / (46656 * stepScale * (648 * 121032)) := by
  have hs := stepScale_pos.ne'
  simp only [rowForm_apply, closureOne_apply, closureTwo_apply, closureThree_apply, sideTable,
    Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  field_simp
  ring

theorem atom_form (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    ∑ k, s k * (rowForm (F.rowOne k) f + rowForm (F.rowThree k) f) =
      tableForm (fun k h => (F.atom k h : ℝ)) s f := by
  simp only [tableForm, rowForm_apply, atom, Int.cast_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring

theorem one_form (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    ∑ k, s k * rowForm (F.rowOne k) f =
      tableForm (fun k h => (F.atom k h : ℝ)) s f +
        tableForm (fun k h => (F.neg k h : ℝ)) s f := by
  simp only [tableForm, rowForm_apply, atom, neg, Int.cast_add, Int.cast_neg,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring

theorem three_form (s : Fin 5 → ℝ) (f : Fin 33 → ℝ) :
    -∑ k, s k * rowForm (F.rowThree k) f = tableForm (fun k h => (F.neg k h : ℝ)) s f := by
  simp only [tableForm, rowForm_apply, neg, Int.cast_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring

/-- The functional on the qubit tables of one more use of each of the five generators. -/
theorem closure_nonneg {g : Fin 4} (hF : F.Certified g) (l : Fin 5) {t : Fin 5 → ℝ}
    (ht : SideP t) (htq : SideQ t) :
    0 ≤ ∑ k, t k * (rowForm (F.rowOne k) (closureOne l) + rowForm (F.rowTwo k) (closureTwo l) +
      rowForm (F.rowThree k) (closureThree l)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hT, hS⟩ := hF
  have h := sum_nonneg_of_sideCertificate (hS l) ⟨ht, htq⟩
  have e : ∑ k, t k * (rowForm (F.rowOne k) (closureOne l) +
      rowForm (F.rowTwo k) (closureTwo l) + rowForm (F.rowThree k) (closureThree l)) =
      (∑ k, (F.sideForm l k : ℝ) * t k) / (46656 * stepScale * (648 * 121032)) := by
    simp only [side_eq, hT l, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact div_nonneg h (mul_pos (mul_pos (by norm_num) stepScale_pos) (by norm_num)).le

/-- At `η = 83/123` the generator `g` of `separableStep` has no identities of the three slots for
one more use over generators on whose slots a functional certified at `g` is nonnegative at every
qubit table of `SideP ∩ SideQ`, with atoms `S1 - S3`, `S1`, `S3` of `SideP` times `FlagP` and
atoms `T2` of `SideQ` times `FlagQ`. -/
theorem false_of_slots {g : Fin 4} (hF : F.Certified g) {K n : ℕ}
    (E₁ E₂ E₃ : Fin K → Fin 33 → ℝ)
    (hE : ∀ i t, SideP t → SideQ t → 0 ≤ ∑ k, t k * (rowForm (F.rowOne k) (E₁ i) +
      rowForm (F.rowTwo k) (E₂ i) + rowForm (F.rowThree k) (E₃ i)))
    (ρ : Fin K → Fin 5 → ℝ) (aq bq cq nq : Fin n → Fin 5 → ℝ)
    (ae be ce ne : Fin n → Fin 33 → ℝ)
    (hρ : ∀ i, SideP (ρ i) ∧ SideQ (ρ i)) (ha : ∀ r, SideP (aq r) ∧ FlagP (ae r))
    (hb : ∀ r, SideP (bq r) ∧ FlagP (be r)) (hc : ∀ r, SideP (cq r) ∧ FlagP (ce r))
    (hn : ∀ r, SideQ (nq r) ∧ FlagQ (ne r))
    (h₁ : ∀ k, tableOne (1 - 4 * (10 / 41) / 3) k • stepSlotOne g =
      ∑ i, ρ i k • E₁ i + ∑ r, (aq r k • ae r + bq r k • be r))
    (h₂ : ∀ k, tableTwo (1 - 4 * (10 / 41) / 3) k • stepSlotTwo g =
      ∑ i, ρ i k • E₂ i + ∑ r, nq r k • ne r)
    (h₃ : ∀ k, tableThree (1 - 4 * (10 / 41) / 3) k • stepSlotThree g =
      ∑ i, ρ i k • E₃ i + ∑ r, (aq r k • ae r - cq r k • ce r)) : False := by
  obtain ⟨hv, hA0, hC0, hN0, hA, hC, hN, hW, -, -⟩ := hF
  have key : ∀ k, tableOne (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowOne k) (stepSlotOne g) +
      tableTwo (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowTwo k) (stepSlotTwo g) +
      tableThree (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowThree k) (stepSlotThree g) =
      ∑ i, ρ i k * (rowForm (F.rowOne k) (E₁ i) + rowForm (F.rowTwo k) (E₂ i) +
        rowForm (F.rowThree k) (E₃ i)) +
      ∑ r, (aq r k * (rowForm (F.rowOne k) (ae r) + rowForm (F.rowThree k) (ae r)) +
        bq r k * rowForm (F.rowOne k) (be r) - cq r k * rowForm (F.rowThree k) (ce r) +
        nq r k * rowForm (F.rowTwo k) (ne r)) := by
    intro k
    have e1 := congrArg (rowForm (F.rowOne k)) (h₁ k)
    have e2 := congrArg (rowForm (F.rowTwo k)) (h₂ k)
    have e3 := congrArg (rowForm (F.rowThree k)) (h₃ k)
    simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul] at e1 e2 e3
    rw [e1, e2, e3]
    have hP : ∑ i, ρ i k * rowForm (F.rowOne k) (E₁ i) +
        ∑ i, ρ i k * rowForm (F.rowTwo k) (E₂ i) + ∑ i, ρ i k * rowForm (F.rowThree k) (E₃ i) =
        ∑ i, ρ i k * (rowForm (F.rowOne k) (E₁ i) + rowForm (F.rowTwo k) (E₂ i) +
          rowForm (F.rowThree k) (E₃ i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hQ : ∑ r, (aq r k * rowForm (F.rowOne k) (ae r) + bq r k * rowForm (F.rowOne k) (be r)) +
        ∑ r, nq r k * rowForm (F.rowTwo k) (ne r) +
        ∑ r, (aq r k * rowForm (F.rowThree k) (ae r) - cq r k * rowForm (F.rowThree k) (ce r)) =
        ∑ r, (aq r k * (rowForm (F.rowOne k) (ae r) + rowForm (F.rowThree k) (ae r)) +
          bq r k * rowForm (F.rowOne k) (be r) - cq r k * rowForm (F.rowThree k) (ce r) +
          nq r k * rowForm (F.rowTwo k) (ne r)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← hP, ← hQ]
    ring
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => key k
  rw [F.lhs_eq g, Finset.sum_add_distrib] at hsum
  have hρs : 0 ≤ ∑ k, ∑ i, ρ i k * (rowForm (F.rowOne k) (E₁ i) + rowForm (F.rowTwo k) (E₂ i) +
      rowForm (F.rowThree k) (E₃ i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun i _ => hE i (ρ i) (hρ i).1 (hρ i).2
  have hat : 0 ≤ ∑ k, ∑ r, (aq r k * (rowForm (F.rowOne k) (ae r) +
      rowForm (F.rowThree k) (ae r)) + bq r k * rowForm (F.rowOne k) (be r) -
      cq r k * rowForm (F.rowThree k) (ce r) + nq r k * rowForm (F.rowTwo k) (ne r)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun r _ => ?_
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [F.atom_form, F.one_form]
    have e3 := F.three_form (cq r) (ce r)
    have n1 := tableForm_nonneg_of_certificate F.atom F.atomPairs F.atomSingles F.atomScale hA0
      hA (ha r).1 (ha r).2
    have n2 := tableForm_nonneg_of_certificate F.atom F.atomPairs F.atomSingles F.atomScale hA0
      hA (hb r).1 (hb r).2
    have n3 := tableForm_nonneg_of_certificate F.neg F.negPairs F.negSingles F.negScale hC0
      hC (hb r).1 (hb r).2
    have n4 := tableForm_nonneg_of_certificate F.neg F.negPairs F.negSingles F.negScale hC0
      hC (hc r).1 (hc r).2
    have n5 := rowForm_nonneg_of_swapCertificate F.rowTwo F.swap hW F.swapPairs F.swapSingles
      F.swapScale hN0 hN (hn r).1 (hn r).2
    linarith
  have hneg : (F.value g : ℝ) / (2214 * 60516 * (46656 * stepScale) * (648 * 121032)) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hv)
      (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) stepScale_pos)) (by norm_num))
  linarith

end SlotFunctional

/-- Every valued recursion certificate at `p = 10/41` with a generator carrying the three slots of
the generator `g` of `separableStep` has, for a functional certified at `g`, a generator on whose
slots the functional is negative at a qubit table of `SideP ∩ SideQ`. -/
theorem ValuedRecursionCertificate.exists_neg_of_slotFunctional (F : SlotFunctional) {g : Fin 4}
    (hF : F.Certified g)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (j : Fin C.K) (h1 : C.E₁ j = stepSlotOne g) (h2 : C.E₂ j = stepSlotTwo g)
    (h3 : C.E₃ j = stepSlotThree g) :
    ∃ i t, SideP t ∧ SideQ t ∧ ∑ k, t k * (rowForm (F.rowOne k) (C.E₁ i) +
      rowForm (F.rowTwo k) (C.E₂ i) + rowForm (F.rowThree k) (C.E₃ i)) < 0 := by
  by_contra hneg
  simp only [not_exists, not_and, not_lt] at hneg
  refine F.false_of_slots hF C.E₁ C.E₂ C.E₃ (fun i t ht htq => hneg i t ht htq) (C.ρ j)
    (C.aq j) (C.bq j) (C.cq j) (C.nq j) (C.ae j) (C.be j) (C.ce j) (C.ne j) (C.ρ_mem j)
    (C.a_mem j) (C.b_mem j) (C.c_mem j) (C.n_mem j) (fun k => ?_) (fun k => ?_) (fun k => ?_)
  · rw [← h1]
    exact C.slot_one j k
  · rw [← h2]
    exact C.slot_two j k
  · rw [← h3]
    exact C.slot_three j k

/-- No valued recursion certificate at `p = 10/41` whose generators have their three slots among
the five generators has a generator with the slots of the generator `g` of `separableStep`, for a
functional certified at `g`. -/
theorem ValuedRecursionCertificate.not_slots_of_slotFunctional (F : SlotFunctional) {g : Fin 4}
    (hF : F.Certified g)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (hgen : ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₂ i = closureTwo l ∧ C.E₃ i = closureThree l)
    (j : Fin C.K) :
    ¬ (C.E₁ j = stepSlotOne g ∧ C.E₂ j = stepSlotTwo g ∧ C.E₃ j = stepSlotThree g) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨i, t, ht, htq, hlt⟩ :=
    ValuedRecursionCertificate.exists_neg_of_slotFunctional F hF C j h1 h2 h3
  obtain ⟨l, hl1, hl2, hl3⟩ := hgen i
  rw [hl1, hl2, hl3] at hlt
  exact absurd (F.closure_nonneg hF l ht htq) (not_le.mpr hlt)

/-! ### The functionals of the generators `2` and `3` -/

/-- The row of the slot `S1` of the functional of the generator `2`, times `10⁶`. -/
def twoRowOne : Fin 5 → Fin 33 → ℤ :=
  ![![805457430, 0, 2855301, -450281591, 0, 999195169, 0, 0, 2855301, 0, 246458785, -154796066,
      -450281591, 0, -154796066, 787325134, 999195169, 233696155, 0, 113388808, 0, 999195169, 0,
      113388808, 0, 205781462, 999999988, 0, 0, 999195169, 236260288, 999999998, 381922172],
   ![999999714, 0, -199605187, 321267606, 0, 0, 0, 0, -199605187, 0, 983508894, -486146309,
      321267606, 0, -486146309, 999999920, 0, 916167180, 0, 385317795, 0, 0, 0, 385317795, 0,
      816133285, -999999975, 0, 0, 0, 972101236, -999999997, -370916287],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![974098409, 0, -386933758, 275154562, 0, 999195169, 0, 0, -386933758, 0, 990180736, -368372712,
      275154562, 0, -368372712, 999999879, 999195169, 898423168, 0, 316712637, 0, 999195169, 0,
      316712637, 0, 848271383, 999999945, 0, 0, 999195169, 999998973, 999999994, 90078197],
   ![998278990, 0, -243948487, -873906714, 0, 999195169, 0, 0, -243948487, 0, 964392287, -247499203,
      -873906714, 0, -247499203, 999999987, 999195169, 252447254, 0, -382679110, 0, 999195169, 0,
      -382669933, 0, 580120305, 422541941, 0, 0, 999195169, 999999977, 999999966, 12010]]

/-- The row of the slot `T2` of the functional of the generator `2`, times `10⁶`. -/
def twoRowTwo : Fin 5 → Fin 33 → ℤ :=
  ![![-33118835, -27962901, 22516258, 0, -27962901, -25733552, 15281717, 0, 22516258, 15281717,
      -21870102, 3794127, 0, 0, 3794127, -18501548, 168681210, -27053213, -586305, 56028764,
      -586305, -41687360, 0, 56028764, 0, 23874383, 27394615, -69092407, -69092407, -41949854,
      -11273021, 7881584, -52015920],
   ![-49968569, -23497512, 18190253, 0, -23497512, 16229142, 13525267, 0, 18190253, 13525267,
      20556364, 4427734, 0, 0, 4427734, 22419303, 564741308, -32361017, -513093, 47410247, -513093,
      3205740, 0, 47410247, 0, 57862806, 162860392, -47660303, -47660303, 3285846, -20324336,
      148842212, 3252500],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![-27757556, 8403332, -7481201, 0, 8403332, 75255360, -3098781, 0, -7481201, -3098781, 75627486,
      -752755, 0, 0, -752755, 76364251, 660352859, -11296850, 34015, -14207519, 34015, 80638615, 0,
      -14207519, 0, 59539110, 248097662, 26352455, 26352455, 81317241, -15344812, 248297666,
      88005107],
   ![254013058, 351683235, -280233743, 0, 351683235, 600070671, -185965317, 0, -280233743,
      -185965317, 580981121, -34204551, 0, 0, -34204551, 516910004, 999999995, 261256043, 7740421,
      -693676446, 7740421, 803245774, 0, -693676446, 0, 36605797, 719645163, 936788850, 936788850,
      809615406, 59569987, 964013686, 999999999]]

/-- The row of the slot `-S3` of the functional of the generator `2`, times `10⁶`. -/
def twoRowThree : Fin 5 → Fin 33 → ℤ :=
  ![![-463437506, 0, -12075357, 132529143, 0, -805090589, 0, 0, -12075357, 0, -145977780, 52727756,
      132529143, 0, 52727756, -369982523, -804796665, -134850693, 0, -89476838, 0, -804996633, 0,
      -89476838, 0, -199989623, -690990220, 0, 0, -804872139, -153420967, -578879521, -185685658],
   ![-924506320, 0, 60413305, -213305932, 0, 0, 0, 0, 60413305, 0, -578528926, 177207200,
      -213305932, 0, 177207200, -793206248, 0, -530971914, 0, -284735339, 0, 0, 0, -284735339, 0,
      -790007522, 438600205, 0, 0, 0, -631275023, 189043301, 179029025],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![-826921168, 0, 143620467, -151131629, 0, -805090589, 0, 0, 143620467, 0, -582091208, 160557907,
      -151131629, 0, 160557907, -894156562, -804796665, -523123291, 0, -211512486, 0, -804996633, 0,
      -211512486, 0, -818772848, -690114141, 0, 0, -804872139, -649401851, -608789967, -43160890],
   ![-600084437, 0, 198731, 599939305, 0, -804872139, 0, 0, 198731, 0, -6094, -198657, 599939305, 0,
      -198657, -599806238, -805092216, -5997, 0, 3, 0, -804809281, 0, 3, 0, -5996, -422535715, 0, 0,
      -804796665, -802201092, -797999058, -6005]]

/-- The exchanged table of the row `T2` of the functional of the generator `2`. -/
def twoSwap : Fin 5 → Fin 33 → ℤ :=
  ![![12306941312, 9697567320, -7783106256, 7125159186, 9697567320, 19759683564, -5089050828,
      227474388, -7783106256, -5089050828, 19549697508, -19248433164, 7125159186, 227474388,
      -19248433164, 32815707768, 24162251496, 9482168412, 0, -603441468, 0, 25402552164, 0,
      -603441468, 0, 4807517544, 21481092504, 0, 0, 25604219556, 4554453816, 35337086352,
      17202157668],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![13823620020, -7613193888, 5893641972, -3943605609, -7613193888, 5258242008, 4382186508,
      -166242132, 5893641972, 4382186508, 6660261936, 15360920028, -3943605609, -166242132,
      15360920028, 1053810000, 2895565536, 15348761604, 0, 1434585816, 0, 1038659760, 0, 1434585816,
      0, 18747549144, 4357183752, 0, 0, 1064614104, 18434176506, -5071525020, 7263854172],
   ![22273179516, 2722679568, -2423909124, 2140059285, 2722679568, 24382736640, -1004005044,
      11020860, -2423909124, -1004005044, 24503305464, -4603236156, 2140059285, 11020860,
      -4603236156, 28513654668, 26354560356, 22597970490, 0, -243892620, 0, 26126911260, 0,
      -243892620, 0, 19290671640, 25309064628, 0, 0, 26346786084, 21926000322, 29211283044,
      24742017324],
   ![23936115480, 1400084676, -325489644, 234091674, 1400084676, 25838770932, -10799892, 3273156,
      -325489644, -10799892, 28424219868, -340652304, 234091674, 3273156, -340652304, 25986804588,
      27779474844, 26329586436, 0, -85842828, 0, 26796089952, 0, -85842828, 0, 29426973516,
      27102330648, 0, 0, 27139558032, 28250562267, 27354099654, 28298885976]]

/-- The weighted pairs of the atom certificate of `S1 - S3` at the generator `2`. -/
def twoAtomPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
    [(1,
      ![19392049643, 0, -522768813, -18016275627, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![2140203487, 0, -1046413238, 616772040, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 14608796963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 10497783200, -11587555047, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-12539043829, 0, 21156186547, -10769549342, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 110182188, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![56971125, 0, -66366355, 47309760, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![91961805, 0, -44845204, 22756824, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 14608796963, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 101300200, -26069768, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 75014932, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293988840866238,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (7237691697,
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (10466155513,
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4388249269,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1389924882,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (164493976,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3294008418790711,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3294000767946670,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4818811089,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5409141549,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (676838690,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3160296216,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293977911642599,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (10402004166,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3218465225,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4237001862,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293995374992430,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (6989908852,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (6913785690,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3294008418790711,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3294001210630995,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4090505590,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3294006960332070,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 10337877335, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 10337877335, 0, 0, 0, 0, 0, 0, 0, 0]),
     (106871707776752544879,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (106871707776752544879,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 10424895218, 0, 2521990726, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 20313234094, 0, 5694085534, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 14612332254, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 66802620, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 23155811, 0, 35315859, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 123566229, 0, 21681449, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 14612332254, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 79751824, 0, 0, 0, 0, 0]),
     (3294508896112624,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1286869548,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3020508284,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (2407994532,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3294527787415420,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3294509755557168,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3397710152,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (197511720,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
     (3294493166510608,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (2641505510,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]),
     (3294527787415420,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3294512543256784,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 17998769269, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, -17147438409, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 14066139954, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 5557361150, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 14066139954, 0, 0, 0]),
     (15804137808571874346,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5093447261,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (15804137824149359164,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (15804137833643270862,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (15804137824149359164,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9543557934, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19633263969, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131375729, 0, 0]),
     (3298636440665642,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (513566098,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (3298644683380172,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21512805505, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20723850189, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 660262438, 0]),
     (226060453428360524,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (6688903603,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
     (226060439224966784,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14688787089],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7181745998]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69182450]),
     (3862787604644109,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3650074834,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
     (3862795609225894,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S1 - S3` at the generator `2`. -/
def twoAtomSingles : List (ℕ × (Fin 13 → ℤ)) :=
    [(1,
      ![20924058657, 0, -12808494537, -14396363381, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 14617014762, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 29938152751, -15256199097, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 86489570, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3310444133139393,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (10489234153,
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4367686933,
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3310477138564636,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3310410855593355,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2217156890,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3310451364976931,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 10330015823, 0, 0, 0, 0, 0, 0, 0, 0]),
     (106709226905728055199,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 16660095945, 0, -25255261682, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 14619379044, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 104331608, 0, 0, 0, 0, 0]),
     (3300499154165041,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (6129946366,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (3300499416871152,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3300467884165630,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 58504527, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 14619849274, 0, 0, 0]),
     (3422779715039647,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (3422775780920028,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10427899453, 0, 0]),
     (108741087016750130551,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10538082064, 0]),
     (111051173579711520512,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57456798]),
     (3301283688382076,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted pairs of the atom certificate of `S3` at the generator `2`. -/
def twoNegPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
    [(1,
      ![22573250379, 0, 588173843, -6455310215, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![22515708454, 0, -977800132, 7663359899, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 29752364109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 12655237023, -4281068471, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-4551171565, 0, 25177304578, -4399117941, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 18622519029, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![10063483686, 0, -2266241363, 25061388637, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![16741031982, 0, 89361571, -16641806212, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 29752364109, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 127135371, -14359382, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 172623409, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293888581381122,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (6628679535,
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (9623045517,
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3490768094,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4958482836,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (8203765911,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293944017236183,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293914915800188,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (575157422,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3491855457,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2648119730,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (767913770,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293866425323425,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2346619201,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (7090915201,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (15599571175,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293929976884252,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (8970510598,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1507910505,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293944017236183,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293872844883823,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5843312261,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3293893159312890,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 21034296888, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 21034296888, 0, 0, 0, 0, 0, 0, 0, 0]),
     (442441645590319682496,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (442441645590319682496,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 12176477526, 0, 8079579960, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 23972852256, 0, 10498639910, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 29750627864, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 12434146676, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -680160347, 0, 28107005387, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 128754725, 0, -35999835, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 29750627864, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 143105198, 0, 0, 0, 0, 0]),
     (3300014486178768,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4830526672,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3436742976,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (3215119676,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3300001816075712,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3300016835933416,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5476939460,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (5579718324,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3300029747638970,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (11441533840,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]),
     (3300001816075712,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3299992528579910,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 22375845289, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, -10776040394, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 25017852556, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 19585508591, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 25017852556, 0, 0, 0]),
     (259073329159292900373,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12939956826,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (259073329189685199728,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (259073329167951543073,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (259073329189685199728,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12987872637, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26720859048, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 131439969, 0, 0]),
     (3301516082495471,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (10122150152,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
     (3301535101075959,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19042869756, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5457562601, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19124141345, 0]),
     (273853875871652106828,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5269568932,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
     (273853875857225460234,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14288453792],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6888236389]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66869752]),
     (3628311969119456,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4149337888,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
     (3628301535241927,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S3` at the generator `2`. -/
def twoNegSingles : List (ℕ × (Fin 13 → ℤ)) :=
    [(1,
      ![25686504563, 0, -8506687, -25680420634, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 29748327285, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 57694089, -513220, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 81421286, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3299442400957880,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (9141960525,
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12351782738,
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3299447965461639,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3299433926124383,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (9162326146,
      ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3299443683133652,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 21038158818, 0, 0, 0, 0, 0, 0, 0, 0]),
     (442604126472555834492,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 57435464, 0, -57430, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 29747165708, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 57425863, 0, 0, 0, 0, 0]),
     (3294938690691568,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (16185808,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (3294942331047792,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3294938664459419,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 15241111045, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 25545876874, 0, 0, 0]),
     (232291465907125027815,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (232291465901278155164,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21000350336, 0, 0]),
     (441014714233869418496,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20945276833, 0]),
     (438704621614288125119,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57456798]),
     (3301283688382076,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted pairs of the atom certificate of `T2` at the generator `2`. -/
def twoSwapPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
    [(1,
      ![116325496791, 91661659083, -73566123204, 67347190349, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![65330608376, -37479834193, 31494790687, -21046708755, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 115430230974, 9942996179, -51312766312, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-86625892893, 54805511915, -5248256994, 16950037946, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 126428945269, -124174109851, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![67104263141, -6050586936, 47699921562, 51379634612, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 116161072659, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-20661020853, 37662376014, 105108234733, 79601095201, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![88247506307, 128886791351, -70331162539, 38450649040, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 65831962754, 87478513752, -142006024414, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 461568308, -589663889, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 333100073, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3870980779955550,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (36710622333,
      ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5083671708,
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (63486519723,
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (22914883656,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (61426596103,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3584144649,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (53883390709,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3871001619643638,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (61626384942,
      ![0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (31670240991,
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (36511534046,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (17484776913,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (23611674585,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (23972806651,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3871152737341006,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (76399538301,
      ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (21013156126,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (51032988445,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (37041404064,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (31042989598,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3871138628820629,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (17078004810,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (80991083555,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (20614046332,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (114286114000,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3871070305722805,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (47484803408,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (74059408302,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (18386244699,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3870900532202830,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4444231092,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (26273235811,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3871193703636389,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (7704446624,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3871102504285744,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 116957441985, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 13610540389, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 126112114840, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12887633237404166544474,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (21243868197,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12887633237227205683138,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 102106565289, 0, -6498023990, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 82639846948, 0, 9995637195, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 167123899335, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 3416682138, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 72413350800, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 15103835133, 0, 143226710458, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 133376375075, 0, -24423165790, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 169455496402, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 140165956, 0, 0, 0, 0, 0]),
     (3750231728027650,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (36204267942,
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (89025031620,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (50512030979,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
     (3750548467696389,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (20710168650,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3750426828362620,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (15347557960,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (28261353522,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3750293848761998,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (34899680644,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (3750540629792462,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3750420164651670,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 111136784940, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 21553503650, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 129941568034, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4504161386, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 126868953287, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 132969861868, 0, 0, 0]),
     (11267326018666835504280,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (13225483224,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
     (11267326018770872221072,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (46129141228,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (11267326018877486997235,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (11267326018852641637536,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68493322252, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 147960346720, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43580825685, 0, 0]),
     (316339735743989539824,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (466901888,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (316339735769882764359,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 152632385210, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18266767968, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127387512089, 0]),
     (15556892320844757493532,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (10009475520,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (15556892320902026761679,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101303080561],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39419789015]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 130378517129]),
     (8651658247646187608326,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (7436503321,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
     (8651658247621734015237,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `T2` at the generator `2`. -/
def twoSwapSingles : List (ℕ × (Fin 13 → ℤ)) :=
    [(1,
      ![116541240935, 13209138403, -3070841235, 2208544507, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 124496471012, 230436733, -205420256, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 136040805029, -2703025341, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 125795036251, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12736176455264607592028,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (34790566229,
      ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (57402797019,
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (22590942979,
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12736176455310119380540,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3994963717,
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (34242002193,
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12736176455308462909699,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (40855453778,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12736176455445549357471,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 123579641536, 0, 0, 0, 0, 0, 0, 0, 0]),
     (15271927802322627227648,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 120316873883, 0, -784471741, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 122429882713, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 133720409270, 0, 0, 0, 0, 0]),
     (14473536299917022198422,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (20500750225,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (14473536300036701466383,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (14473536299829171726210,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 122064179200, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 122231729863, 0, 0, 0]),
     (14899663843536140238848,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (14899663843584129098063,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124623075118, 0, 0]),
     (15530910851909744014268,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122629830459, 0]),
     (15038075318513374238823,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 124729615937]),
     (15557477091927654081407,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The forms of the functional of the generator `2` on the qubit tables of the five generators. -/
def twoSideForm : Fin 5 → Fin 5 → ℤ :=
  ![![(81306601818511240223510618339303680000000000000000000000000 +
        10 ^ 60 * (622894149057924526817735527235228578497099181497713770623755 +
        10 ^ 60 * (896139354006775803366152132571828620028981314046659982842583 +
        10 ^ 60 * (967034793714164563582523936004931239470005301668637271832776 +
        10 ^ 60 * 593668677274109441004571871892100633497915761666754962421)))),
      (933224849034010264083782842219024640000000000000000000000000 +
        10 ^ 60 * (360328498590222978565565423935812132083091640576726603849488 +
        10 ^ 60 * (249940129496520039421696427213696526378417244577138029436093 +
        10 ^ 60 * (727894151114276315000796000251551464318892969258550844038780 +
        10 ^ 60 * 852724257108408182720296211281832715545487601512287895825)))),
      0,
      (135593078116551382675063130640222720000000000000000000000000 +
        10 ^ 60 * (148965818129851965995723145171613357441046315522444677310800 +
        10 ^ 60 * (597439122439238916499017476588569456093341598003106356552616 +
        10 ^ 60 * (890227771228566388093499513972189065866286036514485384429436 +
        10 ^ 60 * 1539379750385862677908634876870016705598007748030295009072)))),
      (920517017211115649351299276123441920000000000000000000000000 +
        10 ^ 60 * (986382293362020256015457041461476796965195029561952439184872 +
        10 ^ 60 * (97343311909819447274418113034185116593714067141837767764735 +
        10 ^ 60 * (890817832440100761361635798521432577617855248687656885782070 +
        10 ^ 60 * 4747664568017767907910507205309018022730440817140040783133))))],
   ![(575602631578704552609348940518146822217323553280000000000000 +
        10 ^ 60 * (543848100972566865316995679084125797391671612861141517644871 +
        10 ^ 60 * (704848332075672484457382208498143328860831635798074514938284 +
        10 ^ 60 * (548062754677305006923477449414319962523953441066745341944306 +
        10 ^ 60 * 546360624419209279704028464198455882333936381279842736)))),
      (515489922615683168686508006808753634214990968320000000000000 +
        10 ^ 60 * (911250894656387727817012454619732470848013974794192007569726 +
        10 ^ 60 * (908077470646293438611858172612810522638998810324638154981151 +
        10 ^ 60 * (54725450169764023748287773277625750432649482490448460383792 +
        10 ^ 60 * 2114778992485908827018835822675029012334181633780047255)))),
      0,
      (248964314449298047493095348975726285066925934080000000000000 +
        10 ^ 60 * (229979624275125695261528684697254745316446350498482201564259 +
        10 ^ 60 * (85723040404298691222852072284479301523167586414797475796406 +
        10 ^ 60 * (318979018660003974698180241607042454139892245809885484689089 +
        10 ^ 60 * 1991647127627378253523622140267135003569634771942353494)))),
      (368775797047054131304741124439214159220734310400000000000000 +
        10 ^ 60 * (175597407756912942602689873749244287895804718292966019287662 +
        10 ^ 60 * (458868444102169406304678331201175542215240293608095486820005 +
        10 ^ 60 * (521527504563083416189567555191119056971512788403775830496756 +
        10 ^ 60 * 755325988961721585062461061831116304730512096551421521))))],
   ![-(407659936433878147060518068728878885129057666560000000000000 +
        10 ^ 60 * (214306982071920780296103917679365688328865907500943597872222 +
        10 ^ 60 * (20179426765045770874983865520256207121215724599732405619632 +
        10 ^ 60 * (621435621760929949017512290987818042611749441471547362135794 +
        10 ^ 60 * 31796937908507200941394255508620850468108681542060532)))),
      (56923393224679586196120869803049800075415754240000000000000 +
        10 ^ 60 * (137362400985452521491396561425512612148478041044029142618134 +
        10 ^ 60 * (947043876788816267047538639044729563323634346725176634607990 +
        10 ^ 60 * (111656642583650657214896412267680201733618121411093504917219 +
        10 ^ 60 * 6296782285681255394504684406452561352298434137817626)))),
      0,
      (380153740263522680113746849477862193119729139200000000000000 +
        10 ^ 60 * (815985435223940435655963269804237642652921982014944319578538 +
        10 ^ 60 * (560016116990679932907533544693511513152336163236077851374896 +
        10 ^ 60 * (57320850065212485916984027464505263968286560578651006532369 +
        10 ^ 60 * 76562702344464510998723329591344497674539213753022918)))),
      (643215103289711532952999889976061624579188480000000000000000 +
        10 ^ 60 * (944495824633888883909413852730073505848889746095666145450115 +
        10 ^ 60 * (160267381937316971462688847562849133096203952367809178129843 +
        10 ^ 60 * (93454752407208328322389022635527403045721913799688879723190 +
        10 ^ 60 * 819827485320544349783247614839443955439771592261841828))))],
   ![-(609560554028410305812913082693809959485096107520000000000000 +
        10 ^ 60 * (939391180443643885974642616008220681105267095633547019426680 +
        10 ^ 60 * (444420855380903935358032051419394540903397088510682167940221 +
        10 ^ 60 * (622326091114320370883154574999420543590391422026517105562419 +
        10 ^ 60 * 76331528465735044090564931695482977466688241038900282)))),
      -(740052787640469160060086688352489332967650470400000000000000 +
        10 ^ 60 * (290402845559828795985842873046866771174442045512936348970063 +
        10 ^ 60 * (851874421231629326409623596854235045744884220118502618285006 +
        10 ^ 60 * (837874340047076907399623133525001110800571786260992810054387 +
        10 ^ 60 * 38118496298982472314928903591014054700565490905313835)))),
      0,
      (648277370379622475697104723118685462363421058560000000000000 +
        10 ^ 60 * (830113654596082884665931024865743644119645315682615637913830 +
        10 ^ 60 * (543480566116668472800648741258258504257099712711927450380738 +
        10 ^ 60 * (378451122048619391462763822046422242977786822279887475395385 +
        10 ^ 60 * 130964449833735091334710625167090284600688843480662418)))),
      (554896903498618517788706699461164815042830284800000000000000 +
        10 ^ 60 * (133217121643475990072001748062654567930067088798537654292609 +
        10 ^ 60 * (713897690546204036547598546793736109152205708019705996642089 +
        10 ^ 60 * (606043211884123511899736100013252779775487642802724227985021 +
        10 ^ 60 * 1029269729355267286461287386477301902260179296380216890))))],
   ![(47010984213131480609730738205605382422251571200000000000000 +
        10 ^ 60 * (152381433556701701358309087415610714866552046948365916815873 +
        10 ^ 60 * (638306769233640536636233600498326618479492221297667597911754 +
        10 ^ 60 * (235988751085242401928275860638977830487402125913132325130933 +
        10 ^ 60 * 558585258369739686478453078591368505678025055759770514)))),
      (724743786626632854707687308430269029998388828160000000000000 +
        10 ^ 60 * (599530727029726578005389494741602076647435437375480012201899 +
        10 ^ 60 * (449053075579017571209352459377409251581880280797612094646553 +
        10 ^ 60 * (996521411019246571807390094468102076885036485448961007831220 +
        10 ^ 60 * 332518299591030336748915714514386099394707188439665113)))),
      0,
      (181754031565557581248463886145195841606423828480000000000000 +
        10 ^ 60 * (424568645165728641391359881533879726537061705259734393160606 +
        10 ^ 60 * (666629858654638258970169249980377285055339612555234653018232 +
        10 ^ 60 * (242634044006078798050360663792521819487188748166369344085853 +
        10 ^ 60 * 122888721929432523472788833168931638103821695709244080)))),
      (110070141394390884310545546266657891313966284800000000000000 +
        10 ^ 60 * (756361591764927982083946243328977585329955994154362340578606 +
        10 ^ 60 * (430869745108586166746400136948506365684314520226188737372499 +
        10 ^ 60 * (571208240994689468350906664888862519636212221920660823384036 +
        10 ^ 60 * 713945407269268135950771603756632329617776738667447702))))]]

/-- The forms `p` of the qubit certificates at the generator `2`. -/
def twoSide : Fin 5 → Fin 4 → ℤ :=
  ![![353673124, 111520173, 1090958406, 1842563841], ![5994, 3, 5998, 5992], ![5992, 0, 5992, 5992],
    ![5992, 0, 5992, 5992], ![470645, 131167, 43022, 5992]]

/-- The functional of the generator `2`. -/
def slotFunctionalTwo : SlotFunctional where
  rowOne := twoRowOne
  rowTwo := twoRowTwo
  rowThree := twoRowThree
  swap := twoSwap
  atomPairs := twoAtomPairs
  atomSingles := twoAtomSingles
  atomScale := 1099511627776
  negPairs := twoNegPairs
  negSingles := twoNegSingles
  negScale := 1099511627776
  swapPairs := twoSwapPairs
  swapSingles := twoSwapSingles
  swapScale := 1099511627776
  sideForm := twoSideForm
  side := twoSide


/-- The row of the slot `S1` of the functional of the generator `3`, times `10⁶`. -/
def threeRowOne : Fin 5 → Fin 33 → ℤ :=
  ![![795130376, 0, -20640951, -666367169, 0, 999998875, 0, 0, -20640951, 0, 236523444, -19716700,
      -666367169, 0, -19716700, 998834192, 999998875, 168544475, 0, 3449630, 0, 999998875, 0,
      3449630, 0, 227832499, 999998944, 0, 0, 999998875, 364457142, 999999104, 987744331],
   ![526852261, 0, -86685647, 208131778, 0, 0, 0, 0, -86685647, 0, 971602163, -119097661, 208131778,
      0, -119097661, 917411842, 0, 689588822, 0, -1430838, 0, 0, 0, -1430838, 0, 944584581,
      -395166574, 0, 0, 0, 999642125, -997995697, 64365748],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![999999335, 0, -97528254, -59963266, 0, 999998875, 0, 0, -97528254, 0, 999999355, -154561691,
      -59963266, 0, -154561691, 999999611, 999998875, 710488849, 0, -23092292, 0, 999998875, 0,
      -23092292, 0, 986321624, 999998834, 0, 0, 999998875, 999998953, 999999278, 230763815],
   ![996708221, 0, -4888031, -943046576, 0, 999998875, 0, 0, -4888031, 0, 574449057, -244096707,
      -943046576, 0, -244096707, 999999997, 999998875, 3477815, 0, -40178619, 0, 999998875, 0,
      -40178619, 0, 465991915, 12684, 0, 0, 999998875, 999999966, 999999988, 12638]]

/-- The row of the slot `T2` of the functional of the generator `3`, times `10⁶`. -/
def threeRowTwo : Fin 5 → Fin 33 → ℤ :=
  ![![-3851639, -5026895, 10647911, 0, -5026895, -8433195, 2005201, 0, 10647911, 2005201, -12447352,
      5296095, 0, 0, 5296095, -7453785, -9651234, -92393, -410760, 14984103, -410760, -11007794, 0,
      14984103, 0, 4045492, -24707203, -8356491, -8356491, -11078976, 519468, -23408757, -18848542],
   ![-9315630, -4276612, 8095193, 0, -4276612, 2924610, 1672923, 0, 8095193, 1672923, 876659,
      4714935, 0, 0, 4714935, 4028592, 107380904, -2941924, -285122, 11509262, -285122, 756172, 0,
      11509262, 0, 13400406, 17514363, -1581089, -1581089, 774819, -2614170, 18841160, -3071876],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![-8801398, 1507137, -2928131, 0, 1507137, 20223392, -315313, 0, -2928131, -315313, 21613686,
      -1107057, 0, 0, -1107057, 20578527, 190854645, -4783747, 16634, -3602515, 16634, 21141151, 0,
      -3602515, 0, 16799083, 73403648, 4987557, 4987557, 21319329, -4906878, 71535628, 24479529],
   ![1909710, 62218236, -139692734, 0, 62218236, 179673876, -26168272, 0, -139692734, -26168272,
      245156472, -61975860, 0, 0, -61975860, 170865015, 999999908, -21078330, 6371760, -198767263,
      6371760, 211405454, 0, -198767263, 0, 32918036, 598476270, 154333780, 154333780, 213100804,
      -30396801, 586097925, 335012670]]

/-- The row of the slot `-S3` of the functional of the generator `3`, times `10⁶`. -/
def threeRowThree : Fin 5 → Fin 33 → ℤ :=
  ![![-360820332, 0, -9588571, 255741740, 0, -476971080, 0, 0, -9588571, 0, -115226376, -14816790,
      255741740, 0, -14816790, -443812829, -476991553, -81440902, 0, -17185845, 0, -476951145, 0,
      -17185845, 0, -190434958, -467055526, 0, 0, -476934860, -159381023, -419037417, -461802463],
   ![-283769321, 0, -32167480, -205847813, 0, 0, 0, 0, -32167480, 0, -475525769, -53084436,
      -205847813, 0, -53084436, -479541414, 0, -336633624, 0, -62953612, 0, 0, 0, -62953612, 0,
      -762505797, 112525055, 0, 0, 0, -405094151, 231194447, -59926874],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![-521676290, 0, -21744425, -41060103, 0, -476971080, 0, 0, -21744425, 0, -490882880, -50399704,
      -41060103, 0, -50399704, -574484592, -476991553, -347984907, 0, -56938543, 0, -476951145, 0,
      -56938543, 0, -763421955, -474997631, 0, 0, -476934860, -435299458, -425460072, -138810672],
   ![-389925562, 0, -17332254, 378242453, 0, -476934860, 0, 0, -17332254, 0, -206367419, 105954940,
      378242453, 0, 105954940, -405572838, -477234437, -1626567, 0, 18875205, 0, -476940885, 0,
      18875205, 0, -219947118, -6342, 0, 0, -476991553, -475693558, -472213605, -6319]]

/-- The exchanged table of the row `T2` of the functional of the generator `3`. -/
def threeSwap : Fin 5 → Fin 33 → ℤ :=
  ![![4914444788, 1696242168, -4114112976, 1499767740, 1696242168, 5826634020, -763214328,
      210362616, -4114112976, -763214328, 8025027264, -5898832380, 1499767740, 210362616,
      -5898832380, 10788784308, 6676243692, 5585431086, 0, -1665121104, 0, 6679526940, 0,
      -1665121104, 0, 1828322892, 6430441068, 0, 0, 6733031724, 5451084189, 7431559002, 5603844276],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0],
   ![2708446320, -1385622288, 2622842532, -174257973, -1385622288, 947573640, 542027052, -92379528,
      2622842532, 542027052, 284037516, 3729000888, -174257973, -92379528, 3729000888, -995287824,
      431150256, 1949629500, 0, 1527638940, 0, 244999728, 0, 1527638940, 0, 4341731544, 511294680,
      0, 0, 251041356, 1895255091, -22223322, 1305263808],
   ![6288275052, 488312388, -948714444, 406686825, 488312388, 6552379008, -102161412, 5389416,
      -948714444, -102161412, 7002834264, -1167214860, 406686825, 5389416, -1167214860, 7931367396,
      6997336956, 6589300104, 0, -358686468, 0, 6849732924, 0, -358686468, 0, 5442902892,
      6819286320, 0, 0, 6907462596, 6720662502, 7241588892, 6667442748],
   ![6626772672, 208971576, 123771024, 74141514, 208971576, 6860400624, -1123416, 3757104,
      123771024, -1123416, 7082881056, 121497300, 74141514, 3757104, 121497300, 7169833584,
      7286819688, 7004048373, 0, 206156664, 0, 7019053920, 0, 206156664, 0, 7559942760, 7095752442,
      0, 0, 7108940808, 7266867534, 7321427676, 7247041164]]

/-- The weighted pairs of the atom certificate of `S1 - S3` at the generator `3`. -/
def threeAtomPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
    [(1,
      ![21852354424, 0, -1521012807, -20660814166, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![6115416990, 0, -3528439823, -2932092738, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 23980650381, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 11447729345, -6061930245, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-3867496222, 0, 23354332682, -9641026484, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 12109197017, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![13996747861, 0, -1216943649, 10050142890, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![16662934842, 0, -132495853, -16269723864, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 23980650381, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 634574637, -738484136, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 232285560, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549546202857200,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (896705096,
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2176345520,
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5956606960,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (8767324152,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1793971440,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549556786588759,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549553782731026,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (810297323,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4882921072,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2041606579,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3289751398,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549576410991505,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (746271375,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3573129249,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5113409846,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549570871430585,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1711083285,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4644010974,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549556786588759,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549563599232747,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3243934556,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3549555581927938,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 16956600956, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 16956600956, 0, 0, 0, 0, 0, 0, 0, 0]),
     (287526315969966461936,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (287526315969966461936,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 9786106465, 0, -1543323503, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 19828025869, 0, -2628742375, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 23981108178, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 6223638176, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -2324241853, 0, 15431788848, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 145181555, 0, -33422651, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 23981108178, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 160485879, 0, 0, 0, 0, 0]),
     (3511579294548954,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3836360945,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2317953261,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (4571984263,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3511571903268796,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3511586192554714,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (8420033853,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (603951319,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3511585077725519,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (10938683564,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]),
     (3511571903268796,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3511562470908827,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 19310475347, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, -8046607633, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 19027136927, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 17303583617, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 19027136927, 0, 0, 0]),
     (213083026902947500180,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (7642907779,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (213083026924893077311,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (213083026897280641371,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (213083026924893077311,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14313913886, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22834859002, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8880733563, 0, 0]),
     (20595446672102621488,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (11748438860,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
     (20595446681771623287,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23063750322, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18277749256, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13812996363, 0]),
     (106837551228886413996,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4419500432,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (106837551216311304119,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22972454465],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106227081]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7109622388]),
     (50545535246337773896,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (7393915447,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
     (50545535238966781416,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S1 - S3` at the generator `3`. -/
def threeAtomSingles : List (ℕ × (Fin 13 → ℤ)) :=
    [(1,
      ![25829459354, 0, -945875846, -24042651925, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 23981479270, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 20095067586, -8690184399, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 86822551, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3618566760930390,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (11809272676,
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4831236002,
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3618586260347740,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3618533031054228,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5041967072,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3618545788620883,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 16952663186, 0, 0, 0, 0, 0, 0, 0, 0]),
     (287392789070826159292,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 1425412032, 0, -16432688145, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 23981340095, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 701574181, 0, 0, 0, 0, 0]),
     (3669236587428800,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (4339266624,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (3669254088121215,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3669248676853062,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 59047027, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 23980182347, 0, 0, 0]),
     (3486551345816663,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (3486555616147463,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16977646953, 0, 0]),
     (288240496052757404399,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17033896576, 0]),
     (290153632528472850432,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58939859]),
     (3473906996976663,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted pairs of the atom certificate of `S3` at the generator `3`. -/
def threeNegPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
    [(1,
      ![19917898441, 0, 529310125, -14117504297, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![7832344084, 0, 925401182, 3856387814, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 22900475461, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 11243180101, 2113616489, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1137643655, 0, 23208134141, 2260459830, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 16858309273, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![15285609477, 0, -301202642, 18584040762, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![16652206176, 0, -308567699, -16316065277, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 22900475461, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 261089045, -198203472, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 218561673, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472239358678179,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5287267029,
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (9639469263,
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2720957004,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4084759090,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4915380586,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472233013555559,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472222553333869,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5177980776,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1839848473,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (9437416119,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2243687684,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472231241548115,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3445203240,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5282325557,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4371071494,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472225243645142,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5795863415,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3702799180,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472233013555559,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472210767662957,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (673095947,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3472263013823919,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 16193482622, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 16193482622, 0, 0, 0, 0, 0, 0, 0, 0]),
     (262228879445416181244,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (262228879445416181244,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 9462649804, 0, 1996907505, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 19557554784, 0, 3642747420, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 22899996777, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 14331585176, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -300486138, 0, 28741954243, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 147421492, 0, -14131602, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 22899996777, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 134524545, 0, 0, 0, 0, 0]),
     (3477410315621684,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (138348300,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (650107776,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (1320377776,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3477421966615791,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3477408070829063,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3370120176,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (3986619868,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (3477385536887922,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (2897913194,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (3477421966615791,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3477385776408364,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 16899437277, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, -3660554028, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 17217822827, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 16760780450, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 17217822827, 0, 0, 0]),
     (227942001373839977531,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (938737916,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (227942001359756399431,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (227942001364605833456,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (227942001359756399431,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12103884790, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18399288207, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10552049473, 0, 0]),
     (28737261017001053190,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (8739697558,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (28737261021961995272,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17093202554, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7435733063, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15618874198, 0]),
     (168558938906185608710,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (6462762966,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (168558938914809891733,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20807700712],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1583315132]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8678726418]),
     (74796768874127557472,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (9803147872,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
     (74796768867885989452,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S3` at the generator `3`. -/
def threeNegSingles : List (ℕ × (Fin 13 → ℤ)) :=
    [(1,
      ![20705654358, 0, 920377327, -20085430192, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 22899603867, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 15035049564, -6518935211, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 86383022, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3566985164766194,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3234853962,
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4727597792,
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3566996197317671,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3566962055279809,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3339441348,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3566973634285279,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 16197604957, 0, 0, 0, 0, 0, 0, 0, 0]),
     (262362406313601950263,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 1335943048, 0, -15534724626, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 22899745923, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 709266544, 0, 0, 0, 0, 0]),
     (3685494900600656,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (7456594032,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (3685481320899831,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3685493274811724,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 59047027, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 22900966624, 0, 0, 0]),
     (3486551345816663,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (3486560870218752,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16171434665, 0, 0]),
     (261515299154773404783,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16112174737, 0]),
     (259602174735902073311,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58939859]),
     (3473906996976663,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted pairs of the atom certificate of `T2` at the generator `3`. -/
def threeSwapPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
    [(1,
      ![73508392151, 25371769572, -61537396244, 22432976982, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![20255974419, -11029492804, 22175209769, -2782086207, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 75912579279, 9512910986, -4450753533, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-16159080118, 10548605715, -4672136827, 989113786, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 70329643154, -71989959701, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![37736600698, -5560379772, 22255218393, 26075552814, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 78465192049, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![28079234008, -2701707618, 40393523699, 17801849069, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![63483157466, 19162023405, -55792057508, -15190975369, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 81031404127, 18307789060, 5540841264, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 40140542027, -86332280902, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 580680033, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471698960913846,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (23414171004,
      ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (40697140532,
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (13879722042,
      ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (31082106891,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1298568476,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (19301184145,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (15327017751,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471605165267056,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (43585253946,
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (34754526981,
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (18373637694,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (26715107277,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (27659009295,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (426343242,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471736057764468,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (15486380780,
      ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (17014201340,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5126632234,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12285320256,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (29563123860,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471733590144725,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (31785009514,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (21342066357,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (17924260661,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (19972989733,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471623967333016,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (7261993596,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (93533559481,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (12318548911,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471670328162563,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (62919498367,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (23375221635,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471571281672152,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (17331483774,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5471754176657838,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 61072178556, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 3881102091, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 63779258521, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3610796575643908338588,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (317405268,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3610796575659087804866,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 78366071400, 0, -23362406495, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 13677094352, 0, 11587437116, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 85698379565, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1571675282, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 38268197806, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 28512570585, 0, 69446765910, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 79025168228, 0, -32052677454, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 86769150943, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 183340880, 0, 0, 0, 0, 0]),
     (5278443080318776,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (40216441704,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (19185763200,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (26150961056,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (5278505448906349,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (785789866,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
     (5278438735399573,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (10638366286,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
     (36692241968,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
     (5278455940686943,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (26023070162,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]),
     (5278536146738385,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (5278396720032934,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 60040463186, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 4681629821, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 62749973421, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2199386509, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 63328346243, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 64222353082, 0, 0, 0]),
     (3465487506383124388038,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (21774246134,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (3465487506381409947744,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5071174839,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (3465487506297865871096,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (3465487506319677385852,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57226169840, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18207185768, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65872976390, 0, 0]),
     (2718695935224799541376,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (10081666688,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (2718695935229104006940,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64732804927, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -188735842, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63098542516, 0]),
     (3980749501454884561821,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (30486002402,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
     (3980749501435519202570,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57019357500],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12584785213]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65286056690]),
     (2910284811980003478180,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (15170481996,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
     (2910284811954358874983,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `T2` at the generator `3`. -/
def threeSwapSingles : List (ℕ × (Fin 13 → ℤ)) :=
    [(1,
      ![61012904018, 3765870210, 2230473738, 1336101896, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 62970384531, -153006586, -14302069, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 64954387876, 2010724292, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 65679889304, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3563639150736329210556,
      ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (19700591196,
      ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (21521316660,
      ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (5001274736,
      ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3563639150838312077520,
      ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (2755626630,
      ![0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (8388302817,
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3563639150726898921424,
      ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (18055087326,
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (3563639150805622383048,
      ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 63292744357, 0, 0, 0, 0, 0, 0, 0, 0]),
     (4005971488222529110439,
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 62353507435, 0, 3635267021, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 62485667659, 0, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 66977287684, 0, 0, 0, 0, 0]),
     (3813072738161850227352,
      ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
     (10623901871,
      ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
     (3813072738235715141639,
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
     (3813072738111093901592,
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 62457434777, 0, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 62573412250, 0, 0, 0]),
     (3900931158875737989263,
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
     (3900931158958862620508,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63206033538, 0, 0]),
     (3995002675534126226940,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63442867454, 0]),
     (4024997430897204286460,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
     (1,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 63119751373]),
     (3984103013399982386135,
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The forms of the functional of the generator `3` on the qubit tables of the five generators. -/
def threeSideForm : Fin 5 → Fin 5 → ℤ :=
  ![![(967998425645720603438007507436190720000000000000000000000000 +
        10 ^ 60 * (645198018856269131249135274043306652331827289017346637684463 +
        10 ^ 60 * (614302389707393088147328448827093869486550799727456298863695 +
        10 ^ 60 * (521455212955745527116242622565185646135683739428349137742595 +
        10 ^ 60 * 848458358442169990027444809639439016914599720691271135284)))),
      (286972457449526048181814769343198720000000000000000000000000 +
        10 ^ 60 * (796880758595982033376294194288595785703861974069104981287436 +
        10 ^ 60 * (32298986972508530690785819126160346785217140323437350936037 +
        10 ^ 60 * (410296167057554295315036042361779243917319996317442219505043 +
        10 ^ 60 * 737343524315798964575267574482081066826841827073407046667)))),
      0,
      (866707455933580088547470244921036800000000000000000000000000 +
        10 ^ 60 * (389499738792973153607132889380235831262354474686437345759589 +
        10 ^ 60 * (711716228840605604929333528384484244810308555955701178807102 +
        10 ^ 60 * (385696222610901345802498372840087723050712466972724387462362 +
        10 ^ 60 * 1257595916906135031482070678232655868601340597579013496691)))),
      (131142450559156342781991038634443520000000000000000000000000 +
        10 ^ 60 * (902614431548366106347807390569137173817300343877723590760754 +
        10 ^ 60 * (523912305682109029674616209515463575799684840531725339017746 +
        10 ^ 60 * (547369003850551959524440923288482121156836365440551438818956 +
        10 ^ 60 * 2402663130973579303630396675323157571902628279571297218604))))],
   ![-(742072071572011198397301444271624751391060902400000000000000 +
        10 ^ 60 * (304019187368720814012908606245359985569011431722536243858908 +
        10 ^ 60 * (239903881570486422854144939382261578969123780803280330850066 +
        10 ^ 60 * (431679660921408536993354852679904152758778545023112070701193 +
        10 ^ 60 * 29006086884239436530696906129932731992212761822650291)))),
      -(69569315672406494646271246887488556925650209280000000000000 +
        10 ^ 60 * (234451870320201984903045614706292057332384457274657827017133 +
        10 ^ 60 * (738312127494246538771135929094494858308744882739207231464686 +
        10 ^ 60 * (6364771759108455890221299224541194452786305261499524562019 +
        10 ^ 60 * 1481590288896814350385754209861548944108287775480507)))),
      0,
      (292364775267256606221570865538089674446221009920000000000000 +
        10 ^ 60 * (91820196147890478873740256746004966279681520823869546493243 +
        10 ^ 60 * (948158013536795917457703250254575860608653256119748649374950 +
        10 ^ 60 * (655965304729781450796892947607128584561939119695215383859459 +
        10 ^ 60 * 80242787127617317298556019929834908607067638359111790)))),
      (553456969527020255137097809030060329844332011520000000000000 +
        10 ^ 60 * (669634433663589114213457801925906123616494357319400843635370 +
        10 ^ 60 * (1791248134129697743524575150456850953305733796149671346290 +
        10 ^ 60 * (711450969198343309094868187740720119701321983891383222577398 +
        10 ^ 60 * 752413436372254499933838840450169103302226095646031362))))],
   ![(854692959464506458382022872835066514285652528640000000000000 +
        10 ^ 60 * (297837842923945139802916411091839264917097471273636065327611 +
        10 ^ 60 * (709304247343177473499417691493054596205816838530005955704888 +
        10 ^ 60 * (459364661101458057909316904257594534654243047562787742676501 +
        10 ^ 60 * 212062082690829323464817647737490977979171669495435670)))),
      -(428285523057464138454807962870413330953702791680000000000000 +
        10 ^ 60 * (74360531145455318733801953849664247131670070485798835741202 +
        10 ^ 60 * (822992754647852568041272669403469848098461611660983751273506 +
        10 ^ 60 * (106835927601043396264641251753264471083550106157476690622947 +
        10 ^ 60 * 224274755979453450411032504070198256293043699764261505)))),
      0,
      (634180918546060174239216926089072280698119296000000000000000 +
        10 ^ 60 * (488801301323648068461905497627623086393325472186466344278968 +
        10 ^ 60 * (220810321520680215597130522906121303108750470510579903971556 +
        10 ^ 60 * (405061767923785550212237494265412714986018768860516473590602 +
        10 ^ 60 * 131566739699481804400558831951184835306600444494170225)))),
      (652002033506474051740069923692910503676689950720000000000000 +
        10 ^ 60 * (785087869738372745933612860093472930019655960157733775616538 +
        10 ^ 60 * (253954864298694359887069163969597185970297606063975777208422 +
        10 ^ 60 * (684894239940455513211026618335883716399203567750919598520499 +
        10 ^ 60 * 752413414842554083379377948852417819148303397948294890))))],
   ![(476393214325926207403533014585877695139642007040000000000000 +
        10 ^ 60 * (733682415545851334295390944124055530310420111357632134723091 +
        10 ^ 60 * (63004600572729940116274518833486837061172184764800354042547 +
        10 ^ 60 * (518317248104072473678958924241139588288418678312509053731373 +
        10 ^ 60 * 441285262604719284736371601065746775968689673212981875)))),
      (615260001078238596361813662043075432161002206720000000000000 +
        10 ^ 60 * (270151305589946380641143914413622685383371094462519045579697 +
        10 ^ 60 * (83044829177296289550862899608812775963130303131775287926908 +
        10 ^ 60 * (745151520661559088334824195783352556480581778310909654644123 +
        10 ^ 60 * 1756618560131232686874225767624418336249493399642618960)))),
      0,
      (485958606393074512405752800965281373712204088320000000000000 +
        10 ^ 60 * (852577206380269507027193597166357911019420023015342670949117 +
        10 ^ 60 * (893670512924505660958133454810812281963895481549232171007997 +
        10 ^ 60 * (18555536915102427667754453357579782338420676422115051869595 +
        10 ^ 60 * 1763484019517912197487486062585396295199411752656735934)))),
      (420338270954023771596335719485073686703229132800000000000000 +
        10 ^ 60 * (468687715405657187123364611486669173348876285764740578819600 +
        10 ^ 60 * (796950015692883211085621263311030847225190811989135579918162 +
        10 ^ 60 * (967428168642740278494760193368153764425286899887369858533935 +
        10 ^ 60 * 752413533744004600519217598031877155298544334600863921))))],
   ![-(49694556547219921144066648615346758454113126400000000000000 +
        10 ^ 60 * (949625591874806129748895795856525646062635190626609947352587 +
        10 ^ 60 * (710236693022459222651423940566375568212448669347070309966930 +
        10 ^ 60 * (47237309821678511549417728265018800091050355189148484000073 +
        10 ^ 60 * 32017509252408755189710680627380115213633203259218069)))),
      (809234758401139849134617681697040874005995919360000000000000 +
        10 ^ 60 * (546026448766949666521598617611504719658317123170720682837006 +
        10 ^ 60 * (463957644260067839817103474085632827064643946348871024103931 +
        10 ^ 60 * (210800061393409348764805556463792877646006896873052831768342 +
        10 ^ 60 * 212856373748309926367303885650114369239090652873)))),
      0,
      (47843964620979778683779604452174425311801856000000000000000 +
        10 ^ 60 * (868452976426472807477296336995765560394495929702303674216685 +
        10 ^ 60 * (462085662876266991637025015748659612935988251326005992360015 +
        10 ^ 60 * (814159446273358660052561382958027030941680795121818210246576 +
        10 ^ 60 * 80044490583310371559344104985098787392037656209207536)))),
      (712984722266058690359398362741886588007577108480000000000000 +
        10 ^ 60 * (272507044182223661255550486387198480074700311994632077765761 +
        10 ^ 60 * (843707078436592981940478256302617348252268196081114426398430 +
        10 ^ 60 * (652236238717116249499352303493287472418783487107401388208341 +
        10 ^ 60 * 752413553378716329267021146762281175547643495248482764))))]]

/-- The forms `p` of the qubit certificates at the generator `3`. -/
def threeSide : Fin 5 → Fin 4 → ℤ :=
  ![![417580412, -2363871, 604194844, 553960034], ![8689, -587, 6467, 6315],
    ![198877, -88469, 46962, 6315], ![223533, 380555, 709693, 6315], ![6315, 0, 6315, 6315]]

/-- The functional of the generator `3`. -/
def slotFunctionalThree : SlotFunctional where
  rowOne := threeRowOne
  rowTwo := threeRowTwo
  rowThree := threeRowThree
  swap := threeSwap
  atomPairs := threeAtomPairs
  atomSingles := threeAtomSingles
  atomScale := 1099511627776
  negPairs := threeNegPairs
  negSingles := threeNegSingles
  negScale := 1099511627776
  swapPairs := threeSwapPairs
  swapSingles := threeSwapSingles
  swapScale := 1099511627776
  sideForm := threeSideForm
  side := threeSide


/-- The fixed certificate of the generator `2` (one `decide +kernel`). -/
theorem slotFunctionalTwo_certified : slotFunctionalTwo.Certified 2 := by
  decide +kernel

/-- The fixed certificate of the generator `3` (one `decide +kernel`). -/
theorem slotFunctionalThree_certified : slotFunctionalThree.Certified 3 := by
  decide +kernel

/-- No valued recursion certificate at `p = 10/41` whose generators have their three slots among
the five generators has a generator with the slots of the generator `2` of `separableStep`. -/
theorem ValuedRecursionCertificate.not_slots_stepSlot_two
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (hgen : ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₂ i = closureTwo l ∧ C.E₃ i = closureThree l)
    (j : Fin C.K) :
    ¬ (C.E₁ j = stepSlotOne 2 ∧ C.E₂ j = stepSlotTwo 2 ∧ C.E₃ j = stepSlotThree 2) :=
  ValuedRecursionCertificate.not_slots_of_slotFunctional slotFunctionalTwo
    slotFunctionalTwo_certified C hgen j

/-- No valued recursion certificate at `p = 10/41` whose generators have their three slots among
the five generators has a generator with the slots of the generator `3` of `separableStep`. -/
theorem ValuedRecursionCertificate.not_slots_stepSlot_three
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (hgen : ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₂ i = closureTwo l ∧ C.E₃ i = closureThree l)
    (j : Fin C.K) :
    ¬ (C.E₁ j = stepSlotOne 3 ∧ C.E₂ j = stepSlotTwo 3 ∧ C.E₃ j = stepSlotThree 3) :=
  ValuedRecursionCertificate.not_slots_of_slotFunctional slotFunctionalThree
    slotFunctionalThree_certified C hgen j

end

end HalfErasure

end DepolarizingThreshold
