import DepolarizingThreshold.ErasureOneUse

/-! One more use of the generator `0` of the separable step at `p = 10/41`, with the two slots
`S1` and `-S3`.

A functional of the two slots `S1`, `-S3` (`TwoSlotFunctional`: integer rows `rowOne`,
`rowThree`) whose forms are nonnegative on the atoms `S1 - S3`, `S1`, `S3` of `SideP` times
`FlagP` and on every qubit table of `SideP ∩ SideQ` times each of the five generators, and
negative on the left sides of the generator `g`, excludes the identities of the slots `S1` and
`-S3` of `g` for one more use of `D_p` (`TwoSlotFunctional.false_of_slots`); the slot `T2` and
its atoms do not enter. One fixed functional does this for the generator `0`
(`slotFunctionalZero_certified`). So no `ValuedRecursionCertificate` at `p = 10/41` whose
generators have their slots `S1`, `-S3` among the five has a generator with the slots of the
generator `0` (`ValuedRecursionCertificate.not_slots_stepSlot_zero`).

Tactic marks: `decide +kernel`: 1 site (`slotFunctionalZero_certified`, one fixed object: the
sign of the value, the coefficient tables of the two atom certificates and the five qubit
certificates); `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-! ### Functionals of the two slots `S1` and `-S3` -/

/-- A functional of the two slots `S1`, `-S3` with the certificates of its forms: integer rows of
the slots (qubit coordinate, label pair), weighted pairs and label vectors with a scale for the
atoms `S1 - S3` and `S3`, and the forms `p` of the qubit certificates of the five generators. -/
structure TwoSlotFunctional where
  /-- The row of the slot `S1`. -/
  rowOne : Fin 5 → Fin 33 → ℤ
  /-- The row of the slot `-S3`. -/
  rowThree : Fin 5 → Fin 33 → ℤ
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
  /-- The forms `p` of the qubit certificates of the five generators. -/
  side : Fin 5 → Fin 4 → ℤ

namespace TwoSlotFunctional

variable (F : TwoSlotFunctional)

/-- The row of the atoms of `S1 - S3`: the sum of the rows of `S1` and `-S3`. -/
def atom (k : Fin 5) (h : Fin 33) : ℤ :=
  F.rowOne k h + F.rowThree k h

/-- The row of the atoms of `S3`: minus the row of `-S3`. -/
def neg (k : Fin 5) (h : Fin 33) : ℤ :=
  -F.rowThree k h

/-- The functional at the qubit coordinate `k` on the generator `l` of the five, times
`5184 stepScale · 648 · 121032`. -/
def sideTable (l k : Fin 5) : ℤ :=
  ∑ h, (F.rowOne k h * closureOneInt l h * (648 * 121032) +
    F.rowThree k h * closureThreeInt l h * (5184 * stepScale))

/-- The functional on the left sides of the generator `g`, times
`2214 · 60516 · 5184 stepScale · 648 · 121032`. -/
def value (g : Fin 4) : ℤ :=
  ∑ k, ∑ h, ((123 * dOneZero k + 83 * dOneOne k) * F.rowOne k h * slotOneInt g h *
      (60516 * (648 * 121032)) +
    (15129 * dThreeZZ k + 10209 * dThreeZO k + 6889 * dThreeOO k) * F.rowThree k h *
      slotThreeInt g h * (2214 * (5184 * stepScale)))

/-- The fixed checks of a functional at the generator `g`: the value is negative, the two atom
certificates hold, and the forms on the five generators have their certificates on
`SideP ∩ SideQ`. -/
abbrev Certified (g : Fin 4) : Prop :=
  F.value g < 0 ∧ 0 < F.atomScale ∧ 0 < F.negScale ∧
    (∀ k h, symTable (fun k h => pairListCoef F.atomPairs k h +
      singleListCoef F.atomSingles k h) k h = (F.atomScale : ℤ) * symTable F.atom k h) ∧
    (∀ k h, symTable (fun k h => pairListCoef F.negPairs k h +
      singleListCoef F.negSingles k h) k h = (F.negScale : ℤ) * symTable F.neg k h) ∧
    ∀ l, SideCertificate (F.sideTable l) (F.side l) (5184 * stepScale * (648 * 121032))

theorem lhs_eq (g : Fin 4) :
    ∑ k, (tableOne (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowOne k) (stepSlotOne g) +
      tableThree (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowThree k) (stepSlotThree g)) =
      (F.value g : ℝ) / (2214 * 60516 * (5184 * stepScale) * (648 * 121032)) := by
  have hs := stepScale_pos.ne'
  simp only [rowForm_apply, stepSlotOne_apply, stepSlotThree_apply, value, Int.cast_sum,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
  simp only [tableOne, tableThree]
  field_simp
  ring

theorem side_eq (l k : Fin 5) :
    rowForm (F.rowOne k) (closureOne l) + rowForm (F.rowThree k) (closureThree l) =
      (F.sideTable l k : ℝ) / (5184 * stepScale * (648 * 121032)) := by
  have hs := stepScale_pos.ne'
  simp only [rowForm_apply, closureOne_apply, closureThree_apply, sideTable, Int.cast_sum,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  field_simp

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
    0 ≤ ∑ k, t k * (rowForm (F.rowOne k) (closureOne l) +
      rowForm (F.rowThree k) (closureThree l)) := by
  obtain ⟨-, -, -, -, -, hS⟩ := hF
  have h := sum_nonneg_of_sideCertificate (hS l) ⟨ht, htq⟩
  have e : ∑ k, t k * (rowForm (F.rowOne k) (closureOne l) +
      rowForm (F.rowThree k) (closureThree l)) =
      (∑ k, (F.sideTable l k : ℝ) * t k) / (5184 * stepScale * (648 * 121032)) := by
    simp only [side_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact div_nonneg h (mul_pos (mul_pos (by norm_num) stepScale_pos) (by norm_num)).le

/-- At `η = 83/123` the generator `g` of `separableStep` has no identities of the slots `S1` and
`-S3` for one more use over generators on whose slots a functional certified at `g` is
nonnegative at every qubit table of `SideP ∩ SideQ`, with atoms `S1 - S3`, `S1`, `S3` of
`SideP` times `FlagP`. -/
theorem false_of_slots {g : Fin 4} (hF : F.Certified g) {K n : ℕ}
    (E₁ E₃ : Fin K → Fin 33 → ℝ)
    (hE : ∀ i t, SideP t → SideQ t → 0 ≤ ∑ k, t k * (rowForm (F.rowOne k) (E₁ i) +
      rowForm (F.rowThree k) (E₃ i)))
    (ρ : Fin K → Fin 5 → ℝ) (aq bq cq : Fin n → Fin 5 → ℝ) (ae be ce : Fin n → Fin 33 → ℝ)
    (hρ : ∀ i, SideP (ρ i) ∧ SideQ (ρ i)) (ha : ∀ r, SideP (aq r) ∧ FlagP (ae r))
    (hb : ∀ r, SideP (bq r) ∧ FlagP (be r)) (hc : ∀ r, SideP (cq r) ∧ FlagP (ce r))
    (h₁ : ∀ k, tableOne (1 - 4 * (10 / 41) / 3) k • stepSlotOne g =
      ∑ i, ρ i k • E₁ i + ∑ r, (aq r k • ae r + bq r k • be r))
    (h₃ : ∀ k, tableThree (1 - 4 * (10 / 41) / 3) k • stepSlotThree g =
      ∑ i, ρ i k • E₃ i + ∑ r, (aq r k • ae r - cq r k • ce r)) : False := by
  obtain ⟨hv, hA0, hC0, hA, hC, -⟩ := hF
  have key : ∀ k, tableOne (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowOne k) (stepSlotOne g) +
      tableThree (1 - 4 * (10 / 41) / 3) k * rowForm (F.rowThree k) (stepSlotThree g) =
      ∑ i, ρ i k * (rowForm (F.rowOne k) (E₁ i) + rowForm (F.rowThree k) (E₃ i)) +
      ∑ r, (aq r k * (rowForm (F.rowOne k) (ae r) + rowForm (F.rowThree k) (ae r)) +
        bq r k * rowForm (F.rowOne k) (be r) - cq r k * rowForm (F.rowThree k) (ce r)) := by
    intro k
    have e1 := congrArg (rowForm (F.rowOne k)) (h₁ k)
    have e3 := congrArg (rowForm (F.rowThree k)) (h₃ k)
    simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul] at e1 e3
    rw [e1, e3, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => key k
  rw [F.lhs_eq g, Finset.sum_add_distrib] at hsum
  have hρs : 0 ≤ ∑ k, ∑ i, ρ i k * (rowForm (F.rowOne k) (E₁ i) +
      rowForm (F.rowThree k) (E₃ i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun i _ => hE i (ρ i) (hρ i).1 (hρ i).2
  have hat : 0 ≤ ∑ k, ∑ r, (aq r k * (rowForm (F.rowOne k) (ae r) +
      rowForm (F.rowThree k) (ae r)) + bq r k * rowForm (F.rowOne k) (be r) -
      cq r k * rowForm (F.rowThree k) (ce r)) := by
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
    linarith
  have hneg : (F.value g : ℝ) / (2214 * 60516 * (5184 * stepScale) * (648 * 121032)) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hv)
      (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) stepScale_pos)) (by norm_num))
  linarith

end TwoSlotFunctional

/-- Every valued recursion certificate at `p = 10/41` with a generator carrying the slots `S1`,
`-S3` of the generator `g` of `separableStep` has, for a two-slot functional certified at `g`,
a generator on whose slots the functional is negative at a qubit table of `SideP ∩ SideQ`. -/
theorem ValuedRecursionCertificate.exists_neg_of_twoSlotFunctional (F : TwoSlotFunctional)
    {g : Fin 4} (hF : F.Certified g)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (j : Fin C.K) (h1 : C.E₁ j = stepSlotOne g) (h3 : C.E₃ j = stepSlotThree g) :
    ∃ i t, SideP t ∧ SideQ t ∧ ∑ k, t k * (rowForm (F.rowOne k) (C.E₁ i) +
      rowForm (F.rowThree k) (C.E₃ i)) < 0 := by
  by_contra hneg
  simp only [not_exists, not_and, not_lt] at hneg
  refine F.false_of_slots hF C.E₁ C.E₃ (fun i t ht htq => hneg i t ht htq) (C.ρ j)
    (C.aq j) (C.bq j) (C.cq j) (C.ae j) (C.be j) (C.ce j) (C.ρ_mem j) (C.a_mem j) (C.b_mem j)
    (C.c_mem j) (fun k => ?_) (fun k => ?_)
  · rw [← h1]
    exact C.slot_one j k
  · rw [← h3]
    exact C.slot_three j k

/-- No valued recursion certificate at `p = 10/41` whose generators have their slots `S1`, `-S3`
among the five generators has a generator with the slots of the generator `g` of
`separableStep`, for a two-slot functional certified at `g`. -/
theorem ValuedRecursionCertificate.not_slots_of_twoSlotFunctional (F : TwoSlotFunctional)
    {g : Fin 4} (hF : F.Certified g)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (hgen : ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₃ i = closureThree l) (j : Fin C.K) :
    ¬ (C.E₁ j = stepSlotOne g ∧ C.E₃ j = stepSlotThree g) := by
  rintro ⟨h1, h3⟩
  obtain ⟨i, t, ht, htq, hlt⟩ :=
    ValuedRecursionCertificate.exists_neg_of_twoSlotFunctional F hF C j h1 h3
  obtain ⟨l, hl1, hl3⟩ := hgen i
  rw [hl1, hl3] at hlt
  exact absurd (F.closure_nonneg hF l ht htq) (not_le.mpr hlt)

/-! ### The functional of the generator `0` -/

/-- The row of the slot `S1` of the functional of the generator `0`, times `10⁶`. -/
def zeroRowOne : Fin 5 → Fin 33 → ℤ :=
  ![![9517141, 0, -5050401, 7940386, 0, 5924807, 0, 0, -5050401, 0, 9370426, -4920394, 7940386, 0,
      -4920394, 9780750, 6050988, 8025251, 0, 6625303, 0, 5942868, 0, 6625303, 0, 9386404, 4381900,
      0, 0, 5975354, 7682783, 8125320, 1637671],
    ![-8451901, 0, 5182195, -8049648, 0, 0, 0, 0, 5182195, 0, -8084937, 5040149, -8049648, 0,
      5040149, -4946184, 0, -6606657, 0, -7021268, 0, 0, 0, -7021268, 0, -8235037, 32827, 0, 0, 0,
      -990318, 934866, 214115],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0],
    ![8109931, 0, -2002250, 3730628, 0, 5924807, 0, 0, -2002250, 0, 7978404, -1743589, 3730628, 0,
      -1743589, 9609346, 6050988, 4458098, 0, 2367085, 0, 5942868, 0, 2367085, 0, 7542539, 4584652,
      0, 0, 5975354, 7346738, 8395676, 1452977],
    ![6115669, 0, 799573, 29120, 0, 5975354, 0, 0, 799573, 0, 4903149, 947416, 29120, 0, 947416,
      10000000, 6145036, 124, 0, 0, 0, 6003748, 0, 0, 0, 3612306, 124, 0, 0, 6050988, 10000000,
      10000000, 124]]

/-- The row of the slot `-S3` of the functional of the generator `0`, times `10⁶`. -/
def zeroRowThree : Fin 5 → Fin 33 → ℤ :=
  ![![-4420766, 0, 96438, -3705333, 0, -2700364, 0, 0, 96438, 0, -2592515, 56323, -3705333, 0,
      56323, -4665683, -2746668, -6324323, 0, -6265080, 0, -2707032, 0, -6265080, 0, -8285746,
      -2074358, 0, 0, -2718993, -3298270, -3366863, -816277],
    ![3062459, 0, 629799, 2746625, 0, 0, 0, 0, 629799, 0, 1377253, 349303, 2746625, 0, 349303,
      1286601, 0, 5365710, 0, 6263930, 0, 0, 0, 6263930, 0, 7459156, -3161, 0, 0, 0, 308226,
      -142076, -100831],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0],
    ![-4028194, 0, -646226, -2152325, 0, -2700364, 0, 0, -646226, 0, -3319297, -802421, -2152325, 0,
      -802421, -4953332, -2746668, -2872004, 0, -2448555, 0, -2707032, 0, -2448555, 0, -6166246,
      -2172380, 0, 0, -2718993, -3189967, -3457034, -727725],
    ![-3452845, 0, -978128, -1091067, 0, -2718993, 0, 0, -978128, 0, -2886291, -1316684, -1091067,
      0, -1316684, -5260105, -2780737, -62, 0, -3, 0, -2729411, 0, -3, 0, -2607374, -62, 0, 0,
      -2746668, -3861090, -3880804, -62]]

/-- The weighted label pairs of the atom certificate of `S1 - S3` at the generator `0`. -/
def zeroAtomPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
  [(1,
    ![2274671153, 0, -2394605442, 2047104704, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1302551830, 0, 1354670476, -1200960213, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1765196265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1135280589, -392937713, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![167207501, 0, -390817026, 101395910, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 921760929, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-397916395, 0, 8795576, 527746982, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1474986610, 0, -731297628, 246846035, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1765196265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1473296975, -649535662, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1573535456, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394715286775664,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (337861662,
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (388228416,
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (123810506,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (785163212,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (794723131,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394717630978543,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394715465511523,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (30883971,
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (54027221,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (691323314,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1335045960,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394715647536649,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (301283640,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (588968090,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (728859200,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394715245198221,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1059443330,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (923661968,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394717630978543,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394711779895135,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (870462914,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (429394714157122493,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1347801592, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1347801592, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1816569130495057856,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1816569130495057856,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 1228871376, 0, 322303363, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -555158043, 0, -355888839, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1788232102, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 863852739, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -250541574, 0, -360988519, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1006425361, 0, -375183705, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1788232102, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 869167712, 0, 0, 0, 0, 0]),
   (360065254608498256,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (86883440,
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (222005232,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (340255824,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
   (360065256952842332,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (360065256210492843,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (342722205,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
   (85666230,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
   (360065254606991059,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (300060802,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]),
   (360065256952842332,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (360065255345308261,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1126817324, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 14473558, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1520840164, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1176715620, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1520840164, 0, 0, 0]),
   (1267451978834483000,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (80482616,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (1267451979300736240,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1267451979044820692,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (1267451979300736240,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1634221399, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -229457308, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1538708533, 0, 0]),
   (2150143444401475691,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (284040196,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (2150143442496412147,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1670310919, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 260934001, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1708791244, 0]),
   (2442040234957866470,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (683610601,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (2442040235290374054,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 720302222],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86461676]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 636906918]),
   (384296962687458340,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (279844120,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
   (384296963174967732,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S1 - S3` at the generator `0`. -/
def zeroAtomSingles : List (ℕ × (Fin 13 → ℤ)) :=
  [(1,
    ![1396414177, 0, -140591024, -836158135, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1613249326, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1104517809, -474026569, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 1819306092, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (977833395965448550,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (375003568,
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (653959977,
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (977833395896828860,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (977833394979014296,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (791500887,
    ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (977833394258960206,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1359979020, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1849542934975008624,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 5838225, 0, -564989, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1897402835, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 1051142243, 0, 0, 0, 0, 0]),
   (34084847792684,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (1978803,
    ![0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
   (34086491147287,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (34084890571259,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 5838224, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1906070349, 0, 0, 0]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (34086555810519,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1837090489, 0, 0]),
   (3374901462096105039,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1834138375, 0]),
   (3364063575992747471,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5838224]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted pairs of label vectors of the atom certificate of `S3` at the generator `0`. -/
def zeroNegPairs : List (ℕ × (Fin 13 → ℤ) × (Fin 13 → ℤ)) :=
  [(1,
    ![2105210603, 0, -50367741, 1935225252, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-799732168, 0, -217958202, -612146960, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1593834897, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1555375048, 22853093, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-176101648, 0, -493855747, -24274585, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 977538609, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-183687373, 0, 57230744, 488861126, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1815475095, 0, 253249726, 1080970802, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1593834897, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1691751651, 257205116, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1780034687, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771934993823878,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (42895935,
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1421617548,
    ![1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (409853288,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (235642430,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (589339728,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771938332709855,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771937200029490,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (236344620,
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (467562968,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (16650490,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (445767752,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771934793436451,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (481911635,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (426962623,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (732753097,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771936615834649,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (517018074,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (918139648,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771938332709855,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771938453439360,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (789185269,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (428771936735327808,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1228819231, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1228819231, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1509996701164819007,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1509996701164819007,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 2538355555, 0, 2713775970, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1162102867, 0, -1458803374, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1570348817, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 1111429846, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -27545946, 0, -127627341, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1138482405, 0, 872582211, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1570348817, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1834024451, 0, 0, 0, 0, 0]),
   (510417751776447744,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (471848730,
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (206104295,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
   (257436854,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
   (510417753708421343,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (510417752350761338,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (618429950,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0]),
   (428416262,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]),
   (510417752617826848,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (451583381,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]),
   (510417753708421343,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (510417751605798320,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1067897175, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1627290, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1359848541, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1117218894, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1359848541, 0, 0, 0]),
   (1140376364530981401,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (266205782,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]),
   (1140376364881720887,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1140376364498493762,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (1140376364881720887,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1390257454, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -121883206, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1341223271, 0, 0]),
   (1693670427974710568,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (167474836,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1693670429977470679,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1368364539, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 57080628, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1402963783, 0]),
   (1829483505831005163,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (205099004,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0]),
   (1829483505909331907,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 714129754],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 77622348]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 637645766]),
   (387524747250010900,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (187998536,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
   (387524747328531204,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The weighted label vectors of the atom certificate of `S3` at the generator `0`. -/
def zeroNegSingles : List (ℕ × (Fin 13 → ℤ)) :=
  [(1,
    ![1630863500, 0, 659443975, 735586303, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 1361189535, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 1265668475, 760571533, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 1878100869, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1136727469925065400,
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (330870828,
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (520036492,
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1136727469148033343,
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1136727470341503554,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (200218184,
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1136727469992688745,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 1236416731, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1528726332590224551,
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 5838224, 0, 564989, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 1732335143, 0, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 1693163792, 0, 0, 0, 0, 0]),
   (34084858904144,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]),
   (2543792,
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]),
   (34083806889487,
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]),
   (34085205887047,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 5838224, 0, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1737803015, 0, 0, 0]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
   (34084697160143,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1456933998, 0, 0]),
   (2122656676361371836,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1460648678, 0]),
   (2133494562576464220,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]),
   (1,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5838224]),
   (34084861447936,
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])]

/-- The forms `p` of the qubit certificates at the generator `0`. -/
def zeroSide : Fin 5 → Fin 4 → ℤ :=
  ![![7455109, -2853823, 4782004, 2351327], ![2047, -47, 2439, 62], ![1572, 442, 1020, 62],
    ![11048, -6638, 7145, 62], ![999, 93, 648, 62]]

/-- The functional of the generator `0`. -/
def slotFunctionalZero : TwoSlotFunctional where
  rowOne := zeroRowOne
  rowThree := zeroRowThree
  atomPairs := zeroAtomPairs
  atomSingles := zeroAtomSingles
  atomScale := 1099511627776
  negPairs := zeroNegPairs
  negSingles := zeroNegSingles
  negScale := 1099511627776
  side := zeroSide

/-- The fixed certificate of the generator `0` (one `decide +kernel`). -/
theorem slotFunctionalZero_certified : slotFunctionalZero.Certified 0 := by
  decide +kernel

/-- No valued recursion certificate at `p = 10/41` whose generators have their slots `S1`, `-S3`
among the five generators has a generator with the slots of the generator `0` of
`separableStep`. -/
theorem ValuedRecursionCertificate.not_slots_stepSlot_zero
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * (10 / 41) / 3))
    (hgen : ∀ i, ∃ l, C.E₁ i = closureOne l ∧ C.E₃ i = closureThree l) (j : Fin C.K) :
    ¬ (C.E₁ j = stepSlotOne 0 ∧ C.E₃ j = stepSlotThree 0) :=
  ValuedRecursionCertificate.not_slots_of_twoSlotFunctional slotFunctionalZero
    slotFunctionalZero_certified C hgen j

end

end HalfErasure

end DepolarizingThreshold
