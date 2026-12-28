import ConwayThrackle.EightCheckPsi

set_option autoImplicit false

/-!
# The hub rotation of a carrier of the check table

An A-edge and a B-edge at the hub of `C_10 ∨ C_10` share the hub, so a pattern has no sign and
no order bit for such a pair: by `lt_dom` every order bit along `A_0` that names `B_0` is
`false`. The check table of `EightEdgeSumTable` assigns bits to these pairs too, so a carrier of
the check table is read on independent pairs only.

* `checkO_hub_empty`, `tablePos_hub_empty`: no pattern has the orders `checkO` along the
  A-edges at every index triple below `10` (the bit `[B_0 <_{A_0} B_1]` of `checkO` is `true`),
  and none has the orders `tablePos` along the B-edges at every index triple below `10` (the bit
  `[A_0 <_{B_0} A_9]` is `true`). These are the order hypotheses of `check_hubRot_psi` and of
  `hubCupWitness_no_pattern`.
* `check_hubRot_cyc`: a pattern with (K2), a block table, the signs `checkS` on the
  independent pairs of an A-edge and a B-edge, and the orders `checkO` along every edge on the
  independent pairs has the rotation `(A_9, A_0, B_0, B_9)` at the hub: the four triples of hub
  edges are fixed by the (K2) instances with `w ∈ {a_1, a_9}` at the cut `B_9` and
  `w ∈ {b_1, b_9}` at the cut `A_9`, and these triples are the triples of one cyclic order.
  The instance at `w = a_1` with the cut `B_0` gives `A_1 <_{B_8} B_0`.

decide sites: the incidences of the one fixed graph `eight 10 10` and the values of the one fixed
check table at the entries used.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue

/-- **The A-orders of the check table have no carrier**: along `A_0` the pattern has no order
bit naming `B_0`, while `checkO` puts `B_0` before `B_1` along `A_0`. -/
theorem checkO_hub_empty (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) :
    ¬ ∀ d < 10, ∀ b < 10, ∀ b' < 10, tabOrdA P d b b' = checkO d b b' := by
  intro hO
  have h := hO 0 (by norm_num) 0 (by norm_num) 1 (by norm_num)
  have h0 : tabOrdA P 0 0 1 = false := by
    unfold tabOrdA
    rw [dif_pos ⟨by norm_num, by norm_num, by norm_num⟩]
    exact Bool.eq_false_iff.mpr (fun e => absurd (P.lt_dom _ _ _ e).1 (by decide))
  rw [h0] at h
  revert h
  unfold checkO checkPos tablePos
  decide

/-- **The B-orders of `tablePos` have no carrier**: along `B_0` the pattern has no order bit
naming `A_0`, while `tablePos` puts `A_0` before `A_9`. -/
theorem tablePos_hub_empty (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) :
    ¬ ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabOrdB P s a a' = decide (tablePos a < tablePos a') := by
  intro hO
  have h := hO 0 (by norm_num) 0 (by norm_num) 9 (by norm_num)
  have h0 : tabOrdB P 0 0 9 = false := by
    unfold tabOrdB
    rw [dif_pos ⟨by norm_num, by norm_num, by norm_num⟩]
    exact Bool.eq_false_iff.mpr (fun e => absurd (P.lt_dom _ _ _ e).1 (by decide))
  rw [h0] at h
  revert h
  unfold tablePos
  decide

/-- The cut `B_9` with `z = b_1`, `w = a_1` and the cut `B_0` with `z = b_9`, `w = a_1`:
`rot(b_0)(B_9, A_0, B_0)` and `A_1 <_{B_8} B_0`. -/
theorem hubRot_B9A0B0_psi
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T)
    (hS : ∀ a b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b) →
        P.sgn (.inl a) (.inr b) = bitSgn (checkS a b))
    (hO : ∀ d b b' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b') →
          P.lt (.inl d) (.inr b) (.inr b') = checkO d b b') :
    P.rot (.inl 0) (.inr 9) (.inl 0) (.inr 0) = true ∧
      P.lt (.inr 8) (.inr 0) (.inl 1) = false := by
  have kY := hK (.inr 9) (.inr 1) (.inl 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inr 0) (.inr 1) (.inl 0) (.inl 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have kX := hK (.inr 0) (.inr 9) (.inl 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inr 8) (.inr 9) (.inl 0) (.inl 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp +decide only [term, MeetsLeg, legEnd, epsIn, epsOut] at kY kX
  simp only [true_and, and_true, false_and, true_or, false_or, or_false,
    ite_true, ite_false, one_mul, mul_one, decide_true, decide_false] at kY kX
  have hdY : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).hd (.inr 9) = .inl 0 := by
    decide
  have tlX : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).tl (.inr 0) = .inl 0 := by
    decide
  have y1 : P.sgn (.inr 0) (.inl 1) = 1 := by
    rw [P.sgn_anti (.inl 1) (.inr 0) (by decide), hS 1 0 (by decide)]
    decide
  have y2 : P.sgn (.inr 1) (.inl 0) = 1 := by
    rw [P.sgn_anti (.inl 0) (.inr 1) (by decide), hS 0 1 (by decide)]
    decide
  have y3 : P.sgn (.inr 1) (.inl 1) = -1 := by
    rw [P.sgn_anti (.inl 1) (.inr 1) (by decide), hS 1 1 (by decide)]
    decide
  have y4 : P.sgn (.inl 1) (.inr 9) = 1 := by
    rw [hS 1 9 (by decide)]
    decide
  have x1 : P.sgn (.inr 8) (.inl 0) = -1 := by
    rw [P.sgn_anti (.inl 0) (.inr 8) (by decide), hS 0 8 (by decide)]
    decide
  have x4 : P.sgn (.inl 1) (.inr 0) = -1 := by
    rw [hS 1 0 (by decide)]
    decide
  have o1 : P.lt (.inl 1) (.inr 0) (.inr 9) = true := by
    rw [hO 1 0 9 (by decide) (by decide)]
    decide
  have o2 : P.lt (.inl 1) (.inr 1) (.inr 9) = true := by
    rw [hO 1 1 9 (by decide) (by decide)]
    decide
  have o3 : P.lt (.inl 1) (.inr 8) (.inr 0) = false := by
    rw [hO 1 8 0 (by decide) (by decide)]
    decide
  have o4 : P.lt (.inl 1) (.inr 9) (.inr 0) = false := by
    rw [hO 1 9 0 (by decide) (by decide)]
    decide
  have bY : P.lt (.inr 1) (.inl 0) (.inr 9) = P.lt (.inr 1) (.inl 1) (.inr 9) :=
    block_side P hB.1 ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨9, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have bX : P.lt (.inr 8) (.inr 0) (.inl 0) = P.lt (.inr 8) (.inr 0) (.inl 1) :=
    block_side' P hB.1 ⟨8, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨0, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide)
  simp only [y1, y2, y3, y4, x1, x4, o1, o2, o3, o4, bY, bX] at kY kX
  have cyc : P.rot (.inl 0) (.inr 9) (.inl 0) (.inr 0) = true →
      P.rot (.inl 0) (.inr 0) (.inr 9) (.inl 0) = true :=
    fun h => P.rot_cyc _ _ _ _ (P.rot_cyc _ _ _ _ h)
  clear y1 y2 y3 y4 x1 x4 o1 o2 o3 o4 bY bX hS hO hK hB
  rcases P.sgn_unit (.inr 1) (.inr 9) (by decide) with t | t <;>
    rcases P.sgn_unit (.inr 8) (.inr 0) (by decide) with t' | t' <;>
    simp only [t, t'] at kY kX <;>
    simp only [↓reduceIte, zero_add, Fin.isValue, and_true, Int.reduceNeg, between, prec,
      decide_true, block, not_lt_zero, decide_false, Bool.false_eq_true, hdY, Bool.or_false,
      Bool.false_or, and_false, add_zero, Nat.lt_add_one, tlX, Bool.true_and, reduceCtorEq,
      Bool.true_eq_false, Bool.and_true, Nat.ofNat_pos, Order.lt_two_iff, zero_le, Bool.and_self,
      Std.le_refl, sub_zero] at kY kX
  all_goals
    have hr : P.rot (.inl 0) (.inr 9) (.inl 0) (.inr 0) = true := by
      cases h1 : P.rot (.inl 0) (.inr 9) (.inl 0) (.inr 0)
      · cases h2 : P.lt (.inr 1) (.inl 1) (.inr 9) <;>
          cases h3 : P.lt (.inr 9) (.inl 1) (.inr 1) <;>
          simp only [h1, h2, h3] at kY <;> norm_num at kY
      · rfl
    refine ⟨hr, ?_⟩
    have hk := cyc hr
    cases h4 : P.lt (.inr 8) (.inr 0) (.inl 1)
    · rfl
    · cases h5 : P.lt (.inr 0) (.inl 1) (.inr 8) <;>
        simp only [h4, h5, hk] at kX <;> norm_num at kX

/-- The cut `B_9` with `z = b_1`, `w = a_9`: `rot(b_0)(B_9, A_9, B_0)`. -/
theorem hubRot_B9A9B0
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T)
    (hS : ∀ a b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b) →
        P.sgn (.inl a) (.inr b) = bitSgn (checkS a b))
    (hO : ∀ d b b' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b') →
          P.lt (.inl d) (.inr b) (.inr b') = checkO d b b') :
    P.rot (.inl 0) (.inr 9) (.inl 9) (.inr 0) = true := by
  have k := hK (.inr 9) (.inr 1) (.inl 9) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inr 0) (.inr 1) (.inl 8) (.inl 9) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp +decide only [term, MeetsLeg, legEnd, epsIn, epsOut] at k
  simp only [true_and, and_true, false_and, true_or, false_or, or_false,
    ite_true, ite_false, one_mul, mul_one, decide_true, decide_false] at k
  have hdY : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).hd (.inr 9) = .inl 0 := by
    decide
  have y1 : P.sgn (.inr 0) (.inl 8) = -1 := by
    rw [P.sgn_anti (.inl 8) (.inr 0) (by decide), hS 8 0 (by decide)]
    decide
  have y2 : P.sgn (.inr 1) (.inl 8) = 1 := by
    rw [P.sgn_anti (.inl 8) (.inr 1) (by decide), hS 8 1 (by decide)]
    decide
  have y3 : P.sgn (.inr 1) (.inl 9) = -1 := by
    rw [P.sgn_anti (.inl 9) (.inr 1) (by decide), hS 9 1 (by decide)]
    decide
  have y4 : P.sgn (.inl 8) (.inr 9) = -1 := by
    rw [hS 8 9 (by decide)]
    decide
  have o1 : P.lt (.inl 8) (.inr 9) (.inr 0) = true := by
    rw [hO 8 9 0 (by decide) (by decide)]
    decide
  have o2 : P.lt (.inl 8) (.inr 9) (.inr 1) = true := by
    rw [hO 8 9 1 (by decide) (by decide)]
    decide
  have bY : P.lt (.inr 1) (.inl 8) (.inr 9) = P.lt (.inr 1) (.inl 9) (.inr 9) :=
    block_side P hB.1 ⟨1, rfl⟩ ⟨8, rfl⟩ ⟨9, rfl⟩ ⟨9, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide)
  simp only [y1, y2, y3, y4, o1, o2, bY] at k
  clear y1 y2 y3 y4 o1 o2 bY hS hO hK hB
  rcases P.sgn_unit (.inr 1) (.inr 9) (by decide) with t | t <;>
    simp only [t] at k <;>
    simp only [↓reduceIte, Fin.isValue, and_true, Int.reduceNeg, between, prec, decide_true,
      block, not_lt_zero, decide_false, Bool.false_eq_true, Bool.or_false, Bool.false_or,
      add_zero, reduceCtorEq, Bool.true_eq_false, Bool.and_true, Order.lt_two_iff, zero_le,
      Std.le_refl, hdY] at k
  all_goals
    cases h1 : P.rot (.inl 0) (.inr 9) (.inl 9) (.inr 0)
    · cases h2 : P.lt (.inr 1) (.inl 9) (.inr 9) <;>
        cases h3 : P.lt (.inr 9) (.inl 8) (.inr 1) <;>
        simp only [h1, h2, h3] at k <;> norm_num at k
    · rfl

/-- The cut `A_9` with `z = a_1`, `w = b_1`: `rot(b_0)(A_0, B_0, A_9)`. -/
theorem hubRot_A0B0A9
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T)
    (hS : ∀ a b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b) →
        P.sgn (.inl a) (.inr b) = bitSgn (checkS a b))
    (hOB : ∀ s a a' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a') →
          P.lt (.inr s) (.inl a) (.inl a') = checkO s a a') :
    P.rot (.inl 0) (.inl 0) (.inr 0) (.inl 9) = true := by
  have k := hK (.inl 9) (.inl 1) (.inr 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl 0) (.inl 1) (.inr 0) (.inr 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp +decide only [term, MeetsLeg, legEnd, epsIn, epsOut] at k
  simp only [true_and, and_true, false_and, true_or, false_or, or_false,
    ite_true, ite_false, one_mul, mul_one, decide_true, decide_false] at k
  have hdY : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).hd (.inl 9) = .inl 0 := by
    decide
  have y1 : P.sgn (.inl 0) (.inr 1) = -1 := by
    rw [hS 0 1 (by decide)]
    decide
  have y2 : P.sgn (.inl 1) (.inr 0) = -1 := by
    rw [hS 1 0 (by decide)]
    decide
  have y3 : P.sgn (.inl 1) (.inr 1) = 1 := by
    rw [hS 1 1 (by decide)]
    decide
  have y4 : P.sgn (.inr 1) (.inl 9) = -1 := by
    rw [P.sgn_anti (.inl 9) (.inr 1) (by decide), hS 9 1 (by decide)]
    decide
  have o1 : P.lt (.inr 1) (.inl 0) (.inl 9) = true := by
    rw [hOB 1 0 9 (by decide) (by decide)]
    decide
  have o2 : P.lt (.inr 1) (.inl 1) (.inl 9) = true := by
    rw [hOB 1 1 9 (by decide) (by decide)]
    decide
  have bY : P.lt (.inl 1) (.inr 0) (.inl 9) = P.lt (.inl 1) (.inr 1) (.inl 9) :=
    block_side P hB.2 ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨9, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide)
  simp only [y1, y2, y3, y4, o1, o2, bY] at k
  clear y1 y2 y3 y4 o1 o2 bY hS hOB hK hB
  rcases P.sgn_unit (.inl 1) (.inl 9) (by decide) with t | t <;>
    simp only [t] at k <;>
    simp only [↓reduceIte, zero_add, Fin.isValue, and_true, Int.reduceNeg, between, prec,
      decide_true, block, not_lt_zero, decide_false, Bool.false_eq_true, Bool.or_false,
      Bool.true_and, reduceCtorEq, Bool.true_eq_false, Bool.and_true, Order.lt_two_iff,
      Std.le_refl, hdY] at k
  all_goals
    have hr : P.rot (.inl 0) (.inl 9) (.inr 0) (.inl 0) = false := by
      cases h1 : P.rot (.inl 0) (.inl 9) (.inr 0) (.inl 0)
      · rfl
      · cases h2 : P.lt (.inl 1) (.inr 1) (.inl 9) <;>
          cases h3 : P.lt (.inl 9) (.inl 1) (.inr 1) <;>
          simp only [h1, h2, h3] at k <;> norm_num at k
    rcases P.rot_total (.inl 0) (.inl 9) (.inr 0) (.inl 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) with h | h
    · rw [hr] at h
      exact absurd h Bool.false_ne_true
    · exact h

/-- The cut `A_9` with `z = a_1`, `w = b_9`: `rot(b_0)(A_0, B_9, A_9)`. -/
theorem hubRot_A0B9A9
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T)
    (hS : ∀ a b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b) →
        P.sgn (.inl a) (.inr b) = bitSgn (checkS a b))
    (hOB : ∀ s a a' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a') →
          P.lt (.inr s) (.inl a) (.inl a') = checkO s a a') :
    P.rot (.inl 0) (.inl 0) (.inr 9) (.inl 9) = true := by
  have k := hK (.inl 9) (.inl 1) (.inr 9) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl 0) (.inl 1) (.inr 8) (.inr 9) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp +decide only [term, MeetsLeg, legEnd, epsIn, epsOut] at k
  simp only [true_and, and_true, false_and, true_or, false_or, or_false,
    ite_true, ite_false, one_mul, mul_one, decide_true, decide_false] at k
  have hdY : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).hd (.inl 9) = .inl 0 := by
    decide
  have y1 : P.sgn (.inl 0) (.inr 8) = 1 := by
    rw [hS 0 8 (by decide)]
    decide
  have y2 : P.sgn (.inl 1) (.inr 8) = -1 := by
    rw [hS 1 8 (by decide)]
    decide
  have y3 : P.sgn (.inl 1) (.inr 9) = 1 := by
    rw [hS 1 9 (by decide)]
    decide
  have y4 : P.sgn (.inr 8) (.inl 9) = 1 := by
    rw [P.sgn_anti (.inl 9) (.inr 8) (by decide), hS 9 8 (by decide)]
    decide
  have o1 : P.lt (.inr 8) (.inl 9) (.inl 0) = true := by
    rw [hOB 8 9 0 (by decide) (by decide)]
    decide
  have o2 : P.lt (.inr 8) (.inl 9) (.inl 1) = true := by
    rw [hOB 8 9 1 (by decide) (by decide)]
    decide
  have bY : P.lt (.inl 1) (.inr 8) (.inl 9) = P.lt (.inl 1) (.inr 9) (.inl 9) :=
    block_side P hB.2 ⟨1, rfl⟩ ⟨8, rfl⟩ ⟨9, rfl⟩ ⟨9, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide)
  simp only [y1, y2, y3, y4, o1, o2, bY] at k
  clear y1 y2 y3 y4 o1 o2 bY hS hOB hK hB
  rcases P.sgn_unit (.inl 1) (.inl 9) (by decide) with t | t <;>
    simp only [t] at k <;>
    simp only [↓reduceIte, Fin.isValue, and_true, Int.reduceNeg, between, prec, decide_true,
      block, not_lt_zero, decide_false, Bool.false_eq_true, Bool.or_false, add_zero,
      Bool.true_and, reduceCtorEq, Bool.true_eq_false, Bool.and_true, Order.lt_two_iff,
      Std.le_refl, hdY] at k
  all_goals
    have hr : P.rot (.inl 0) (.inl 9) (.inr 9) (.inl 0) = false := by
      cases h1 : P.rot (.inl 0) (.inl 9) (.inr 9) (.inl 0)
      · rfl
      · cases h2 : P.lt (.inl 1) (.inr 9) (.inl 9) <;>
          cases h3 : P.lt (.inl 9) (.inl 1) (.inr 8) <;>
          simp only [h1, h2, h3] at k <;> norm_num at k
    rcases P.rot_total (.inl 0) (.inl 9) (.inr 9) (.inl 0) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) with h | h
    · rw [hr] at h
      exact absurd h Bool.false_ne_true
    · exact h

/-- **The hub rotation of a carrier of the check table.** A pattern on `C_10 ∨ C_10` with (K2),
a block table, the signs `checkS` and the orders `checkO` on the independent pairs has the
triples `(B_9, A_0, B_0)`, `(B_9, A_9, B_0)`, `(A_0, B_0, A_9)`, `(A_0, B_9, A_9)` in
`rot(b_0)`, the four triples of the cyclic order `(A_9, A_0, B_0, B_9)`, and `A_1 <_{B_8} B_0`. -/
theorem check_hubRot_cyc
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T)
    (hS : ∀ a b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b) →
        P.sgn (.inl a) (.inr b) = bitSgn (checkS a b))
    (hO : ∀ d b b' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b') →
          P.lt (.inl d) (.inr b) (.inr b') = checkO d b b')
    (hOB : ∀ s a a' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a') →
          P.lt (.inr s) (.inl a) (.inl a') = checkO s a a') :
    P.rot (.inl 0) (.inr 9) (.inl 0) (.inr 0) = true ∧
      P.rot (.inl 0) (.inr 9) (.inl 9) (.inr 0) = true ∧
      P.rot (.inl 0) (.inl 0) (.inr 0) (.inl 9) = true ∧
      P.rot (.inl 0) (.inl 0) (.inr 9) (.inl 9) = true ∧
      P.lt (.inr 8) (.inr 0) (.inl 1) = false :=
  ⟨(hubRot_B9A0B0_psi P hK hB hS hO).1, hubRot_B9A9B0 P hK hB hS hO,
    hubRot_A0B0A9 P hK hB hS hOB, hubRot_A0B9A9 P hK hB hS hOB,
    (hubRot_B9A0B0_psi P hK hB hS hO).2⟩

end ConwayThrackle.Gen.EightHub
