import ConwayThrackle.EightEdgeSumTable

set_option autoImplicit false

/-!
# The hub rotation binds the side of `B_0` along `B_8` on the check table

The check table of `EightEdgeSumTable` (sign bits `checkS a b = a + b` modulo `2`, the orders
`checkO`) meets `EdgeCutLaws`. Along it every (K2) instance at an interior vertex `a_k` with the
cut and both edges at `z` in the B-cycle has both sides `0`: the signs flip and the orders reverse
between `A_{k-1}` and `A_k`. Two instances at `w = a_1`, where `A_0` ends at a corner of the cut,
do not vanish, and they share the rotation at the hub.

* `checkTab_sgn`, `checkTab_ord`: the signs of the A-edges against the B-edges and the orders of
  the B-edges along the A-edges of a carrier are those of the table.
* `check_hubRot_psi`: every pattern on `C_10 ∨ C_10` with (K2) and a block table that carries
  the signs and the A-orders of the check table has `rot(b_0)(B_9, A_0, B_0)` and
  `B_0` after the A-block along `B_8`. The cut `B_9` with `z = b_1`, `w = a_1` gives
  `1 = [rot(b_0)(B_9, A_0, B_0)] - [sgn(B_1, B_9) = 1] [A_1 <_{B_9} B_1]`; the cut `B_0` with
  `z = b_9`, `w = a_1` gives `-[B_0 <_{B_8} A_1] = [rot(b_0)(B_0, B_9, A_0)] - X` with
  `X ∈ {0, 1}`; the two rotation bits are one cyclic triple.

decide sites: the incidences of the one fixed graph `eight 10 10` and the values of the one fixed
check table at the entries used.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue

/-- The sign of `A_a` against `B_b` of a carrier of the check table is the sign of its bit. -/
theorem checkTab_sgn (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hS : ∀ a < 10, ∀ b < 10, tabSgn P a b = checkS a b) (a b : Fin 10)
    (i : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b)) :
    P.sgn (.inl a) (.inr b) = bitSgn (checkS a b) := by
  have h := hS a a.isLt b b.isLt
  unfold tabSgn at h
  rw [dif_pos ⟨a.isLt, b.isLt⟩] at h
  rw [← bitSgn_sgnBit (P.sgn_unit _ _ i), ← h]

/-- The order of `B_b`, `B_b'` along `A_d` of a carrier of the check table is `checkO`. -/
theorem checkTab_ord (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hO : ∀ d < 10, ∀ b < 10, ∀ b' < 10, tabOrdA P d b b' = checkO d b b') (d b b' : Fin 10) :
    P.lt (.inl d) (.inr b) (.inr b') = checkO d b b' := by
  have h := hO d d.isLt b b.isLt b' b'.isLt
  unfold tabOrdA at h
  rw [dif_pos ⟨d.isLt, b.isLt, b'.isLt⟩] at h
  exact h

/-- **The hub rotation binds the side of `B_0` along `B_8`.** A pattern on `C_10 ∨ C_10` with
(K2) and a block table that carries the signs and the A-orders of the check table has
`rot(b_0)(B_9, A_0, B_0)` and `A_1 <_{B_8} B_0`. -/
theorem check_hubRot_psi
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T)
    (hS : ∀ a < 10, ∀ b < 10, tabSgn P a b = checkS a b)
    (hO : ∀ d < 10, ∀ b < 10, ∀ b' < 10, tabOrdA P d b b' = checkO d b b') :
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
    rw [P.sgn_anti (.inl 1) (.inr 0) (by decide), checkTab_sgn P hS 1 0 (by decide)]
    decide
  have y2 : P.sgn (.inr 1) (.inl 0) = 1 := by
    rw [P.sgn_anti (.inl 0) (.inr 1) (by decide), checkTab_sgn P hS 0 1 (by decide)]
    decide
  have y3 : P.sgn (.inr 1) (.inl 1) = -1 := by
    rw [P.sgn_anti (.inl 1) (.inr 1) (by decide), checkTab_sgn P hS 1 1 (by decide)]
    decide
  have y4 : P.sgn (.inl 1) (.inr 9) = 1 := by
    rw [checkTab_sgn P hS 1 9 (by decide)]
    decide
  have x1 : P.sgn (.inr 8) (.inl 0) = -1 := by
    rw [P.sgn_anti (.inl 0) (.inr 8) (by decide), checkTab_sgn P hS 0 8 (by decide)]
    decide
  have x4 : P.sgn (.inl 1) (.inr 0) = -1 := by
    rw [checkTab_sgn P hS 1 0 (by decide)]
    decide
  have o1 : P.lt (.inl 1) (.inr 0) (.inr 9) = true := by
    rw [checkTab_ord P hO]
    decide
  have o2 : P.lt (.inl 1) (.inr 1) (.inr 9) = true := by
    rw [checkTab_ord P hO]
    decide
  have o3 : P.lt (.inl 1) (.inr 8) (.inr 0) = false := by
    rw [checkTab_ord P hO]
    decide
  have o4 : P.lt (.inl 1) (.inr 9) (.inr 0) = false := by
    rw [checkTab_ord P hO]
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

end ConwayThrackle.Gen.EightHub
