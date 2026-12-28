import ConwayThrackle.GenEvenTouch

set_option autoImplicit false

/-!
# The signs of a (K)-pattern on `C₁₀` with the orders of the doubled pentagram

Let `Q` be a pattern on `C₁₀` with (K) whose orders are those of `P10 = dbl pentagram`
(`Q.lt = P10.lt`). Then `Q.sgn = P10.sgn` or `Q.sgn = -P10.sgn` on every independent pair
(`sgn_P10_or_neg`).

The proof reads (K2) at corner instances: the cut `r = a_t`, the vertex `z = a_{t+2}` with the
edges `a_{t+1}` (its only leg ends at the corner `hd a_t`) and `a_{t+2}`, and a vertex `w`.

* `w = a_{t+4}` (`cornerFour`). Along `a_t` the order is `a_{t+4} < a_{t+2} < a_{t+3}` for
  every `t`, the pair `(a_{t+2}, a_{t+3})` is adjacent, and (K2) reads
  `sgn(a_{t+1}, a_{t+3}) + sgn(a_{t+1}, a_{t+4}) + sgn(a_{t+2}, a_{t+4}) =
  [sgn(a_{t+3}, a_t) = 1] - [sgn(a_{t+2}, a_t) = 1]`. The left side is a sum of three units, so
  `sgn(a_{t+3}, a_t) = -sgn(a_{t+2}, a_t)` and the sum is `-sgn(a_{t+2}, a_t)`.
* `w = a_{t+6}` (`cornerSix_even`, `cornerSix_odd`). Along `a_t` the order is
  `a_{t+5} < a_{t+2} < a_{t+6}`, and (K2) reads
  `sgn(a_{t+1}, a_{t+5}) + sgn(a_{t+1}, a_{t+6}) + [t odd] sgn(a_{t+2}, a_{t+5}) =
  [sgn(a_{t+2}, a_t) = 1] - [sgn(a_{t+6}, a_t) = -1]`.

With antisymmetry and `α = sgn(a₀, a₂)`: `sgn(a_t, a_{t+2}) = α`, `sgn(a_t, a_{t+3}) = -α`,
`sgn(a_t, a_{t+4}) = α` for even `t` and `-α` for odd `t`, `sgn(a_t, a_{t+5}) = -α` for even
`t` and `α` for odd `t`; this is `-α` times the sign of `P10` (`sgn_eq_neg_mul_P10`).

decide sites (the fixed object `P10` and the fixed size `10`): `fourTable`, `sixTableEven`,
`sixTableOdd`, `finTen`, `pTenClasses`, `indepTen`.
-/

namespace ConwayThrackle.RankParity.TenSigns

open ConwayThrackle.RankParity
open ConwayThrackle.EvenTouch (P10)

section Legs

variable (Q : Pattern 10)

/-- The leg end of an edge adjacent to the cut at its head is the corner end. -/
theorem legEnd_cut_corner {r e z : Fin 10} (h : ¬ Indep e r) (hi : Incident e (hd r)) :
    legEnd Q r e z = .cornerY e := by
  unfold legEnd
  rw [if_neg h, if_pos hi]

/-- The leg end of an independent edge at its tail. -/
theorem legEnd_cut_tail {r e : Fin 10} (h : Indep e r) :
    legEnd Q r e e = if Q.sgn e r = 1 then .left e else .right e := by
  unfold legEnd
  rw [if_pos h]
  by_cases hs : Q.sgn e r = 1 <;> simp [hs, tl]

/-- The leg end of an independent edge at a vertex other than its tail. -/
theorem legEnd_cut_head {r e z : Fin 10} (h : Indep e r) (hz : z ≠ e) :
    legEnd Q r e z = if Q.sgn e r = 1 then .right e else .left e := by
  unfold legEnd
  rw [if_pos h]
  by_cases hs : Q.sgn e r = 1 <;> simp [hs, tl, hz]

/-- A term of (K2) whose meeting condition holds on the orders of `P10`. -/
theorem term_meet (hl : ∀ a b c, Q.lt a b c = P10.lt a b c) {r z w e f : Fin 10} {εe εf : ℤ}
    (h : Indep e f ∧ MeetsLeg P10 r e z f ∧ MeetsLeg P10 r f w e) :
    term Q r z w e f εe εf = εe * εf * Q.sgn e f := by
  have hc : Indep e f ∧ MeetsLeg Q r e z f ∧ MeetsLeg Q r f w e := by
    unfold MeetsLeg at h ⊢
    simpa only [hl] using h
  unfold term
  rw [if_pos hc]

/-- A term of (K2) whose meeting condition fails on the orders of `P10`. -/
theorem term_miss (hl : ∀ a b c, Q.lt a b c = P10.lt a b c) {r z w e f : Fin 10} {εe εf : ℤ}
    (h : ¬ (Indep e f ∧ MeetsLeg P10 r e z f ∧ MeetsLeg P10 r f w e)) :
    term Q r z w e f εe εf = 0 := by
  have hc : ¬ (Indep e f ∧ MeetsLeg Q r e z f ∧ MeetsLeg Q r f w e) := by
    unfold MeetsLeg at h ⊢
    simpa only [hl] using h
  unfold term
  rw [if_neg hc]

end Legs

/-- The data of the corner instance at `w = a_{t+4}` on the fixed object `P10`. -/
theorem fourTable : ∀ t : Fin 10,
    (t + 2 ≠ t + 4 ∧ t + 2 ≠ tl t ∧ t + 2 ≠ hd t ∧ t + 4 ≠ tl t ∧ t + 4 ≠ hd t) ∧
    (t + 1 ≠ t + 2 ∧ Incident (t + 1) (t + 2) ∧ Incident (t + 2) (t + 2)) ∧
    (t + 3 ≠ t + 4 ∧ Incident (t + 3) (t + 4) ∧ Incident (t + 4) (t + 4)) ∧
    (epsIn (t + 1) (t + 2) = 1 ∧ epsIn (t + 3) (t + 4) = 1 ∧
      epsOut (t + 2) (t + 2) = 1 ∧ epsOut (t + 4) (t + 4) = 1) ∧
    (¬ Indep (t + 1) t ∧ Incident (t + 1) (hd t) ∧ Indep (t + 2) t ∧ Indep (t + 3) t ∧
      Indep (t + 4) t ∧ t + 4 ≠ t + 3) ∧
    (Indep (t + 1) (t + 3) ∧ Indep (t + 1) (t + 4) ∧ Indep (t + 2) (t + 4)) ∧
    (Indep (t + 1) (t + 3) ∧ MeetsLeg P10 t (t + 1) (t + 2) (t + 3) ∧
      MeetsLeg P10 t (t + 3) (t + 4) (t + 1)) ∧
    (Indep (t + 1) (t + 4) ∧ MeetsLeg P10 t (t + 1) (t + 2) (t + 4) ∧
      MeetsLeg P10 t (t + 4) (t + 4) (t + 1)) ∧
    ¬ (Indep (t + 2) (t + 3) ∧ MeetsLeg P10 t (t + 2) (t + 2) (t + 3) ∧
      MeetsLeg P10 t (t + 3) (t + 4) (t + 2)) ∧
    (Indep (t + 2) (t + 4) ∧ MeetsLeg P10 t (t + 2) (t + 2) (t + 4) ∧
      MeetsLeg P10 t (t + 4) (t + 4) (t + 2)) ∧
    (P10.lt t (t + 4) (t + 2) = true ∧ P10.lt t (t + 2) (t + 3) = true ∧
      P10.lt t (t + 2) (t + 4) = false ∧ P10.lt t (t + 3) (t + 2) = false) := by
  decide +kernel

/-- **The corner instance at `w = a_{t+4}`.** -/
theorem cornerFour (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) :
    Q.sgn (t + 3) t = -Q.sgn (t + 2) t ∧
      Q.sgn (t + 1) (t + 3) + Q.sgn (t + 1) (t + 4) + Q.sgn (t + 2) (t + 4) =
        -Q.sgn (t + 2) t := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8⟩, ⟨c9, c10, c11⟩, ⟨e1, e2, e3, e4⟩,
    ⟨n1, i1, d2, d3, d4, h43⟩, ⟨j13, j14, j24⟩, m1, m2, m3, m4,
    ⟨l1, l2, l4, l5⟩⟩ := fourTable t
  have h := hK t (t + 2) (t + 4) c1 c2 c3 c4 c5 (t + 1) (t + 2) (t + 3) (t + 4) c6 c7 c8
    c9 c10 c11
  rw [term_meet Q hl m1, term_meet Q hl m2, term_miss Q hl m3, term_meet Q hl m4, e1, e2, e3,
    e4, legEnd_cut_corner Q n1 i1, legEnd_cut_tail Q d2, legEnd_cut_head Q d3 h43,
    legEnd_cut_tail Q d4] at h
  rcases Q.sgn_unit _ _ j13 with a | a <;> rcases Q.sgn_unit _ _ j14 with b | b <;>
    rcases Q.sgn_unit _ _ j24 with c | c <;>
    rcases Q.sgn_unit _ _ d2 with s2 | s2 <;> rcases Q.sgn_unit _ _ d3 with s3 | s3 <;>
    rcases Q.sgn_unit _ _ d4 with s4 | s4 <;>
    simp [a, b, c, s2, s3, s4, between, prec, block, hl, l1, l2, l4, l5] at h ⊢

/-- The data of the corner instance at `w = a_{t+6}` for even `t` on the fixed object `P10`. -/
theorem sixTableEven : ∀ t : Fin 10, t.val % 2 = 0 →
    (t + 2 ≠ t + 6 ∧ t + 2 ≠ tl t ∧ t + 2 ≠ hd t ∧ t + 6 ≠ tl t ∧ t + 6 ≠ hd t) ∧
    (t + 1 ≠ t + 2 ∧ Incident (t + 1) (t + 2) ∧ Incident (t + 2) (t + 2)) ∧
    (t + 5 ≠ t + 6 ∧ Incident (t + 5) (t + 6) ∧ Incident (t + 6) (t + 6)) ∧
    (epsIn (t + 1) (t + 2) = 1 ∧ epsIn (t + 5) (t + 6) = 1 ∧
      epsOut (t + 2) (t + 2) = 1 ∧ epsOut (t + 6) (t + 6) = 1) ∧
    (¬ Indep (t + 1) t ∧ Incident (t + 1) (hd t) ∧ Indep (t + 2) t ∧ Indep (t + 5) t ∧
      Indep (t + 6) t ∧ t + 6 ≠ t + 5) ∧
    (Indep (t + 1) (t + 5) ∧ Indep (t + 1) (t + 6) ∧ Indep (t + 2) (t + 5)) ∧
    (Indep (t + 1) (t + 5) ∧ MeetsLeg P10 t (t + 1) (t + 2) (t + 5) ∧
      MeetsLeg P10 t (t + 5) (t + 6) (t + 1)) ∧
    (Indep (t + 1) (t + 6) ∧ MeetsLeg P10 t (t + 1) (t + 2) (t + 6) ∧
      MeetsLeg P10 t (t + 6) (t + 6) (t + 1)) ∧
    ¬ (Indep (t + 2) (t + 5) ∧ MeetsLeg P10 t (t + 2) (t + 2) (t + 5) ∧
      MeetsLeg P10 t (t + 5) (t + 6) (t + 2)) ∧
    ¬ (Indep (t + 2) (t + 6) ∧ MeetsLeg P10 t (t + 2) (t + 2) (t + 6) ∧
      MeetsLeg P10 t (t + 6) (t + 6) (t + 2)) ∧
    (P10.lt t (t + 5) (t + 2) = true ∧ P10.lt t (t + 2) (t + 6) = true ∧
      P10.lt t (t + 2) (t + 5) = false ∧ P10.lt t (t + 6) (t + 2) = false) := by
  decide +kernel

/-- The data of the corner instance at `w = a_{t+6}` for odd `t` on the fixed object `P10`. -/
theorem sixTableOdd : ∀ t : Fin 10, t.val % 2 = 1 →
    (t + 2 ≠ t + 6 ∧ t + 2 ≠ tl t ∧ t + 2 ≠ hd t ∧ t + 6 ≠ tl t ∧ t + 6 ≠ hd t) ∧
    (t + 1 ≠ t + 2 ∧ Incident (t + 1) (t + 2) ∧ Incident (t + 2) (t + 2)) ∧
    (t + 5 ≠ t + 6 ∧ Incident (t + 5) (t + 6) ∧ Incident (t + 6) (t + 6)) ∧
    (epsIn (t + 1) (t + 2) = 1 ∧ epsIn (t + 5) (t + 6) = 1 ∧
      epsOut (t + 2) (t + 2) = 1 ∧ epsOut (t + 6) (t + 6) = 1) ∧
    (¬ Indep (t + 1) t ∧ Incident (t + 1) (hd t) ∧ Indep (t + 2) t ∧ Indep (t + 5) t ∧
      Indep (t + 6) t ∧ t + 6 ≠ t + 5) ∧
    (Indep (t + 1) (t + 5) ∧ Indep (t + 1) (t + 6) ∧ Indep (t + 2) (t + 5)) ∧
    (Indep (t + 1) (t + 5) ∧ MeetsLeg P10 t (t + 1) (t + 2) (t + 5) ∧
      MeetsLeg P10 t (t + 5) (t + 6) (t + 1)) ∧
    (Indep (t + 1) (t + 6) ∧ MeetsLeg P10 t (t + 1) (t + 2) (t + 6) ∧
      MeetsLeg P10 t (t + 6) (t + 6) (t + 1)) ∧
    (Indep (t + 2) (t + 5) ∧ MeetsLeg P10 t (t + 2) (t + 2) (t + 5) ∧
      MeetsLeg P10 t (t + 5) (t + 6) (t + 2)) ∧
    ¬ (Indep (t + 2) (t + 6) ∧ MeetsLeg P10 t (t + 2) (t + 2) (t + 6) ∧
      MeetsLeg P10 t (t + 6) (t + 6) (t + 2)) ∧
    (P10.lt t (t + 5) (t + 2) = true ∧ P10.lt t (t + 2) (t + 6) = true ∧
      P10.lt t (t + 2) (t + 5) = false ∧ P10.lt t (t + 6) (t + 2) = false) := by
  decide +kernel

/-- **The corner instance at `w = a_{t+6}`, even `t`.** -/
theorem cornerSix_even (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) (ht : t.val % 2 = 0) :
    Q.sgn (t + 6) t = -Q.sgn (t + 2) t ∧ Q.sgn (t + 1) (t + 6) = -Q.sgn (t + 1) (t + 5) := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8⟩, ⟨c9, c10, c11⟩, ⟨e1, e2, e3, e4⟩,
    ⟨n1, i1, d2, d5, d6, h65⟩, ⟨j15, j16, -⟩, m1, m2, m3, m4,
    ⟨l1, l2, l3, l4⟩⟩ := sixTableEven t ht
  have h := hK t (t + 2) (t + 6) c1 c2 c3 c4 c5 (t + 1) (t + 2) (t + 5) (t + 6) c6 c7 c8
    c9 c10 c11
  rw [term_meet Q hl m1, term_meet Q hl m2, term_miss Q hl m3, term_miss Q hl m4, e1, e2,
    e4, legEnd_cut_corner Q n1 i1, legEnd_cut_tail Q d2, legEnd_cut_head Q d5 h65,
    legEnd_cut_tail Q d6] at h
  rcases Q.sgn_unit _ _ j15 with a | a <;> rcases Q.sgn_unit _ _ j16 with b | b <;>
    rcases Q.sgn_unit _ _ d2 with s2 | s2 <;> rcases Q.sgn_unit _ _ d5 with s5 | s5 <;>
    rcases Q.sgn_unit _ _ d6 with s6 | s6 <;>
    simp [a, b, s2, s5, s6, between, prec, block, hl, l1, l2, l3, l4] at h ⊢

/-- **The corner instance at `w = a_{t+6}`, odd `t`.** -/
theorem cornerSix_odd (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) (ht : t.val % 2 = 1) :
    Q.sgn (t + 6) t = Q.sgn (t + 2) t ∧
      Q.sgn (t + 1) (t + 5) + Q.sgn (t + 1) (t + 6) + Q.sgn (t + 2) (t + 5) = Q.sgn (t + 2) t := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8⟩, ⟨c9, c10, c11⟩, ⟨e1, e2, e3, e4⟩,
    ⟨n1, i1, d2, d5, d6, h65⟩, ⟨j15, j16, j25⟩, m1, m2, m3, m4,
    ⟨l1, l2, l3, l4⟩⟩ := sixTableOdd t ht
  have h := hK t (t + 2) (t + 6) c1 c2 c3 c4 c5 (t + 1) (t + 2) (t + 5) (t + 6) c6 c7 c8
    c9 c10 c11
  rw [term_meet Q hl m1, term_meet Q hl m2, term_meet Q hl m3, term_miss Q hl m4, e1, e2, e3,
    e4, legEnd_cut_corner Q n1 i1, legEnd_cut_tail Q d2, legEnd_cut_head Q d5 h65,
    legEnd_cut_tail Q d6] at h
  rcases Q.sgn_unit _ _ j15 with a | a <;> rcases Q.sgn_unit _ _ j16 with b | b <;>
    rcases Q.sgn_unit _ _ j25 with c | c <;>
    rcases Q.sgn_unit _ _ d2 with s2 | s2 <;> rcases Q.sgn_unit _ _ d5 with s5 | s5 <;>
    rcases Q.sgn_unit _ _ d6 with s6 | s6 <;>
    simp [a, b, c, s2, s5, s6, between, prec, block, hl, l1, l2, l3, l4] at h ⊢

/-- Shifts, parities and independence on `C₁₀` (the fixed size `10`). -/
theorem finTen : ∀ t : Fin 10,
    t + 1 + 3 = t + 4 ∧ t + 1 + 2 = t + 3 ∧ t + 4 + 6 = t ∧ t + 4 + 2 = t + 6 ∧
    t + 9 + 1 = t ∧ t + 9 + 6 = t + 5 ∧ t + 9 + 5 = t + 4 ∧ t + 9 + 2 = t + 1 ∧
    (t + 4).val % 2 = t.val % 2 ∧ (t + 9).val % 2 + t.val % 2 = 1 ∧
    Indep t (t + 2) ∧ Indep t (t + 3) ∧ Indep t (t + 4) ∧ Indep t (t + 5) ∧
    Indep (t + 1) (t + 3) ∧ Indep (t + 1) (t + 4) ∧ Indep (t + 4) (t + 6) ∧
    Indep (t + 9) (t + 1) := by
  decide

/-- The distance-two signs repeat with period two. -/
theorem sgnStep (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) : Q.sgn (t + 2) (t + 4) = Q.sgn t (t + 2) := by
  obtain ⟨f13, f12, -, -, -, -, -, -, -, -, i02, -, -, -, i13, i14, -, -⟩ := finTen t
  have A1 := (cornerFour Q hK hl (t + 1)).1
  have A2 := (cornerFour Q hK hl t).2
  rw [f13, f12] at A1
  have x1 := Q.sgn_anti _ _ i14
  have x2 := Q.sgn_anti _ _ i13
  have x3 := Q.sgn_anti _ _ i02
  linarith

/-- The distance-two signs at odd and at even edges agree. -/
theorem sgnOddEven (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c) :
    Q.sgn 1 3 = Q.sgn 0 2 := by
  have k1 : Q.sgn 6 0 = -Q.sgn 2 0 := (cornerSix_even Q hK hl 0 (by decide)).1
  have k2 : Q.sgn 1 6 = -Q.sgn 1 5 := (cornerSix_even Q hK hl 0 (by decide)).2
  have k3 : Q.sgn 1 5 = Q.sgn 7 5 := (cornerSix_odd Q hK hl 5 (by decide)).1
  have k4 : Q.sgn 6 0 + Q.sgn 6 1 + Q.sgn 7 0 = Q.sgn 7 5 :=
    (cornerSix_odd Q hK hl 5 (by decide)).2
  have k5 : Q.sgn 0 7 = -Q.sgn 9 7 := (cornerFour Q hK hl 7).1
  have u5 : Q.sgn 5 7 = Q.sgn 1 3 := (sgnStep Q hK hl 3).trans (sgnStep Q hK hl 1)
  have u7 : Q.sgn 7 9 = Q.sgn 1 3 := (sgnStep Q hK hl 5).trans u5
  have a20 := Q.sgn_anti 0 2 (by decide)
  have a61 := Q.sgn_anti 1 6 (by decide)
  have a70 := Q.sgn_anti 0 7 (by decide)
  have a97 := Q.sgn_anti 7 9 (by decide)
  have a75 := Q.sgn_anti 5 7 (by decide)
  linarith

/-- The signs at distance two. -/
theorem sgnSecond (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) : Q.sgn t (t + 2) = Q.sgn 0 2 := by
  have st := sgnStep Q hK hl
  have hab := sgnOddEven Q hK hl
  fin_cases t
  · rfl
  · exact hab
  · exact st 0
  · exact (st 1).trans hab
  · exact (st 2).trans (st 0)
  · exact (st 3).trans ((st 1).trans hab)
  · exact (st 4).trans ((st 2).trans (st 0))
  · exact (st 5).trans ((st 3).trans ((st 1).trans hab))
  · exact (st 6).trans ((st 4).trans ((st 2).trans (st 0)))
  · exact (st 7).trans ((st 5).trans ((st 3).trans ((st 1).trans hab)))

/-- The signs at distance three. -/
theorem sgnThird (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) : Q.sgn t (t + 3) = -Q.sgn 0 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, i02, i03, -, -, -, -, -, -⟩ := finTen t
  have A1 := (cornerFour Q hK hl t).1
  have x1 := Q.sgn_anti _ _ i03
  have x2 := Q.sgn_anti _ _ i02
  have u := sgnSecond Q hK hl t
  linarith

/-- The signs at distance four. -/
theorem sgnFourth (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) : Q.sgn t (t + 4) = if t.val % 2 = 0 then Q.sgn 0 2 else -Q.sgn 0 2 := by
  obtain ⟨-, -, f46, f42, -, -, -, -, p4, -, -, -, -, -, -, -, i46, -⟩ := finTen t
  have u := sgnSecond Q hK hl (t + 4)
  rw [f42] at u
  have x := Q.sgn_anti _ _ i46
  by_cases hp : t.val % 2 = 0
  · have B := (cornerSix_even Q hK hl (t + 4) (by rw [p4]; exact hp)).1
    rw [f46, f42] at B
    rw [if_pos hp]
    linarith
  · have B := (cornerSix_odd Q hK hl (t + 4) (by rw [p4]; omega)).1
    rw [f46, f42] at B
    rw [if_neg hp]
    linarith

/-- The signs at distance five. -/
theorem sgnFifth (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c)
    (t : Fin 10) : Q.sgn t (t + 5) = if t.val % 2 = 0 then -Q.sgn 0 2 else Q.sgn 0 2 := by
  obtain ⟨f13, -, -, -, f91, f96, f95, f92, -, p9, -, -, -, -, -, -, -, i91⟩ := finTen t
  have hx := sgnFourth Q hK hl t
  by_cases hp : t.val % 2 = 0
  · have B := (cornerSix_odd Q hK hl (t + 9) (by omega)).2
    rw [f91, f95, f96, f92] at B
    have w1 := sgnThird Q hK hl (t + 1)
    rw [f13] at w1
    have u9 := sgnSecond Q hK hl (t + 9)
    rw [f92] at u9
    have x := Q.sgn_anti _ _ i91
    rw [if_pos hp] at hx ⊢
    linarith
  · have B := (cornerSix_even Q hK hl (t + 9) (by omega)).2
    rw [f91, f96, f95] at B
    rw [if_neg hp] at hx ⊢
    linarith

/-- The signs of `P10` by distance and parity (the fixed object `P10`). -/
theorem pTenClasses : ∀ t : Fin 10,
    P10.sgn t (t + 2) = -1 ∧ P10.sgn t (t + 3) = 1 ∧
      P10.sgn t (t + 4) = (if t.val % 2 = 0 then -1 else 1) ∧
      P10.sgn t (t + 5) = (if t.val % 2 = 0 then 1 else -1) := by
  decide +kernel

/-- Independent edges of `C₁₀` are at distance two to five in one direction. -/
theorem indepTen : ∀ a b : Fin 10, Indep a b →
    b = a + 2 ∨ b = a + 3 ∨ b = a + 4 ∨ b = a + 5 ∨ a = b + 2 ∨ a = b + 3 ∨ a = b + 4 := by
  decide

/-- **The signs are `-sgn(a₀, a₂)` times those of `P10`.** -/
theorem sgn_eq_neg_mul_P10 (Q : Pattern 10) (hK : CondK Q)
    (hl : ∀ a b c, Q.lt a b c = P10.lt a b c) (a b : Fin 10) (hab : Indep a b) :
    Q.sgn a b = -Q.sgn 0 2 * P10.sgn a b := by
  have key : ∀ t : Fin 10, Q.sgn t (t + 2) = -Q.sgn 0 2 * P10.sgn t (t + 2) ∧
      Q.sgn t (t + 3) = -Q.sgn 0 2 * P10.sgn t (t + 3) ∧
      Q.sgn t (t + 4) = -Q.sgn 0 2 * P10.sgn t (t + 4) ∧
      Q.sgn t (t + 5) = -Q.sgn 0 2 * P10.sgn t (t + 5) := by
    intro t
    obtain ⟨p2, p3, p4, p5⟩ := pTenClasses t
    rw [p2, p3, p4, p5, sgnSecond Q hK hl t, sgnThird Q hK hl t, sgnFourth Q hK hl t,
      sgnFifth Q hK hl t]
    split_ifs <;> refine ⟨by ring, by ring, by ring, by ring⟩
  have ind : ∀ t : Fin 10, Indep t (t + 2) ∧ Indep t (t + 3) ∧ Indep t (t + 4) := fun t =>
    ⟨(finTen t).2.2.2.2.2.2.2.2.2.2.1, (finTen t).2.2.2.2.2.2.2.2.2.2.2.1,
      (finTen t).2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rcases indepTen a b hab with h | h | h | h | h | h | h <;> subst h
  · exact (key a).1
  · exact (key a).2.1
  · exact (key a).2.2.1
  · exact (key a).2.2.2
  · rw [Q.sgn_anti _ _ (ind b).1, P10.sgn_anti _ _ (ind b).1, (key b).1]
    ring
  · rw [Q.sgn_anti _ _ (ind b).2.1, P10.sgn_anti _ _ (ind b).2.1, (key b).2.1]
    ring
  · rw [Q.sgn_anti _ _ (ind b).2.2, P10.sgn_anti _ _ (ind b).2.2, (key b).2.2.1]
    ring

/-- **A (K)-pattern on `C₁₀` with the orders of `P10` has the signs of `P10` or their
negatives.** -/
theorem sgn_P10_or_neg (Q : Pattern 10) (hK : CondK Q) (hl : ∀ a b c, Q.lt a b c = P10.lt a b c) :
    (∀ a b, Indep a b → Q.sgn a b = P10.sgn a b) ∨
      (∀ a b, Indep a b → Q.sgn a b = -P10.sgn a b) := by
  rcases Q.sgn_unit 0 2 (by decide) with h | h
  · right
    intro a b hab
    rw [sgn_eq_neg_mul_P10 Q hK hl a b hab, h]
    ring
  · left
    intro a b hab
    rw [sgn_eq_neg_mul_P10 Q hK hl a b hab, h]
    ring

/-- The hypotheses are met: `P10` itself has (K) and its own orders. -/
theorem sgn_P10_or_neg_nonvacuous :
    ∃ Q : Pattern 10, CondK Q ∧ ∀ a b c, Q.lt a b c = P10.lt a b c :=
  ⟨P10, ConwayThrackle.Double.dbl_pentagram_condK, fun _ _ _ => rfl⟩

end ConwayThrackle.RankParity.TenSigns
