import ConwayThrackle.EightCupCount

set_option autoImplicit false

/-!
# The doubled-pentagram station: the cup law holds and the hub link refutes it

Take the B-cycle of the figure-eight `C₁₀ ∨ C₁₀` with the signs of the doubled pentagram
`EvenTouch.P10`, the region bits `[B_b <_{B_a} A_x] = [a even]` (every crossing of two B-edges
lies on an even cup) and, along a station `A_x` off the hub, the order
`(B_8, B_9, B_6, B_7, B_4, B_5, B_2, B_3, B_0, B_1)` when `s(x) = 1` and the reversed order
otherwise (`pentaLt`, `PentaStation`).

* **The cup law holds** (`penta_cupLaw`): along every such station and for every pair of
  vertices `b_v ≠ b_w` of `B`, the hub included, `cupLegs = [v ≡ w] σ_v D(x; v, w)`, the form of
  `cupLegs_alt` on the zigzag class. The even neighbour cups interleave once each, the far even
  pairs and the odd pairs do not (`penta_cupLaw_model`).
* **Transfer** (`penta_flip`, `penta_keep`): the station orders meet the switch-row forms at every
  sign change and every kept sign, as the grid of `grid_flip`, `grid_keep` does; the stations
  `A_5`, `A_8` carry one order (`penta_five_eight`).
* **The hub link refutes it** (`pentaStation_excluded`): in the zigzag class no pattern has these
  B-signs and region bits along any station. The legs of the hub edge `B_0` meet both legs of the
  cup at `b_6` with sign `+1`, so `hubLegPair = 2`, while `linkRow_zigzag` bounds it by
  `|β| ≤ 1`.

decide sites (fixed objects of size `10`): `pentaPos_inj` (the station order is a permutation),
`penta_cupLaw_model` (the cup law on the doubled-pentagram station, one check per sign),
`besideLastSgn_unit` (the pendant row off the hub), and in `pentaStation_excluded` the independence
of `B_0` from `B_5`, `B_6`, the signs `P10.sgn 0 5`, `P10.sgn 0 6`, `prv 6 = 5`, the region bits of
`B_0, B_5, B_6` and `ε_in(B_0, a_0)`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv)

section Model

/-- The place of `B_u` along a station with `s(y) = 1`, in the order
`(B_8, B_9, B_6, B_7, B_4, B_5, B_2, B_3, B_0, B_1)`. -/
def pentaPos (u : Fin 10) : ℕ := 8 + 2 * (u.val % 2) - u.val

/-- `[B_s <_{A_y} B_u]` along a station of sign `c`: the order of `pentaPos` for `c = 1` and the
reversed order for `c = -1`. -/
def pentaLt (c : ℤ) (s u : Fin 10) : Bool :=
  decide (c * (pentaPos s : ℤ) < c * (pentaPos u : ℤ))

/-- The station order of the doubled-pentagram station, in the form of `gridOrd`. -/
def pentaOrd (y s u : Fin 10) : ℤ := if pentaLt (besideLastSgn y) s u = true then 1 else 0

/-- The region bit `[B_b <_{B_a} A_x] = [a even]`. -/
def pentaTau (a : Fin 10) : Bool := decide (a.val % 2 = 0)

/-- `β` along a station of sign `c`. -/
def pentaBeta (c : ℤ) (a b d : Fin 10) : ℤ :=
  (if pentaLt c a b = true ∧ pentaLt c b d = true then 1 else 0) -
    (if pentaLt c d b = true ∧ pentaLt c b a = true then 1 else 0)

/-- The signed interleaving of the chords of the cups at `b_v`, `b_w` along a station of sign
`c`. -/
def pentaDiag (c : ℤ) (v w : Fin 10) : ℤ :=
  pentaBeta c (prv v) (prv w) v - pentaBeta c (prv v) w v

/-- One leg term of two cups on the doubled-pentagram station: `B_a`, `B_b` independent, the leg
of `B_a` (before the cut for `p`, after it otherwise) meets `B_b` and conversely. -/
def pentaTerm (a b : Fin 10) (p q : Bool) : ℤ :=
  if RankParity.Indep a b ∧ cond p (pentaTau a) (!pentaTau a) = true ∧
      cond q (pentaTau b) (!pentaTau b) = true then EvenTouch.P10.sgn a b else 0

/-- The meetings of the cups at `b_v` and `b_w` on the doubled-pentagram station. -/
def pentaCupLegs (v w : Fin 10) : ℤ :=
  pentaTerm (prv v) (prv w) false false + pentaTerm (prv v) w false true +
    pentaTerm v (prv w) true false + pentaTerm v w true true

/-- The station order is a permutation (one fixed object, evaluated by `decide`). -/
theorem pentaPos_inj : ∀ a b : Fin 10, pentaPos a = pentaPos b → a = b := by
  decide

/-- **The cup law on the doubled-pentagram station** (one fixed object per sign, evaluated by
`decide`). -/
theorem penta_cupLaw_model (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ∀ v w : Fin 10, v ≠ w → pentaCupLegs v w =
      if v.val % 2 = w.val % 2 then
        ((if v.val % 2 = 0 then 1 else -1) * c) * pentaDiag c v w else 0 := by
  rcases hc with rfl | rfl
  · decide +kernel
  · decide +kernel

/-- The pendant row off the hub has signs `±1` (one fixed vector, evaluated by `decide`). -/
theorem besideLastSgn_unit : ∀ x : Fin 10, ¬ AtHub x →
    besideLastSgn x = 1 ∨ besideLastSgn x = -1 := by
  decide +kernel

/-- **The station orders meet the switch row at every sign change** (the form of `grid_flip`). -/
theorem penta_flip (x s t : Fin 10) (hσ : besideLastSgn x = 1 ∨ besideLastSgn x = -1)
    (hc : besideLastSgn (nxt x) = -besideLastSgn x) (hts : t ≠ s) (hts' : t ≠ nxt s) :
    gridH s t * (pentaOrd x s (prv t) + pentaOrd (nxt x) s (prv t) - 1) =
      gridG s t * (pentaOrd x s t + pentaOrd (nxt x) s t - 1) := by
  have f : ∀ u, u ≠ s → pentaOrd x s u + pentaOrd (nxt x) s u = 1 := by
    intro u hu
    have hp : pentaPos s ≠ pentaPos u := fun h => hu (pentaPos_inj s u h).symm
    unfold pentaOrd pentaLt
    rw [hc]
    rcases hσ with h | h <;> rw [h] <;> simp only [decide_eq_true_eq] <;> split_ifs <;> omega
  have hps : prv t ≠ s := fun h => hts' (by rw [← h, nxt_prv])
  rw [sub_eq_zero.mpr (f _ hps), sub_eq_zero.mpr (f _ hts), mul_zero, mul_zero]

/-- **The station orders meet the switch row at every kept sign** (the form of `grid_keep`). -/
theorem penta_keep (x s t : Fin 10) (hc : besideLastSgn (nxt x) = besideLastSgn x)
    (hts : t ≠ s) (hts' : t ≠ nxt s) :
    zigSgn (prv t) x * (gridH s t * (1 + pentaOrd x s (prv t) - pentaOrd (nxt x) s (prv t)) -
      gridG s t * (1 + pentaOrd x s t - pentaOrd (nxt x) s t)) =
      zigSgn s x * (gridAfter s t - gridAfterPrv s t) := by
  have kp : ∀ u, pentaOrd (nxt x) s u = pentaOrd x s u := fun u => by
    unfold pentaOrd
    rw [hc]
  have kg : ∀ u, gridOrd (nxt x) s u = gridOrd x s u := fun u => by
    unfold gridOrd
    rw [hc]
  have g := grid_keep x s t hc hts hts'
  rw [kg, kg, add_sub_cancel_right, add_sub_cancel_right] at g
  rw [kp, kp, add_sub_cancel_right, add_sub_cancel_right]
  exact g

/-- On the doubled-pentagram station the stations `A_5` and `A_8` carry one order. -/
theorem penta_five_eight (s u : Fin 10) :
    pentaOrd ⟨5, by norm_num⟩ s u = pentaOrd ⟨8, by norm_num⟩ s u := rfl

end Model

section Pattern

/-- **The doubled-pentagram station** along the cut `A_x`: the B-signs of the doubled pentagram,
the region bits `[B_b <_{B_a} A_x] = [a even]` and the station order `pentaLt`. -/
def PentaStation (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) : Prop :=
  (∀ a b : Fin 10, RankParity.Indep a b → P.sgn (.inr a) (.inr b) = EvenTouch.P10.sgn a b) ∧
  (∀ a b : Fin 10, RankParity.Indep a b → P.lt (.inr a) (.inr b) (.inl x) = pentaTau a) ∧
  (∀ s u : Fin 10, P.lt (.inl x) (.inr s) (.inr u) = pentaLt (besideLastSgn x) s u)

/-- One leg term of `cupLegs`: `B_a`, `B_b` independent, the leg of `B_a` (at its tail for `p`,
at its head otherwise) meets `B_b` and conversely. -/
def cupLegTerm (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x a b : Fin 10) (p q : Bool) : ℤ :=
  if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr a) (.inr b) ∧
      cond p (P.lt (.inr a) (.inr b) (.inl x)) (P.lt (.inr a) (.inl x) (.inr b)) = true ∧
      cond q (P.lt (.inr b) (.inr a) (.inl x)) (P.lt (.inr b) (.inl x) (.inr a)) = true
    then P.sgn (.inr a) (.inr b) else 0

theorem cupLegs_cupLegTerm (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x v w : Fin 10) :
    cupLegs P x v w =
      cupLegTerm P x (prv v) (prv w) false false + cupLegTerm P x (prv v) w false true +
        cupLegTerm P x v (prv w) true false + cupLegTerm P x v w true true := rfl

theorem lt_cut_tau (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x)
    (hτ : ∀ a b : Fin 10, RankParity.Indep a b → P.lt (.inr a) (.inr b) (.inl x) = pentaTau a)
    (a b : Fin 10) (i : RankParity.Indep a b) :
    P.lt (.inr a) (.inl x) (.inr b) = !pentaTau a := by
  have e := lt_flipB P x hx a b ((indep_rr a b).mpr i)
  rw [hτ a b i] at e
  rw [e, Bool.not_not]

theorem legTerm_penta (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x) (hP : PentaStation P x) (a b : Fin 10) (p q : Bool) :
    cupLegTerm P x a b p q = pentaTerm a b p q := by
  unfold cupLegTerm pentaTerm
  by_cases i : RankParity.Indep a b
  · have gi : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr a) (.inr b) :=
      (indep_rr a b).mpr i
    have j : RankParity.Indep b a := (indep_rr b a).mp (Gen.indep_comm.mp gi)
    rw [hP.2.1 a b i, hP.2.1 b a j, lt_cut_tau P x hx hP.2.1 a b i,
      lt_cut_tau P x hx hP.2.1 b a j, hP.1 a b i]
    simp only [gi, i, true_and]
  · have gi : ¬ (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr a) (.inr b) :=
      fun k => i ((indep_rr a b).mp k)
    simp [i, gi]

theorem cupDiag_penta (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hP : PentaStation P x) (v w : Fin 10) :
    cupDiag P x v w = pentaDiag (besideLastSgn x) v w := by
  unfold cupDiag beta pentaDiag pentaBeta
  simp only [hP.2.2]

/-- **The cup law holds on the doubled-pentagram station**: along every station off the hub and
for every pair of vertices `b_v ≠ b_w` of `B`, the hub included, the conclusion of
`cupLegs_alt` on the zigzag class. -/
theorem penta_cupLaw (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hx : ¬ AtHub x) (hP : PentaStation P x) (v w : Fin 10) (hvw : v ≠ w) :
    cupLegs P x v w = if v.val % 2 = w.val % 2 then zigSgn v x * cupDiag P x v w else 0 := by
  rw [cupLegs_cupLegTerm, legTerm_penta P x hx hP, legTerm_penta P x hx hP,
    legTerm_penta P x hx hP, legTerm_penta P x hx hP, cupDiag_penta P x hP]
  exact penta_cupLaw_model _ (besideLastSgn_unit x hx) v w hvw

theorem beta_range (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (r a b c : Fin 10 ⊕ Fin 10) :
    beta P r a b c = 1 ∨ beta P r a b c = 0 ∨ beta P r a b c = -1 := by
  unfold beta
  split_ifs <;> norm_num

/-- **The hub link refutes the doubled-pentagram station.** In the zigzag class (block pattern
with (K2), the doubled pentagram on `A`, the hub data of the zigzag completion) no pattern has the
B-signs of the doubled pentagram and the region bits `[B_b <_{B_a} A_x] = [a even]` along a
station `A_x` off the hub. -/
theorem pentaStation_excluded
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (x : Fin 10) (hx : ¬ AtHub x)
    (hsB : ∀ a b : Fin 10, RankParity.Indep a b → P.sgn (.inr a) (.inr b) = EvenTouch.P10.sgn a b)
    (hτ : ∀ a b : Fin 10, RankParity.Indep a b → P.lt (.inr a) (.inr b) (.inl x) = pentaTau a) :
    False := by
  have link := linkRow_zigzag P hK hB hl hZ x hx 6 (by decide) 0 (by decide) (by decide)
    (by decide)
  have i05 : RankParity.Indep (0 : Fin 10) 5 := by decide
  have i06 : RankParity.Indep (0 : Fin 10) 6 := by decide
  have i50 : RankParity.Indep (5 : Fin 10) 0 := by decide
  have i60 : RankParity.Indep (6 : Fin 10) 0 := by decide
  have p6 : prv (6 : Fin 10) = 5 := by decide
  have eps : epsIn (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) (.inr 0)
      (.inl ⟨0, by norm_num⟩) = -1 := by decide
  have s05 : EvenTouch.P10.sgn 0 5 = 1 := by decide
  have s06 : EvenTouch.P10.sgn 0 6 = 1 := by decide
  have t0 : pentaTau 0 = true := by decide
  have t6 : pentaTau 6 = true := by decide
  have l50 : P.lt (.inr 5) (.inl x) (.inr 0) = true := by
    rw [lt_cut_tau P x hx hτ 5 0 i50]
    decide
  have hlp : hubLegPair P x 6 0 = 2 := by
    unfold hubLegPair hubLegB
    have h0 : (0 : Fin 10).val = 0 := rfl
    rw [p6, if_pos h0, if_pos h0, hτ 0 5 i05, hτ 0 6 i06, hτ 6 0 i60, l50, t0, t6,
      if_pos ⟨(indep_rr 0 5).mpr i05, rfl, rfl⟩, if_pos ⟨(indep_rr 0 6).mpr i06, rfl, rfl⟩,
      hsB 0 5 i05, hsB 0 6 i06, s05, s06]
    norm_num
  have c6 : (6 : Fin 10).val % 2 = 0 := by decide
  rw [eps, hlp, if_pos c6] at link
  have hb := beta_range P (.inl x) (.inr (prv 6)) (.inr 0) (.inr 6)
  rcases besideLastSgn_unit x hx with h | h <;> rcases hb with b | b | b <;>
    rw [h, b] at link <;> norm_num at link

end Pattern

end ConwayThrackle.Gen.EightHub
