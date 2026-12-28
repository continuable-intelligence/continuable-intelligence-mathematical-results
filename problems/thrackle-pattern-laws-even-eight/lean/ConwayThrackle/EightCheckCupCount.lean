import ConwayThrackle.EightHubRotTable
import ConwayThrackle.EightCupCount

set_option autoImplicit false

/-!
# The parity of interleaving cups closes the check table

The check table of `EightEdgeSumTable` (sign bits `checkS a b = a + b` modulo `2`, the
orders `checkO`) meets `EdgeCutLaws`. Along every A-edge off the hub its signs against the
B-edges alternate along `B`, so the parity law of interleaving cups (`cupCount_parity`)
applies: the number of pairs of cups of one parity whose chords interleave has the parity of
the `35` independent pairs of edges of `C₁₀`. Along the orders `checkO` no two cups of one
parity interleave, so this number is `0`.

* `tabBeta`, `tabCup`: `β` and the interleaving of two cups on the order of the places
  `tablePos`; `tabCup_same_parity`: on this order the cups of one parity never interleave.
* `beta_checkO`: along `A_x` with the orders `checkO x` the value of `β` is `tabBeta` for
  odd `x` and `-tabBeta` for even `x` (the order is reversed); `checkO_cupDiag`: so for every
  `x` the cups of one parity never interleave.
* `tableCut_no_carrier`: no pattern with (K2) has, along one A-edge off the hub, signs of the
  B-edges alternating along `B` and the orders `checkO`.
* `check_no_carrier`: the check table has no carrier (its signs and its orders along the
  A-edges, on the independent pairs); `ownCut_no_carrier`: the same read along one B-edge off
  the hub with the cups of the A-cycle, through `swapPat`.
* `checkPat`, `checkPat_class`: one pattern with a block table that carries the signs and the
  orders along both cycles of the check table on the independent pairs; the hypotheses of
  `check_no_carrier` and of `check_hubRot_cyc` other than (K2) are met.

decide sites: `tabCup_same_parity` (the one order `tablePos` on `Fin 10`), the residue of
`35` modulo `2` in `tableCut_no_carrier`, `bitSgn` of the two bits, one hub condition.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (prv prv_val)

/-- The places `tablePos` of `Fin 10` are at most `9`. -/
theorem tablePos_le (b : Fin 10) : tablePos b ≤ 9 := by
  have := b.isLt
  unfold tablePos
  split_ifs <;> omega

/-- The places of the check table are below `10`. -/
theorem checkPos_lt_ten (d : ℕ) (b : Fin 10) : checkPos d b < 10 := by
  have := tablePos_le b
  unfold checkPos
  split_ifs <;> omega

/-- The sign of a bit of the check table. -/
theorem bitSgn_checkS (a b : ℕ) : bitSgn (checkS a b) = if (a + b) % 2 = 0 then 1 else -1 := by
  unfold checkS
  by_cases h : (a + b) % 2 = 0
  · rw [if_pos h, if_pos h]
    decide
  · rw [if_neg h, if_neg h]
    decide

/-- `β(a; b; c)` on the order of the places `tablePos`. -/
def tabBeta (a b c : ℕ) : ℤ :=
  (if tablePos a < tablePos b ∧ tablePos b < tablePos c then 1 else 0) -
    (if tablePos c < tablePos b ∧ tablePos b < tablePos a then 1 else 0)

/-- The interleaving of the cups at `b_v` and `b_w` on the order `tablePos`. -/
def tabCup (v w : Fin 10) : ℤ :=
  tabBeta (prv v) (prv w) v - tabBeta (prv v) w v

/-- **On the order `tablePos` the cups of one parity never interleave** (decide on this one
fixed order). -/
theorem tabCup_same_parity : ∀ v w : Fin 10, v.val % 2 = w.val % 2 → tabCup v w = 0 := by
  decide

/-- **`β` along `A_x` with the orders `checkO x`**: the order of the places `tablePos` for odd
`x`, its reverse for even `x`, which changes the sign of `β`. -/
theorem beta_checkO (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hO : ∀ b b' : Fin 10, P.lt (.inl x) (.inr b) (.inr b') = checkO x b b')
    (a b c : Fin 10) :
    beta P (.inl x) (.inr a) (.inr b) (.inr c) =
      if x.val % 2 = 1 then tabBeta a b c else -tabBeta a b c := by
  have ha := tablePos_le a
  have hb := tablePos_le b
  have hc := tablePos_le c
  unfold beta tabBeta
  simp only [hO]
  unfold checkO checkPos
  by_cases hx : x.val % 2 = 1
  · simp only [hx, ↓reduceIte, decide_eq_true_eq]
  · simp only [hx, ↓reduceIte, decide_eq_true_eq]
    split_ifs <;> omega

/-- **Along every A-edge with the orders `checkO` the cups of one parity never interleave.** -/
theorem checkO_cupDiag (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (x : Fin 10) (hO : ∀ b b' : Fin 10, P.lt (.inl x) (.inr b) (.inr b') = checkO x b b')
    (v w : Fin 10) (h : v.val % 2 = w.val % 2) : cupDiag P x v w = 0 := by
  have t := tabCup_same_parity v w h
  unfold tabCup at t
  unfold cupDiag
  rw [beta_checkO P x hO, beta_checkO P x hO]
  split_ifs <;> linarith

/-- **No carrier of the check orders along one cut.** No pattern on `C_10 ∨ C_10` with (K2) has,
along one A-edge `A_x` off the hub, signs of the B-edges alternating along `B` and the orders
`checkO x` of the B-edges: the parity law of interleaving cups asks for an odd number of
interleaving pairs of cups of one parity, the orders `checkO x` give none. -/
theorem tableCut_no_carrier
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (x : Fin 10) (hx : ¬ AtHub x) (c : ℤ) (hc : c = 1 ∨ c = -1)
    (hσ : ∀ u : Fin 10, P.sgn (.inr u) (.inl x) = (if u.val % 2 = 0 then 1 else -1) * c)
    (hO : ∀ b b' : Fin 10, P.lt (.inl x) (.inr b) (.inr b') = checkO x b b') : False := by
  have halt : ∀ u : Fin 10, P.sgn (.inr (prv u)) (.inl x) = -P.sgn (.inr u) (.inl x) := by
    intro u
    rw [hσ, hσ, prv_val]
    by_cases h0 : u.val = 0
    · rw [if_pos h0, h0]
      norm_num
    · rw [if_neg h0]
      by_cases h2 : u.val % 2 = 0
      · rw [if_neg (by omega), if_pos h2]
        ring
      · rw [if_pos (by omega), if_neg h2]
        ring
  have hz : (∑ v : Fin 10, ∑ w : Fin 10,
        if v < w ∧ P.sgn (.inr v) (.inl x) = P.sgn (.inr w) (.inl x) then
          |cupDiag P x v w| else 0 : ℤ) = 0 := by
    refine Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun w _ => ?_))
    split_ifs with h
    · have hp : v.val % 2 = w.val % 2 := by
        have e := h.2
        rw [hσ, hσ] at e
        rcases hc with rfl | rfl <;> split_ifs at e <;> omega
      rw [checkO_cupDiag P x hO v w hp, abs_zero]
    · rfl
  have key := cupCount_parity (by norm_num) (by norm_num) P hK x hx halt
  have e : ((0 : ℤ) : ZMod 2) = ((35 : ℤ) : ZMod 2) := by
    rw [← hz, ← indepPairs_ten]
    exact key
  exact absurd e (by decide)

/-- **The check table has no carrier.** No pattern on `C_10 ∨ C_10` with (K2) has the signs
`checkS` and the orders `checkO` along the A-edges on the independent pairs; the cut `A_1` alone
decides it. -/
theorem check_no_carrier
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hS : ∀ a b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b) →
        P.sgn (.inl a) (.inr b) = bitSgn (checkS a b))
    (hO : ∀ d b b' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b') →
          P.lt (.inl d) (.inr b) (.inr b') = checkO d b b') : False := by
  have hx : ¬ AtHub (1 : Fin 10) := by decide
  have i : ∀ b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl 1) (.inr b) :=
    fun b => (indep_lr _ _).mpr (fun h => hx h.1)
  refine tableCut_no_carrier P hK 1 hx (if (1 : Fin 10).val % 2 = 0 then -1 else 1)
    (by split_ifs <;> simp) (fun u => ?_) (fun b b' => hO 1 b b' (i b) (i b'))
  rw [P.sgn_anti _ _ (i u), hS 1 u (i u), bitSgn_checkS]
  split_ifs <;> omega

/-- **The check table read along a B-edge has no carrier.** No pattern on `C_10 ∨ C_10` with (K2)
has, along one B-edge `B_s` off the hub, the signs `checkS` of the A-edges against `B_s` and the
orders `checkO s` of the A-edges: the cups of the A-cycle along `B_s`, through `swapPat`. -/
theorem ownCut_no_carrier
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (s : Fin 10) (hs : ¬ AtHub s)
    (hS : ∀ a : Fin 10, P.sgn (.inl a) (.inr s) = bitSgn (checkS a s))
    (hO : ∀ a a' : Fin 10, P.lt (.inr s) (.inl a) (.inl a') = checkO s a a') : False := by
  refine tableCut_no_carrier (swapPat P) (condK2_swapPat P hK) s hs
    (if s.val % 2 = 0 then 1 else -1) (by split_ifs <;> simp) (fun u => ?_)
    (fun b b' => hO b b')
  rw [swapPat_sgn]
  change P.sgn (.inl u) (.inr s) = _
  rw [hS u, bitSgn_checkS]
  split_ifs <;> omega

/-! ## One pattern with the check table on the independent pairs -/

/-- The key of the check pattern along an edge: the edges of the other cycle at the places
`checkPos`, then the edges of its own cycle by index. -/
def checkKey : Fin 10 ⊕ Fin 10 → Fin 10 ⊕ Fin 10 → ℕ
  | .inl d, .inr b => checkPos d b
  | .inr s, .inl a => checkPos s a
  | .inl _, .inl a => 10 + a
  | .inr _, .inr b => 10 + b

theorem checkKey_ne (e f g : Fin 10 ⊕ Fin 10) (h : f ≠ g) : checkKey e f ≠ checkKey e g := by
  rcases e with d | d <;> rcases f with a | a <;> rcases g with b | b <;>
    simp only [checkKey]
  · exact fun k => h (congrArg Sum.inl (Fin.ext (by omega)))
  · have := checkPos_lt_ten d b
    omega
  · have := checkPos_lt_ten d a
    omega
  · exact checkPos_inj d a a.isLt b b.isLt (fun k => h (congrArg Sum.inr (Fin.ext k)))
  · exact checkPos_inj d a a.isLt b b.isLt (fun k => h (congrArg Sum.inl (Fin.ext k)))
  · have := checkPos_lt_ten d a
    omega
  · have := checkPos_lt_ten d b
    omega
  · exact fun k => h (congrArg Sum.inr (Fin.ext (by omega)))

/-- The signs of the check pattern: `checkS` across the cycles, the index order inside each. -/
def checkSgnPat : Fin 10 ⊕ Fin 10 → Fin 10 ⊕ Fin 10 → ℤ
  | .inl a, .inr b => bitSgn (checkS a b)
  | .inr b, .inl a => -bitSgn (checkS a b)
  | .inl a, .inl a' => if a.val < a'.val then 1 else -1
  | .inr b, .inr b' => if b.val < b'.val then 1 else -1

/-- The orders of the check pattern: by the key, on the independent pairs. -/
def checkLtPat (e f g : Fin 10 ⊕ Fin 10) : Bool :=
  decide ((eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep e f ∧
    (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep e g ∧
      checkKey e f < checkKey e g)

/-- The glued pattern of the doubled pentagrams; only its hub rotation is used. -/
def checkRotPat : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) :=
  glue (by norm_num) (by norm_num)
    (Double.dbl (k := 5) (by norm_num) (by norm_num) RankParity.pentagram)
    (Double.dbl (k := 5) (by norm_num) (by norm_num) RankParity.pentagram)

/-- **The check pattern**: the signs and the orders of the check table across the cycles, the
index order inside each cycle, the own cycle after the other along every edge, and the hub
rotation of the glued pattern. -/
def checkPat : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) where
  sgn := checkSgnPat
  lt := checkLtPat
  rot := checkRotPat.rot
  sgn_unit := by
    rintro (a | a) (b | b) _ <;> simp only [checkSgnPat, bitSgn_checkS] <;> split_ifs <;> simp
  sgn_anti := by
    rintro (a | a) (b | b) h
    · have hne : a.val ≠ b.val := fun k => h.1 (congrArg Sum.inl (Fin.ext k))
      simp only [checkSgnPat]
      split_ifs <;> omega
    · rfl
    · exact (neg_neg _).symm
    · have hne : a.val ≠ b.val := fun k => h.1 (congrArg Sum.inr (Fin.ext k))
      simp only [checkSgnPat]
      split_ifs <;> omega
  lt_dom := by
    intro e f g h
    simp only [checkLtPat, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  lt_irrefl := by
    intro e f
    simp [checkLtPat]
  lt_trans := by
    intro e f g k h1 h2
    simp only [checkLtPat, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  lt_total := by
    intro e f g hf hg hne
    rcases Nat.lt_or_gt_of_ne (checkKey_ne e f g hne) with h | h
    · left
      simp only [checkLtPat, decide_eq_true_eq]
      exact ⟨hf, hg, h⟩
    · right
      simp only [checkLtPat, decide_eq_true_eq]
      exact ⟨hg, hf, h⟩
  rot_dom := checkRotPat.rot_dom
  rot_cyc := checkRotPat.rot_cyc
  rot_asymm := checkRotPat.rot_asymm
  rot_trans := checkRotPat.rot_trans
  rot_total := checkRotPat.rot_total

/-- **The class of the check table is not empty without (K2).** The check pattern has a block
table, the signs `checkS` and the orders `checkO` along both cycles on the independent pairs. -/
theorem checkPat_class :
    BlockTable checkPat xfc_S xfc_T ∧
    (∀ a b : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl a) (.inr b) →
        checkPat.sgn (.inl a) (.inr b) = bitSgn (checkS a b)) ∧
    (∀ d b b' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl d) (.inr b') →
          checkPat.lt (.inl d) (.inr b) (.inr b') = checkO d b b') ∧
    (∀ s a a' : Fin 10,
      (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a) →
        (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inr s) (.inl a') →
          checkPat.lt (.inr s) (.inl a) (.inl a') = checkO s a a') := by
  refine ⟨⟨?_, ?_⟩, fun a b _ => rfl, ?_, ?_⟩
  · rintro e f g k ⟨t, rfl⟩ ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨t', rfl⟩ - h2
    change checkLtPat _ _ _ = true at h2
    obtain ⟨-, -, h3⟩ := of_decide_eq_true h2
    simp only [checkKey] at h3
    have := checkPos_lt_ten t i'
    omega
  · rintro e f g k ⟨i, rfl⟩ ⟨t, rfl⟩ ⟨t', rfl⟩ ⟨i', rfl⟩ - h2
    change checkLtPat _ _ _ = true at h2
    obtain ⟨-, -, h3⟩ := of_decide_eq_true h2
    simp only [checkKey] at h3
    have := checkPos_lt_ten i t'
    omega
  · intro d b b' h1 h2
    change checkLtPat _ _ _ = _
    simp [checkLtPat, h1, h2, checkKey, checkO]
  · intro s a a' h1 h2
    change checkLtPat _ _ _ = _
    simp [checkLtPat, h1, h2, checkKey, checkO]

end ConwayThrackle.Gen.EightHub
