import ConwayThrackle.EightHubCup

set_option autoImplicit false

/-!
# A cup without leg members along a cut: the chord law and the parity of the ranks

Cut the figure-eight `C_m ∨ C_n` along an A-edge `A_x` off the hub. The cup at a vertex `b_v` is
the leg of `B_{v-1}` after the cut and the leg of `B_v` before it. It has **no leg members**
(`LegFree`) when every B-crossing of `B_{v-1}` comes before `A_x` and every B-crossing of `B_v`
after it. Every size `m, n ≥ 3`; no block law and no fixed orders.

* **The chord law** (`cupLegs_legFree`, `arcTerm_legFree`). Such a cup meets no other cup, so under
  (K2) the right side of the cup law vanishes at every pair `(v, w)`: both leg ends of every other
  cup lie on one side of the chord of the cup at `b_v`.
* **The parity of the ranks of a cup** (`cup_rank_parity`). Let `ρ(B_a)` be the number of
  B-edges before `B_a` along `A_x` (`cutRank`). The cups pair the `2n` B-ends of the cut, so the
  number of B-ends inside the arc of the cup at `b_v` has the parity of the signed meetings of its
  legs with the other legs; read through the order of the leg ends (`endCount`) this is
  `ρ(B_{v-1}) + ρ(B_v) ≡ [the cut changes sign at b_v] + Σ_w cupLegs(v, w)` modulo `2`.
* **Without leg members** (`legFree_rank_parity`, `legFree_kept_even`, `legFree_changed_odd`):
  `ρ(B_{v-1}) + ρ(B_v)` is even when the cut keeps its sign at `b_v` and odd when it changes.
* **The hypothesis at `n = 3`** (`legFree_three`). No two edges of `C_3` are independent, so every
  cup of every pattern on `C_m ∨ C_3` has no leg members.
* **The zigzag block class for any orders on A** (`zigBlock_anyA_false`, `oddClass_anyA_false`).
  On `C₁₀ ∨ C₁₀` the block law and the zigzag data put every A-crossing of `A₀` after a cut `B_s`
  and every A-crossing of `A₉` before it, while the arc of the hub cup holds one leg end of a
  neighbouring cup (`arcTerm_hub_cross`): no pattern with (K2), the block law and the zigzag data
  exists, whatever its orders on `A`.

decide sites: `indep_three` (the fixed size `3`), single values of `prv`, `AtHub` and of the index
`2`, and closed residues modulo `2`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self bz bz_true bz_false zmod2_add_self)

section Ends

variable {V E : Type} {G : DGraph V E}

/-- The first end of an arc is not inside it. -/
theorem between_first_end (Q : Pattern G) (r : E) (X Y : LegEnd E) :
    between Q r X X Y = false := by
  unfold between
  cases prec Q r X Y <;> simp [prec_irrefl]

/-- The second end of an arc is not inside it. -/
theorem between_second_end (Q : Pattern G) (r : E) (X Y : LegEnd E) :
    between Q r Y X Y = false := by
  unfold between
  cases prec Q r X Y <;> simp [prec_irrefl]

theorem prec_left_left (Q : Pattern G) (r e f : E) :
    prec Q r (.left e) (.left f) = Q.lt r e f := rfl

theorem prec_left_right (Q : Pattern G) (r e f : E) : prec Q r (.left e) (.right f) = true := rfl

theorem prec_right_left (Q : Pattern G) (r e f : E) : prec Q r (.right e) (.left f) = false := rfl

theorem prec_right_right (Q : Pattern G) (r e f : E) :
    prec Q r (.right e) (.right f) = Q.lt r f e := rfl

/-- The arc indicator in `ZMod 2` at every valid leg end other than the second end of the arc. -/
theorem between_bz_of_ne (Q : Pattern G) (r : E) {X P₁ P₂ : LegEnd E} (hX : Valid G r X)
    (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    bz (between Q r X P₁ P₂) =
      bz (prec Q r P₁ X) + bz (prec Q r P₂ X) + bz (prec Q r P₂ P₁) := by
  by_cases hX1 : X = P₁
  · subst hX1
    rw [between_first_end, prec_irrefl, bz_false, zero_add, zmod2_add_self]
  · exact between_bz Q r hX h₁ h₂ hX1 hX2 h12

/-- Of two different valid leg ends exactly one comes first. -/
theorem bz_prec_pair (Q : Pattern G) (r : E) {P₁ P₂ : LegEnd E} (h₁ : Valid G r P₁)
    (h₂ : Valid G r P₂) (h12 : P₁ ≠ P₂) :
    bz (prec Q r P₁ P₂) + bz (prec Q r P₂ P₁) = 1 := by
  rcases prec_total Q r h₁ h₂ h12 with h | h
  · rw [h, prec_asymm Q r h, bz_true, bz_false, add_zero]
  · rw [h, prec_asymm Q r h, bz_true, bz_false, zero_add]

end Ends

/-- A difference of two indicators, read modulo `2`. -/
theorem bz_sub_cast (b₁ b₂ : Bool) :
    (((if b₁ = true then 1 else 0 : ℤ) - (if b₂ = true then 1 else 0) : ℤ) : ZMod 2) =
      bz b₁ + bz b₂ := by
  cases b₁ <;> cases b₂ <;> decide

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- **No leg members.** Cut along `A_x`, the cup at `b_v` meets no B-edge: every B-crossing of
`B_{v-1}` comes before `A_x` and every B-crossing of `B_v` after it. -/
def LegFree (P : Pattern (eight hm hn)) (x : Fin m) (v : Fin n) : Prop :=
  (∀ f : Fin n, (eight hm hn).Indep (.inr (prv v)) (.inr f) →
      P.lt (.inr (prv v)) (.inr f) (.inl x) = true) ∧
    ∀ f : Fin n, (eight hm hn).Indep (.inr v) (.inr f) → P.lt (.inr v) (.inl x) (.inr f) = true

/-- A cup without leg members meets no cup. -/
theorem cupLegs_legFree (P : Pattern (eight hm hn)) (x : Fin m) (v : Fin n) (h : LegFree P x v)
    (w : Fin n) : cupLegs P x v w = 0 := by
  have n1 : ∀ (f : Fin n) (Q : Prop), ¬ ((eight hm hn).Indep (.inr (prv v)) (.inr f) ∧
      P.lt (.inr (prv v)) (.inl x) (.inr f) = true ∧ Q) :=
    fun f _ k => Bool.false_ne_true ((lt_asymm P (h.1 f k.1)).symm.trans k.2.1)
  have n2 : ∀ (f : Fin n) (Q : Prop), ¬ ((eight hm hn).Indep (.inr v) (.inr f) ∧
      P.lt (.inr v) (.inr f) (.inl x) = true ∧ Q) :=
    fun f _ k => Bool.false_ne_true ((lt_asymm P (h.2 f k.1)).symm.trans k.2.1)
  unfold cupLegs
  rw [if_neg (n1 _ _), if_neg (n1 _ _), if_neg (n2 _ _), if_neg (n2 _ _)]
  norm_num

/-- The cup at `b_v` does not meet itself. -/
theorem cupLegs_self (P : Pattern (eight hm hn)) (x : Fin m) (v : Fin n) : cupLegs P x v v = 0 := by
  unfold cupLegs
  rw [if_neg (fun k => k.1.1 rfl), if_neg (fun k => k.1.2.2.2.1 (hd_prv_eq_tl v)),
    if_neg (fun k => k.1.2.2.1 (hd_prv_eq_tl v).symm), if_neg (fun k => k.1.1 rfl)]
  norm_num

/-- The cup law at every pair of vertices, the pair `(v, v)` included. -/
theorem arcTerm_eq_cupLegs (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m)
    (hx : ¬ AtHub x) (v w : Fin n) : arcTerm P x v w = cupLegs P x v w := by
  by_cases hvw : v = w
  · subst hvw
    rw [cupLegs_self]
    unfold arcTerm
    rw [between_first_end, between_second_end]
    simp
  · exact (cupLegs_arc hm hn P hK x hx v w hvw).symm

/-- **The chord law.** Under (K2), along a cut `A_x` off the hub, a cup without leg members has
the right side `0` of the cup law at every pair: every other cup has both leg ends on one side of
its chord. -/
theorem arcTerm_legFree (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m) (hx : ¬ AtHub x)
    (v : Fin n) (h : LegFree P x v) (w : Fin n) : arcTerm P x v w = 0 := by
  rw [arcTerm_eq_cupLegs P hK x hx v w]
  exact cupLegs_legFree P x v h w

/-- The rank of `B_a` along `A_x`: the number of B-edges before it. -/
def cutRank (P : Pattern (eight hm hn)) (x : Fin m) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun b : Fin n => P.lt (.inl x) (.inr b) (.inr a) = true).card

/-- The number, modulo `2`, of B-ends after the leg end `X` in the order of leg ends along `A_x`. -/
def endCount (P : Pattern (eight hm hn)) (x : Fin m) (X : LegEnd (Fin m ⊕ Fin n)) : ZMod 2 :=
  ∑ b : Fin n, (bz (prec P (.inl x) X (.left (.inr b))) + bz (prec P (.inl x) X (.right (.inr b))))

/-- After the right end of `B_a` come the right ends of the B-edges before `B_a`. -/
theorem endCount_right (P : Pattern (eight hm hn)) (x : Fin m) (a : Fin n) :
    endCount P x (.right (.inr a)) = (cutRank P x a : ZMod 2) := by
  unfold endCount cutRank
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [prec_right_left, prec_right_right, bz_false, zero_add]
  unfold bz
  exact if_congr Iff.rfl rfl rfl

/-- The two ends of `B_a` have `2n - 1` B-ends after them together. -/
theorem endCount_pair (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (a : Fin n) :
    endCount P x (.left (.inr a)) + endCount P x (.right (.inr a)) = 1 := by
  have iB : ∀ c : Fin n, (eight hm hn).Indep (.inl x) (.inr c) :=
    fun c => (indep_lr _ _).mpr (fun h => hx h.1)
  unfold endCount
  rw [← Finset.sum_add_distrib]
  have e : ∀ b : Fin n,
      bz (prec P (.inl x) (.left (.inr a)) (.left (.inr b))) +
          bz (prec P (.inl x) (.left (.inr a)) (.right (.inr b))) +
        (bz (prec P (.inl x) (.right (.inr a)) (.left (.inr b))) +
          bz (prec P (.inl x) (.right (.inr a)) (.right (.inr b)))) =
        if b = a then 1 else 0 := by
    intro b
    rw [prec_left_left, prec_left_right, prec_right_left, prec_right_right]
    by_cases hb : b = a
    · subst hb
      rw [P.lt_irrefl, if_pos rfl]
      decide
    · rw [if_neg hb, lt_flip P (iB a) (iB b) (fun h => hb (Sum.inr.inj h).symm)]
      generalize P.lt (.inl x) (.inr a) (.inr b) = t
      cases t <;> decide
  rw [Finset.sum_congr rfl (fun b _ => e b)]
  simp

/-- The B-ends after a side end of `B_c`, modulo `2`: the rank, and one more on the left side. -/
theorem endCount_sideEnd (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (q : Bool)
    (c : Fin n) : endCount P x (sideEnd q (.inr c)) = bz q + (cutRank P x c : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have L := endCount_pair P x hx c
  rw [endCount_right] at L
  cases q
  · change endCount P x (.right (.inr c)) = bz false + _
    rw [bz_false, zero_add]
    exact endCount_right P x c
  · change endCount P x (.left (.inr c)) = bz true + _
    rw [bz_true]
    linear_combination L - (cutRank P x c : ZMod 2) * h2

/-- The cups pair the B-ends of the cut: a sum over the two ends of every cup is a sum over the
two ends of every B-edge. -/
theorem cupEnds_sum (P : Pattern (eight hm hn)) (x : Fin m) (F : LegEnd (Fin m ⊕ Fin n) → ZMod 2) :
    ∑ w : Fin n, (F (sideEnd (decide (P.sgn (.inr (prv w)) (.inl x) ≠ 1)) (.inr (prv w))) +
        F (sideEnd (decide (P.sgn (.inr w) (.inl x) = 1)) (.inr w))) =
      ∑ b : Fin n, (F (.left (.inr b)) + F (.right (.inr b))) := by
  have hbij : Function.Bijective (prv : Fin n → Fin n) :=
    Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (g := nxt) nxt_prv)
  rw [Finset.sum_add_distrib,
    hbij.sum_comp (fun a => F (sideEnd (decide (P.sgn (.inr a) (.inl x) ≠ 1)) (.inr a))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hs : P.sgn (.inr a) (.inl x) = 1
  · rw [decide_eq_false (fun k => k hs), decide_eq_true hs]
    change F (.right (.inr a)) + F (.left (.inr a)) = _
    exact add_comm _ _
  · rw [decide_eq_true hs, decide_eq_false hs]
    rfl

/-- The arc indicators of the two ends of one B-edge, read through the order of leg ends. -/
theorem endPair_between (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x)
    {P₁ P₂ : LegEnd (Fin m ⊕ Fin n)} (h₁ : Valid (eight hm hn) (.inl x) P₁) (c : Fin n)
    (hP₂ : P₂ = .left (.inr c) ∨ P₂ = .right (.inr c)) (h12 : P₁ ≠ P₂) (b : Fin n) :
    bz (between P (.inl x) (.left (.inr b)) P₁ P₂) +
        bz (between P (.inl x) (.right (.inr b)) P₁ P₂) =
      (bz (prec P (.inl x) P₁ (.left (.inr b))) + bz (prec P (.inl x) P₁ (.right (.inr b)))) +
        (bz (prec P (.inl x) P₂ (.left (.inr b))) + bz (prec P (.inl x) P₂ (.right (.inr b)))) +
        if b = c then 1 else 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have iB : ∀ c : Fin n, (eight hm hn).Indep (.inl x) (.inr c) :=
    fun c => (indep_lr _ _).mpr (fun h => hx h.1)
  have vl : ∀ c : Fin n, Valid (eight hm hn) (.inl x) (.left (.inr c)) := iB
  have vr : ∀ c : Fin n, Valid (eight hm hn) (.inl x) (.right (.inr c)) := iB
  have h₂ : Valid (eight hm hn) (.inl x) P₂ := by
    rcases hP₂ with rfl | rfl
    · exact iB c
    · exact iB c
  have pp := bz_prec_pair P (.inl x) h₁ h₂ h12
  by_cases hb : b = c
  · rw [hb, if_pos rfl]
    rcases hP₂ with rfl | rfl
    · rw [between_second_end, between_bz_of_ne P (.inl x) (vr c) h₁ h₂ (by simp) h12,
        prec_irrefl, bz_false]
      linear_combination (-1 : ZMod 2) * pp +
        (bz (prec P (.inl x) (.left (.inr c)) P₁) - 1) * h2
    · rw [between_second_end, between_bz_of_ne P (.inl x) (vl c) h₁ h₂ (by simp) h12,
        prec_irrefl, bz_false]
      linear_combination (-1 : ZMod 2) * pp +
        (bz (prec P (.inl x) (.right (.inr c)) P₁) - 1) * h2
  · have nL : (LegEnd.left (Sum.inr b) : LegEnd (Fin m ⊕ Fin n)) ≠ P₂ := by
      rcases hP₂ with rfl | rfl <;> simp [hb]
    have nR : (LegEnd.right (Sum.inr b) : LegEnd (Fin m ⊕ Fin n)) ≠ P₂ := by
      rcases hP₂ with rfl | rfl <;> simp [hb]
    rw [if_neg hb, between_bz_of_ne P (.inl x) (vl b) h₁ h₂ nL h12,
      between_bz_of_ne P (.inl x) (vr b) h₁ h₂ nR h12]
    linear_combination bz (prec P (.inl x) P₂ P₁) * h2

/-- **The B-ends inside an arc.** The number of B-ends inside the arc from `P₁` to an end `P₂` of
`B_c` is, modulo `2`, one more than the B-ends after `P₁` and after `P₂`. -/
theorem endCount_arc (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x)
    {P₁ P₂ : LegEnd (Fin m ⊕ Fin n)} (h₁ : Valid (eight hm hn) (.inl x) P₁) (c : Fin n)
    (hP₂ : P₂ = .left (.inr c) ∨ P₂ = .right (.inr c)) (h12 : P₁ ≠ P₂) (S : ZMod 2)
    (hz : ∑ b : Fin n, (bz (between P (.inl x) (.left (.inr b)) P₁ P₂) +
        bz (between P (.inl x) (.right (.inr b)) P₁ P₂)) = S) :
    endCount P x P₁ + endCount P x P₂ + 1 = S := by
  rw [Finset.sum_congr rfl (fun b _ => endPair_between P x hx h₁ c hP₂ h12 b),
    Finset.sum_add_distrib, Finset.sum_add_distrib] at hz
  unfold endCount
  simpa using hz

/-- **The parity of the ranks of a cup.** Under (K2), along a cut `A_x` off the hub, the ranks of
the two edges of the cup at `b_v` have the parity of the sign change of the cut at `b_v` plus the
signed meetings of the legs of this cup with the legs of the other cups. -/
theorem cup_rank_parity (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m)
    (hx : ¬ AtHub x) (v : Fin n) :
    ((cutRank P x (prv v) + cutRank P x v : ℕ) : ZMod 2) =
      (if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then 0 else 1) +
        ((∑ w : Fin n, cupLegs P x v w : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have iB : ∀ c : Fin n, (eight hm hn).Indep (.inl x) (.inr c) :=
    fun c => (indep_lr _ _).mpr (fun h => hx h.1)
  have iB' : ∀ c : Fin n, (eight hm hn).Indep (.inr c) (.inl x) :=
    fun c => (indep_rl _ _).mpr (fun h => hx h.1)
  have hpv : prv v ≠ v := prv_ne_self (by omega) v
  have h₁ : Valid (eight hm hn) (.inl x)
      (sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v))) := by
    cases decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)
    · exact iB (prv v)
    · exact iB (prv v)
  have hP₂ : sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (Sum.inr v : Fin m ⊕ Fin n) =
      .left (.inr v) ∨
      sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (Sum.inr v : Fin m ⊕ Fin n) =
      .right (.inr v) := by
    cases decide (P.sgn (.inr v) (.inl x) = 1)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h12 : sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1))
      (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠
        sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v) := by
    cases decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1) <;>
      cases decide (P.sgn (.inr v) (.inl x) = 1) <;> simp [sideEnd, hpv]
  have az : ∀ w : Fin n,
      bz (between P (.inl x) (sideEnd (decide (P.sgn (.inr (prv w)) (.inl x) ≠ 1)) (.inr (prv w)))
          (sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)))
          (sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v))) +
        bz (between P (.inl x) (sideEnd (decide (P.sgn (.inr w) (.inl x) = 1)) (.inr w))
          (sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)))
          (sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v))) =
        ((cupLegs P x v w : ℤ) : ZMod 2) := by
    intro w
    rw [← arcTerm_eq_cupLegs P hK x hx v w]
    unfold arcTerm
    exact (bz_sub_cast _ _).symm
  have hz := (cupEnds_sum P x (fun X => bz (between P (.inl x) X
      (sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)))
      (sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v))))).symm.trans
    (Finset.sum_congr rfl (fun w _ => az w))
  have E0 := endCount_arc P x hx h₁ v hP₂ h12 _ hz
  rw [endCount_sideEnd P x hx, endCount_sideEnd P x hx] at E0
  push_cast
  have E1 : (cutRank P x (prv v) : ZMod 2) + cutRank P x v =
      bz (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) +
        bz (decide (P.sgn (.inr v) (.inl x) = 1)) + 1 +
          ∑ w : Fin n, ((cupLegs P x v w : ℤ) : ZMod 2) := by
    linear_combination E0 - (bz (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) +
      bz (decide (P.sgn (.inr v) (.inl x) = 1)) + 1) * h2
  rw [E1]
  rcases P.sgn_unit _ _ (iB' (prv v)) with s1 | s1 <;>
    rcases P.sgn_unit _ _ (iB' v) with s2 | s2 <;> rw [s1, s2, add_left_inj] <;> decide

/-- **The parity of the ranks of a cup without leg members.** Under (K2), along a cut `A_x` off the
hub, if the cup at `b_v` has no leg members then `ρ(B_{v-1}) + ρ(B_v) ≡ 0` when the cut keeps its
sign at `b_v` and `≡ 1` when it changes sign. -/
theorem legFree_rank_parity (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m)
    (hx : ¬ AtHub x) (v : Fin n) (h : LegFree P x v) :
    ((cutRank P x (prv v) + cutRank P x v : ℕ) : ZMod 2) =
      if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then 0 else 1 := by
  rw [cup_rank_parity P hK x hx v, Finset.sum_eq_zero (fun w _ => cupLegs_legFree P x v h w)]
  simp

/-- The sign kept: the two ranks have an even sum. -/
theorem legFree_kept_even (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m)
    (hx : ¬ AtHub x) (v : Fin n) (h : LegFree P x v)
    (hs : P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x)) :
    Even (cutRank P x (prv v) + cutRank P x v) := by
  rw [← ZMod.natCast_eq_zero_iff_even, legFree_rank_parity P hK x hx v h, if_pos hs]

/-- The sign changed: the two ranks have an odd sum, so an odd difference. -/
theorem legFree_changed_odd (P : Pattern (eight hm hn)) (hK : CondK2 P) (x : Fin m)
    (hx : ¬ AtHub x) (v : Fin n) (h : LegFree P x v)
    (hs : P.sgn (.inr (prv v)) (.inl x) ≠ P.sgn (.inr v) (.inl x)) :
    Odd (cutRank P x (prv v) + cutRank P x v) := by
  rw [← ZMod.natCast_eq_one_iff_odd, legFree_rank_parity P hK x hx v h, if_neg hs]

/-- No two edges of `C_3` are independent (the fixed size `3`). -/
theorem indep_three : ∀ a b : Fin 3, ¬ RankParity.Indep a b := by
  decide

/-- **On `C_m ∨ C_3` every cup of every cut has no leg members.** -/
theorem legFree_three {hm : 3 ≤ m} {h3 : 3 ≤ 3} (P : Pattern (eight hm h3)) (x : Fin m)
    (v : Fin 3) : LegFree P x v :=
  ⟨fun _ i => absurd ((indep_rr _ _).mp i) (indep_three _ _),
    fun _ i => absurd ((indep_rr _ _).mp i) (indep_three _ _)⟩

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- **The zigzag block class is empty for any orders on `A`.** No pattern on `C₁₀ ∨ C₁₀` with
(K2), the block law and the zigzag data exists: along the cut `B₂` the hub cup has no leg
members, so the right side of its cup law vanishes, while the zigzag data make it `±1`. -/
theorem zigBlock_anyA_false (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hZ : ZigClass P) : False := by
  have h2 : ¬ AtHub (2 : Fin 10) := by decide
  have p0 : prv (0 : Fin 10) = 9 := by decide
  have i9 : DGraph.Indep G₁₀ (.inl 9) (.inr 2) := (indep_lr _ _).mpr (fun h => h2 h.2)
  have i0 : DGraph.Indep G₁₀ (.inl 0) (.inr 2) := (indep_lr _ _).mpr (fun h => h2 h.2)
  have hL : LegFree (swapPat P) (2 : Fin 10) 0 := by
    refine ⟨fun f i => ?_, fun f i => ?_⟩
    · rw [p0] at i ⊢
      exact hubA_last P hB hZ 2 f i9 ((indep_ll _ _).mpr ((indep_rr _ _).mp i))
    · exact hubA_first P hB hZ 2 f i0 ((indep_ll _ _).mpr ((indep_rr _ _).mp i))
  have z := arcTerm_legFree (swapPat P) (condK2_swapPat P hK) 2 h2 0 hL
  rcases arcTerm_hub_cross P hZ 2 h2 (by decide) with e | e
  · rw [z 1] at e
    exact absurd e (by norm_num)
  · rw [z 9] at e
    exact absurd e (by norm_num)

/-- **The odd-hub class is empty for any orders on `A`.** -/
theorem oddClass_anyA_false (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hD : OddClassData P) : False :=
  zigBlock_anyA_false P hK hB hD.1

end ConwayThrackle.Gen.EightHub
