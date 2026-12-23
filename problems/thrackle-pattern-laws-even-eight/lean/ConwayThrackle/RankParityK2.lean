import ConwayThrackle.RankParityOrder

set_option autoImplicit false

/-!
# Condition (K2) modulo 2 as a sum over pairs of legs

Cut along `r`. For vertices `z ≠ w` off `r`, take at `z` the edges `prv z` (entering `z`) and `z`
(leaving `z`), and likewise at `w`; all four signs `ε` of (K2) are then `+1`. Read in `ZMod 2`, with
the arc indicator in its bilinear form (`between_bz`), (K2) becomes (`K2_mod2`)

`Σ_{e at z, f at w} ([Indep e f ∧ f meets leg(e,z) ∧ e meets leg(f,w)] + [E(e,z) ≺ E(f,w)]) = 0`.

`meets_one_leg`: an edge `f ∈ I(e)`, `f ≠ r`, meets exactly one of the two legs of an edge `e ∈
I(r)`; every edge of `I(e)` meets the single leg of an edge `e` adjacent to `r`.
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-- The crossing indicator of a pair of legs: `e, f` independent, `f` meets the leg of `e` at `z`
and `e` meets the leg of `f` at `w`. -/
def mi (P : Pattern n) (r e z f w : Fin n) : ZMod 2 :=
  if Indep e f ∧ MeetsLeg P r e z f ∧ MeetsLeg P r f w e then 1 else 0

/-- The order indicator of a pair of legs: `[E(e, z) ≺ E(f, w)]`. -/
def pc (P : Pattern n) (r e z f w : Fin n) : ZMod 2 :=
  bz (prec P r (legEnd P r e z) (legEnd P r f w))

theorem lab_legEnd (P : Pattern n) (r e z : Fin n) : lab (legEnd P r e z) = e := by
  unfold legEnd
  split_ifs <;> rfl

theorem ne_of_incident_off (r : Fin n) {e z : Fin n} (hez : Incident e z) (h1 : z ≠ tl r)
    (h2 : z ≠ hd r) : e ≠ r := by
  rintro rfl
  rcases hez with h | h
  · exact h1 h
  · exact h2 h

theorem legEnd_valid (P : Pattern n) (r : Fin n) {e z : Fin n} (hez : Incident e z)
    (h1 : z ≠ tl r) (h2 : z ≠ hd r) : Valid r (legEnd P r e z) := by
  have her := ne_of_incident_off r hez h1 h2
  unfold legEnd
  by_cases hi : Indep e r
  · rw [if_pos hi]
    split_ifs <;> exact (indep_comm e r).mp hi
  · rw [if_neg hi]
    by_cases hy : Incident e (hd r)
    · rw [if_pos hy]
      change e = hd r
      rcases hy with h | h
      · exact h.symm
      · exact absurd (nxt_inj h).symm her
    · rw [if_neg hy]
      change hd e = tl r
      by_contra hx
      apply hi
      exact ⟨her, fun h => her h, fun h => hy (Or.inl h.symm), hx, fun h => hy (Or.inr h.symm)⟩

/-- The two legs of one edge at different vertices off `r` end at different places. -/
theorem legEnd_ne_same (P : Pattern n) (r : Fin n) {e z w : Fin n} (hez : Incident e z)
    (hew : Incident e w) (hzw : z ≠ w) (hz1 : z ≠ tl r) (hz2 : z ≠ hd r) (hw1 : w ≠ tl r)
    (hw2 : w ≠ hd r) : legEnd P r e z ≠ legEnd P r e w := by
  have her := ne_of_incident_off r hez hz1 hz2
  -- `z` and `w` are the two ends of `e`
  have key : (z = tl e ∧ w = hd e) ∨ (z = hd e ∧ w = tl e) := by
    rcases hez with h | h <;> rcases hew with h' | h'
    · exact absurd (h.trans h'.symm) hzw
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hzw
  have hi : Indep e r := by
    rcases key with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨her, fun x => hz1 (h.trans x), fun x => hz2 (h.trans x),
        fun x => hw1 (h'.trans x), fun x => hw2 (h'.trans x)⟩
    · exact ⟨her, fun x => hw1 (h'.trans x), fun x => hw2 (h'.trans x),
        fun x => hz1 (h.trans x), fun x => hz2 (h.trans x)⟩
  unfold legEnd
  rw [if_pos hi, if_pos hi]
  rcases key with ⟨h, h'⟩ | ⟨h, h'⟩
  · have hw : ¬ w = tl e := fun x => hzw (h.trans x.symm)
    by_cases hs : P.sgn e r = 1 <;> simp [h, hw, hs]
  · have hz : ¬ z = tl e := fun x => hzw (x.trans h'.symm)
    by_cases hs : P.sgn e r = 1 <;> simp [h', hz, hs]

theorem legEnd_ne_lab (P : Pattern n) (r : Fin n) {e f z w : Fin n} (hef : e ≠ f) :
    legEnd P r e z ≠ legEnd P r f w := by
  intro h
  apply hef
  have := congrArg lab h
  rwa [lab_legEnd, lab_legEnd] at this

/-- Leg ends at different vertices off `r` are different. -/
theorem legEnd_ne (P : Pattern n) (r : Fin n) {e f z w : Fin n} (hez : Incident e z)
    (hfw : Incident f w) (hzw : z ≠ w) (hz1 : z ≠ tl r) (hz2 : z ≠ hd r) (hw1 : w ≠ tl r)
    (hw2 : w ≠ hd r) : legEnd P r e z ≠ legEnd P r f w := by
  by_cases hef : e = f
  · subst hef
    exact legEnd_ne_same P r hez hfw hzw hz1 hz2 hw1 hw2
  · exact legEnd_ne_lab P r hef

theorem meets_one_leg (P : Pattern n) (hn : 2 ≤ n) {r e f : Fin n} (hi : Indep e r)
    (hf : Indep e f) (hfr : f ≠ r) :
    (if MeetsLeg P r e (tl e) f then 1 else 0 : ZMod 2)
      + (if MeetsLeg P r e (hd e) f then 1 else 0) = 1 := by
  have hth := tl_ne_hd hn e
  have h1 : MeetsLeg P r e (tl e) f ↔ P.lt e f r = true := by
    simp [MeetsLeg, hi, hth]
  have h2 : MeetsLeg P r e (hd e) f ↔ P.lt e r f = true := by
    simp [MeetsLeg, hi, hth.symm]
  rcases P.lt_total e f r hf hi hfr with h | h
  · rw [if_pos (h1.mpr h), if_neg (fun x => absurd (h2.mp x) (by simp [lt_asymm P h]))]
    rfl
  · rw [if_neg (fun x => absurd (h1.mp x) (by simp [lt_asymm P h])), if_pos (h2.mpr h)]
    rfl

/-- The single leg of an edge adjacent to `r` is met by every edge. -/
theorem meets_adj (P : Pattern n) {r e z f : Fin n} (h : ¬ Indep e r) : MeetsLeg P r e z f :=
  Or.inl h

theorem term_cast (P : Pattern n) (r z w e f : Fin n) :
    ((term P r z w e f 1 1 : ℤ) : ZMod 2) = mi P r e z f w := by
  unfold term mi
  split_ifs with h
  · rcases P.sgn_unit e f h.1 with hs | hs <;> rw [hs] <;> rfl
  · rfl

theorem ite_cast_bz (b : Bool) : ((if b = true then (1 : ℤ) else 0 : ℤ) : ZMod 2) = bz b := by
  cases b <;> rfl

theorem zmod2_sub (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem K2_mod2 (P : Pattern n) (hK : CondK P) (hn : 3 ≤ n) {r z w : Fin n} (hzw : z ≠ w)
    (hz1 : z ≠ tl r) (hz2 : z ≠ hd r) (hw1 : w ≠ tl r) (hw2 : w ≠ hd r) :
    (mi P r (prv z) z (prv w) w + pc P r (prv z) z (prv w) w)
      + (mi P r (prv z) z w w + pc P r (prv z) z w w)
      + (mi P r z z (prv w) w + pc P r z z (prv w) w)
      + (mi P r z z w w + pc P r z z w w) = 0 := by
  have hpz : Incident (prv z) z := Or.inr (nxt_prv z).symm
  have hpw : Incident (prv w) w := Or.inr (nxt_prv w).symm
  have hz : Incident z z := Or.inl rfl
  have hw : Incident w w := Or.inl rfl
  have h := hK r z w hzw hz1 hz2 hw1 hw2 (prv z) z (prv w) w (prv_ne_self (by omega) z) hpz hz
    (prv_ne_self (by omega) w) hpw hw
  have e1 : ∀ k : Fin n, epsIn (prv k) k = 1 := fun k => by
    unfold epsIn; exact if_pos (show hd (prv k) = k from nxt_prv k)
  have e2 : ∀ k : Fin n, epsOut k k = 1 := fun k => by
    unfold epsOut; exact if_pos (show tl k = k from rfl)
  rw [e1, e1, e2, e2] at h
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
  rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_add, term_cast, term_cast, term_cast,
    term_cast, ite_cast_bz, ite_cast_bz, zmod2_sub] at h2
  have vP1 := legEnd_valid P r hpz hz1 hz2
  have vP2 := legEnd_valid P r hz hz1 hz2
  have vQ1 := legEnd_valid P r hpw hw1 hw2
  have vQ2 := legEnd_valid P r hw hw1 hw2
  have n12 : legEnd P r (prv z) z ≠ legEnd P r z z := legEnd_ne_lab P r (prv_ne_self (by omega) z)
  rw [between_bz P r vQ1 vP1 vP2 (legEnd_ne P r hpw hpz (Ne.symm hzw) hw1 hw2 hz1 hz2)
      (legEnd_ne P r hpw hz (Ne.symm hzw) hw1 hw2 hz1 hz2) n12,
    between_bz P r vQ2 vP1 vP2 (legEnd_ne P r hw hpz (Ne.symm hzw) hw1 hw2 hz1 hz2)
      (legEnd_ne P r hw hz (Ne.symm hzw) hw1 hw2 hz1 hz2) n12] at h2
  unfold pc
  linear_combination h2 + zmod2_add_self (bz (prec P r (legEnd P r z z) (legEnd P r (prv z) z)))
    + zmod2_add_self (bz (prec P r (legEnd P r (prv z) z) (legEnd P r (prv w) w)))
    + zmod2_add_self (bz (prec P r (legEnd P r (prv z) z) (legEnd P r w w)))
    + zmod2_add_self (bz (prec P r (legEnd P r z z) (legEnd P r (prv w) w)))
    + zmod2_add_self (bz (prec P r (legEnd P r z z) (legEnd P r w w)))

end ConwayThrackle.RankParity
