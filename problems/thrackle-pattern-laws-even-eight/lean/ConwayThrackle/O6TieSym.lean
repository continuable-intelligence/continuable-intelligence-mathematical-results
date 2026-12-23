import ConwayThrackle.PatternGenLocal
import ConwayThrackle.GenSum

set_option autoImplicit false

/-!
# The (K2) equation under leg swaps, and the corner tie at `x = tl r`

* `k2Eq_swapF`, `k2Eq_swapE`, `k2Eq_perm`: the (K2) equation at one instance is invariant under
  exchanging the two edges at `w` and the two edges at `z` (both sides change sign: `ε_in = -ε_out`
  at an incident end, and `[X ∈ (P₂, P₁)] = 1 - [X ∈ (P₁, P₂)]`).
* `between_tieX`, `k2Eq_tieX_iff`: at a corner tie at `x = tl r` the (K2) equation is `[rot x r f₁
  e₁] = LHS + [E(f₂, w) ∈ (E(e₁, z), E(e₂, z))]`.
* `rot_eq_of_k2_tieX`, `rot_eq_of_k2_tie`: two patterns with the same signs and orders that both
  meet (K2) at an instance with a tie of `a ∈ {e₁, e₂}` and `b ∈ {f₁, f₂}` at either corner (no
  second tie of the other two at the other corner) have the same rotation bit there.

All statements are laws for every graph and every pattern; no size parameter.
-/

namespace ConwayThrackle.Gen.O6Tie

open ConwayThrackle.Gen.PatternGenLoc (K2Eq k2Eq_tieY_iff rot_eq_of_k2_tieY NoTie)

variable {V E : Type} {G : DGraph V E}

/-! ## Leg swaps -/

theorem term_neg_right [DecidableEq V] [DecidableEq E] (P : Pattern G) (r : E) (z w : V)
    (e f : E) (a b : ℤ) : term P r z w e f a (-b) = -term P r z w e f a b := by
  unfold term
  split_ifs <;> ring

theorem term_neg_left [DecidableEq V] [DecidableEq E] (P : Pattern G) (r : E) (z w : V)
    (e f : E) (a b : ℤ) : term P r z w e f (-a) b = -term P r z w e f a b := by
  unfold term
  split_ifs <;> ring

/-- At an incident end the two orientation signs are opposite. -/
theorem epsIn_eq_neg [DecidableEq V] {e : E} {z : V} (h : G.Incident e z) :
    epsIn G e z = -epsOut G e z := by
  have hth : G.tl e ≠ G.hd e := G.tl_ne_hd e
  unfold epsIn epsOut
  rcases h with rfl | rfl
  · simp [hth.symm]
  · simp [hth]

/-- The Boolean form of `between_flip`: the two arcs between two leg ends partition the other
leg ends. -/
theorem between_swap (P : Pattern G) (r : E) {X P₁ P₂ : LegEnd E} (hX : Valid G r X)
    (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    between P r X P₂ P₁ = !between P r X P₁ P₂ := by
  have h := between_flip P r hX h₁ h₂ hX1 hX2 h12
  cases a : between P r X P₁ P₂ <;> cases b : between P r X P₂ P₁ <;>
    rw [a, b] at h <;> simp only [RankParity.bz_true, RankParity.bz_false] at h
  · have k : (0 : ZMod 2) = 1 := by linear_combination h
    exact absurd k zero_ne_one
  · rfl
  · rfl
  · have k : (1 : ZMod 2) = 0 := by linear_combination h
    exact absurd k one_ne_zero

variable [DecidableEq V] [DecidableEq E]

/-- **Exchange of the two edges at `w`.** -/
theorem k2Eq_swapF (P : Pattern G) {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E}
    (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w) :
    K2Eq P r z w e₁ e₂ f₁ f₂ ↔ K2Eq P r z w e₁ e₂ f₂ f₁ := by
  unfold K2Eq
  rw [epsIn_eq_neg hf₁, epsIn_eq_neg hf₂]
  simp only [term_neg_right]
  constructor <;> intro h <;> linarith

/-- **Exchange of the two edges at `z`.** -/
theorem k2Eq_swapE (P : Pattern G) {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E} (hzw : z ≠ w)
    (hz : Off G r z) (hw : Off G r w) (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w) :
    K2Eq P r z w e₁ e₂ f₁ f₂ ↔ K2Eq P r z w e₂ e₁ f₁ f₂ := by
  have v₁ := legEnd_valid P (r := r) he₁ hz
  have v₂ := legEnd_valid P (r := r) he₂ hz
  have n12 : legEnd P r e₁ z ≠ legEnd P r e₂ z := legEnd_ne_lab P he
  have s₁ := between_swap P r (legEnd_valid P hf₁ hw) v₁ v₂
    (legEnd_ne P hf₁ he₁ (Ne.symm hzw) hw hz) (legEnd_ne P hf₁ he₂ (Ne.symm hzw) hw hz) n12
  have s₂ := between_swap P r (legEnd_valid P hf₂ hw) v₁ v₂
    (legEnd_ne P hf₂ he₁ (Ne.symm hzw) hw hz) (legEnd_ne P hf₂ he₂ (Ne.symm hzw) hw hz) n12
  unfold K2Eq
  rw [s₁, s₂, epsIn_eq_neg he₁, epsIn_eq_neg he₂]
  simp only [term_neg_left]
  cases between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) <;>
    cases between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> intro h <;> linarith

/-- **The Klein group of leg swaps**: the (K2) equation does not depend on which edge at `z`
and which edge at `w` is named first. -/
theorem k2Eq_perm (P : Pattern G) {r : E} {z w : V} {e₁ e₂ f₁ f₂ a a' b b' : E}
    (hzw : z ≠ w) (hz : Off G r z) (hw : Off G r w) (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w)
    (ha : (a = e₁ ∧ a' = e₂) ∨ (a = e₂ ∧ a' = e₁))
    (hb : (b = f₁ ∧ b' = f₂) ∨ (b = f₂ ∧ b' = f₁)) :
    K2Eq P r z w e₁ e₂ f₁ f₂ ↔ K2Eq P r z w a a' b b' := by
  have sE := k2Eq_swapE P (f₁ := f₁) (f₂ := f₂) hzw hz hw he he₁ he₂ hf₁ hf₂
  have sE' := k2Eq_swapE P (f₁ := f₂) (f₂ := f₁) hzw hz hw he he₁ he₂ hf₂ hf₁
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact k2Eq_swapF P hf₁ hf₂
  · exact sE
  · exact (k2Eq_swapF P hf₁ hf₂).trans sE'

/-! ## The corner tie at `x = tl r` -/

omit [DecidableEq V] [DecidableEq E] in
/-- At a corner tie at `x = tl r` the indicator of the tied pair is the rotation bit
`rot x r a b`, whatever the third leg end off `x`. -/
theorem between_tieX (P : Pattern G) (r : E) (a b : E) {Q : LegEnd E} (hQ : block Q ≠ 3) :
    between P r (.cornerX a) (.cornerX b) Q = P.rot (G.tl r) r a b := by
  unfold between
  cases Q <;> simp_all [prec, block]

omit [DecidableEq V] [DecidableEq E] in
/-- An edge other than `r` at the corner `x` is not at the corner `y`. -/
theorem not_incident_hd {r e : E} (her : e ≠ r) (hex : G.Incident e (G.tl r)) :
    ¬ G.Incident e (G.hd r) := fun hey =>
  her (PatternGenLoc.eq_of_ends (G.tl_ne_hd r) hex hey (Or.inl rfl) (Or.inr rfl))

theorem legEnd_cornerX (P : Pattern G) {r e : E} (z : V) (her : e ≠ r)
    (hex : G.Incident e (G.tl r)) : legEnd P r e z = .cornerX e :=
  PatternGenLoc.legEnd_tl P z (PatternGenLoc.not_indep_of_common hex (Or.inl rfl))
    (not_incident_hd her hex)

/-- The second edge at `z` is not at the corner `x` of a tie of the first. -/
theorem block_legEnd_ne_three (P : Pattern G) {r e₁ e₂ : E} {z : V} (hz : z ≠ G.tl r)
    (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z)
    (hex : G.Incident e₁ (G.tl r)) : block (legEnd P r e₂ z) ≠ 3 := by
  by_cases hi : G.Indep e₂ r
  · rcases PatternGenLoc.legEnd_side P z hi with h | h <;> rw [h] <;> simp [block]
  by_cases hy : G.Incident e₂ (G.hd r)
  · rw [PatternGenLoc.legEnd_hd P z hi hy]
    simp [block]
  · have hx : G.Incident e₂ (G.tl r) := by
      by_contra hx
      apply hi
      exact ⟨fun h => by subst h; exact hy (Or.inr rfl), fun h => hx (Or.inl h.symm),
        fun h => hy (Or.inl h.symm), fun h => hx (Or.inr h.symm), fun h => hy (Or.inr h.symm)⟩
    exact absurd (PatternGenLoc.eq_of_ends hz he₁ hex he₂ hx) he

/-- **(K2) at a corner tie at `x`, closed form.** If `e₁` (at `z`) and `f₁` (at `w`) share
the end `x = tl r`, the (K2) equation is
`[rot x r f₁ e₁] = LHS + [E(f₂, w) ∈ (E(e₁, z), E(e₂, z))]`. -/
theorem k2Eq_tieX_iff (P : Pattern G) {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E}
    (hz : Off G r z) (hw : Off G r w) (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (hf₁ : G.Incident f₁ w) (hex : G.Incident e₁ (G.tl r))
    (hfx : G.Incident f₁ (G.tl r)) :
    K2Eq P r z w e₁ e₂ f₁ f₂ ↔
      (if P.rot (G.tl r) r f₁ e₁ then (1 : ℤ) else 0) =
        term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
          + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
          + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
          + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
          + (if between P r (legEnd P r f₂ w) (.cornerX e₁) (legEnd P r e₂ z) then 1 else 0) := by
  unfold K2Eq
  rw [legEnd_cornerX P z (ne_of_incident_off he₁ hz) hex,
    legEnd_cornerX P w (ne_of_incident_off hf₁ hw) hfx,
    between_tieX P r f₁ e₁ (block_legEnd_ne_three P hz.1 he he₁ he₂ hex)]
  constructor <;> intro h <;> linarith

omit [DecidableEq V] [DecidableEq E] in
theorem noTie_cornerX_left {a : E} {Y : LegEnd E} (h : block Y ≠ 3) :
    NoTie (.cornerX a) Y := by
  cases Y
  · exact trivial
  · exact trivial
  · exact trivial
  · exact absurd rfl h

/-- **(K2) determines the corner order at a tie at `x`.** -/
theorem rot_eq_of_k2_tieX {P P' : Pattern G} (hsgn : P.sgn = P'.sgn) (hlt : P.lt = P'.lt)
    {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E} (hz : Off G r z) (hw : Off G r w) (he : e₁ ≠ e₂)
    (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z) (hf : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w)
    (hf₂ : G.Incident f₂ w) (hex : G.Incident e₁ (G.tl r)) (hfx : G.Incident f₁ (G.tl r))
    (hY : f₂ ≠ e₂ → ¬ (G.Incident f₂ (G.hd r) ∧ G.Incident e₂ (G.hd r)))
    (hK : K2Eq P r z w e₁ e₂ f₁ f₂) (hK' : K2Eq P' r z w e₁ e₂ f₁ f₂) :
    P.rot (G.tl r) r f₁ e₁ = P'.rot (G.tl r) r f₁ e₁ := by
  have A := (k2Eq_tieX_iff P hz hw he he₁ he₂ hf₁ hex hfx).mp hK
  have B := (k2Eq_tieX_iff P' hz hw he he₁ he₂ hf₁ hex hfx).mp hK'
  have hb₂ := block_legEnd_ne_three P hz.1 he he₁ he₂ hex
  have hb₄ := block_legEnd_ne_three P hw.1 hf hf₁ hf₂ hfx
  have hQP : NoTie (legEnd P r f₂ w) (legEnd P r e₂ z) :=
    PatternGenLoc.noTie_legEnd P w z (ne_of_incident_off hf₂ hw) (ne_of_incident_off he₂ hz) hY
      (fun _ h => hf (PatternGenLoc.eq_of_ends hw.1 hf₁ hfx hf₂ h.1))
  rw [← PatternGenLoc.term_congr hsgn hlt, ← PatternGenLoc.term_congr hsgn hlt,
    ← PatternGenLoc.term_congr hsgn hlt, ← PatternGenLoc.term_congr hsgn hlt,
    ← PatternGenLoc.legEnd_congr hsgn, ← PatternGenLoc.legEnd_congr hsgn,
    ← PatternGenLoc.between_congr hlt r (noTie_cornerX_left hb₂) (noTie_cornerX_left hb₄) hQP]
    at B
  have hc : (if P.rot (G.tl r) r f₁ e₁ then (1 : ℤ) else 0) =
      if P'.rot (G.tl r) r f₁ e₁ then 1 else 0 := A.trans B.symm
  revert hc
  cases P.rot (G.tl r) r f₁ e₁ <;> cases P'.rot (G.tl r) r f₁ e₁ <;> simp

/-- **(K2) determines the corner order at every tie.** Two patterns with the same signs and
orders that both meet (K2) at an instance where `a ∈ {e₁, e₂}` (at `z`) and `b ∈ {f₁, f₂}`
(at `w`) share an end `c` of `r`, and the other two edges `a'`, `b'` share no other end of
`r`, have the same rotation bit `rot c r b a`. -/
theorem rot_eq_of_k2_tie {P P' : Pattern G} (hsgn : P.sgn = P'.sgn) (hlt : P.lt = P'.lt)
    {r : E} {z w : V} {e₁ e₂ f₁ f₂ a a' b b' : E} (hzw : z ≠ w) (hz : Off G r z)
    (hw : Off G r w) (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z)
    (hf : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w)
    (ha : (a = e₁ ∧ a' = e₂) ∨ (a = e₂ ∧ a' = e₁))
    (hb : (b = f₁ ∧ b' = f₂) ∨ (b = f₂ ∧ b' = f₁)) {c : V} (hc : c = G.tl r ∨ c = G.hd r)
    (hac : G.Incident a c) (hbc : G.Incident b c)
    (hother : b' ≠ a' → ∀ c' : V, (c' = G.tl r ∨ c' = G.hd r) → c' ≠ c →
      ¬ (G.Incident b' c' ∧ G.Incident a' c'))
    (hK : K2Eq P r z w e₁ e₂ f₁ f₂) (hK' : K2Eq P' r z w e₁ e₂ f₁ f₂) :
    P.rot c r b a = P'.rot c r b a := by
  have p := k2Eq_perm P hzw hz hw he he₁ he₂ hf₁ hf₂ ha hb
  have p' := k2Eq_perm P' hzw hz hw he he₁ he₂ hf₁ hf₂ ha hb
  have hK₂ := p.mp hK
  have hK₂' := p'.mp hK'
  have haz : G.Incident a z ∧ G.Incident a' z ∧ a ≠ a' := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he₁, he₂, he⟩
    · exact ⟨he₂, he₁, Ne.symm he⟩
  have hbw : G.Incident b w ∧ G.Incident b' w ∧ b ≠ b' := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hf₁, hf₂, hf⟩
    · exact ⟨hf₂, hf₁, Ne.symm hf⟩
  have hxy := G.tl_ne_hd r
  rcases hc with rfl | rfl
  · exact rot_eq_of_k2_tieX hsgn hlt hz hw haz.2.2 haz.1 haz.2.1 hbw.2.2 hbw.1 hbw.2.1 hac hbc
      (fun h => hother h (G.hd r) (Or.inr rfl) (Ne.symm hxy)) hK₂ hK₂'
  · exact rot_eq_of_k2_tieY hsgn hlt hz.1 hz.2 hw.1 hw.2 haz.2.2 haz.1 haz.2.1 hbw.2.2 hbw.1
      hbw.2.1 hac hbc (fun h => hother h (G.tl r) (Or.inl rfl) hxy) hK₂ hK₂'

end ConwayThrackle.Gen.O6Tie
