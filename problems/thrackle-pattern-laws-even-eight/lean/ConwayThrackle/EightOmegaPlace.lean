import ConwayThrackle.EightOmegaEdgeSum

set_option autoImplicit false

/-!
# The place law of one (K2) instance on a block cut (the place law) and its flip form

* `omg_T_head`, `omg_T_tail`: the leg of an edge independent of the cut is the whole edge times one
  side bit of the cut along that edge.
* `omg_Pi P j x`: the B-block comes before `A_x` along `A_j` (one bit for every B-edge, by
  `block_side`; `omg_Pi_lt`).
* `omg_place` (the place law): `(1 - Π(k-1,x)) G(A_{k-1}) + Π(k,x) G(A_k) = bet(A_{k-1}) -
  bet(A_k)`, the factor `1` in place of `Π` at the two neighbours of the cut.
* `omg_bet_const`: when the two B-edges cross the cut with opposite signs, the arc of (K2) holds
  every leg end of the other family or none of them.
* `omg_flip` (the flip law): with `σ_{l-1}(x) ≠ σ_l(x)` the right side of the place law vanishes:
  `(1 - Π(k-1,x)) G(A_{k-1}) + Π(k,x) G(A_k) = 0`.

Every size `m, n ≥ 3`; no parity enters.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self nxt_eq_iff nxt_inj)

section Generic

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}
variable (P : Pattern G)

/-- **The head leg** of an edge `f` independent of the cut: its two (K2) terms are the whole-edge
terms when `r <_f e` holds (as the bit `c`) for both edges, and `0` otherwise. -/
theorem omg_T_head {r e₁ e₂ f : E} {z w : V} (hf : G.Indep f r) (hw : G.hd f = w) (c : Bool)
    (h1 : G.Indep e₁ f → P.lt f r e₁ = c) (h2 : G.Indep e₂ f → P.lt f r e₂ = c) :
    omg_T P r z w e₁ e₂ f = if c = true then omg_G P r z e₁ e₂ f else 0 := by
  subst hw
  have hne : G.hd f ≠ G.tl f := fun h => G.tl_ne_hd f h.symm
  have mh : ∀ e, MeetsLeg P r f (G.hd f) e ↔ P.lt f r e = true := by
    intro e
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd hf h
      · exact absurd h hne
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨rfl, h⟩)
  have key : ∀ e, (G.Indep e f → P.lt f r e = c) →
      term P r z (G.hd f) e f 1 1 =
        if c = true then (if G.Indep e f ∧ MeetsLeg P r e z f then P.sgn e f else 0) else 0 := by
    intro e he
    unfold term
    by_cases hc : G.Indep e f ∧ MeetsLeg P r e z f
    · have hl := he hc.1
      rw [if_pos hc]
      by_cases hct : c = true
      · rw [if_pos ⟨hc.1, hc.2, (mh e).mpr (hl.trans hct)⟩, if_pos hct]
        ring
      · rw [if_neg (fun h => hct (hl.symm.trans ((mh e).mp h.2.2))), if_neg hct]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
      split_ifs <;> rfl
  unfold omg_T omg_G
  rw [key e₁ h1, key e₂ h2]
  split_ifs <;> ring

/-- **The tail leg** of an edge `f` independent of the cut: the whole-edge terms when `e <_f r`
holds (as the bit `c`) for both edges, and `0` otherwise. -/
theorem omg_T_tail {r e₁ e₂ f : E} {z w : V} (hf : G.Indep f r) (hw : G.tl f = w) (c : Bool)
    (h1 : G.Indep e₁ f → P.lt f e₁ r = c) (h2 : G.Indep e₂ f → P.lt f e₂ r = c) :
    omg_T P r z w e₁ e₂ f = if c = true then omg_G P r z e₁ e₂ f else 0 := by
  subst hw
  have hne : G.hd f ≠ G.tl f := fun h => G.tl_ne_hd f h.symm
  have mt : ∀ e, MeetsLeg P r f (G.tl f) e ↔ P.lt f e r = true := by
    intro e
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd hf h
      · exact h
      · exact absurd h.symm hne
    · intro h
      exact Or.inr (Or.inl ⟨rfl, h⟩)
  have key : ∀ e, (G.Indep e f → P.lt f e r = c) →
      term P r z (G.tl f) e f 1 1 =
        if c = true then (if G.Indep e f ∧ MeetsLeg P r e z f then P.sgn e f else 0) else 0 := by
    intro e he
    unfold term
    by_cases hc : G.Indep e f ∧ MeetsLeg P r e z f
    · have hl := he hc.1
      rw [if_pos hc]
      by_cases hct : c = true
      · rw [if_pos ⟨hc.1, hc.2, (mt e).mpr (hl.trans hct)⟩, if_pos hct]
        ring
      · rw [if_neg (fun h => hct (hl.symm.trans ((mt e).mp h.2.2))), if_neg hct]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
      split_ifs <;> rfl
  unfold omg_T omg_G
  rw [key e₁ h1, key e₂ h2]
  split_ifs <;> ring

/-- **Opposite signs, constant arc**: along a block cut `r`, when `e₁` (into `z`) and `e₂` (out
of `z`) cross `r` with opposite signs, the arc `(E(e₁, z), E(e₂, z))` holds every leg end of an
edge `f` of the cut's family, side or corner, or none of them. -/
theorem omg_bet_const {S T : E → Prop} (hB : Block P S T) {r e₁ e₂ f : E} {z w : V}
    (hr : S r) (s1 : T e₁) (s2 : T e₂) (sf : S f) (i1 : G.Indep e₁ r) (i2 : G.Indep e₂ r)
    (h1 : G.hd e₁ = z) (h2 : G.tl e₂ = z) (hs : P.sgn e₁ r ≠ P.sgn e₂ r) (h12 : e₁ ≠ e₂)
    (f1 : f ≠ e₁) (f2 : f ≠ e₂) :
    omg_bet P r z w e₁ e₂ f =
      if prec P r (legEnd P r e₁ z) (legEnd P r e₂ z) = true then 0 else 1 := by
  have i1' : G.Indep r e₁ := indep_comm.mp i1
  have i2' : G.Indep r e₂ := indep_comm.mp i2
  have c21 : P.lt r e₂ e₁ = !P.lt r e₁ e₂ := lt_flip P i1' i2' h12
  unfold omg_bet
  rw [legEnd_head P h1 i1, legEnd_tail P h2 i2]
  have hfin : ∀ X : LegEnd E, (X = .left f ∨ X = .right f) ∧ G.Indep f r ∨
      (X = .cornerY f ∨ X = .cornerX f) →
      ((if between P r X (if P.sgn e₁ r = 1 then .right e₁ else .left e₁)
          (if P.sgn e₂ r = 1 then .left e₂ else .right e₂) = true then 1 else 0 : ℤ) =
        if prec P r (if P.sgn e₁ r = 1 then .right e₁ else .left e₁)
          (if P.sgn e₂ r = 1 then .left e₂ else .right e₂) = true then 0 else 1) := by
    intro X hX
    rcases P.sgn_unit e₁ r i1 with a | a <;> rcases P.sgn_unit e₂ r i2 with b | b
    · exact absurd (a.trans b.symm) hs
    · have nb : P.sgn e₂ r ≠ 1 := by rw [b]; norm_num
      rw [if_pos a, if_neg nb]
      rcases hX with ⟨hX, hi⟩ | hX
      · have if' : G.Indep r f := indep_comm.mp hi
        have bs : P.lt r e₁ f = P.lt r e₂ f :=
          block_side P hB hr s1 s2 sf i1' i2' if' (Ne.symm f1) (Ne.symm f2)
        have fl1 : P.lt r f e₁ = !P.lt r e₁ f := lt_flip P i1' if' (Ne.symm f1)
        have fl2 : P.lt r f e₂ = !P.lt r e₂ f := lt_flip P i2' if' (Ne.symm f2)
        rcases hX with rfl | rfl <;>
          by_cases ha : P.lt r e₂ f = true <;> by_cases hc : P.lt r e₁ e₂ = true <;>
          simp [between, prec, block, fl1, bs, c21, ha, hc]
      · rcases hX with rfl | rfl <;> by_cases hc : P.lt r e₁ e₂ = true <;>
          simp [between, prec, block, c21, hc]
    · have na : P.sgn e₁ r ≠ 1 := by rw [a]; norm_num
      rw [if_neg na, if_pos b]
      rcases hX with ⟨hX, hi⟩ | hX
      · have if' : G.Indep r f := indep_comm.mp hi
        have bs : P.lt r e₁ f = P.lt r e₂ f :=
          block_side P hB hr s1 s2 sf i1' i2' if' (Ne.symm f1) (Ne.symm f2)
        have fl1 : P.lt r f e₁ = !P.lt r e₁ f := lt_flip P i1' if' (Ne.symm f1)
        have fl2 : P.lt r f e₂ = !P.lt r e₂ f := lt_flip P i2' if' (Ne.symm f2)
        rcases hX with rfl | rfl <;>
          by_cases ha : P.lt r e₂ f = true <;> by_cases hc : P.lt r e₁ e₂ = true <;>
          simp [between, prec, block, fl2, bs, ha, hc]
      · rcases hX with rfl | rfl <;> by_cases hc : P.lt r e₁ e₂ = true <;>
          simp [between, prec, block, hc]
    · exact absurd (a.trans b.symm) hs
  apply hfin
  by_cases hi : G.Indep f r
  · exact Or.inl ⟨omg_legEnd_side P hi, hi⟩
  · right
    unfold legEnd
    rw [if_neg hi]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

end Generic

namespace EightHub

open ConwayThrackle.Glue

variable {m n : ℕ}

/-- **The place bit** `Π(j, x)`: along `A_j` some B-edge comes before `A_x`. -/
def omg_Pi {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (j x : Fin m) : Bool :=
  decide (∃ t : Fin n, P.lt (.inl j) (.inr t) (.inl x) = true)

/-- Along `A_j` every B-edge it crosses sits on the side `Π(j, x)` of `A_x` (block table along the
A-edges). -/
theorem omg_Pi_lt {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) {j x : Fin m} (t : Fin n)
    (hjx : (eight hm hn).Indep (.inl j) (.inl x)) (hjt : (eight hm hn).Indep (.inl j) (.inr t)) :
    P.lt (.inl j) (.inr t) (.inl x) = omg_Pi P j x := by
  unfold omg_Pi
  by_cases h : ∃ t : Fin n, P.lt (.inl j) (.inr t) (.inl x) = true
  · rw [decide_eq_true h]
    obtain ⟨t', ht'⟩ := h
    have it' := (P.lt_dom _ _ _ ht').1
    rw [← block_side P hB ⟨j, rfl⟩ ⟨t', rfl⟩ ⟨t, rfl⟩ ⟨x, rfl⟩ it' hjt hjx (by simp) (by simp)]
    exact ht'
  · rw [decide_eq_false h]
    cases hh : P.lt (.inl j) (.inr t) (.inl x)
    · rfl
    · exact absurd ⟨t, hh⟩ h

/-- **The place law** : one (K2) instance on a block cut, the places written as bits: `(1 - Π(k-1,x))
 G(A_{k-1}) + Π(k,x) G(A_k) = bet(A_{k-1}) - bet(A_k)`, with the factor `1` at the neighbours
 `A_{x+1}` (`k = x+2`) and `A_{x-1}` (`k = x-1`) of the cut. -/
theorem omg_place (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m)
    (l : Fin n) (hl : l.val ≠ 0) (k : Fin m) (hk0 : k ≠ x) (hk1 : k ≠ nxt x) :
    (if prv k = nxt x then 1 else if omg_Pi P (prv k) x = true then 0 else 1) *
          omg_G P (.inl x) (.inr l) (.inr (prv l)) (.inr l) (.inl (prv k)) +
        (if k = prv x then 1 else if omg_Pi P k x = true then 1 else 0) *
          omg_G P (.inl x) (.inr l) (.inr (prv l)) (.inr l) (.inl k) =
      omg_bet P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k)) -
        omg_bet P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl k) := by
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  have h1 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have h2 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have h12 : (.inr (prv l) : Fin m ⊕ Fin n) ≠ .inr l := fun h =>
    prv_ne_self hn2 l (Sum.inr.inj h)
  have hz : Off (eight hm hn) (.inl x) (.inr l) :=
    ⟨by change Sum.inr l ≠ Sum.inl x; simp, by change Sum.inr l ≠ Sum.inl (nxt x); simp⟩
  have indA : ∀ y : Fin m, y ≠ prv x → y ≠ x → y ≠ nxt x →
      (eight hm hn).Indep (.inl y) (.inl x) := by
    intro y a b c
    rw [indep_ll]
    exact ⟨b, b, c, fun h => a ((nxt_eq_iff y x).mp h), fun h => b (nxt_inj h)⟩
  have nA1 : ¬ (eight hm hn).Indep (.inl (prv x)) (.inl x) := by
    rw [indep_ll]
    intro h
    exact h.2.2.2.1 (nxt_prv x)
  have nA2 : ¬ (eight hm hn).Indep (.inl (nxt x)) (.inl x) := by
    rw [indep_ll]
    intro h
    exact h.2.2.1 rfl
  have inst := omg_inst P hK (r := .inl x) (z := .inr l) (w := .inl k) (e₁ := .inr (prv l))
    (e₂ := .inr l) (f₁ := .inl (prv k)) (f₂ := .inl k) (by simp) hz
    ⟨fun h => hk0 (Sum.inl.inj h), fun h => hk1 (Sum.inl.inj h)⟩ h1 h2 h12
    (by change Sum.inl (nxt (prv k)) = Sum.inl k; rw [nxt_prv]) rfl
    (fun h => prv_ne_self hm2 k (Sum.inl.inj h))
  rw [← inst]
  -- the side bits along an A-edge independent of the cut
  have sideB : ∀ j : Fin m, (eight hm hn).Indep (.inl j) (.inl x) →
      ∀ e : Fin m ⊕ Fin n, e = .inr (prv l) ∨ e = .inr l →
        (eight hm hn).Indep e (.inl j) → P.lt (.inl j) e (.inl x) = omg_Pi P j x := by
    intro j hjx e he hej
    rcases he with rfl | rfl
    · exact omg_Pi_lt P hB _ hjx (indep_comm.mp hej)
    · exact omg_Pi_lt P hB _ hjx (indep_comm.mp hej)
  congr 1
  · by_cases a : prv k = nxt x
    · rw [if_pos a, one_mul]
      have na : ¬ (eight hm hn).Indep (.inl (prv k)) (.inl x) := by rw [a]; exact nA2
      exact (omg_T_adj P na).symm
    · rw [if_neg a]
      have b : prv k ≠ prv x := fun h => hk0 (by rw [← nxt_prv k, h, nxt_prv])
      have c : prv k ≠ x := fun h => hk1 (by rw [← h, nxt_prv])
      have ind := indA (prv k) b c a
      have hw : (eight hm hn).hd (.inl (prv k)) = .inl k := by
        change Sum.inl (nxt (prv k)) = Sum.inl k
        rw [nxt_prv]
      have side : ∀ e : Fin m ⊕ Fin n, e = .inr (prv l) ∨ e = .inr l →
          (eight hm hn).Indep e (.inl (prv k)) →
          P.lt (.inl (prv k)) (.inl x) e = !omg_Pi P (prv k) x := by
        intro e he hej
        rw [lt_flip P (indep_comm.mp hej) ind (by rcases he with rfl | rfl <;> simp),
          sideB _ ind e he hej]
      rw [omg_T_head P ind hw (!omg_Pi P (prv k) x) (side _ (Or.inl rfl)) (side _ (Or.inr rfl))]
      cases omg_Pi P (prv k) x <;> simp
  · by_cases a : k = prv x
    · rw [if_pos a, one_mul]
      have na : ¬ (eight hm hn).Indep (.inl k) (.inl x) := by rw [a]; exact nA1
      exact (omg_T_adj P na).symm
    · rw [if_neg a]
      have ind := indA k a hk0 hk1
      have hw2 : (eight hm hn).tl (.inl k) = .inl k := rfl
      rw [omg_T_tail P ind hw2 (omg_Pi P k x) (sideB k ind _ (Or.inl rfl))
        (sideB k ind _ (Or.inr rfl))]
      cases omg_Pi P k x <;> simp

/-- **The flip law** (on a sign flip): when `A_x` changes its sign at `b_l` (`σ_{l-1}(x) ≠ σ_l(x)`),
 the right side of the place law vanishes: `(1 - Π(k-1,x)) G(A_{k-1}) + Π(k,x) G(A_k) = 0`. -/
theorem omg_flip (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l : Fin n) (hl : l.val ≠ 0) (k : Fin m) (hk0 : k ≠ x) (hk1 : k ≠ nxt x)
    (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x)) :
    (if prv k = nxt x then 1 else if omg_Pi P (prv k) x = true then 0 else 1) *
          omg_G P (.inl x) (.inr l) (.inr (prv l)) (.inr l) (.inl (prv k)) +
        (if k = prv x then 1 else if omg_Pi P k x = true then 1 else 0) *
          omg_G P (.inl x) (.inr l) (.inr (prv l)) (.inr l) (.inl k) = 0 := by
  have hn2 : 2 ≤ n := by omega
  have h1 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have h2 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have h12 : (.inr (prv l) : Fin m ⊕ Fin n) ≠ .inr l := fun h =>
    prv_ne_self hn2 l (Sum.inr.inj h)
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  rw [omg_place hm hn P hK hB x l hl k hk0 hk1,
    omg_bet_const P hB ⟨x, rfl⟩ ⟨prv l, rfl⟩ ⟨l, rfl⟩ ⟨prv k, rfl⟩ i1 i2 h1 h2 hs h12
      (by simp) (by simp),
    omg_bet_const P hB ⟨x, rfl⟩ ⟨prv l, rfl⟩ ⟨l, rfl⟩ ⟨k, rfl⟩ i1 i2 h1 h2 hs h12
      (by simp) (by simp), sub_self]

end EightHub

end ConwayThrackle.Gen
