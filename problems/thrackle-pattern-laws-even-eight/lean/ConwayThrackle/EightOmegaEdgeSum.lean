import ConwayThrackle.EightNoBlock3
import ConwayThrackle.GenMalNo

set_option autoImplicit false

/-!
# The edge sum of the cross instances at one vertex (the edge-sum law)

* left side: the two legs of every `A_y` independent of the cut add up to the whole edge
  (`omg_T_pair`, totality of `<_{A_y}`); the two neighbours `A_{x±1}` of the cut enter once, whole
  (`omg_T_adj`); no block condition is used;
* right side: with `Block P xfc_T xfc_S` along the cut both leg ends of every independent `A_y` lie
  in the arc `(E(e₁, z), E(e₂, z))` or neither (`omg_bet_pair`, by `block_side`), so the sum
  telescopes to the two corners, which give `-σ_l [σ_{l-1} = σ_l]` (`omg_corner`).

Result (`omg_edgeSum`), with `σ_t(y) = sgn(B_t, A_y)`: `Σ_{A_x <_{B_{l-1}} A_y} σ_{l-1}(y) + Σ_{A_y
<_{B_l} A_x} σ_l(y) = -σ_l(x) [σ_{l-1}(x) = σ_l(x)]`. The places of the B-block along the A-edges
cancel; it is a law on the within-block orders and the signs only. Every size `m, n ≥ 3`; no parity
enters.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self nxt_eq_iff nxt_inj)

section Generic

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The two (K2) terms of an edge `f` at `w` against the edges `e₁, e₂` at `z`, all
`ε = +1`. -/
def omg_T (P : Pattern G) (r : E) (z w : V) (e₁ e₂ f : E) : ℤ :=
  term P r z w e₁ f 1 1 + term P r z w e₂ f 1 1

/-- The same two terms with the whole edge `f` in place of its leg. -/
def omg_G (P : Pattern G) (r : E) (z : V) (e₁ e₂ f : E) : ℤ :=
  (if G.Indep e₁ f ∧ MeetsLeg P r e₁ z f then P.sgn e₁ f else 0) +
    (if G.Indep e₂ f ∧ MeetsLeg P r e₂ z f then P.sgn e₂ f else 0)

/-- The arc indicator of the right side of (K2) at the leg end of `f` at `w`. -/
def omg_bet (P : Pattern G) (r : E) (z w : V) (e₁ e₂ f : E) : ℤ :=
  if between P r (legEnd P r f w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0

variable (P : Pattern G)

/-- One (K2) instance with `e₁` into `z`, `e₂` out of `z`, `f₁` into `w`, `f₂` out of
`w`. -/
theorem omg_inst (hK : CondK2 P) {r e₁ e₂ f₁ f₂ : E} {z w : V} (hzw : z ≠ w) (hz : Off G r z)
    (hw : Off G r w) (h1 : G.hd e₁ = z) (h2 : G.tl e₂ = z) (h12 : e₁ ≠ e₂)
    (g1 : G.hd f₁ = w) (g2 : G.tl f₂ = w) (g12 : f₁ ≠ f₂) :
    omg_T P r z w e₁ e₂ f₁ + omg_T P r z w e₁ e₂ f₂ =
      omg_bet P r z w e₁ e₂ f₁ - omg_bet P r z w e₁ e₂ f₂ := by
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ h12 (Or.inr h1.symm)
    (Or.inl h2.symm) g12 (Or.inr g1.symm) (Or.inl g2.symm)
  have a1 : epsIn G e₁ z = 1 := by simp [epsIn, h1]
  have a2 : epsOut G e₂ z = 1 := by simp [epsOut, h2]
  have b1 : epsIn G f₁ w = 1 := by simp [epsIn, g1]
  have b2 : epsOut G f₂ w = 1 := by simp [epsOut, g2]
  rw [a1, a2, b1, b2] at k
  unfold omg_T omg_bet
  linarith

/-- **The two legs of an edge independent of the cut** give the whole edge. -/
theorem omg_T_pair {r e₁ e₂ f : E} {z : V} (hf : G.Indep f r) (h1 : e₁ ≠ r) (h2 : e₂ ≠ r) :
    omg_T P r z (G.hd f) e₁ e₂ f + omg_T P r z (G.tl f) e₁ e₂ f = omg_G P r z e₁ e₂ f := by
  have hne : G.hd f ≠ G.tl f := fun h => G.tl_ne_hd f h.symm
  have key : ∀ e, e ≠ r →
      term P r z (G.hd f) e f 1 1 + term P r z (G.tl f) e f 1 1 =
        if G.Indep e f ∧ MeetsLeg P r e z f then P.sgn e f else 0 := by
    intro e he
    have mh : MeetsLeg P r f (G.hd f) e ↔ P.lt f r e = true := by
      constructor
      · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd hf h
        · exact absurd h hne
        · exact h
      · intro h
        exact Or.inr (Or.inr ⟨rfl, h⟩)
    have mt : MeetsLeg P r f (G.tl f) e ↔ P.lt f e r = true := by
      constructor
      · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd hf h
        · exact h
        · exact absurd h.symm hne
      · intro h
        exact Or.inr (Or.inl ⟨rfl, h⟩)
    unfold term
    by_cases hc : G.Indep e f ∧ MeetsLeg P r e z f
    · have ief : G.Indep f e := indep_comm.mp hc.1
      rw [if_pos hc]
      rcases P.lt_total f r e hf ief (Ne.symm he) with h | h
      · have h' := lt_asymm P h
        rw [if_pos ⟨hc.1, hc.2, mh.mpr h⟩, if_neg (fun c => by rw [mt.mp c.2.2] at h'; simp at h')]
        ring
      · have h' := lt_asymm P h
        rw [if_neg (fun c => by rw [mh.mp c.2.2] at h'; simp at h'), if_pos ⟨hc.1, hc.2, mt.mpr h⟩]
        ring
    · rw [if_neg hc, if_neg (fun c => hc ⟨c.1, c.2.1⟩), if_neg (fun c => hc ⟨c.1, c.2.1⟩)]
      ring
  unfold omg_T omg_G
  rw [← key e₁ h1, ← key e₂ h2]
  ring

/-- **A neighbour of the cut** enters whole at either end. -/
theorem omg_T_adj {r e₁ e₂ f : E} {z w : V} (hf : ¬ G.Indep f r) :
    omg_T P r z w e₁ e₂ f = omg_G P r z e₁ e₂ f := by
  have m : ∀ e, MeetsLeg P r f w e := fun _ => Or.inl hf
  unfold omg_T omg_G term
  simp only [m, and_true, one_mul]

/-- The whole-edge terms read through the orders along `e₁` and `e₂`. -/
theorem omg_G_eq {r e₁ e₂ f : E} {z : V} (h1 : G.hd e₁ = z) (h2 : G.tl e₂ = z)
    (i1 : G.Indep e₁ r) (i2 : G.Indep e₂ r) :
    omg_G P r z e₁ e₂ f =
      (if P.lt e₁ r f = true then P.sgn e₁ f else 0) +
        (if P.lt e₂ f r = true then P.sgn e₂ f else 0) := by
  have hz1 : z ≠ G.tl e₁ := fun h => G.tl_ne_hd e₁ (h.symm.trans h1.symm)
  have hz2 : z ≠ G.hd e₂ := fun h => G.tl_ne_hd e₂ (h2.trans h)
  have m1 : (G.Indep e₁ f ∧ MeetsLeg P r e₁ z f) ↔ P.lt e₁ r f = true := by
    constructor
    · rintro ⟨-, h | ⟨h, -⟩ | ⟨-, h⟩⟩
      · exact absurd i1 h
      · exact absurd h hz1
      · exact h
    · intro h
      exact ⟨(P.lt_dom _ _ _ h).2, Or.inr (Or.inr ⟨h1.symm, h⟩)⟩
  have m2 : (G.Indep e₂ f ∧ MeetsLeg P r e₂ z f) ↔ P.lt e₂ f r = true := by
    constructor
    · rintro ⟨-, h | ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact absurd i2 h
      · exact h
      · exact absurd h hz2
    · intro h
      exact ⟨(P.lt_dom _ _ _ h).1, Or.inr (Or.inl ⟨h2.symm, h⟩)⟩
  unfold omg_G
  by_cases a : P.lt e₁ r f = true <;> by_cases b : P.lt e₂ f r = true
  · rw [if_pos (m1.mpr a), if_pos a, if_pos (m2.mpr b), if_pos b]
  · rw [if_pos (m1.mpr a), if_pos a, if_neg (fun c => b (m2.mp c)), if_neg b]
  · rw [if_neg (fun c => a (m1.mp c)), if_neg a, if_pos (m2.mpr b), if_pos b]
  · rw [if_neg (fun c => a (m1.mp c)), if_neg a, if_neg (fun c => b (m2.mp c)), if_neg b]

/-- A side leg end of an edge independent of the cut. -/
theorem omg_legEnd_side {r e : E} {z : V} (h : G.Indep e r) :
    legEnd P r e z = .left e ∨ legEnd P r e z = .right e := by
  unfold legEnd
  rw [if_pos h]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Both leg ends of an independent edge on the same side of the arc**: along a block cut the
two leg ends of `f` lie in the arc `(E(e₁, z), E(e₂, z))` together or not at all. -/
theorem omg_bet_pair {S T : E → Prop} (hB : Block P S T) {r e₁ e₂ f : E} {z : V}
    (hr : S r) (s1 : T e₁) (s2 : T e₂) (sf : S f) (hf : G.Indep f r) (i1 : G.Indep e₁ r)
    (i2 : G.Indep e₂ r) (f1 : f ≠ e₁) (f2 : f ≠ e₂) (h12 : e₁ ≠ e₂) :
    omg_bet P r z (G.hd f) e₁ e₂ f = omg_bet P r z (G.tl f) e₁ e₂ f := by
  have i1' : G.Indep r e₁ := indep_comm.mp i1
  have i2' : G.Indep r e₂ := indep_comm.mp i2
  have if' : G.Indep r f := indep_comm.mp hf
  have bs : P.lt r e₁ f = P.lt r e₂ f :=
    block_side P hB hr s1 s2 sf i1' i2' if' (Ne.symm f1) (Ne.symm f2)
  have fl1 : P.lt r f e₁ = !P.lt r e₁ f := lt_flip P i1' if' (Ne.symm f1)
  have fl2 : P.lt r f e₂ = !P.lt r e₂ f := lt_flip P i2' if' (Ne.symm f2)
  have c21 : P.lt r e₂ e₁ = !P.lt r e₁ e₂ := lt_flip P i1' i2' h12
  have key : ∀ P₁ P₂ : LegEnd E, (P₁ = .left e₁ ∨ P₁ = .right e₁) →
      (P₂ = .left e₂ ∨ P₂ = .right e₂) →
      between P r (.left f) P₁ P₂ = between P r (.right f) P₁ P₂ := by
    rintro P₁ P₂ (rfl | rfl) (rfl | rfl) <;>
      simp only [between, prec, block, fl1, fl2, bs, c21] <;>
      by_cases ha : P.lt r e₂ f = true <;> by_cases hc : P.lt r e₁ e₂ = true <;>
      simp [ha, hc]
  have k1 := key (legEnd P r e₁ z) (legEnd P r e₂ z) (omg_legEnd_side P i1)
    (omg_legEnd_side P i2)
  unfold omg_bet
  rw [legEnd_head P rfl hf, legEnd_tail P rfl hf]
  by_cases hs : P.sgn f r = 1
  · rw [if_pos hs, if_pos hs, k1]
  · rw [if_neg hs, if_neg hs, k1]

/-- **The two corners**: the arc `(E(e₁, z), E(e₂, z))` holds the corner `y` and not the corner
`x` when both signs are `-1`, the reverse when both are `+1`, and both or neither otherwise. -/
theorem omg_corner {r e₁ e₂ g g' : E} {z : V} (h1 : G.hd e₁ = z) (h2 : G.tl e₂ = z)
    (i1 : G.Indep e₁ r) (i2 : G.Indep e₂ r) :
    ((if between P r (.cornerY g) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0 : ℤ) -
      (if between P r (.cornerX g') (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)) =
      if P.sgn e₁ r = P.sgn e₂ r then -P.sgn e₂ r else 0 := by
  have n1 : (-1 : ℤ) ≠ 1 := by norm_num
  have n2 : (1 : ℤ) ≠ -1 := by norm_num
  rw [legEnd_head P h1 i1, legEnd_tail P h2 i2]
  rcases P.sgn_unit e₁ r i1 with s1 | s1 <;> rcases P.sgn_unit e₂ r i2 with s2 | s2 <;>
    simp [s1, s2, n1, n2, between, prec, block]

end Generic

namespace EightHub

open ConwayThrackle.Glue

variable {m n : ℕ}

/-- The left side of the edge-sum law at the cut `A_x` and the vertex `b_l`. -/
def omg_esL {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (l : Fin n) : ℤ :=
  ∑ y : Fin m, ((if P.lt (.inr (prv l)) (.inl x) (.inl y) = true
        then P.sgn (.inr (prv l)) (.inl y) else 0) +
      (if P.lt (.inr l) (.inl y) (.inl x) = true then P.sgn (.inr l) (.inl y) else 0))

/-- The right side of the edge-sum law at the cut `A_x` and the vertex `b_l`. -/
def omg_esR {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m) (l : Fin n) : ℤ :=
  if P.sgn (.inr (prv l)) (.inl x) = P.sgn (.inr l) (.inl x)
    then -P.sgn (.inr l) (.inl x) else 0

/-- **The edge-sum law** : on a pattern with (K2) whose A-edges see the B-edges as one block, for every
 cut `A_x` off the hub and every vertex `b_l` off the hub, `Σ_{A_x <_{B_{l-1}} A_y} σ_{l-1}(y) +
 Σ_{A_y <_{B_l} A_x} σ_l(y) = -σ_l(x) [σ_{l-1}(x) = σ_l(x)]`, `σ_t(y) = sgn(B_t, A_y)`. -/
theorem omg_edgeSum (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l : Fin n) (hl : l.val ≠ 0) :
    omg_esL P x l = omg_esR P x l := by
  unfold omg_esL omg_esR
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  have h1 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have h2 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have h12 : (.inr (prv l) : Fin m ⊕ Fin n) ≠ .inr l := fun h =>
    prv_ne_self hn2 l (Sum.inr.inj h)
  have hz : Off (eight hm hn) (.inl x) (.inr l) :=
    ⟨by change Sum.inr l ≠ Sum.inl x; simp, by change Sum.inr l ≠ Sum.inl (nxt x); simp⟩
  have ne1 : (.inr (prv l) : Fin m ⊕ Fin n) ≠ .inl x := by simp
  have ne2 : (.inr l : Fin m ⊕ Fin n) ≠ .inl x := by simp
  -- the A-edges against the cut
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
  have px_ne : prv x ≠ nxt x := by
    intro h
    apply nxt_nxt_ne hm x
    rw [← h, nxt_prv]
  have cY : ∀ w, legEnd P (.inl x) (.inl (nxt x)) w = .cornerY (.inl (nxt x)) := by
    intro w
    have hinc : (eight hm hn).Incident (.inl (nxt x)) ((eight hm hn).hd (.inl x)) := Or.inl rfl
    unfold legEnd
    rw [if_neg nA2, if_pos hinc]
  have cX : ∀ w, legEnd P (.inl x) (.inl (prv x)) w = .cornerX (.inl (prv x)) := by
    intro w
    unfold legEnd
    rw [if_neg nA1, if_neg]
    change ¬ (eight hm hn).Incident (.inl (prv x)) (.inl (nxt x))
    rw [inc_ll]
    rintro (h | h)
    · exact px_ne h.symm
    · rw [nxt_prv] at h
      exact nxt_ne_self hm2 x h
  -- one instance at every w = a_k off the cut
  have inst : ∀ k : Fin m, k ≠ x → k ≠ nxt x →
      omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k)) +
          omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl k) =
        omg_bet P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k)) -
          omg_bet P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl k) := by
    intro k a b
    refine omg_inst P hK ?_ hz ?_ h1 h2 h12 ?_ rfl ?_
    · simp
    · exact ⟨fun h => a (Sum.inl.inj h), fun h => b (Sum.inl.inj h)⟩
    · change Sum.inl (nxt (prv k)) = Sum.inl k
      rw [nxt_prv]
    · intro h
      exact prv_ne_self hm2 k (Sum.inl.inj h)
  have nxx : nxt (nxt x) ≠ x := nxt_nxt_ne hm x
  have q1 : ∀ y : Fin m, y ≠ x → y ≠ prv x → ¬ (nxt y = x ∨ nxt y = nxt x) := by
    intro y a b h
    rcases h with h | h
    · exact b ((nxt_eq_iff y x).mp h)
    · exact a (nxt_inj h)
  have q2 : ∀ y : Fin m, y ≠ x → y ≠ nxt x → ¬ (y = x ∨ y = nxt x) := by
    intro y a b h
    rcases h with h | h
    · exact a h
    · exact b h
  have pxx : prv x ≠ x := prv_ne_self hm2 x
  have nxn : nxt x ≠ x := nxt_ne_self hm2 x
  -- the left side, edge by edge
  have hL : ∀ y : Fin m,
      (if nxt y = x ∨ nxt y = nxt x then 0 else
          omg_T P (.inl x) (.inr l) (.inl (nxt y)) (.inr (prv l)) (.inr l) (.inl y)) +
        (if y = x ∨ y = nxt x then 0 else
          omg_T P (.inl x) (.inr l) (.inl y) (.inr (prv l)) (.inr l) (.inl y)) =
      omg_G P (.inl x) (.inr l) (.inr (prv l)) (.inr l) (.inl y) := by
    intro y
    by_cases e0 : y = x
    · subst e0
      rw [if_pos (Or.inr rfl), if_pos (Or.inl rfl), add_zero, omg_G_eq P h1 h2 i1 i2]
      simp [P.lt_irrefl]
    by_cases e1 : y = prv x
    · subst e1
      rw [if_pos (Or.inl (nxt_prv x)), zero_add, if_neg (q2 _ pxx px_ne)]
      exact omg_T_adj P nA1
    by_cases e2 : y = nxt x
    · subst e2
      rw [if_neg (q1 _ nxn (Ne.symm px_ne)), if_pos (Or.inr rfl), add_zero]
      exact omg_T_adj P nA2
    rw [if_neg (q1 y e0 e1), if_neg (q2 y e0 e2)]
    exact omg_T_pair P (indA y e1 e0 e2) ne1 ne2
  -- the right side, edge by edge
  have hR : ∀ y : Fin m,
      (if nxt y = x ∨ nxt y = nxt x then 0 else
          omg_bet P (.inl x) (.inr l) (.inl (nxt y)) (.inr (prv l)) (.inr l) (.inl y)) -
        (if y = x ∨ y = nxt x then 0 else
          omg_bet P (.inl x) (.inr l) (.inl y) (.inr (prv l)) (.inr l) (.inl y)) =
      (if y = nxt x then
          omg_bet P (.inl x) (.inr l) (.inl (nxt (nxt x))) (.inr (prv l)) (.inr l) (.inl (nxt x))
        else 0) -
      (if y = prv x then
          omg_bet P (.inl x) (.inr l) (.inl (prv x)) (.inr (prv l)) (.inr l) (.inl (prv x))
        else 0) := by
    intro y
    by_cases e0 : y = x
    · subst e0
      rw [if_pos (Or.inr rfl), if_pos (Or.inl rfl), if_neg (nxt_ne_self hm2 y).symm,
        if_neg (prv_ne_self hm2 y).symm]
    by_cases e1 : y = prv x
    · subst e1
      rw [if_pos (Or.inl (nxt_prv x)), if_neg (q2 _ pxx px_ne), if_neg px_ne, if_pos rfl]
    by_cases e2 : y = nxt x
    · subst e2
      rw [if_neg (q1 _ nxn (Ne.symm px_ne)), if_pos (Or.inr rfl), if_pos rfl,
        if_neg (Ne.symm px_ne)]
    rw [if_neg (q1 y e0 e1), if_neg (q2 y e0 e2), if_neg e2, if_neg e1, sub_zero]
    have := omg_bet_pair P hB (r := .inl x) (e₁ := .inr (prv l)) (e₂ := .inr l) (f := .inl y)
      (z := .inr l) ⟨x, rfl⟩ ⟨prv l, rfl⟩ ⟨l, rfl⟩ ⟨y, rfl⟩ (indA y e1 e0 e2) i1 i2 (by simp)
      (by simp) h12
    exact sub_eq_zero.mpr this
  -- the sum over k
  have split : ∀ k : Fin m,
      (if k = x ∨ k = nxt x then 0 else
        omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k)) +
          omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl k)) =
      (if k = x ∨ k = nxt x then 0 else
        omg_bet P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k))) -
      (if k = x ∨ k = nxt x then 0 else
        omg_bet P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl k)) := by
    intro k
    by_cases h : k = x ∨ k = nxt x
    · rw [if_pos h, if_pos h, if_pos h, sub_zero]
    · rw [if_neg h, if_neg h, if_neg h]
      exact inst k (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
  have splitT : ∀ k : Fin m,
      (if k = x ∨ k = nxt x then 0 else
        omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k)) +
          omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl k)) =
      (if k = x ∨ k = nxt x then 0 else
        omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k))) +
      (if k = x ∨ k = nxt x then 0 else
        omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl k)) := by
    intro k
    split_ifs <;> ring
  have reT : ∑ k : Fin m, (if k = x ∨ k = nxt x then 0 else
        omg_T P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k))) =
      ∑ y : Fin m, (if nxt y = x ∨ nxt y = nxt x then 0 else
        omg_T P (.inl x) (.inr l) (.inl (nxt y)) (.inr (prv l)) (.inr l) (.inl y)) := by
    rw [← (nxt_bijective (p := m)).sum_comp]
    simp only [prv_nxt]
  have reB : ∑ k : Fin m, (if k = x ∨ k = nxt x then 0 else
        omg_bet P (.inl x) (.inr l) (.inl k) (.inr (prv l)) (.inr l) (.inl (prv k))) =
      ∑ y : Fin m, (if nxt y = x ∨ nxt y = nxt x then 0 else
        omg_bet P (.inl x) (.inr l) (.inl (nxt y)) (.inr (prv l)) (.inr l) (.inl y)) := by
    rw [← (nxt_bijective (p := m)).sum_comp]
    simp only [prv_nxt]
  have main := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => split k)
  rw [Finset.sum_sub_distrib, reB] at main
  simp only [splitT] at main
  rw [Finset.sum_add_distrib, reT, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at main
  simp only [hL, hR] at main
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _)] at main
  have cor := omg_corner P (r := .inl x) (g := .inl (nxt x)) (g' := .inl (prv x)) h1 h2 i1 i2
  unfold omg_bet at main
  rw [cY, cX] at main
  rw [cor] at main
  rw [← main]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [omg_G_eq P h1 h2 i1 i2]

/-- The signed count before `A_x` along `B_t`. -/
def omg_pre {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (t : Fin n) (x : Fin m) : ℤ :=
  ∑ y : Fin m, if P.lt (.inr t) (.inl y) (.inl x) = true then P.sgn (.inr t) (.inl y) else 0

/-- The signed count after `A_x` along `B_t`. -/
def omg_post {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (t : Fin n) (x : Fin m) : ℤ :=
  ∑ y : Fin m, if P.lt (.inr t) (.inl x) (.inl y) = true then P.sgn (.inr t) (.inl y) else 0

/-- The row sum `S_t`: the signs of the A-edges crossed by `B_t`. -/
def omg_S {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (t : Fin n) : ℤ :=
  ∑ y : Fin m, if (eight hm hn).Indep (.inr t) (.inl y) then P.sgn (.inr t) (.inl y) else 0

def omg_low {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (t : Fin n) (x : Fin m) : ℤ :=
  omg_pre P t x + if P.sgn (.inr t) (.inl x) = 1 then 0 else -1

/-- The walk of signs along `B_t` splits at a crossing `A_x`: `pre + σ_t(x) + post = S_t`. -/
theorem omg_split {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (t : Fin n) (x : Fin m)
    (hi : (eight hm hn).Indep (.inr t) (.inl x)) :
    omg_pre P t x + P.sgn (.inr t) (.inl x) + omg_post P t x = omg_S P t := by
  have hx : P.sgn (.inr t) (.inl x) =
      ∑ y : Fin m, if y = x then P.sgn (.inr t) (.inl y) else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ _)]
  unfold omg_pre omg_post omg_S
  rw [hx, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases e : y = x
  · subst e
    rw [if_pos hi, if_pos rfl, P.lt_irrefl]
    simp
  rw [if_neg e]
  by_cases hy : (eight hm hn).Indep (.inr t) (.inl y)
  · rw [if_pos hy]
    have ne : (.inl y : Fin m ⊕ Fin n) ≠ .inl x := fun h => e (Sum.inl.inj h)
    rcases P.lt_total (.inr t) (.inl y) (.inl x) hy hi ne with h | h
    · have h' := lt_asymm P h
      rw [if_pos h, if_neg (by simp [h'])]
      ring
    · have h' := lt_asymm P h
      rw [if_neg (by simp [h']), if_pos h]
      ring
  · rw [if_neg hy, if_neg (fun h => hy (P.lt_dom _ _ _ h).1),
      if_neg (fun h => hy (P.lt_dom _ _ _ h).2)]
    ring

/-- **The segment law** : along the B-cycle the lower end of the segment of an A-edge off the hub drops
 by the row sum, `low_l(x) = low_{l-1}(x) - S_{l-1}` for `l ≠ 0`; so `h(x) = low_t(x) + S_0 + ... +
 S_{t-1}` is one height for all `t`. -/
theorem omg_segment (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l : Fin n) (hl : l.val ≠ 0) :
    omg_low P l x = omg_low P (prv l) x - omg_S P (prv l) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hxh h.1)
  have es := omg_edgeSum hm hn P hK hB x hx0 hx1 l hl
  have sp := omg_split P (prv l) x i1
  have ee : omg_esL P x l = omg_post P (prv l) x + omg_pre P l x := by
    unfold omg_esL omg_post omg_pre
    rw [Finset.sum_add_distrib]
  rw [ee] at es
  unfold omg_esR at es
  unfold omg_low
  rcases P.sgn_unit _ _ i1 with s1 | s1 <;> rcases P.sgn_unit _ _ i2 with s2 | s2 <;>
    rw [s1, s2] at es <;> simp only [s1, s2] at es ⊢ <;> norm_num at es ⊢ <;> linarith

/-- Along every A-edge of `MalNo.T` the crossings with the B-edges form one block. -/
theorem omg_malNo_blockAB : Block MalNo.T xfc_T xfc_S := by
  intro e f g k he hf hg hk
  obtain ⟨i, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hf
  obtain ⟨s, rfl⟩ := hg
  obtain ⟨j, rfl⟩ := hk
  revert i t s j
  decide

/-- **The edge-sum law separates the vertex sums from (K2)**: the table `MalNo.T` (`GenMalNo`), which
 meets every per-vertex instance (`malNo_vertex`, `malNo_vertex'`) and whose A-edges see the B-edges
 as one block (`omg_malNo_blockAB`, the block hypothesis of `omg_edgeSum`), breaks the edge-sum law
 at the cut `A_1` and the vertex `b_1`. -/
theorem omg_malNo_fail : omg_esL MalNo.T (1 : Fin 6) (1 : Fin 6) ≠ omg_esR MalNo.T 1 1 := by
  decide

end EightHub

end ConwayThrackle.Gen
