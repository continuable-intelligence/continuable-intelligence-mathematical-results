import ConwayThrackle.EightOmegaTvOdd

set_option autoImplicit false

/-!
# Mixed pairs at the hub of the eight: (K2) with one A-edge and one B-edge at a₀

Cut `r = A_x` with `A_x` off the hub, `z = a₀` (the hub), `w = b_l` a neighbour of the hub on the
B-cycle, the pair at `a₀` made of a hub A-edge `A_j` and the hub B-edge that ends at `b_l`, the pair
at `b_l` made of the two B-edges at `b_l`.

* `between_pairSide`: two leg ends `Q₁, Q₂` on one side of the cut and a leg end `P₂` on the other
  side; if no side leg end `P₁` lies between the edges of `Q₁` and `Q₂`, then `Q₁ ∈ (P₁, P₂) = Q₂ ∈
  (P₁, P₂)`;
* `hubMixed_succ` (`w = b_1`) and `hubMixed_pred` (`w = b_{n-1}`): on a pattern with (K2) whose
  A-edges see the B-edges as one block and with a sign flip of `A_x` at `w`, the right side of the
  instance is `0` (the two B-legs at `w` lie on one side, the other leg of the hub B-edge on the
  other, and no A-edge lies between two B-edges along `A_x`), and the left side has one independent
  pair, so `A_j` and `B_1` (resp. `B_{n-2}`) cannot meet each other's legs;
* `meetsLeg_hubIn`, `meetsLeg_hubOut`: the leg of a hub A-edge at `a₀` against a B-edge, read with
  the place bit `omg_Pi`;
* `hubMixed_succ_last`, `hubMixed_succ_first`, `hubMixed_pred_last`, `hubMixed_pred_first`: the laws
  in place bits. If `A_{m-1} <_{B_1} A_x`, then `A_{m-1}` is independent of `A_x` and some B-edge
  comes before `A_x` along `A_{m-1}`; if `A_0 <_{B_1} A_x`, then `A_0` is independent of `A_x` and
  no B-edge comes before `A_x` along `A_0`; the same with `A_x <_{B_{n-2}} A_j` in place of `A_j
  <_{B_1} A_x`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self nxt_val prv_val)

variable {m n : ℕ}

/-- Two leg ends of one side and one leg end of the other side: the arc from any `X` to the lone
leg end holds both or neither of the two, when the edge of a side leg end `X` is not between
them. -/
theorem between_pairSide {V E : Type} {G : DGraph V E} (P : Pattern G) (r c₁ c₂ d : E)
    (X : LegEnd E) (hR : ∀ a, X = .right a → P.lt r c₁ a = P.lt r c₂ a)
    (hL : ∀ a, X = .left a → P.lt r a c₁ = P.lt r a c₂) :
    between P r (.right c₁) X (.left d) = between P r (.right c₂) X (.left d) ∧
      between P r (.left c₁) X (.right d) = between P r (.left c₂) X (.right d) := by
  cases X with
  | left a =>
    have h := hL a rfl
    constructor <;> simp [between, prec, block, h]
  | right a =>
    have h := hR a rfl
    constructor <;> simp [between, prec, block, h]
  | cornerY a => constructor <;> simp [between, prec, block]
  | cornerX a => constructor <;> simp [between, prec, block]

/-- A side leg end carries its own edge, and that edge is independent of the cut. -/
theorem legEnd_side_inv {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}
    (P : Pattern G) (r e : E) (z : V) (a : E)
    (h : legEnd P r e z = .left a ∨ legEnd P r e z = .right a) : a = e ∧ G.Indep e r := by
  unfold legEnd at h
  split_ifs at h <;> simp_all

/-- **Mixed pair at the hub, `w = b_1`.** Cut `A_x` off the hub, `z = a₀`, `w = b_l` with
`l - 1 = 0`, pairs `(A_j, B_0)` at `a₀` (`A_j` a hub A-edge) and `(B_0, B_1)` at `b_1`: with a
sign flip of `A_x` at `b_1` the leg of `A_j` at `a₀` does not meet `B_1` or `A_x <_{B_1} A_j`. -/
theorem hubMixed_succ (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l : Fin n) (hl : l.val ≠ 0) (hl1 : (prv l).val = 0) (j : Fin m) (hj : AtHub j)
    (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x)) :
    ¬ (MeetsLeg P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) (.inr l) ∧
      P.lt (.inr l) (.inl j) (.inl x) = true) := by
  rintro ⟨hM, hlt⟩
  have hn2 : 2 ≤ n := by omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have hl1' : l.val = 1 := by
    have h := hl1
    rw [prv_val, if_neg hl] at h
    omega
  have hlh : ¬ AtHub l := by
    have e := nxt_val l
    unfold AtHub
    rintro (h | h)
    · exact hl h
    · rw [e] at h
      split_ifs at h with h'
      omega
  have t0 : (eight hm hn).tl (.inr (prv l)) = .inl ⟨0, by omega⟩ := by
    change vB _ (prv l) = _
    simp [vB, hl1]
  have h0 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have tl1 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have incj : (eight hm hn).Incident (.inl j) (.inl ⟨0, by omega⟩) := by
    rcases hj with h | h
    · left
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl j
      exact congrArg Sum.inl (Fin.ext h.symm)
    · right
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl (nxt j)
      exact congrArg Sum.inl (Fin.ext h.symm)
  have iB0 : (eight hm hn).Indep (.inr (prv l)) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have iBl : (eight hm hn).Indep (.inr l) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have iJB : (eight hm hn).Indep (.inl j) (.inr l) := (indep_lr _ _).mpr (fun h => hlh h.2)
  have nJB0 : ¬ (eight hm hn).Indep (.inl j) (.inr (prv l)) := fun h =>
    (indep_lr _ _).mp h ⟨hj, Or.inl hl1⟩
  have nB0B0 : ¬ (eight hm hn).Indep (.inr (prv l)) (.inr (prv l)) := fun h => h.1 rfl
  have nB0Bl : ¬ (eight hm hn).Indep (.inr (prv l)) (.inr l) := fun h =>
    h.2.2.2.1 (h0.trans tl1.symm)
  have z1 : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ (eight hm hn).tl (.inl x) := by
    simp only [eight, tlE, ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega
  have z2 : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inl x) := by
    simp only [eight, hdE, ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega
  have k := hK (.inl x) (.inl ⟨0, by omega⟩) (.inr l) (by simp) z1 z2
    (fun h => by simp [eight, tlE] at h) (fun h => by simp [eight, hdE] at h)
    (.inl j) (.inr (prv l)) (.inr (prv l)) (.inr l) (by simp) incj (Or.inl t0.symm)
    (fun h => prv_ne_self hn2 l (Sum.inr.inj h)) (Or.inr h0.symm) (Or.inl tl1.symm)
  have tz : ∀ (e f : Fin m ⊕ Fin n) (a b : ℤ), ¬ (eight hm hn).Indep e f →
      term P (.inl x) (.inl ⟨0, by omega⟩) (.inr l) e f a b = 0 := fun e f a b h => by
    unfold term
    rw [if_neg (fun c => h c.1)]
  rw [tz _ _ _ _ nJB0, tz _ _ _ _ nB0B0, tz _ _ _ _ nB0Bl] at k
  have lE0 : legEnd P (.inl x) (.inr (prv l)) (.inl ⟨0, by omega⟩) =
      if P.sgn (.inr (prv l)) (.inl x) = 1 then .left (.inr (prv l))
        else .right (.inr (prv l)) := by
    unfold legEnd
    rw [if_pos iB0, decide_eq_true t0.symm]
    by_cases h : P.sgn (.inr (prv l)) (.inl x) = 1 <;> simp [h]
  have hR : ∀ a, legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) = .right a →
      P.lt (.inl x) (.inr (prv l)) a = P.lt (.inl x) (.inr l) a := by
    intro a ha
    obtain ⟨rfl, hi⟩ := legEnd_side_inv P _ _ _ a (Or.inr ha)
    exact block_side P hB ⟨x, rfl⟩ ⟨prv l, rfl⟩ ⟨l, rfl⟩ ⟨j, rfl⟩ (indep_comm.mp iB0)
      (indep_comm.mp iBl) (indep_comm.mp hi) (by simp) (by simp)
  have hL : ∀ a, legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) = .left a →
      P.lt (.inl x) a (.inr (prv l)) = P.lt (.inl x) a (.inr l) := by
    intro a ha
    obtain ⟨rfl, hi⟩ := legEnd_side_inv P _ _ _ a (Or.inl ha)
    exact block_side' P hB ⟨x, rfl⟩ ⟨prv l, rfl⟩ ⟨l, rfl⟩ ⟨j, rfl⟩ (indep_comm.mp iB0)
      (indep_comm.mp iBl) (indep_comm.mp hi) (by simp) (by simp)
  have pe := between_pairSide P (.inl x) (.inr (prv l)) (.inr l) (.inr (prv l)) _ hR hL
  rw [omg_legEnd_in P x hxh l hl, omg_legEnd_out P x hxh l hl, lE0] at k
  have eO : epsOut (eight hm hn) (.inr l) (.inr l) = 1 := by simp [epsOut, tl1]
  have eI : epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) = 1 ∨
      epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) = -1 := by
    unfold epsIn
    split_ifs <;> simp
  have hM2 : MeetsLeg P (.inl x) (.inr l) (.inr l) (.inl j) := Or.inr (Or.inl ⟨tl1.symm, hlt⟩)
  have lhs : term P (.inl x) (.inl ⟨0, by omega⟩) (.inr l) (.inl j) (.inr l)
      (epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩))
      (epsOut (eight hm hn) (.inr l) (.inr l)) ≠ 0 := by
    unfold term
    rw [if_pos ⟨iJB, hM, hM2⟩, eO]
    rcases eI with e | e <;> rcases P.sgn_unit _ _ iJB with s | s <;> rw [e, s] <;> norm_num
  rcases P.sgn_unit _ _ iB0 with s0 | s0 <;> rcases P.sgn_unit _ _ iBl with s1 | s1
  · exact hs (s0.trans s1.symm)
  · have c1 : ¬ P.sgn (.inr l) (.inl x) = 1 := by rw [s1]; norm_num
    simp only [if_pos s0, if_neg c1, pe.1, sub_self, zero_add, add_zero] at k
    exact lhs k
  · have c0 : ¬ P.sgn (.inr (prv l)) (.inl x) = 1 := by rw [s0]; norm_num
    simp only [if_neg c0, if_pos s1, pe.2, sub_self, zero_add, add_zero] at k
    exact lhs k
  · exact hs (s0.trans s1.symm)

/-- **Mixed pair at the hub, `w = b_{n-1}`.** Cut `A_x` off the hub, `z = a₀`, `w = b_l` with
`l + 1 = 0`, pairs `(A_j, B_{n-1})` at `a₀` (`A_j` a hub A-edge) and `(B_{n-2}, B_{n-1})` at
`b_{n-1}`: with a sign flip of `A_x` at `b_{n-1}` the leg of `A_j` at `a₀` does not meet
`B_{n-2}` or `A_j <_{B_{n-2}} A_x`. -/
theorem hubMixed_pred (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (l : Fin n) (hl : l.val ≠ 0) (hl2 : (nxt l).val = 0) (j : Fin m) (hj : AtHub j)
    (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x)) :
    ¬ (MeetsLeg P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) (.inr (prv l)) ∧
      P.lt (.inr (prv l)) (.inl x) (.inl j) = true) := by
  rintro ⟨hM, hlt⟩
  have hn2 : 2 ≤ n := by omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have hlv : l.val + 1 = n := by
    have e := nxt_val l
    rw [hl2] at e
    by_contra hne
    rw [if_neg hne] at e
    omega
  have hph : ¬ AtHub (prv l) := by
    unfold AtHub
    rw [nxt_prv, prv_val, if_neg hl]
    omega
  have hd0 : (eight hm hn).hd (.inr l) = .inl ⟨0, by omega⟩ := by
    change vB _ (nxt l) = _
    simp [vB, hl2]
  have h0 : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have tl1 : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have incj : (eight hm hn).Incident (.inl j) (.inl ⟨0, by omega⟩) := by
    rcases hj with h | h
    · left
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl j
      exact congrArg Sum.inl (Fin.ext h.symm)
    · right
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl (nxt j)
      exact congrArg Sum.inl (Fin.ext h.symm)
  have iBp : (eight hm hn).Indep (.inr (prv l)) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have iBl : (eight hm hn).Indep (.inr l) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have iJB : (eight hm hn).Indep (.inl j) (.inr (prv l)) :=
    (indep_lr _ _).mpr (fun h => hph h.2)
  have nJBl : ¬ (eight hm hn).Indep (.inl j) (.inr l) := fun h =>
    (indep_lr _ _).mp h ⟨hj, Or.inr hl2⟩
  have nBlBp : ¬ (eight hm hn).Indep (.inr l) (.inr (prv l)) := fun h =>
    h.2.2.1 (tl1.trans h0.symm)
  have nBlBl : ¬ (eight hm hn).Indep (.inr l) (.inr l) := fun h => h.1 rfl
  have z1 : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ (eight hm hn).tl (.inl x) := by
    simp only [eight, tlE, ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega
  have z2 : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inl x) := by
    simp only [eight, hdE, ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega
  have k := hK (.inl x) (.inl ⟨0, by omega⟩) (.inr l) (by simp) z1 z2
    (fun h => by simp [eight, tlE] at h) (fun h => by simp [eight, hdE] at h)
    (.inl j) (.inr l) (.inr (prv l)) (.inr l) (by simp) incj (Or.inr hd0.symm)
    (fun h => prv_ne_self hn2 l (Sum.inr.inj h)) (Or.inr h0.symm) (Or.inl tl1.symm)
  have tz : ∀ (e f : Fin m ⊕ Fin n) (a b : ℤ), ¬ (eight hm hn).Indep e f →
      term P (.inl x) (.inl ⟨0, by omega⟩) (.inr l) e f a b = 0 := fun e f a b h => by
    unfold term
    rw [if_neg (fun c => h c.1)]
  rw [tz _ _ _ _ nJBl, tz _ _ _ _ nBlBp, tz _ _ _ _ nBlBl] at k
  have lEl : legEnd P (.inl x) (.inr l) (.inl ⟨0, by omega⟩) =
      if P.sgn (.inr l) (.inl x) = 1 then .right (.inr l) else .left (.inr l) := by
    have nz : ¬ ((Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) = (eight hm hn).tl (.inr l)) := by
      rw [tl1]
      simp
    unfold legEnd
    rw [if_pos iBl, decide_eq_false nz]
    by_cases h : P.sgn (.inr l) (.inl x) = 1 <;> simp [h]
  have hR : ∀ a, legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) = .right a →
      P.lt (.inl x) (.inr (prv l)) a = P.lt (.inl x) (.inr l) a := by
    intro a ha
    obtain ⟨rfl, hi⟩ := legEnd_side_inv P _ _ _ a (Or.inr ha)
    exact block_side P hB ⟨x, rfl⟩ ⟨prv l, rfl⟩ ⟨l, rfl⟩ ⟨j, rfl⟩ (indep_comm.mp iBp)
      (indep_comm.mp iBl) (indep_comm.mp hi) (by simp) (by simp)
  have hL : ∀ a, legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) = .left a →
      P.lt (.inl x) a (.inr (prv l)) = P.lt (.inl x) a (.inr l) := by
    intro a ha
    obtain ⟨rfl, hi⟩ := legEnd_side_inv P _ _ _ a (Or.inl ha)
    exact block_side' P hB ⟨x, rfl⟩ ⟨prv l, rfl⟩ ⟨l, rfl⟩ ⟨j, rfl⟩ (indep_comm.mp iBp)
      (indep_comm.mp iBl) (indep_comm.mp hi) (by simp) (by simp)
  have pe := between_pairSide P (.inl x) (.inr (prv l)) (.inr l) (.inr l) _ hR hL
  rw [omg_legEnd_in P x hxh l hl, omg_legEnd_out P x hxh l hl, lEl] at k
  have eI2 : epsIn (eight hm hn) (.inr (prv l)) (.inr l) = 1 := by simp [epsIn, h0]
  have eI : epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) = 1 ∨
      epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) = -1 := by
    unfold epsIn
    split_ifs <;> simp
  have hM2 : MeetsLeg P (.inl x) (.inr (prv l)) (.inr l) (.inl j) :=
    Or.inr (Or.inr ⟨h0.symm, hlt⟩)
  have lhs : term P (.inl x) (.inl ⟨0, by omega⟩) (.inr l) (.inl j) (.inr (prv l))
      (epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩))
      (epsIn (eight hm hn) (.inr (prv l)) (.inr l)) ≠ 0 := by
    unfold term
    rw [if_pos ⟨iJB, hM, hM2⟩, eI2]
    rcases eI with e | e <;> rcases P.sgn_unit _ _ iJB with s | s <;> rw [e, s] <;> norm_num
  rcases P.sgn_unit _ _ iBp with s0 | s0 <;> rcases P.sgn_unit _ _ iBl with s1 | s1
  · exact hs (s0.trans s1.symm)
  · have c1 : ¬ P.sgn (.inr l) (.inl x) = 1 := by rw [s1]; norm_num
    simp only [if_pos s0, if_neg c1, pe.1, sub_self, add_zero] at k
    exact lhs k
  · have c0 : ¬ P.sgn (.inr (prv l)) (.inl x) = 1 := by rw [s0]; norm_num
    simp only [if_neg c0, if_pos s1, pe.2, sub_self, add_zero] at k
    exact lhs k
  · exact hs (s0.trans s1.symm)

/-- The leg of the hub A-edge `A_j` into `a₀` (`j = m - 1`) against a B-edge `B_t`: it meets
`B_t` iff `A_j` is adjacent to the cut `A_x` or no B-edge comes before `A_x` along `A_j`. -/
theorem meetsLeg_hubIn (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x j : Fin m) (hj : (nxt j).val = 0) (t : Fin n)
    (hjt : (eight hm hn).Indep (.inl j) (.inr t)) :
    MeetsLeg P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) (.inr t) ↔
      (¬ (eight hm hn).Indep (.inl j) (.inl x) ∨ omg_Pi P j x = false) := by
  have hj0 : j.val ≠ 0 := fun h => nxt_ne_zero_of_zero (by omega) h hj
  have hhd : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) = (eight hm hn).hd (.inl j) := by
    change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl (nxt j)
    exact congrArg Sum.inl (Fin.ext hj.symm)
  have htl : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ (eight hm hn).tl (.inl j) := by
    change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl j
    intro h
    exact hj0 (congrArg Fin.val (Sum.inl.inj h)).symm
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact Or.inl h
    · exact absurd h htl
    · by_cases hi : (eight hm hn).Indep (.inl j) (.inl x)
      · right
        rw [lt_flip P hjt hi (by simp), omg_Pi_lt P hB t hi hjt] at h
        simpa using h
      · exact Or.inl hi
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hi : (eight hm hn).Indep (.inl j) (.inl x)
      · refine Or.inr (Or.inr ⟨hhd, ?_⟩)
        rw [lt_flip P hjt hi (by simp), omg_Pi_lt P hB t hi hjt, h]
        rfl
      · exact Or.inl hi

/-- The leg of the hub A-edge `A_j` out of `a₀` (`j = 0`) against a B-edge `B_t`: it meets
`B_t` iff `A_j` is adjacent to the cut `A_x` or some B-edge comes before `A_x` along `A_j`. -/
theorem meetsLeg_hubOut (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x j : Fin m) (hj : j.val = 0) (t : Fin n)
    (hjt : (eight hm hn).Indep (.inl j) (.inr t)) :
    MeetsLeg P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) (.inr t) ↔
      (¬ (eight hm hn).Indep (.inl j) (.inl x) ∨ omg_Pi P j x = true) := by
  have hj1 : (nxt j).val ≠ 0 := nxt_ne_zero_of_zero (by omega) hj
  have htl : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) = (eight hm hn).tl (.inl j) := by
    change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl j
    exact congrArg Sum.inl (Fin.ext hj.symm)
  have hhd : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inl j) := by
    change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl (nxt j)
    intro h
    exact hj1 (congrArg Fin.val (Sum.inl.inj h)).symm
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · by_cases hi : (eight hm hn).Indep (.inl j) (.inl x)
      · right
        rw [omg_Pi_lt P hB t hi hjt] at h
        exact h
      · exact Or.inl hi
    · exact absurd h hhd
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hi : (eight hm hn).Indep (.inl j) (.inl x)
      · exact Or.inr (Or.inl ⟨htl, by rw [omg_Pi_lt P hB t hi hjt, h]⟩)
      · exact Or.inl hi

/-- **The mixed hub law at `b_1`, the edge into the hub.** If `A_{m-1} <_{B_1} A_x` (with a sign flip
 of `A_x` at `b_1`), then `A_{m-1}` is independent of `A_x` and some B-edge comes before `A_x` along
 `A_{m-1}`. -/
theorem hubMixed_succ_last (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0)
    (hx1 : (nxt x).val ≠ 0) (l : Fin n) (hl : l.val ≠ 0) (hl1 : (prv l).val = 0) (j : Fin m)
    (hj : (nxt j).val = 0) (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x))
    (hlt : P.lt (.inr l) (.inl j) (.inl x) = true) :
    (eight hm hn).Indep (.inl j) (.inl x) ∧ omg_Pi P j x = true := by
  have iJB : (eight hm hn).Indep (.inl j) (.inr l) := indep_comm.mp (P.lt_dom _ _ _ hlt).1
  have h := hubMixed_succ hm hn P hK hB x hx0 hx1 l hl hl1 j (Or.inr hj) hs
  rw [meetsLeg_hubIn hm hn P hB x j hj l iJB] at h
  have hi : (eight hm hn).Indep (.inl j) (.inl x) := by
    by_contra hi
    exact h ⟨Or.inl hi, hlt⟩
  refine ⟨hi, ?_⟩
  cases hP : omg_Pi P j x
  · exact (h ⟨Or.inr hP, hlt⟩).elim
  · rfl

/-- **The mixed hub law at `b_1`, the edge out of the hub.** If `A_0 <_{B_1} A_x` (with a sign flip of
 `A_x` at `b_1`), then `A_0` is independent of `A_x` and no B-edge comes before `A_x` along `A_0`. -/
theorem hubMixed_succ_first (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0)
    (hx1 : (nxt x).val ≠ 0) (l : Fin n) (hl : l.val ≠ 0) (hl1 : (prv l).val = 0) (j : Fin m)
    (hj : j.val = 0) (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x))
    (hlt : P.lt (.inr l) (.inl j) (.inl x) = true) :
    (eight hm hn).Indep (.inl j) (.inl x) ∧ omg_Pi P j x = false := by
  have iJB : (eight hm hn).Indep (.inl j) (.inr l) := indep_comm.mp (P.lt_dom _ _ _ hlt).1
  have h := hubMixed_succ hm hn P hK hB x hx0 hx1 l hl hl1 j (Or.inl hj) hs
  rw [meetsLeg_hubOut hm hn P hB x j hj l iJB] at h
  have hi : (eight hm hn).Indep (.inl j) (.inl x) := by
    by_contra hi
    exact h ⟨Or.inl hi, hlt⟩
  refine ⟨hi, ?_⟩
  cases hP : omg_Pi P j x
  · rfl
  · exact (h ⟨Or.inr hP, hlt⟩).elim

/-- **The mixed hub law at `b_{n-1}`, the edge into the hub.** If `A_x <_{B_{n-2}} A_{m-1}` (with a
 sign flip of `A_x` at `b_{n-1}`), then `A_{m-1}` is independent of `A_x` and some B-edge comes
 before `A_x` along `A_{m-1}`. -/
theorem hubMixed_pred_last (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0)
    (hx1 : (nxt x).val ≠ 0) (l : Fin n) (hl : l.val ≠ 0) (hl2 : (nxt l).val = 0) (j : Fin m)
    (hj : (nxt j).val = 0) (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x))
    (hlt : P.lt (.inr (prv l)) (.inl x) (.inl j) = true) :
    (eight hm hn).Indep (.inl j) (.inl x) ∧ omg_Pi P j x = true := by
  have iJB : (eight hm hn).Indep (.inl j) (.inr (prv l)) :=
    indep_comm.mp (P.lt_dom _ _ _ hlt).2
  have h := hubMixed_pred hm hn P hK hB x hx0 hx1 l hl hl2 j (Or.inr hj) hs
  rw [meetsLeg_hubIn hm hn P hB x j hj (prv l) iJB] at h
  have hi : (eight hm hn).Indep (.inl j) (.inl x) := by
    by_contra hi
    exact h ⟨Or.inl hi, hlt⟩
  refine ⟨hi, ?_⟩
  cases hP : omg_Pi P j x
  · exact (h ⟨Or.inr hP, hlt⟩).elim
  · rfl

/-- **The mixed hub law at `b_{n-1}`, the edge out of the hub.** If `A_x <_{B_{n-2}} A_0` (with a sign
 flip of `A_x` at `b_{n-1}`), then `A_0` is independent of `A_x` and no B-edge comes before `A_x`
 along `A_0`. -/
theorem hubMixed_pred_first (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0)
    (hx1 : (nxt x).val ≠ 0) (l : Fin n) (hl : l.val ≠ 0) (hl2 : (nxt l).val = 0) (j : Fin m)
    (hj : j.val = 0) (hs : P.sgn (.inr (prv l)) (.inl x) ≠ P.sgn (.inr l) (.inl x))
    (hlt : P.lt (.inr (prv l)) (.inl x) (.inl j) = true) :
    (eight hm hn).Indep (.inl j) (.inl x) ∧ omg_Pi P j x = false := by
  have iJB : (eight hm hn).Indep (.inl j) (.inr (prv l)) :=
    indep_comm.mp (P.lt_dom _ _ _ hlt).2
  have h := hubMixed_pred hm hn P hK hB x hx0 hx1 l hl hl2 j (Or.inl hj) hs
  rw [meetsLeg_hubOut hm hn P hB x j hj (prv l) iJB] at h
  have hi : (eight hm hn).Indep (.inl j) (.inl x) := by
    by_contra hi
    exact h ⟨Or.inl hi, hlt⟩
  refine ⟨hi, ?_⟩
  cases hP : omg_Pi P j x
  · rfl
  · exact (h ⟨Or.inr hP, hlt⟩).elim

end ConwayThrackle.Gen.EightHub
