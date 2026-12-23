import ConwayThrackle.EightOmegaTransversal

set_option autoImplicit false

/-!
# The odd transversal law: the B-cycle instances of (K2) across two sides of a transversal A-edge

* `omg_bet_otherSide`: an arc between two leg ends of one side of the cut holds a leg end of the
  other side iff it is the long arc: `X ∈ (P₁, P₂) = ¬ (P₁ ≺ P₂)`, whatever `X` is;
* `omg_legEnd_in`, `omg_legEnd_out`: the sides of the two B-legs at `b_l` along `A_y`, read off the
  signs `sgn(B_{l-1}, A_y)`, `sgn(B_l, A_y)`;
* `omg_tvOdd` (the odd transversal law): when `A_y` changes its sign at `b_l` and at `b_k` and the
  two pairs of legs lie on opposite sides of `A_y` (`sgn(B_l, A_y) ≠ sgn(B_k, A_y)`), the right side
  of (K2) is `0`, so the left side `LT(l, k)` (all `ε = +1`) vanishes. In the chessboard class
  `sgn(B_t, A_y) = s (-1)^(t+y)` this is every pair `l, k` with `l - k` odd; with `omg_tvTerm` the
  left side is one number for all `A_y` off the hub, a law on the self signs of `B` and the places
  of the A-block along the B-edges only.
* `n3h_tvOdd`: on the table `N3H` every odd transversal law instance holds (the odd transversal
  law alone excludes no table of the chessboard class at `m = n = 6`).

Every size `m, n ≥ 3` in `omg_tvOdd`; no block hypothesis, no parity.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

/-- An arc between two leg ends of one side holds a leg end of the other side iff it is the long
arc. -/
theorem omg_bet_otherSide {V E : Type} {G : DGraph V E}
    (P : Pattern G) (r a b c : E) :
    between P r (.right c) (.left a) (.left b) = !P.lt r a b ∧
      between P r (.left c) (.right a) (.right b) = !P.lt r b a := by
  constructor
  · unfold between
    cases h : P.lt r a b <;> simp [prec, block, h]
  · unfold between
    cases h : P.lt r b a <;> simp [prec, block, h]

/-- The side of the leg of `B_{l-1}` at `b_l` along `A_y`: right iff `sgn(B_{l-1}, A_y) = 1`. -/
theorem omg_legEnd_in {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (y : Fin m)
    (hy : ¬ AtHub y) (l : Fin n) (hl : l.val ≠ 0) :
    legEnd P (.inl y) (.inr (prv l)) (.inr l) =
      if P.sgn (.inr (prv l)) (.inl y) = 1 then .right (.inr (prv l))
        else .left (.inr (prv l)) := by
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  have hdl : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have hz : ¬ ((.inr l : Fin m ⊕ Fin n) = (eight hm hn).tl (.inr (prv l))) := fun h =>
    (eight hm hn).tl_ne_hd _ (h.symm.trans hdl.symm)
  unfold legEnd
  rw [if_pos i1, decide_eq_false hz]
  by_cases hs : P.sgn (.inr (prv l)) (.inl y) = 1 <;> simp [hs]

/-- The side of the leg of `B_l` at `b_l` along `A_y`: left iff `sgn(B_l, A_y) = 1`. -/
theorem omg_legEnd_out {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (y : Fin m)
    (hy : ¬ AtHub y) (l : Fin n) (hl : l.val ≠ 0) :
    legEnd P (.inl y) (.inr l) (.inr l) =
      if P.sgn (.inr l) (.inl y) = 1 then .left (.inr l) else .right (.inr l) := by
  have i2 : (eight hm hn).Indep (.inr l) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  have htl : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  unfold legEnd
  rw [if_pos i2, decide_eq_true htl.symm]
  by_cases hs : P.sgn (.inr l) (.inl y) = 1 <;> simp [hs]

/-- **The odd transversal law**: if `A_y` (off the hub) changes its sign at `b_l` and at `b_k` and the
 legs at `b_l` and at `b_k` lie on opposite sides of `A_y`, the left side of the B-cycle instance of
 (K2) vanishes. -/
theorem omg_tvOdd (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    {y : Fin m} (hy : ¬ AtHub y) (l k : Fin n) (hl : l.val ≠ 0) (hk : k.val ≠ 0) (hlk : l ≠ k)
    (hsl : P.sgn (.inr (prv l)) (.inl y) ≠ P.sgn (.inr l) (.inl y))
    (hsk : P.sgn (.inr (prv k)) (.inl y) ≠ P.sgn (.inr k) (.inl y))
    (hside : P.sgn (.inr l) (.inl y) ≠ P.sgn (.inr k) (.inl y)) :
    term P (.inl y) (.inr l) (.inr k) (.inr (prv l)) (.inr (prv k)) 1 1
        + term P (.inl y) (.inr l) (.inr k) (.inr (prv l)) (.inr k) 1 1
        + term P (.inl y) (.inr l) (.inr k) (.inr l) (.inr (prv k)) 1 1
        + term P (.inl y) (.inr l) (.inr k) (.inr l) (.inr k) 1 1 = 0 := by
  have hn2 : 2 ≤ n := by omega
  have hdl : (eight hm hn).hd (.inr (prv l)) = .inr l := by
    change vB _ (nxt (prv l)) = _
    rw [nxt_prv, vB_of_ne _ hl]
  have htl : (eight hm hn).tl (.inr l) = .inr l := by
    change vB _ l = _
    rw [vB_of_ne _ hl]
  have hdk : (eight hm hn).hd (.inr (prv k)) = .inr k := by
    change vB _ (nxt (prv k)) = _
    rw [nxt_prv, vB_of_ne _ hk]
  have htk : (eight hm hn).tl (.inr k) = .inr k := by
    change vB _ k = _
    rw [vB_of_ne _ hk]
  have nl : (.inr (prv l) : Fin m ⊕ Fin n) ≠ .inr l := fun h =>
    prv_ne_self hn2 l (Sum.inr.inj h)
  have nk : (.inr (prv k) : Fin m ⊕ Fin n) ≠ .inr k := fun h =>
    prv_ne_self hn2 k (Sum.inr.inj h)
  have zw : (.inr l : Fin m ⊕ Fin n) ≠ .inr k := fun h => hlk (Sum.inr.inj h)
  have off : ∀ (x : Fin m) (j : Fin n),
      (.inr j : Fin m ⊕ Fin n) ≠ (eight hm hn).tl (.inl x) ∧
        (.inr j : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inl x) := fun x j =>
    ⟨fun h => (by simp [eight, tlE] at h), fun h => (by simp [eight, hdE] at h)⟩
  have h1 := hK (.inl y) (.inr l) (.inr k) zw (off y l).1 (off y l).2 (off y k).1 (off y k).2
    (.inr (prv l)) (.inr l) (.inr (prv k)) (.inr k) nl (Or.inr hdl.symm) (Or.inl htl.symm)
    nk (Or.inr hdk.symm) (Or.inl htk.symm)
  have e1 : epsIn (eight hm hn) (.inr (prv l)) (.inr l) = 1 := by simp [epsIn, hdl]
  have e2 : epsOut (eight hm hn) (.inr l) (.inr l) = 1 := by simp [epsOut, htl]
  have e3 : epsIn (eight hm hn) (.inr (prv k)) (.inr k) = 1 := by simp [epsIn, hdk]
  have e4 : epsOut (eight hm hn) (.inr k) (.inr k) = 1 := by simp [epsOut, htk]
  rw [e1, e2, e3, e4] at h1
  rw [h1, omg_legEnd_in P y hy l hl, omg_legEnd_out P y hy l hl, omg_legEnd_in P y hy k hk,
    omg_legEnd_out P y hy k hk]
  clear h1
  have i1 : (eight hm hn).Indep (.inr (prv l)) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  have i2 : (eight hm hn).Indep (.inr l) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  have i3 : (eight hm hn).Indep (.inr (prv k)) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  have i4 : (eight hm hn).Indep (.inr k) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  rcases P.sgn_unit _ _ i1 with a | a <;> rcases P.sgn_unit _ _ i2 with b | b <;>
    rcases P.sgn_unit _ _ i3 with c | c <;> rcases P.sgn_unit _ _ i4 with d | d <;>
    simp [a, b, c, d, omg_bet_otherSide] at hsl hsk hside ⊢

/-- **The odd transversal law on `N3H`**: every B-cycle instance of (K2) at a cut `A_y` off the hub
 with `l - k` odd holds on the table `N3H`. -/
theorem n3h_tvOdd : ∀ y l k : Fin 6, y.val ≠ 0 → (nxt y).val ≠ 0 → l.val ≠ 0 → k.val ≠ 0 →
    (l.val + k.val) % 2 = 1 →
    n3h_K2 (.inl y) (.inr l) (.inr k) (.inr (prv l)) (.inr l) (.inr (prv k)) (.inr k) := by
  decide

end ConwayThrackle.Gen.EightHub
