import ConwayThrackle.EightSameSide

set_option autoImplicit false

/-!
# The cup law at every pair of vertices of a cut cycle, and its parity along a B-cut

* **The cup law at every pair** (`cupLegs_arc`). Cut `C_m ∨ C_n` along `A_x` off the hub. For
  every two vertices `b_v ≠ b_w`, with no hypothesis on the signs of the cut, (K2) reads: the
  signed meetings of the legs of the cups at `b_v` and `b_w` are `[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]`
  (`arcTerm`), where `P₁, P₂` are the leg ends of the cup at `b_v` and `Q₁, Q₂` those at `b_w`.
  At a vertex where the cut keeps its sign the two leg ends lie on opposite sides.
* **Parity** (`cupArc_parity`). The double count `cupLegs_total` makes the sum of these right
  sides over the pairs `v < w` congruent modulo `2` to the number of independent pairs of edges
  of `C_n`.
* **The A-side in the gaps** (`cupGap_arc`, `cupGap_arcRank`). Through the swap of the cycles, on
  `C₁₀ ∨ C₁₀` with (K2) and the orders of `P10` on `A`: `ε · cupGap g v w = arc(s; v, w)` for every
  cut `B_s` off the hub and every `v ≠ w`, the kept vertices included. When the A-edges along
  `B_s` have ranks `ρ ≤ 9`, the leg ends sit on one circle (`left(A_a)` at `ρ a`, `right(A_a)` at
  `19 - ρ a`) and `arc` is read off the positions (`arcRank`).
* **The parity law of the A-side** (`arcRank_parity`). On the zigzag class, along every cut off
  the hub the chords of the ten cups of the A-cycle cross an odd number of times.
* **The path order fails it** (`pathRank_parity`, `pathOrder_parity_false`). Along the path order
  `A₀, A₉, A₁, …, A₈` the ten chords cross an even number of times, so no pattern of the zigzag
  class with (K2) has this order along a cut off the hub, whatever its gaps. At the gaps `g*` the
  failing instance is the kept pair `(3, 5)` (`gapStar_three_five`, `pathRank_three_five`).

decide sites: `pathRank_le`, `pathRank_parity`, `pathRank_three_five` (the fixed path order and
the fixed sign table), `gapStar_three_five` (the fixed gap vector and `P10`), and the residue of
`35` modulo `2`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

section Arc

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The right side of (K2) at the vertices `b_v`, `b_w`, cut along `A_x`: the leg ends of the cup
at `b_w` against the arc between the leg ends of the cup at `b_v`. -/
def arcTerm (P : Pattern (eight hm hn)) (x : Fin m) (v w : Fin n) : ℤ :=
  (if between P (.inl x) (sideEnd (decide (P.sgn (.inr (prv w)) (.inl x) ≠ 1)) (.inr (prv w)))
      (sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)))
      (sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v)) then 1 else 0) -
    (if between P (.inl x) (sideEnd (decide (P.sgn (.inr w) (.inl x) = 1)) (.inr w))
      (sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)))
      (sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v)) then 1 else 0)

end Arc

/-- **The cup law at every pair of vertices.** Under (K2), for a cut `A_x` off the hub and any
two vertices `b_v ≠ b_w`, the signed meetings of the legs of the two cups are `arcTerm`. -/
theorem cupLegs_arc (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x) (v w : Fin n) (hvw : v ≠ w) :
    cupLegs P x v w = arcTerm P x v w := by
  have hz := off_tl (hm := hm) (hn := hn) x hx v
  have hz' := off_tl (hm := hm) (hn := hn) x hx w
  have hzw : (eight hm hn).tl (.inr v) ≠ (eight hm hn).tl (.inr w) := by
    change vB _ v ≠ vB _ w
    exact fun h => hvw (vB_injective _ h)
  have nv : (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠ .inr v := fun h =>
    prv_ne_self (by omega) v (Sum.inr.inj h)
  have nw : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr w := fun h =>
    prv_ne_self (by omega) w (Sum.inr.inj h)
  have incp : (eight hm hn).Incident (.inr (prv v)) ((eight hm hn).tl (.inr v)) :=
    Or.inr (hd_prv_eq_tl v).symm
  have incv : (eight hm hn).Incident (.inr v) ((eight hm hn).tl (.inr v)) := Or.inl rfl
  have incp' : (eight hm hn).Incident (.inr (prv w)) ((eight hm hn).tl (.inr w)) :=
    Or.inr (hd_prv_eq_tl w).symm
  have incw : (eight hm hn).Incident (.inr w) ((eight hm hn).tl (.inr w)) := Or.inl rfl
  have k := hK (.inl x) _ _ hzw hz.1 hz.2 hz'.1 hz'.2 (.inr (prv v)) (.inr v)
    (.inr (prv w)) (.inr w) nv incp incv nw incp' incw
  rw [epsIn_prvV v, epsOut_vtxV v, epsIn_prvV w, epsOut_vtxV w,
    legEnd_headV P x hx v, legEnd_tailV P x hx v, legEnd_headV P x hx w,
    legEnd_tailV P x hx w] at k
  unfold term at k
  simp only [meetsLeg_headV P x hx v, meetsLeg_tailV P x hx v, meetsLeg_headV P x hx w,
    meetsLeg_tailV P x hx w, one_mul] at k
  unfold cupLegs arcTerm
  exact k

/-- **The parity of the cup law.** Under (K2), along a cut `A_x` off the hub, the right sides of
the cup law over the pairs `v < w` sum modulo `2` to the number of independent pairs of edges of
`C_n`. -/
theorem cupArc_parity (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x) :
    ((∑ v : Fin n, ∑ w : Fin n, if v < w then arcTerm P x v w else 0 : ℤ) : ZMod 2) =
      ((∑ a : Fin n, ∑ b : Fin n,
        if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0 : ℤ) : ZMod 2) := by
  have e1 : (∑ v : Fin n, ∑ w : Fin n, if v < w then arcTerm P x v w else 0) =
      ∑ v : Fin n, ∑ w : Fin n, if v < w then cupLegs P x v w else 0 := by
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    by_cases h : v < w
    · rw [if_pos h, if_pos h, cupLegs_arc hm hn P hK x hx v w (ne_of_lt h)]
    · rw [if_neg h, if_neg h]
  have e3 : (∑ a : Fin n, ∑ b : Fin n,
        if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
          (1 : ℤ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0 := by
    refine pair_swap_sum _ _ (fun a b => ?_)
    by_cases h : RankParity.Indep a b
    · have h' : (eight hm hn).Indep (.inr a) (.inr b) := (indep_rr a b).mpr h
      have hs : (eight hm hn).Indep (.inr b) (.inr a) := Gen.indep_comm.mp h'
      have hr : RankParity.Indep b a := (indep_rr b a).mp hs
      have hne := cupOf_ne P x a b h'
      have hab : a ≠ b := h.1
      rcases lt_or_gt_of_ne hne with c | c <;> rcases lt_or_gt_of_ne hab with d | d <;>
        simp [h, h', hs, hr, c, d, _root_.lt_asymm c, _root_.lt_asymm d]
    · have h' : ¬ (eight hm hn).Indep (.inr a) (.inr b) := fun k => h ((indep_rr a b).mp k)
      have hs : ¬ (eight hm hn).Indep (.inr b) (.inr a) := fun k => h' (Gen.indep_comm.mp k)
      have hr : ¬ RankParity.Indep b a := fun k => hs ((indep_rr b a).mpr k)
      simp [h, h', hs, hr]
  rw [e1, cupLegs_total P x hx]
  calc ((∑ a : Fin n, ∑ b : Fin n,
        if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
          P.sgn (.inr a) (.inr b) else 0 : ℤ) : ZMod 2)
      = ((∑ a : Fin n, ∑ b : Fin n,
          if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
            (1 : ℤ) else 0 : ℤ) : ZMod 2) := by
        refine cast_sum2_congr _ _ (fun a b => ?_)
        split_ifs with h
        · exact zmod2_unit _ (P.sgn_unit _ _ h.1)
        · rfl
    _ = _ := by rw [e3]

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- The place of a leg end of `A_a` on the circle of leg ends along a cut with ranks `ρ`: the left
side at `ρ a`, the right side at `19 - ρ a`. -/
def lpos (ρ : Fin 10 → ℕ) (p : Bool) (a : Fin 10) : ℕ := if p then ρ a else 19 - ρ a

/-- `x` lies on the cyclic arc from `p` to `q`. -/
def cycB (x p q : ℕ) : Bool :=
  if decide (p < q) then decide (p < x) && decide (x < q) else decide (p < x) || decide (x < q)

/-- The order of leg ends of A-edges along a cut is the order of their places. -/
theorem prec_rank (Q : Pattern G₁₀) (r : Fin 10 ⊕ Fin 10) (ρ : Fin 10 → ℕ)
    (hρ : ∀ a b : Fin 10, Q.lt r (.inr a) (.inr b) = decide (ρ a < ρ b)) (h9 : ∀ a, ρ a ≤ 9)
    (p q : Bool) (a b : Fin 10) :
    prec Q r (sideEnd p (.inr a)) (sideEnd q (.inr b)) = decide (lpos ρ p a < lpos ρ q b) := by
  have ha := h9 a
  have hb := h9 b
  cases p <;> cases q <;> simp only [sideEnd, prec, block, lpos, hρ, Bool.false_eq_true,
    if_false, if_true]
  · exact decide_eq_decide.mpr (by omega)
  · exact (decide_eq_false (by omega)).symm
  · exact (decide_eq_true (by omega)).symm

/-- The arc indicator of leg ends of A-edges is the cyclic arc of their places. -/
theorem between_rank (Q : Pattern G₁₀) (r : Fin 10 ⊕ Fin 10) (ρ : Fin 10 → ℕ)
    (hρ : ∀ a b : Fin 10, Q.lt r (.inr a) (.inr b) = decide (ρ a < ρ b)) (h9 : ∀ a, ρ a ≤ 9)
    (p q t : Bool) (a b c : Fin 10) :
    between Q r (sideEnd p (.inr a)) (sideEnd q (.inr b)) (sideEnd t (.inr c)) =
      cycB (lpos ρ p a) (lpos ρ q b) (lpos ρ t c) := by
  unfold between cycB
  rw [prec_rank Q r ρ hρ h9 q t b c, prec_rank Q r ρ hρ h9 q p b a,
    prec_rank Q r ρ hρ h9 p t a c]

/-- The right side of the cup law read off the places of the leg ends, with cut signs `σ`. -/
def arcRank (ρ : Fin 10 → ℕ) (σ : Fin 10 → ℤ) (v w : Fin 10) : ℤ :=
  (if cycB (lpos ρ (decide (σ (prv w) ≠ 1)) (prv w)) (lpos ρ (decide (σ (prv v) ≠ 1)) (prv v))
      (lpos ρ (decide (σ v = 1)) v) then 1 else 0) -
    (if cycB (lpos ρ (decide (σ w = 1)) w) (lpos ρ (decide (σ (prv v) ≠ 1)) (prv v))
      (lpos ρ (decide (σ v = 1)) v) then 1 else 0)

/-- On the zigzag class, along a cut `B_s` off the hub whose A-edges have ranks `ρ ≤ 9`, the right
side of the cup law at `a_v`, `a_w` is `arcRank ρ (cutSgn s) v w`. -/
theorem arcTerm_rank (P : Pattern G₁₀) (hZ : ZigClass P) (s : Fin 10) (hs : ¬ AtHub s)
    (ρ : Fin 10 → ℕ) (hρ : ∀ a b : Fin 10, P.lt (.inr s) (.inl a) (.inl b) = decide (ρ a < ρ b))
    (h9 : ∀ a, ρ a ≤ 9) (v w : Fin 10) :
    arcTerm (swapPat P) s v w = arcRank ρ (cutSgn s) v w := by
  have hρ' : ∀ a b : Fin 10,
      (swapPat P).lt (.inl s) (.inr a) (.inr b) = decide (ρ a < ρ b) := fun a b => hρ a b
  unfold arcTerm arcRank
  rw [sgn_cut P hZ s (prv w) hs, sgn_cut P hZ s (prv v) hs, sgn_cut P hZ s v hs,
    sgn_cut P hZ s w hs, between_rank (swapPat P) (.inl s) ρ hρ' h9,
    between_rank (swapPat P) (.inl s) ρ hρ' h9]

/-- **The A-side cup law in the gaps, at every pair of vertices.** On a pattern with (K2) and the
orders of `P10` on `A` there is one sign `ε = ±1` with `ε · cupGap g v w = arc(s; v, w)` for every
cut `B_s` off the hub and every `v ≠ w`, the vertices where the cut keeps its sign included. -/
theorem cupGap_arc (P : Pattern G₁₀) (hK : CondK2 P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s : Fin 10, ¬ AtHub s → ∀ v w : Fin 10, v ≠ w →
      ε * cupGap (fun a => gapA P a s) v w = arcTerm (swapPat P) s v w := by
  obtain ⟨ε, hε1, hε⟩ := signsA_ten P hK hl
  refine ⟨ε, hε1, fun s hs v w h => ?_⟩
  rw [← cupLegs_gap P hl ε hε s hs v w]
  exact cupLegs_arc (by norm_num) (by norm_num) (swapPat P) (condK2_swapPat P hK) s hs v w h

/-- **The A-side cup law in the gaps and the ranks.** -/
theorem cupGap_arcRank (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s : Fin 10, ¬ AtHub s → ∀ ρ : Fin 10 → ℕ,
      (∀ a b : Fin 10, P.lt (.inr s) (.inl a) (.inl b) = decide (ρ a < ρ b)) →
      (∀ a, ρ a ≤ 9) → ∀ v w : Fin 10, v ≠ w →
      ε * cupGap (fun a => gapA P a s) v w = arcRank ρ (cutSgn s) v w := by
  obtain ⟨ε, hε1, hε⟩ := cupGap_arc P hK hl
  refine ⟨ε, hε1, fun s hs ρ hρ h9 v w h => ?_⟩
  rw [hε s hs v w h, arcTerm_rank P hZ s hs ρ hρ h9 v w]

/-- **The parity law of the A-side.** On the zigzag class with (K2), along every cut `B_s` off the
hub whose A-edges have ranks `ρ ≤ 9`, the right sides of the cup law over the pairs `v < w` sum to
an odd number: the chords of the ten cups of the A-cycle cross an odd number of times. -/
theorem arcRank_parity (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P) (s : Fin 10)
    (hs : ¬ AtHub s) (ρ : Fin 10 → ℕ)
    (hρ : ∀ a b : Fin 10, P.lt (.inr s) (.inl a) (.inl b) = decide (ρ a < ρ b))
    (h9 : ∀ a, ρ a ≤ 9) :
    ((∑ v : Fin 10, ∑ w : Fin 10, if v < w then arcRank ρ (cutSgn s) v w else 0 : ℤ) :
      ZMod 2) = 1 := by
  have k := cupArc_parity (by norm_num) (by norm_num) (swapPat P) (condK2_swapPat P hK) s hs
  have e : (∑ v : Fin 10, ∑ w : Fin 10, if v < w then arcTerm (swapPat P) s v w else 0) =
      ∑ v : Fin 10, ∑ w : Fin 10, if v < w then arcRank ρ (cutSgn s) v w else 0 :=
    Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => by
      rw [arcTerm_rank P hZ s hs ρ hρ h9 v w]))
  rw [e, indepPairs_ten] at k
  rw [k]
  decide

/-- The path order has places at most `9` (the fixed path order). -/
theorem pathRank_le : ∀ s a : Fin 10, pathRankAt s a ≤ 9 := by
  unfold pathRankAt pathRank
  decide

/-- Along the path order the ten chords cross an even number of times (the fixed path order and
the fixed sign table, evaluated by `decide`). -/
theorem pathRank_parity : ∀ s : Fin 10, ¬ AtHub s →
    ((∑ v : Fin 10, ∑ w : Fin 10,
      if v < w then arcRank (pathRankAt s) (cutSgn s) v w else 0 : ℤ) : ZMod 2) = 0 := by
  unfold arcRank cycB lpos pathRankAt pathRank cutSgn zigHubSgn zigSgn
  decide +kernel

/-- **The path order is excluded by the parity law**: no pattern of the zigzag class with (K2)
orders the A-edges along a cut off the hub by the path order, whatever its gaps. -/
theorem pathOrder_parity_false (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P) (s : Fin 10)
    (hs : ¬ AtHub s)
    (hρ : ∀ a b : Fin 10,
      P.lt (.inr s) (.inl a) (.inl b) = decide (pathRankAt s a < pathRankAt s b)) : False := by
  have k := arcRank_parity P hK hZ s hs (pathRankAt s) hρ (pathRank_le s)
  rw [pathRank_parity s hs] at k
  exact absurd k (by decide)

/-- At `g*` the cups at `a₃` and `a₅` meet once, with sign `-1` (the fixed gap vector and `P10`). -/
theorem gapStar_three_five : cupGap gapStar 3 5 = -1 := by
  unfold cupGap gapStar rankTen
  decide +kernel

/-- Along the path order the arc of the cup at `a₃` separates neither leg end of the cup at `a₅`
(the fixed path order and the fixed sign table). -/
theorem pathRank_three_five : ∀ s : Fin 10, ¬ AtHub s →
    arcRank (pathRankAt s) (cutSgn s) 3 5 = 0 := by
  unfold arcRank cycB lpos pathRankAt pathRank cutSgn zigHubSgn zigSgn
  decide +kernel

/-- **At `g*` the path order fails at the kept pair `(3, 5)`.** -/
theorem pathOrder_gapStar_false (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hg : ∀ a : Fin 10, gapA P a 1 = gapStar a) (s : Fin 10) (hs : ¬ AtHub s)
    (hρ : ∀ a b : Fin 10,
      P.lt (.inr s) (.inl a) (.inl b) = decide (pathRankAt s a < pathRankAt s b)) : False := by
  obtain ⟨ε, hε1, hε⟩ := cupGap_arcRank P hK hZ hl
  have e := hε s hs (pathRankAt s) hρ (pathRank_le s) 3 5 (by decide)
  have g : (fun a => gapA P a s) = gapStar := funext fun a => (gapA_free P hB a s hs).trans (hg a)
  rw [g, gapStar_three_five, pathRank_three_five s hs] at e
  rcases hε1 with rfl | rfl <;> norm_num at e

end ConwayThrackle.Gen.EightHub
