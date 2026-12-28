import ConwayThrackle.EightHubCutChain

set_option autoImplicit false

/-!
# The rows of the hub cut and one table outside the run law

The place law `omg_place` at the cut `A_9` of `C_10 ∨ C_10` reads the vertex `b_l` and the vertex
`a_k`. Its place coefficients `1 - Π(k-1, 9)`, `Π(k, 9)` and the leg end of `A_j` at `a_k` do not
depend on `l`. On the alternating tables (`checkS`, `altO pos`):

* at a row `2 ≤ l ≤ 8` the two whole-edge terms of `A_j` carry one order bit with opposite signs and
  cancel (`hubCutRow_G_inner`); the leg ends of `B_{l-1}` and `B_l` lie on one side of `A_9`
  (`hubRow_legEnds`), and since the B-edges are one block along `A_9` the arc between them holds
  every leg end of `A_1, …, A_8` or none (`hubCutRow_bet_inner`): the instance reads `0 = 0`
  (`hubCutRow_inner_inst`);
* at the row `b_9` the edge `B_9` meets the cut at the hub and enters whole, and `B_8` is read in
  the reversed order: every whole-edge term is the negative of the one at `b_1` (`hubCutNine_G`),
  and the arc `(right B_8, cornerY B_9)` is the complement of the arc `(cornerY B_0, right B_1)`
  on the leg ends of `A_1, …, A_8` (`hubCutNine_bet`): the instance at `b_9` is the negative of
  the instance at `b_1` (`hubCutNine_inst_neg`).

So for every positions `pos` the instances of the hub cut `A_9` at the rows `b_2, …, b_9` add no
condition to those at `b_1`.

The positions `rotPos`: the places of the exchanged table with its last two places, those of `A_7`
and `A_8`, moved to just after the first, that of `A_1` (`rotPos_eq`). The alternating table
of `rotPos` meets the flip law, the cup parity and the hub cross laws of both cycles with the hub
and side bits of the exchanged table (`rotPos_family`). Along `B_1` exactly `A_2, …, A_6` come after
`A_9` (`rotPos_after`), so `A_8` comes before `A_9` and the run law `hubCut_run_no_carrier` does not
apply (`rotPos_not_run`), and `A_1` comes before `A_0` and `A_9` (`rotPos_not_mirror`).

decide sites: graph facts at the fixed size `10` (independence, incidence, `prv`, `nxt`), signs
`bitSgn` at fixed residues, and the one fixed table of the positions `rotPos`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv prv_val nxt_prv)

/-- Two signs of `A_j` against consecutive B-edges are opposite on the alternating sign table. -/
theorem bitSgn_checkS_step (j t : ℕ) (ht : 1 ≤ t) :
    -bitSgn (checkS j (t - 1)) + -bitSgn (checkS j t) = 0 := by
  unfold checkS bitSgn
  by_cases h : (j + (t - 1)) % 2 = 0
  · have h' : ¬ (j + t) % 2 = 0 := by omega
    rw [if_pos h, if_neg h']
    decide
  · have h' : (j + t) % 2 = 0 := by omega
    rw [if_neg h, if_pos h']
    decide

/-- The predecessor of an index off zero. -/
theorem prv_val_ten (l : Fin 10) (h : 1 ≤ l.val) : (prv l).val = l.val - 1 := by
  rw [prv_val, if_neg (by omega)]

section Ten

local notation "E₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- A B-edge off the hub shares no vertex with any A-edge. -/
theorem indep_offB (t : Fin 10) (h1 : 1 ≤ t.val) (h8 : t.val ≤ 8) (j : Fin 10) :
    (E₁₀).Indep (.inr t) (.inl j) :=
  (indep_rl _ _).mpr (fun h => by
    have := (atHub_iff t).mp h.2
    omega)

/-- The vertex `b_l`, `2 ≤ l ≤ 8`, is the head of `B_{l-1}` and the tail of `B_l` only. -/
theorem hubRow_graph : ∀ l : Fin 10, 2 ≤ l.val → l.val ≤ 8 →
    (E₁₀).hd (.inr (prv l)) = .inr l ∧ (E₁₀).tl (.inr (prv l)) ≠ .inr l ∧
      (E₁₀).tl (.inr l) = .inr l ∧ (E₁₀).hd (.inr l) ≠ .inr l := by
  decide

/-- **The whole-edge terms at an inner row of the hub cut vanish.** At the cut `A_9` and the
vertex `b_l`, `2 ≤ l ≤ 8`, the edges `B_{l-1}` and `B_l` read one order bit of `A_j` against `A_9`
with opposite signs. -/
theorem hubCutRow_G_inner (pos : ℕ → ℕ) (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (l : Fin 10) (hl2 : 2 ≤ l.val) (hl8 : l.val ≤ 8) (j : Fin 10) :
    omg_G P (.inl 9) (.inr l) (.inr (prv l)) (.inr l) (.inl j) = 0 := by
  obtain ⟨hd1, tl1, tl2, hd2⟩ := hubRow_graph l hl2 hl8
  have pv := prv_val_ten l (by omega)
  have ip : (E₁₀).Indep (.inr (prv l)) (.inl j) := indep_offB (prv l) (by omega) (by omega) j
  have il : (E₁₀).Indep (.inr l) (.inl j) := indep_offB l (by omega) hl8 j
  have ip9 : (E₁₀).Indep (.inr (prv l)) (.inl 9) := indep_offB (prv l) (by omega) (by omega) 9
  have il9 : (E₁₀).Indep (.inr l) (.inl 9) := indep_offB l (by omega) hl8 9
  have m1 : MeetsLeg P (.inl 9) (.inr (prv l)) (.inr l) (.inl j) ↔
      P.lt (.inr (prv l)) (.inl 9) (.inl j) = true := by
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd ip9 h
      · exact absurd h.symm tl1
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨hd1.symm, h⟩)
  have m2 : MeetsLeg P (.inl 9) (.inr l) (.inr l) (.inl j) ↔
      P.lt (.inr l) (.inl j) (.inl 9) = true := by
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd il9 h
      · exact h
      · exact absurd h.symm hd2
    · intro h
      exact Or.inr (Or.inl ⟨tl2.symm, h⟩)
  have o1 : P.lt (.inr (prv l)) (.inl 9) (.inl j) = altO pos (l.val - 1) 9 j.val := by
    have t := lt_alt pos P hO (prv l) 9 j ip9 ip
    rw [pv] at t
    exact t
  have o2 : P.lt (.inr l) (.inl j) (.inl 9) = altO pos l.val j.val 9 :=
    lt_alt pos P hO l j 9 il il9
  have e : altO pos (l.val - 1) 9 j.val = altO pos l.val j.val 9 := by
    unfold altO
    split_ifs <;> first | rfl | omega
  have s1 : P.sgn (.inr (prv l)) (.inl j) = -bitSgn (checkS j.val (l.val - 1)) := by
    have t := sgn_alt P hS j (prv l) (indep_comm.mp ip)
    rw [pv] at t
    rw [P.sgn_anti _ _ (indep_comm.mp ip)]
    exact congrArg Neg.neg t
  have s2 : P.sgn (.inr l) (.inl j) = -bitSgn (checkS j.val l.val) := by
    rw [P.sgn_anti _ _ (indep_comm.mp il)]
    exact congrArg Neg.neg (sgn_alt P hS j l (indep_comm.mp il))
  unfold omg_G
  rw [s1, s2]
  by_cases hc : altO pos l.val j.val 9 = true
  · rw [if_pos ⟨ip, m1.mpr (by rw [o1, e]; exact hc)⟩, if_pos ⟨il, m2.mpr (by rw [o2]; exact hc)⟩]
    exact bitSgn_checkS_step j.val l.val (by omega)
  · rw [if_neg (fun c => hc (by rw [← e, ← o1]; exact m1.mp c.2)),
      if_neg (fun c => hc (by rw [← o2]; exact m2.mp c.2))]
    simp

/-- **The leg ends of an inner row lie on one side.** At the cut `A_9` and the vertex `b_l`,
`2 ≤ l ≤ 8`, the leg ends of `B_{l-1}` and `B_l` are both on the left or both on the right. -/
theorem hubRow_legEnds (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (l : Fin 10) (hl2 : 2 ≤ l.val) (hl8 : l.val ≤ 8) :
    (legEnd P (.inl 9) (.inr (prv l)) (.inr l) = .left (.inr (prv l)) ∧
        legEnd P (.inl 9) (.inr l) (.inr l) = .left (.inr l)) ∨
      (legEnd P (.inl 9) (.inr (prv l)) (.inr l) = .right (.inr (prv l)) ∧
        legEnd P (.inl 9) (.inr l) (.inr l) = .right (.inr l)) := by
  obtain ⟨-, tl1, tl2, -⟩ := hubRow_graph l hl2 hl8
  have pv := prv_val_ten l (by omega)
  have ip9 : (E₁₀).Indep (.inr (prv l)) (.inl 9) := indep_offB (prv l) (by omega) (by omega) 9
  have il9 : (E₁₀).Indep (.inr l) (.inl 9) := indep_offB l (by omega) hl8 9
  have s1 : P.sgn (.inr (prv l)) (.inl 9) = -bitSgn (checkS 9 (l.val - 1)) := by
    have t := sgn_alt P hS 9 (prv l) (indep_comm.mp ip9)
    rw [pv] at t
    rw [P.sgn_anti _ _ (indep_comm.mp ip9)]
    exact congrArg Neg.neg t
  have s2 : P.sgn (.inr l) (.inl 9) = -bitSgn (checkS 9 l.val) := by
    rw [P.sgn_anti _ _ (indep_comm.mp il9)]
    exact congrArg Neg.neg (sgn_alt P hS 9 l (indep_comm.mp il9))
  have d1 : decide ((Sum.inr l : Fin 10 ⊕ Fin 10) = (E₁₀).tl (.inr (prv l))) = false :=
    decide_eq_false (fun h => tl1 h.symm)
  have d2 : decide ((Sum.inr l : Fin 10 ⊕ Fin 10) = (E₁₀).tl (.inr l)) = true :=
    decide_eq_true tl2.symm
  unfold legEnd
  rw [if_pos ip9, if_pos il9, d1, d2]
  by_cases hp : l.val % 2 = 0
  · have c1 : checkS 9 (l.val - 1) = 0 := by
      unfold checkS
      rw [if_pos (by omega)]
    have c2 : checkS 9 l.val = 1 := by
      unfold checkS
      rw [if_neg (by omega)]
    have h1 : P.sgn (.inr (prv l)) (.inl 9) = -1 := by
      rw [s1, c1]
      decide
    have h2 : P.sgn (.inr l) (.inl 9) = 1 := by
      rw [s2, c2]
      decide
    simp [h1, h2]
  · have c1 : checkS 9 (l.val - 1) = 1 := by
      unfold checkS
      rw [if_neg (by omega)]
    have c2 : checkS 9 l.val = 0 := by
      unfold checkS
      rw [if_pos (by omega)]
    have h1 : P.sgn (.inr (prv l)) (.inl 9) = 1 := by
      rw [s1, c1]
      decide
    have h2 : P.sgn (.inr l) (.inl 9) = -1 := by
      rw [s2, c2]
      decide
    simp [h1, h2]

/-- **The arc at an inner row of the hub cut is all or nothing.** At the cut `A_9` and the vertex
`b_l`, `2 ≤ l ≤ 8`, a leg end of `A_j`, `1 ≤ j ≤ 8`, lies in the arc of `B_{l-1}` and `B_l` exactly
when the leg end of `B_{l-1}` does not precede that of `B_l`: no A-edge crosses `A_9` inside the
block of B-edges. -/
theorem hubCutRow_bet_inner (P : Pattern E₁₀) (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (l : Fin 10) (hl2 : 2 ≤ l.val) (hl8 : l.val ≤ 8) (j : Fin 10) (hj1 : 1 ≤ j.val)
    (hj8 : j.val ≤ 8) (w : Fin 10 ⊕ Fin 10) :
    omg_bet P (.inl 9) (.inr l) w (.inr (prv l)) (.inr l) (.inl j) =
      if prec P (.inl 9) (legEnd P (.inl 9) (.inr (prv l)) (.inr l))
          (legEnd P (.inl 9) (.inr l) (.inr l)) = true then 0 else 1 := by
  have pv := prv_val_ten l (by omega)
  have ip9 : (E₁₀).Indep (.inr (prv l)) (.inl 9) := indep_offB (prv l) (by omega) (by omega) 9
  have il9 : (E₁₀).Indep (.inr l) (.inl 9) := indep_offB l (by omega) hl8 9
  unfold omg_bet
  rcases (show j.val = 8 ∨ j.val ≤ 7 by omega) with h8 | h7
  · have hj : j = 8 := Fin.ext h8
    subst hj
    have h1 : ¬ (E₁₀).Indep (.inl 8) (.inl 9) := by decide
    have h2 : ¬ (E₁₀).Incident (.inl 8) ((E₁₀).hd (.inl 9)) := by decide
    have e : legEnd P (.inl 9) (.inl 8) w = .cornerX (.inl 8) := by
      unfold legEnd
      rw [if_neg h1, if_neg h2]
    rw [e]
    rcases hubRow_legEnds P hS l hl2 hl8 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
      cases hq : P.lt (.inl 9) (.inr (prv l)) (.inr l) <;>
      cases hq' : P.lt (.inl 9) (.inr l) (.inr (prv l)) <;>
      simp [between, prec, block, hq, hq']
  · have hjx : (E₁₀).Indep (.inl 9) (.inl j) := indep_nine j hj1 h7
    have p1 : P.lt (.inl 9) (.inr (prv l)) (.inl j) = omg_Pi P 9 j :=
      omg_Pi_lt P hB (prv l) hjx (indep_comm.mp ip9)
    have p2 : P.lt (.inl 9) (.inr l) (.inl j) = omg_Pi P 9 j :=
      omg_Pi_lt P hB l hjx (indep_comm.mp il9)
    have r1 : P.lt (.inl 9) (.inl j) (.inr (prv l)) = !omg_Pi P 9 j := by
      rw [← p1]
      exact lt_flip P (indep_comm.mp ip9) hjx (by simp)
    have r2 : P.lt (.inl 9) (.inl j) (.inr l) = !omg_Pi P 9 j := by
      rw [← p2]
      exact lt_flip P (indep_comm.mp il9) hjx (by simp)
    have hX : legEnd P (.inl 9) (.inl j) w = .left (.inl j) ∨
        legEnd P (.inl 9) (.inl j) w = .right (.inl j) := by
      unfold legEnd
      rw [if_pos (indep_comm.mp hjx)]
      split_ifs <;> simp
    rcases hubRow_legEnds P hS l hl2 hl8 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
      rcases hX with h | h <;> rw [h] <;>
      cases hq : P.lt (.inl 9) (.inr (prv l)) (.inr l) <;>
      cases hq' : P.lt (.inl 9) (.inr l) (.inr (prv l)) <;>
      cases hπ : omg_Pi P 9 j <;>
      simp [between, prec, block, p1, p2, r1, r2, hq, hq', hπ]

/-- **An inner row of the hub cut reads nothing.** At the cut `A_9`, the vertex `b_l`,
`2 ≤ l ≤ 8`, and `a_k`, `2 ≤ k ≤ 8`, both whole-edge terms vanish for every place coefficients and
the two arc terms are equal: the place law reads `0 = 0`. -/
theorem hubCutRow_inner_inst (pos : ℕ → ℕ) (P : Pattern E₁₀) (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (l : Fin 10) (hl2 : 2 ≤ l.val) (hl8 : l.val ≤ 8) (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8)
    (c₁ c₂ : ℤ) :
    c₁ * omg_G P (.inl 9) (.inr l) (.inr (prv l)) (.inr l) (.inl ⟨k - 1, by omega⟩) +
        c₂ * omg_G P (.inl 9) (.inr l) (.inr (prv l)) (.inr l) (.inl ⟨k, by omega⟩) = 0 ∧
      omg_bet P (.inl 9) (.inr l) (.inl ⟨k, by omega⟩) (.inr (prv l)) (.inr l)
          (.inl ⟨k - 1, by omega⟩) -
        omg_bet P (.inl 9) (.inr l) (.inl ⟨k, by omega⟩) (.inr (prv l)) (.inr l)
          (.inl ⟨k, by omega⟩) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [hubCutRow_G_inner pos P hS hO l hl2 hl8, hubCutRow_G_inner pos P hS hO l hl2 hl8]
    ring
  · rw [hubCutRow_bet_inner P hB hS l hl2 hl8 ⟨k - 1, by omega⟩ (show 1 ≤ k - 1 by omega)
        (show k - 1 ≤ 8 by omega),
      hubCutRow_bet_inner P hB hS l hl2 hl8 ⟨k, by omega⟩ (show 1 ≤ k by omega) hk8]
    exact sub_self _

/-- **The whole-edge terms at the row `b_9` are the negatives of those at `b_1`.** At the cut `A_9`
the edge `B_9` meets the cut at the hub and enters whole, and `B_8` reads `A_j` against `A_9` in
the reversed order of `B_1`. -/
theorem hubCutNine_G (pos : ℕ → ℕ) (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (j : Fin 10) (hj1 : 1 ≤ j.val) (hj8 : j.val ≤ 8) :
    omg_G P (.inl 9) (.inr 9) (.inr 8) (.inr 9) (.inl j) =
      -omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl j) := by
  rw [hubCutG_alt pos P hS hO j (by omega) (by omega)]
  have hj : ¬ AtHub j := by
    rw [atHub_iff]
    omega
  have i8 : (E₁₀).Indep (.inr 8) (.inl j) := indep_offB 8 (by decide) (by decide) j
  have i9 : (E₁₀).Indep (.inr 9) (.inl j) := (indep_rl _ _).mpr (fun h => hj h.1)
  have i89 : (E₁₀).Indep (.inr 8) (.inl 9) := by decide
  have n99 : ¬ (E₁₀).Indep (.inr 9) (.inl 9) := by decide
  have t8 : (E₁₀).tl (.inr 8) ≠ .inr 9 := by decide
  have h8 : (E₁₀).hd (.inr 8) = .inr 9 := by decide
  have m8 : MeetsLeg P (.inl 9) (.inr 8) (.inr 9) (.inl j) ↔
      P.lt (.inr 8) (.inl 9) (.inl j) = true := by
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd i89 h
      · exact absurd h.symm t8
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨h8.symm, h⟩)
  have o8 : P.lt (.inr 8) (.inl 9) (.inl j) = altO pos 1 j.val 9 := by
    have t := lt_alt pos P hO 8 9 j i89 i8
    have u : altO pos (8 : Fin 10).val (9 : Fin 10).val j.val = altO pos 1 j.val 9 := by
      unfold altO
      rfl
    exact t.trans u
  have c8 : checkS j.val 8 = checkS j.val 0 := by
    unfold checkS
    by_cases h : (j.val + 0) % 2 = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have c9 : checkS j.val 9 = checkS j.val 1 := by
    unfold checkS
    by_cases h : (j.val + 1) % 2 = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have s8 : P.sgn (.inr 8) (.inl j) = -bitSgn (checkS j.val 0) := by
    have t := sgn_alt P hS j 8 (indep_comm.mp i8)
    rw [P.sgn_anti _ _ (indep_comm.mp i8), ← c8]
    exact congrArg Neg.neg t
  have s9 : P.sgn (.inr 9) (.inl j) = -bitSgn (checkS j.val 1) := by
    have t := sgn_alt P hS j 9 (indep_comm.mp i9)
    rw [P.sgn_anti _ _ (indep_comm.mp i9), ← c9]
    exact congrArg Neg.neg t
  have pair := bitSgn_checkS_pair j.val
  unfold omg_G
  rw [if_pos (show (E₁₀).Indep (.inr 9) (.inl j) ∧
    MeetsLeg P (.inl 9) (.inr 9) (.inr 9) (.inl j) from ⟨i9, Or.inl n99⟩), s9]
  by_cases hc : altO pos 1 j.val 9 = true
  · rw [if_pos (show (E₁₀).Indep (.inr 8) (.inl j) ∧
      MeetsLeg P (.inl 9) (.inr 8) (.inr 9) (.inl j) from ⟨i8, m8.mpr (by rw [o8]; exact hc)⟩),
      s8, if_pos hc]
    linarith
  · rw [if_neg (show ¬ ((E₁₀).Indep (.inr 8) (.inl j) ∧
      MeetsLeg P (.inl 9) (.inr 8) (.inr 9) (.inl j)) from
        fun c => hc (by rw [← o8]; exact m8.mp c.2)), if_neg hc]
    linarith

/-- **The arc at the row `b_9` is the complement of the arc at `b_1`** on the leg ends of
`A_1, …, A_8`: left ends and the corner end of `A_8` lie in `(right B_8, cornerY B_9)` and not in
`(cornerY B_0, right B_1)`, and a right end of `A_j` lies in the first iff `A_j <_{A_9} B_8` and in
the second iff `B_1 <_{A_9} A_j`; along `A_9` the edges `B_1` and `B_8` lie on one side of `A_j`. -/
theorem hubCutNine_bet (P : Pattern E₁₀) (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (j : Fin 10) (hj1 : 1 ≤ j.val) (hj8 : j.val ≤ 8) (w : Fin 10 ⊕ Fin 10) :
    omg_bet P (.inl 9) (.inr 9) w (.inr 8) (.inr 9) (.inl j) =
      1 - omg_bet P (.inl 9) (.inr 1) w (.inr 0) (.inr 1) (.inl j) := by
  have e8 : legEnd P (.inl 9) (.inr 8) (.inr 9) = .right (.inr 8) := by
    have i : (E₁₀).Indep (.inr 8) (.inl 9) := by decide
    have s : P.sgn (.inr 8) (.inl 9) = 1 := by
      have t := sgn_alt P hS 9 8 (indep_comm.mp i)
      rw [P.sgn_anti _ _ (indep_comm.mp i), t]
      decide
    have c : ¬ (decide ((Sum.inr 9 : Fin 10 ⊕ Fin 10) = (E₁₀).tl (Sum.inr 8)) =
        decide ((1 : ℤ) = 1)) := by decide
    unfold legEnd
    rw [if_pos i, s, if_neg c]
  have e9 : legEnd P (.inl 9) (.inr 9) (.inr 9) = .cornerY (.inr 9) := by
    have h1 : ¬ (E₁₀).Indep (.inr 9) (.inl 9) := by decide
    have h2 : (E₁₀).Incident (.inr 9) ((E₁₀).hd (.inl 9)) := by decide
    unfold legEnd
    rw [if_neg h1, if_pos h2]
  unfold omg_bet
  rw [e8, e9, hubCut_legEnd_zero P, hubCut_legEnd_one P hS]
  rcases (show j.val = 8 ∨ j.val ≤ 7 by omega) with h8 | h7
  · have hj : j = 8 := Fin.ext h8
    subst hj
    have h1 : ¬ (E₁₀).Indep (.inl 8) (.inl 9) := by decide
    have h2 : ¬ (E₁₀).Incident (.inl 8) ((E₁₀).hd (.inl 9)) := by decide
    have e : legEnd P (.inl 9) (.inl 8) w = .cornerX (.inl 8) := by
      unfold legEnd
      rw [if_neg h1, if_neg h2]
    rw [e]
    simp [between, prec, block]
  · have hjx : (E₁₀).Indep (.inl 9) (.inl j) := indep_nine j hj1 h7
    have p1 : P.lt (.inl 9) (.inr 1) (.inl j) = omg_Pi P 9 j :=
      omg_Pi_lt P hB 1 hjx (by decide)
    have p8 : P.lt (.inl 9) (.inr 8) (.inl j) = omg_Pi P 9 j :=
      omg_Pi_lt P hB 8 hjx (by decide)
    have r8 : P.lt (.inl 9) (.inl j) (.inr 8) = !omg_Pi P 9 j := by
      rw [← p8]
      exact lt_flip P (by decide) hjx (by simp)
    have hX : legEnd P (.inl 9) (.inl j) w = .left (.inl j) ∨
        legEnd P (.inl 9) (.inl j) w = .right (.inl j) := by
      unfold legEnd
      rw [if_pos (indep_comm.mp hjx)]
      split_ifs <;> simp
    rcases hX with h | h <;> rw [h] <;> cases hπ : omg_Pi P 9 j <;>
      simp [between, prec, block, p1, r8, hπ]

/-- **The place law at the row `b_9` is the negative of the place law at `b_1`.** At the cut `A_9`
and `a_k`, `2 ≤ k ≤ 8`, for every place coefficients `c₁, c₂` (those of `omg_place` do not depend
on the row), both sides of the instance at `b_9` are the negatives of those at `b_1`. -/
theorem hubCutNine_inst_neg (pos : ℕ → ℕ) (P : Pattern E₁₀) (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (c₁ c₂ : ℤ) :
    c₁ * omg_G P (.inl 9) (.inr 9) (.inr 8) (.inr 9) (.inl ⟨k - 1, by omega⟩) +
        c₂ * omg_G P (.inl 9) (.inr 9) (.inr 8) (.inr 9) (.inl ⟨k, by omega⟩) =
      -(c₁ * omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl ⟨k - 1, by omega⟩) +
        c₂ * omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl ⟨k, by omega⟩)) ∧
    omg_bet P (.inl 9) (.inr 9) (.inl ⟨k, by omega⟩) (.inr 8) (.inr 9) (.inl ⟨k - 1, by omega⟩) -
        omg_bet P (.inl 9) (.inr 9) (.inl ⟨k, by omega⟩) (.inr 8) (.inr 9) (.inl ⟨k, by omega⟩) =
      -(omg_bet P (.inl 9) (.inr 1) (.inl ⟨k, by omega⟩) (.inr 0) (.inr 1)
          (.inl ⟨k - 1, by omega⟩) -
        omg_bet P (.inl 9) (.inr 1) (.inl ⟨k, by omega⟩) (.inr 0) (.inr 1)
          (.inl ⟨k, by omega⟩)) := by
  refine ⟨?_, ?_⟩
  · rw [hubCutNine_G pos P hS hO ⟨k - 1, by omega⟩ (show 1 ≤ k - 1 by omega)
        (show k - 1 ≤ 8 by omega),
      hubCutNine_G pos P hS hO ⟨k, by omega⟩ (show 1 ≤ k by omega) hk8]
    ring
  · rw [hubCutNine_bet P hB hS ⟨k - 1, by omega⟩ (show 1 ≤ k - 1 by omega)
        (show k - 1 ≤ 8 by omega),
      hubCutNine_bet P hB hS ⟨k, by omega⟩ (show 1 ≤ k by omega) hk8]
    ring

end Ten

/-! ## One table of the alternating family outside the run law -/

/-- **The rotated positions**: the places of the exchanged table with its last two places, those
of `A_7` and `A_8`, moved to just after the first, that of `A_1`. Along `B_1` the A-edges come in
the order `A_1, A_7, A_8, A_0, A_9, A_2, A_4, A_3, A_5, A_6`. -/
def rotPos (b : ℕ) : ℕ :=
  if b = 1 then 0 else if b = 7 then 1 else if b = 8 then 2 else if b = 0 then 3 else
    if b = 9 then 4 else if b = 2 then 5 else if b = 4 then 6 else if b = 3 then 7 else b + 3

/-- The rotated positions are the places of the exchanged table with the places `8, 9` moved to
`1, 2` and the places `1, …, 7` to `3, …, 9` (decide on the ten indices of the one table). -/
theorem rotPos_eq : ∀ b < 10, rotPos b =
    if tablePos (transThreeFour b) = 0 then 0 else
      if 8 ≤ tablePos (transThreeFour b) then tablePos (transThreeFour b) - 7 else
        tablePos (transThreeFour b) + 2 := by
  unfold rotPos tablePos transThreeFour
  decide

/-- The reversed order of a strict total order is a strict total order. -/
theorem strictOrderOn_swap {k : ℕ} {r : ℕ → ℕ → Bool} (h : StrictOrderOn k r) :
    StrictOrderOn k (fun a b => r b a) :=
  ⟨h.1, fun a ha b hb c hc h1 h2 => h.2.1 c hc b hb a ha h2 h1,
    fun a ha b hb hab => (h.2.2 a ha b hb hab).symm⟩

/-- The alternating orders of the rotated positions are strict total orders. -/
theorem altO_rotPos_order (d : ℕ) : StrictOrderOn 10 (altO rotPos d) := by
  have h := strictOrderOn_of_pos 10 rotPos (by unfold rotPos; decide)
  by_cases hd : d % 2 = 1
  · have e : altO rotPos d = fun a b => decide (rotPos a < rotPos b) := by
      funext a b
      simp [altO, hd]
    rw [e]
    exact h
  · have e : altO rotPos d = fun a b => decide (rotPos b < rotPos a) := by
      funext a b
      simp [altO, hd]
    rw [e]
    exact strictOrderOn_swap h

/-- **The rotated table meets `TwoCutLaws`** with side bit `1` at every cut (decide on this one
object for the rank shifts). -/
theorem twoCutLaws_rotPos :
    TwoCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) (altO rotPos) (altO rotPos) := by
  unfold TwoCutLaws
  refine ⟨⟨fun d _ _ _ => altO_rotPos_order d, fun s _ _ _ => altO_rotPos_order s⟩,
    fun x _ _ _ => cutLaws_one _ _ _ (fun d => ?_), fun s _ _ _ => cutLaws_one _ _ _ (fun d => ?_),
    ?_, ?_⟩
  · rw [checkS_cast, checkS_cast]
    push_cast
    ring
  · rw [checkS_cast, checkS_cast]
    push_cast
    ring
  · unfold altO rotPos checkS
    decide
  · unfold altO rotPos checkS
    decide

/-- **The hub cup law on the rotated table** (decide on this one object). -/
theorem hubCupLaw_rotPos : HubCupLaw 10 10 checkS (altO rotPos) hubCheckBeta0 hubCheckBeta1 := by
  unfold HubCupLaw hubPot checkS altO rotPos hubCheckBeta0 hubCheckBeta1
  decide

/-- **The edge sum along the B-edges on the rotated table** (decide on this one object). -/
theorem edgeSumTab_rotPos : EdgeSumTab 10 10 checkS (altO rotPos) := by
  intro x hx1 hx2 l hl1 hl2
  have hx : x ≤ 8 := by omega
  have hl : l ≤ 8 := by omega
  unfold checkS altO rotPos bitSgn
  interval_cases x <;> interval_cases l <;> decide

/-- **The edge sum along the A-edges on the rotated table** (decide on this one object). -/
theorem edgeSumTab_rotPos_swap : EdgeSumTab 10 10 (fun a b => 1 + checkS b a) (altO rotPos) := by
  intro x hx1 hx2 l hl1 hl2
  have hx : x ≤ 8 := by omega
  have hl : l ≤ 8 := by omega
  unfold checkS altO rotPos bitSgn
  interval_cases x <;> interval_cases l <;> decide

/-- **The hub cross law of the B-cycle on the rotated table** with the hub data of the exchanged
table (decide on this one object). -/
theorem hubCrossTab_rotPos :
    HubCrossTab 10 10 checkS (fun _ => 0) (fun _ => 0) (fun _ => 1) (altO rotPos) (altO rotPos)
      hubCheckBeta0 hubCheckBeta1 hubCheckAfter (hubCheckSgn 1) := by
  refine ⟨fun t u => ?_, fun u h1 h2 => ?_, fun x hx2 hx3 v hv1 hv2 _ => ?_⟩
  · unfold hubCheckSgn
    split_ifs <;> simp
  · have hu : u ≤ 7 := by omega
    unfold hubCheckAfter
    interval_cases u <;> decide
  · have hx : x ≤ 7 := by omega
    have hv : v ≤ 9 := by omega
    unfold rowPairTab legPairTab cupArcTab hubCheckBeta0 hubCheckBeta1 hubCheckAfter hubCheckSgn
      checkS altO rotPos bitSgn
    interval_cases x <;> interval_cases v <;> decide

/-- **The hub cross law of the A-cycle on the rotated table** with the hub data of the exchanged
table (decide on this one object). -/
theorem hubCrossTab_rotPos_swap :
    HubCrossTab 10 10 (fun a b => 1 + checkS b a) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (altO rotPos) (altO rotPos) hubCheckBeta0 hubCheckBeta1 hubCheckAfter (hubCheckSgn (-1)) := by
  refine ⟨fun t u => ?_, fun u h1 h2 => ?_, fun x hx2 hx3 v hv1 hv2 _ => ?_⟩
  · unfold hubCheckSgn
    split_ifs <;> simp
  · have hu : u ≤ 7 := by omega
    unfold hubCheckAfter
    interval_cases u <;> decide
  · have hx : x ≤ 7 := by omega
    have hv : v ≤ 9 := by omega
    unfold rowPairTab legPairTab cupArcTab hubCheckBeta0 hubCheckBeta1 hubCheckAfter hubCheckSgn
      checkS altO rotPos bitSgn
    interval_cases x <;> interval_cases v <;> decide

/-- **The cup parity of the B-cycle on the rotated table** (decide on this one object). -/
theorem cupTab_rotPos : CupTab 10 10 checkS (altO rotPos) := by
  intro x hx1 hx2
  rw [indepPairs_ten]
  have hx : x ≤ 8 := by omega
  unfold cupTabRhs tabHeadEnd tabTailEnd prvN altO rotPos checkS
  interval_cases x <;> decide

/-- **The cup parity of the A-cycle on the rotated table** (decide on this one object). -/
theorem cupTab_rotPos_swap : CupTab 10 10 (fun a b => 1 + checkS b a) (altO rotPos) := by
  intro x hx1 hx2
  rw [indepPairs_ten]
  have hx : x ≤ 8 := by omega
  unfold cupTabRhs tabHeadEnd tabTailEnd prvN altO rotPos checkS
  interval_cases x <;> decide

/-- **The flip law along the B-edges on the rotated table** with the place bits `transPi` (decide
on this one object). -/
theorem flipEqs_rotPos : FlipEqs 10 10 checkS (altO rotPos) transPi := by
  intro x hx1 hx2 l hl1 hl2 hs
  have hx : x ≤ 8 := by omega
  revert hs
  unfold flipG tabIndep transPi prvN checkS altO rotPos bitSgn
  interval_cases x <;> interval_cases l <;> decide

/-- **The flip law along the A-edges on the rotated table** with the place bits `transPi` (decide
on this one object). -/
theorem flipEqs_rotPos_swap : FlipEqs 10 10 (fun a b => 1 + checkS b a) (altO rotPos) transPi := by
  intro x hx1 hx2 l hl1 hl2 hs
  have hx : x ≤ 8 := by omega
  revert hs
  unfold flipG tabIndep transPi prvN checkS altO rotPos bitSgn
  interval_cases x <;> interval_cases l <;> decide

/-- **The rotated table lies in the alternating family**: it meets the flip law, the cup parity
and the hub cross laws of both cycles, with the hub and side bits of the exchanged table. -/
theorem rotPos_family :
    FlipTabs 10 10 checkS (altO rotPos) (altO rotPos) ∧
      CupTabs 10 10 checkS (altO rotPos) (altO rotPos) ∧
      HubCrossCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1)
        (fun _ => 0) (fun _ => 0) (altO rotPos) (altO rotPos) hubCheckBeta0 hubCheckBeta1 :=
  ⟨⟨⟨transPi, flipEqs_rotPos⟩, ⟨transPi, flipEqs_rotPos_swap⟩⟩,
    ⟨cupTab_rotPos, cupTab_rotPos_swap⟩,
    ⟨⟨⟨twoCutLaws_rotPos, hubSideBits_hubCheck, hubCupLaw_rotPos⟩, edgeSumTab_rotPos,
      edgeSumTab_rotPos_swap⟩, ⟨_, _, hubCrossTab_rotPos⟩, ⟨_, _, _, _, hubCrossTab_rotPos_swap⟩⟩⟩

/-- Along `B_1` on the rotated table exactly `A_2, …, A_6` among `A_1, …, A_8` come after `A_9`,
and the same edges come after `A_0` (decide on this one object). -/
theorem rotPos_after : ∀ j, 1 ≤ j → j ≤ 8 →
    (rotPos 9 < rotPos j ↔ 2 ≤ j ∧ j ≤ 6) ∧ (rotPos 0 < rotPos j ↔ 2 ≤ j ∧ j ≤ 6) := by
  unfold rotPos
  decide

/-- **The run law does not reach the rotated table**: along `B_1` the edge `A_8` comes before
`A_9`, so no even `a`, `2 ≤ a ≤ 8`, has `A_a, …, A_8` after `A_9`. -/
theorem rotPos_not_run :
    ¬ ∃ a, 2 ≤ a ∧ a ≤ 8 ∧ a % 2 = 0 ∧ rotPos (a - 1) < rotPos 9 ∧
      ∀ j, a ≤ j → j ≤ 8 → rotPos 9 < rotPos j := by
  rintro ⟨a, -, ha8, -, -, hr⟩
  have h := hr 8 ha8 le_rfl
  revert h
  unfold rotPos
  decide

/-- Along `B_1` on the rotated table the edge `A_1` comes before `A_0` and `A_9`: the run of
A-edges after `A_0` does not start at `A_1`. -/
theorem rotPos_not_mirror : rotPos 1 < rotPos 0 ∧ rotPos 1 < rotPos 9 := by
  unfold rotPos
  decide

end ConwayThrackle.Gen.EightHub
