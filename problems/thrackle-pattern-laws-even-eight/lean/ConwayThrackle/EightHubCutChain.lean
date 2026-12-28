import ConwayThrackle.EightFlipTable

set_option autoImplicit false

/-!
# The hub cut chain on the alternating tables

The place law `omg_place` (module `EightOmegaPlace`) holds at every cut, also at an edge of the
hub. At the cut `A_9` of `C_10 ∨ C_10` and the vertex `b_1` the edge `B_0` meets the cut at the
hub, so its leg end is the corner `cornerY B_0`; the edge `B_1` ends on the right side when
`sgn(B_1, A_9) = -1`. The arc between these two leg ends holds a side end of `A_j` only when it is a
right end and `B_1 <_{A_9} A_j`, that is when the place bit `Π(9, j)` is `1`; it never holds the
corner end of `A_8`.

The alternating tables: the sign of `A_a` against `B_b` has the bit `a + b` (`checkS`), and along
`B_s` the A-edges come in the order of positions `pos` for odd `s` and in the reverse order for
even `s` (`altO`). The exchanged table of `EightFlipTable` is the member with the positions
`tablePos ∘ transThreeFour` (`transO_eq_altO`).

* `flipEqs_congr_indep`: the flip law transfers between tables equal on the independent pairs.
* `tabPi_nine_alt`: on every alternating table the flip law pins `Π(9, x) = 0` for every `A_x`,
  `2 ≤ x ≤ 7`, that comes after `A_9` along `B_1`.
* `hubCutG_alt`, `hubCut_bet_zero`, `hubCut_bet_corner`: the whole-edge terms and the arc at the
  cut `A_9` and the vertex `b_1`.
* `hubCut_inner`, `hubCut_first`: one instance of `omg_place` at the cut `A_9`, the vertex `b_1`
  and `a_k`, with `A_{k-1}` after `A_9` along `B_1`, or before it.
* `hubCut_run_no_carrier`: for every positions `pos` and every even `a`, `2 ≤ a ≤ 8`, with `A_{a-1}`
  before `A_9` and `A_a, …, A_8` after `A_9` in `pos`, no pattern with (K2) whose A-edges see the
  B-edges as one block has the alternating table of `pos` on its independent pairs. The instances
  at `a_a, …, a_8` add up to `-1` on the left side (every place bit `Π(j, 9)` enters with weight
  `1`) and to the arc bit of `A_{a-1}` at `a_a` on the right side.
* `trans_no_carrier`: the exchanged table has no carrier.

decide sites: graph facts and residues at the fixed size `10` (independence, incidence, the
values `prv` and `nxt` at fixed indices, signs `bitSgn (checkS j b)` at fixed indices) and the
positions `tablePos ∘ transThreeFour` of the one fixed exchanged table.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv prv_val nxt_prv)

/-- **The alternating orders.** Along `B_s` the A-edges in the order of the positions `pos` for
odd `s`, in the reverse order for even `s`. -/
def altO (pos : ℕ → ℕ) (s a a' : ℕ) : Bool :=
  if s % 2 = 1 then decide (pos a < pos a') else decide (pos a' < pos a)

/-- `flipG` reads the signs and the orders only where the two edges share no vertex. -/
theorem flipG_congr_indep {m n : ℕ} {S S' : ℕ → ℕ → ZMod 2} {o o' : ℕ → ℕ → ℕ → Bool}
    (hS : ∀ a < m, ∀ b < n, tabIndep m n b a = true → S a b = S' a b)
    (ho : ∀ s < n, ∀ a < m, ∀ a' < m, tabIndep m n s a = true → tabIndep m n s a' = true →
      o s a a' = o' s a a')
    {x l k : ℕ} (hx1 : 1 ≤ x) (hx2 : x + 2 ≤ m) (hl1 : 1 ≤ l) (hl : l < n) (hk : k < m) :
    flipG m n S o x l k = flipG m n S' o' x l k := by
  have hxm : x < m := by omega
  unfold flipG
  congr 1
  · by_cases g : tabIndep m n (l - 1) k = true
    · rw [ho (l - 1) (by omega) x hxm k hk (tabIndep_off (l - 1) hx1 hx2) g,
        hS k hk (l - 1) (by omega) g]
    · simp [g]
  · by_cases g : tabIndep m n l k = true
    · rw [ho l hl k hk x hxm g (tabIndep_off l hx1 hx2), hS k hk l hl g]
    · simp [g]

/-- **The flip law transfers between tables equal on the independent pairs.** -/
theorem flipEqs_congr_indep {m n : ℕ} {S S' : ℕ → ℕ → ZMod 2} {o o' : ℕ → ℕ → ℕ → Bool}
    {Pi : ℕ → ℕ → Bool}
    (hS : ∀ a < m, ∀ b < n, tabIndep m n b a = true → S a b = S' a b)
    (ho : ∀ s < n, ∀ a < m, ∀ a' < m, tabIndep m n s a = true → tabIndep m n s a' = true →
      o s a a' = o' s a a')
    (h : FlipEqs m n S o Pi) : FlipEqs m n S' o' Pi := by
  intro x hx1 hx2 l hl1 hl2 hs k hk hkx hkx1
  have hxm : x < m := by omega
  have hs' : S x (l - 1) ≠ S x l := by
    rwa [hS x hxm (l - 1) (by omega) (tabIndep_off (l - 1) hx1 hx2),
      hS x hxm l hl2 (tabIndep_off l hx1 hx2)]
  have e := h x hx1 hx2 l hl1 hl2 hs' k hk hkx hkx1
  rwa [flipG_congr_indep hS ho hx1 hx2 hl1 hl2 (prvN_lt hk),
    flipG_congr_indep hS ho hx1 hx2 hl1 hl2 hk] at e

/-- At the vertex `b_1` the term of `A_8` vanishes on every alternating table. -/
theorem flipG_alt_eight (pos : ℕ → ℕ) (x : ℕ) : flipG 10 10 checkS (altO pos) x 1 8 = 0 := by
  unfold flipG altO
  by_cases h : pos 8 < pos x <;> simp [h, tabIndep, checkS, bitSgn]

/-- At the vertex `b_1` the term of `A_9` is `-1` when `A_9` comes before `A_x` along `B_1`. -/
theorem flipG_alt_nine (pos : ℕ → ℕ) (x : ℕ) (h : pos 9 < pos x) :
    flipG 10 10 checkS (altO pos) x 1 9 = -1 := by
  unfold flipG altO
  simp [h, tabIndep, checkS, bitSgn]


section Ten

local notation "E₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- The exchanged table is the alternating table of the positions `tablePos ∘ transThreeFour`. -/
theorem transO_eq_altO (s a a' : ℕ) (ha : a < 10) (ha' : a' < 10) :
    transO s a a' = altO (fun b => tablePos (transThreeFour b)) s a a' := by
  have h9 : ∀ b < 10, tablePos (transThreeFour b) ≤ 9 := by
    intro b hb
    interval_cases b <;> decide
  have p := h9 a ha
  have p' := h9 a' ha'
  unfold transO transPos checkPos altO
  dsimp only
  split_ifs
  · rfl
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega

/-- The two signs of `A_j` against `B_0` and `B_1` on the alternating sign table are opposite. -/
theorem bitSgn_checkS_pair (j : ℕ) : -bitSgn (checkS j 0) + -bitSgn (checkS j 1) = 0 := by
  unfold checkS bitSgn
  by_cases h0 : (j + 0) % 2 = 0
  · have h1 : ¬ (j + 1) % 2 = 0 := by omega
    rw [if_pos h0, if_neg h1]
    decide
  · have h1 : (j + 1) % 2 = 0 := by omega
    rw [if_neg h0, if_pos h1]
    decide

/-- A leg end of (K2) lies in an arc or not: the arc term is `0` or `1`. -/
theorem omg_bet_nonneg (P : Pattern E₁₀) (r z w e₁ e₂ f : Fin 10 ⊕ Fin 10) :
    0 ≤ omg_bet P r z w e₁ e₂ f := by
  unfold omg_bet
  split_ifs <;> norm_num

/-- The A-edges `A_1, …, A_7` share no vertex with `A_9`. -/
theorem indep_nine (j : Fin 10) (h1 : 1 ≤ j.val) (h7 : j.val ≤ 7) :
    (E₁₀).Indep (.inl 9) (.inl j) := by
  obtain ⟨v, hv⟩ := j
  simp only at h1 h7
  interval_cases v <;> decide +revert

/-- The sign of `A_j` against `B_b` read from the sign table. -/
theorem sgn_alt (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (j b : Fin 10) (hi : (E₁₀).Indep (.inl j) (.inr b)) :
    P.sgn (.inl j) (.inr b) = bitSgn (checkS j.val b.val) := by
  rw [← hS j.val j.isLt b.val b.isLt ((tabIndep_iff b j).mp (indep_comm.mp hi)), tabSgn_fin,
    bitSgn_sgnBit (P.sgn_unit _ _ hi)]

/-- The order along `B_s` read from the alternating order table. -/
theorem lt_alt (pos : ℕ → ℕ) (P : Pattern E₁₀)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (s a a' : Fin 10) (h1 : (E₁₀).Indep (.inr s) (.inl a)) (h2 : (E₁₀).Indep (.inr s) (.inl a')) :
    P.lt (.inr s) (.inl a) (.inl a') = altO pos s.val a.val a'.val := by
  rw [← tabOrdB_fin, hO s.val s.isLt a.val a.isLt a'.val a'.isLt ((tabIndep_iff s a).mp h1)
    ((tabIndep_iff s a').mp h2)]

/-- **The pinned place bits on every alternating table.** Every pattern with (K2) whose A-edges
see the B-edges as one block and whose table on the independent pairs is the alternating table of
`pos` has `Π(9, x) = 0` for every `A_x`, `2 ≤ x ≤ 7`, after `A_9` in `pos`. -/
theorem tabPi_nine_alt (pos : ℕ → ℕ) (P : Pattern E₁₀) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (x : ℕ) (hx2 : 2 ≤ x) (hx7 : x ≤ 7) (hx : pos 9 < pos x) : tabPi P 9 x = false :=
  (flipEqs_hubRow_forced (flipEqs_congr_indep hS hO (flipEqs_pattern P hK hB)) hx2 (by omega)
    (checkS_flip_one x) (flipG_alt_eight pos x) (by rw [flipG_alt_nine pos x hx]; decide)).1 hx7

/-- Along `A_9` the B-block comes after every `A_j`, `2 ≤ j ≤ 7`, that comes after `A_9` in
`pos`. -/
theorem lt_nine_alt (pos : ℕ → ℕ) (P : Pattern E₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (j : Fin 10) (hj2 : 2 ≤ j.val) (hj7 : j.val ≤ 7) (hj : pos 9 < pos j.val) :
    P.lt (.inl 9) (.inr 1) (.inl j) = false := by
  rw [omg_Pi_lt P hB 1 (indep_nine j (by omega) hj7) (by decide), ← tabPi_fin]
  exact tabPi_nine_alt pos P hK hB hS hO j.val hj2 hj7 hj

/-- **The whole-edge terms at the hub cut.** At the cut `A_9` and the vertex `b_1` the term of
`A_j`, `j ≠ 0, 9`: `B_0` meets the cut at the hub and enters whole, `B_1` enters when
`A_j <_{B_1} A_9`. -/
theorem hubCutG_alt (pos : ℕ → ℕ) (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (j : Fin 10) (hj0 : j.val ≠ 0) (hj9 : j.val ≠ 9) :
    omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl j) =
      -bitSgn (checkS j.val 0) +
        (if altO pos 1 j.val 9 = true then -bitSgn (checkS j.val 1) else 0) := by
  have hj : ¬ AtHub j := by
    rw [atHub_iff]
    omega
  have i0 : (E₁₀).Indep (.inr 0) (.inl j) := (indep_rl _ _).mpr (fun h => hj h.1)
  have i1 : (E₁₀).Indep (.inr 1) (.inl j) := (indep_rl _ _).mpr (fun h => hj h.1)
  have n09 : ¬ (E₁₀).Indep (.inr 0) (.inl 9) := by decide
  have i19 : (E₁₀).Indep (.inr 1) (.inl 9) := by decide
  have s0 : P.sgn (.inr 0) (.inl j) = -bitSgn (checkS j.val 0) := by
    have t := sgn_alt P hS j 0 (indep_comm.mp i0)
    rw [P.sgn_anti _ _ (indep_comm.mp i0), t]
    all_goals rfl
  have s1 : P.sgn (.inr 1) (.inl j) = -bitSgn (checkS j.val 1) := by
    have t := sgn_alt P hS j 1 (indep_comm.mp i1)
    rw [P.sgn_anti _ _ (indep_comm.mp i1), t]
    all_goals rfl
  have o1 : P.lt (.inr 1) (.inl j) (.inl 9) = altO pos 1 j.val 9 := lt_alt pos P hO 1 j 9 i1 i19
  have m1 : MeetsLeg P (.inl 9) (.inr 1) (.inr 1) (.inl j) ↔
      P.lt (.inr 1) (.inl j) (.inl 9) = true := by
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd i19 h
      · exact h
      · exact absurd h (by decide)
    · intro h
      exact Or.inr (Or.inl ⟨by decide, h⟩)
  unfold omg_G
  rw [if_pos ⟨i0, Or.inl n09⟩, s0, ← o1, s1]
  by_cases h : P.lt (.inr 1) (.inl j) (.inl 9) = true
  · rw [if_pos ⟨i1, m1.mpr h⟩, if_pos h]
  · rw [if_neg (fun c => h (m1.mp c.2)), if_neg h]

/-- The leg end of `B_0` at `b_1` after cutting along `A_9` is the corner at the hub. -/
theorem hubCut_legEnd_zero (P : Pattern E₁₀) :
    legEnd P (.inl 9) (.inr 0) (.inr 1) = .cornerY (.inr 0) := by
  have h1 : ¬ (E₁₀).Indep (.inr 0) (.inl 9) := by decide
  have h2 : (E₁₀).Incident (.inr 0) ((E₁₀).hd (.inl 9)) := by decide
  unfold legEnd
  rw [if_neg h1, if_pos h2]

/-- The leg end of `B_1` at `b_1` after cutting along `A_9` is on the right side. -/
theorem hubCut_legEnd_one (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b) :
    legEnd P (.inl 9) (.inr 1) (.inr 1) = .right (.inr 1) := by
  have i : (E₁₀).Indep (.inr 1) (.inl 9) := by decide
  have s : P.sgn (.inr 1) (.inl 9) = -1 := by
    have t := sgn_alt P hS 9 1 (indep_comm.mp i)
    rw [P.sgn_anti _ _ (indep_comm.mp i), t]
    decide
  have c : ¬ (decide ((Sum.inr 1 : Fin 10 ⊕ Fin 10) = (E₁₀).tl (Sum.inr 1)) =
      decide ((-1 : ℤ) = 1)) := by decide
  unfold legEnd
  rw [if_pos i, s, if_neg c]

/-- **The arc at the hub cut misses every leg end of `A_j` placed before the B-block.** -/
theorem hubCut_bet_zero (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (j : Fin 10) (hj : (E₁₀).Indep (.inl j) (.inl 9)) (w : Fin 10 ⊕ Fin 10)
    (hlt : P.lt (.inl 9) (.inr 1) (.inl j) = false) :
    omg_bet P (.inl 9) (.inr 1) w (.inr 0) (.inr 1) (.inl j) = 0 := by
  have hX : legEnd P (.inl 9) (.inl j) w = .left (.inl j) ∨
      legEnd P (.inl 9) (.inl j) w = .right (.inl j) := by
    unfold legEnd
    rw [if_pos hj]
    split_ifs <;> simp
  unfold omg_bet
  rw [hubCut_legEnd_zero P, hubCut_legEnd_one P hS]
  rcases hX with h | h <;> rw [h] <;> simp [between, prec, block, hlt]

/-- The arc at the hub cut misses the corner end of `A_8` at `a_8`. -/
theorem hubCut_bet_corner (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b) :
    omg_bet P (.inl 9) (.inr 1) (.inl 8) (.inr 0) (.inr 1) (.inl 8) = 0 := by
  have h1 : ¬ (E₁₀).Indep (.inl 8) (.inl 9) := by decide
  have h2 : ¬ (E₁₀).Incident (.inl 8) ((E₁₀).hd (.inl 9)) := by decide
  have e : legEnd P (.inl 9) (.inl 8) (.inl 8) = .cornerX (.inl 8) := by
    unfold legEnd
    rw [if_neg h1, if_neg h2]
  unfold omg_bet
  rw [hubCut_legEnd_zero P, hubCut_legEnd_one P hS, e]
  simp [between, prec, block]


/-- The term of `A_j` against `B_0` on the alternating sign table. -/
theorem bitSgn_checkS_zero (j : ℕ) : -bitSgn (checkS j 0) = if j % 2 = 0 then -1 else 1 := by
  unfold checkS bitSgn
  by_cases h : j % 2 = 0
  · have h' : (j + 0) % 2 = 0 := by omega
    rw [if_pos h, if_pos h']
    decide
  · have h' : ¬ (j + 0) % 2 = 0 := by omega
    rw [if_neg h, if_neg h']
    decide

/-- The whole-edge term at the hub cut of an `A_j` after `A_9` in the positions. -/
theorem hubCutG_after (pos : ℕ → ℕ) (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (j : ℕ) (hj1 : 1 ≤ j) (hj8 : j ≤ 8) (hj : pos 9 < pos j) :
    omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl ⟨j, by omega⟩) = -bitSgn (checkS j 0) := by
  have h : altO pos 1 j 9 = false := by
    simp [altO]
    omega
  rw [hubCutG_alt pos P hS hO ⟨j, by omega⟩ (show j ≠ 0 by omega) (show j ≠ 9 by omega)]
  rw [h]
  simp

/-- The whole-edge term at the hub cut of an `A_j` before `A_9` in the positions vanishes. -/
theorem hubCutG_before (pos : ℕ → ℕ) (P : Pattern E₁₀)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (j : ℕ) (hj1 : 1 ≤ j) (hj8 : j ≤ 8) (hj : pos j < pos 9) :
    omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl ⟨j, by omega⟩) = 0 := by
  have h : altO pos 1 j 9 = true := by simp [altO, hj]
  rw [hubCutG_alt pos P hS hO ⟨j, by omega⟩ (show j ≠ 0 by omega) (show j ≠ 9 by omega), h,
    if_pos (Eq.refl true)]
  exact bitSgn_checkS_pair j

/-- **One place instance at the hub cut.** The place law at the cut `A_9`, the vertex `b_1` and
`a_k`, `2 ≤ k ≤ 8`. -/
theorem hubCut_inst (P : Pattern E₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (k : ℕ)
    (hk2 : 2 ≤ k) (hk8 : k ≤ 8) :
    (if omg_Pi P ⟨k - 1, by omega⟩ 9 = true then 0 else 1) *
        omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl ⟨k - 1, by omega⟩) +
      (if k = 8 then 1 else if omg_Pi P ⟨k, by omega⟩ 9 = true then 1 else 0) *
        omg_G P (.inl 9) (.inr 1) (.inr 0) (.inr 1) (.inl ⟨k, by omega⟩) =
      omg_bet P (.inl 9) (.inr 1) (.inl ⟨k, by omega⟩) (.inr 0) (.inr 1)
          (.inl ⟨k - 1, by omega⟩) -
        omg_bet P (.inl 9) (.inr 1) (.inl ⟨k, by omega⟩) (.inr 0) (.inr 1)
          (.inl ⟨k, by omega⟩) := by
  have hp : prv (⟨k, by omega⟩ : Fin 10) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by rw [prv_val]; split <;> simp_all; omega)
  have h1 : prv (1 : Fin 10) = 0 := by decide
  have hn : nxt (9 : Fin 10) = 0 := by decide
  have h98 : (prv (9 : Fin 10)).val = 8 := by decide
  have h9 : ∀ i : Fin 10, i = prv 9 ↔ i.val = 8 := fun i => by rw [Fin.ext_iff, h98]
  have hj0 : ¬ (⟨k - 1, by omega⟩ : Fin 10) = 0 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have k9 : (⟨k, by omega⟩ : Fin 10) ≠ 9 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have kn : (⟨k, by omega⟩ : Fin 10) ≠ nxt 9 := by
    rw [hn]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have e := omg_place (by norm_num) (by norm_num) P hK hB 9 1 (by decide) ⟨k, by omega⟩ k9 kn
  rw [hp, h1, hn, if_neg hj0] at e
  simpa only [h9] using e

/-- The arc at the hub cut misses the end of `A_k` at `a_k` for every `A_k`, `2 ≤ k ≤ 8`, after
`A_9` in the positions. -/
theorem hubCut_bet_self (pos : ℕ → ℕ) (P : Pattern E₁₀) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hq : pos 9 < pos k) :
    omg_bet P (.inl 9) (.inr 1) (.inl ⟨k, by omega⟩) (.inr 0) (.inr 1)
      (.inl ⟨k, by omega⟩) = 0 := by
  rcases (show k = 8 ∨ k ≤ 7 by omega) with rfl | hk7
  · exact hubCut_bet_corner P hS
  · exact hubCut_bet_zero P hS ⟨k, by omega⟩
      (indep_comm.mp (indep_nine ⟨k, by omega⟩ (show 1 ≤ k by omega) hk7)) _
      (lt_nine_alt pos P hK hB hS hO ⟨k, by omega⟩ hk2 hk7 hq)

/-- **The first instance of a run.** At `a_k` with `A_{k-1}` before and `A_k` after `A_9` in the
positions the term of `A_k` is the arc bit of `A_{k-1}`, so it is not negative. -/
theorem hubCut_first (pos : ℕ → ℕ) (P : Pattern E₁₀) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) (hp : pos (k - 1) < pos 9) (hq : pos 9 < pos k) :
    0 ≤ (if k = 8 then 1 else if tabPi P k 9 = true then 1 else 0) * -bitSgn (checkS k 0) := by
  have e := hubCut_inst P hK hB k hk2 hk8
  have t : tabPi P k 9 = omg_Pi P ⟨k, by omega⟩ 9 := tabPi_fin P ⟨k, by omega⟩ 9
  rw [hubCutG_before pos P hS hO (k - 1) (by omega) (by omega) hp,
    hubCutG_after pos P hS hO k (by omega) hk8 hq, ← t, mul_zero, zero_add,
    hubCut_bet_self pos P hK hB hS hO k hk2 hk8 hq, sub_zero] at e
  rw [e]
  exact omg_bet_nonneg P _ _ _ _ _ _

/-- **An inner instance of a run.** At `a_k` with `A_{k-1}` and `A_k` after `A_9` in the positions
the two terms cancel. -/
theorem hubCut_inner (pos : ℕ → ℕ) (P : Pattern E₁₀) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (k : ℕ) (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hp : pos 9 < pos (k - 1)) (hq : pos 9 < pos k) :
    (if tabPi P (k - 1) 9 = true then 0 else 1) * -bitSgn (checkS (k - 1) 0) +
      (if k = 8 then 1 else if tabPi P k 9 = true then 1 else 0) * -bitSgn (checkS k 0) = 0 := by
  have e := hubCut_inst P hK hB k (by omega) hk8
  have t₁ : tabPi P (k - 1) 9 = omg_Pi P ⟨k - 1, by omega⟩ 9 := tabPi_fin P ⟨k - 1, by omega⟩ 9
  have t₂ : tabPi P k 9 = omg_Pi P ⟨k, by omega⟩ 9 := tabPi_fin P ⟨k, by omega⟩ 9
  have z : omg_bet P (.inl 9) (.inr 1) (.inl ⟨k, by omega⟩) (.inr 0) (.inr 1)
      (.inl ⟨k - 1, by omega⟩) = 0 :=
    hubCut_bet_zero P hS ⟨k - 1, by omega⟩
      (indep_comm.mp (indep_nine ⟨k - 1, by omega⟩ (show 1 ≤ k - 1 by omega)
        (show k - 1 ≤ 7 by omega))) _
      (lt_nine_alt pos P hK hB hS hO ⟨k - 1, by omega⟩ (show 2 ≤ k - 1 by omega)
        (show k - 1 ≤ 7 by omega) hp)
  rw [hubCutG_after pos P hS hO (k - 1) (by omega) (by omega) hp,
    hubCutG_after pos P hS hO k (by omega) hk8 hq, ← t₁, ← t₂, z,
    hubCut_bet_self pos P hK hB hS hO k (by omega) hk8 hq, sub_zero] at e
  exact e

/-- **No carrier along a run to `A_8` from an even start.** For every positions `pos` and every
even `a`, `2 ≤ a ≤ 8`, with `A_{a-1}` before `A_9` and `A_a, …, A_8` after `A_9` in `pos`, no
pattern with (K2) whose A-edges see the B-edges as one block has the alternating table of `pos` on
its independent pairs. -/
theorem hubCut_run_no_carrier (pos : ℕ → ℕ) (P : Pattern E₁₀) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = altO pos s a a')
    (a : ℕ) (ha2 : 2 ≤ a) (ha8 : a ≤ 8) (hae : a % 2 = 0) (hb : pos (a - 1) < pos 9)
    (hr : ∀ j, a ≤ j → j ≤ 8 → pos 9 < pos j) : False := by
  have chain : ∀ k, a ≤ k → k ≤ 7 →
      (if tabPi P k 9 = true then 0 else 1) * -bitSgn (checkS k 0) ≤
        if k % 2 = 0 then -1 else 0 := by
    intro k hak
    induction k, hak using Nat.le_induction with
    | base =>
      intro ha7
      have f := hubCut_first pos P hK hB hS hO a ha2 ha8 hb (hr a le_rfl ha8)
      simp only [bitSgn_checkS_zero] at f ⊢
      split_ifs at f ⊢ <;> omega
    | succ k hak ih =>
      intro hk7
      have e := hubCut_inner pos P hK hB hS hO (k + 1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; exact hr k hak (by omega)) (hr (k + 1) (by omega) (by omega))
      have c := ih (by omega)
      rw [Nat.add_sub_cancel] at e
      simp only [bitSgn_checkS_zero] at e c ⊢
      split_ifs at e c ⊢ <;> omega
  rcases (show a = 8 ∨ a ≤ 7 by omega) with rfl | ha7
  · have f := hubCut_first pos P hK hB hS hO 8 (by norm_num) le_rfl hb (hr 8 le_rfl le_rfl)
    simp only [bitSgn_checkS_zero] at f
    split_ifs at f <;> omega
  · have c := chain 7 (by omega) le_rfl
    have e := hubCut_inner pos P hK hB hS hO 8 (by norm_num) le_rfl (hr 7 (by omega) (by norm_num))
      (hr 8 (by omega) le_rfl)
    rw [show (8 : ℕ) - 1 = 7 from rfl] at e
    simp only [bitSgn_checkS_zero] at e c
    split_ifs at e c <;> omega

/-- **The exchanged table has no carrier.** No pattern on `C_10 ∨ C_10` with (K2) whose A-edges
see the B-edges as one block has the exchanged table on its independent pairs: along `B_1` the
edge `A_1` comes before `A_9` and `A_2, …, A_8` after it. -/
theorem trans_no_carrier (P : Pattern E₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hS : ∀ a < 10, ∀ b < 10, tabIndep 10 10 b a = true → tabSgn P a b = checkS a b)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabIndep 10 10 s a = true → tabIndep 10 10 s a' = true →
      tabOrdB P s a a' = transO s a a') : False :=
  hubCut_run_no_carrier (fun b => tablePos (transThreeFour b)) P hK hB hS
    (fun s hs a ha a' ha' h₁ h₂ => (hO s hs a ha a' ha' h₁ h₂).trans (transO_eq_altO s a a' ha ha'))
    2 le_rfl (by norm_num) rfl (by decide)
    (fun j h₂ h₈ => by
      simp only [tablePos, transThreeFour]
      split_ifs <;> first | omega | contradiction)

end Ten

end ConwayThrackle.Gen.EightHub
