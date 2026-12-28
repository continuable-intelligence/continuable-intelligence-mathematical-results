import ConwayThrackle.EightHubCupLaw
import ConwayThrackle.EightOmegaEdgeSum
import ConwayThrackle.EightCrossLink
import ConwayThrackle.EightCycleSwap

set_option autoImplicit false

/-!
# The edge sum on the table of both cycles

The edge sum `omg_edgeSum` (module `EightOmegaEdgeSum`) is an integer law of (K2) on the block
class. At a cut `A_x` off the hub and a vertex `b_l` it reads the order of the A-edges along
`B_{l-1}` and along `B_l` and the signs of all A-edges against these two edges, nothing else.
When both edges are off the hub these are bits of the table of both cycles (`TwoCutLaws`): the
sign bits `S` and the order bits `oB`. So the law has no bit outside the table, while
`TwoCutLaws` carries only its residue modulo `2` (the rank shift).

* `EdgeSumTab m n S oB`: the edge sum at every cut `A_x`, `1 ≤ x ≤ m - 2`, and every vertex
  `b_l`, `2 ≤ l ≤ n - 2`, with the sign `-bitSgn (S y t)` of `B_t` against `A_y`.
* `edgeSumTab_pattern`: every pattern with (K2) and the block law along the A-edges meets it on
  its own sign bits `tabSgn P` and order bits `tabOrdB P`. `edgeCutLaws_pattern`: on a block
  table these are the bits `S`, `oA`, `oB` of `hubCupCutLaws_pattern`, and the same law holds
  along the A-edges through the swap of the cycles (`EdgeCutLaws`).
* `edgeSumTab_hubCupWitness`: the table of `hubCupCutLaws_witness` violates the edge sum at
  `x = l = 2`: the left side is `-7`, the right side `1` (along `B_1` and `B_2` every sign is
  `-1` except at `A_9`). `hubCupWitness_no_pattern`: no pattern on `C_10 ∨ C_10` with (K2) and
  a block table has the sign bits and the B-orders of that table.
* The check table: sign bits `a + b` modulo `2` (`checkS`); along the edges of odd index the
  order `1, 0, 9, 2, …, 8` of `tablePos`, along the edges of even index its reverse (`checkO`);
  every hub bit `0`; side bits `[2 ≤ j ≤ 7]` (`checkBeta`). `edgeCutLaws_check`: it meets
  `EdgeCutLaws`. `check_not_zigClass`: a pattern with the sign bit of `A_3` against `B_0` of
  this table lies outside `ZigClass`.

decide sites: `edgeSumTab_hubCupWitness` (one instance of one fixed table); `checkPos_inj`,
`twoCutLaws_check`, `hubSideBits_check`, `hubCupLaw_check`, `edgeSumTab_check`,
`edgeSumTab_check_swap`, `check_not_zigClass` (the one fixed table of size `10`); residues of
`ZMod 2` in `bitSgn_sgnBit` and `edgeSum_rhs_bits`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (prv prv_val bz)

variable {m n : ℕ}

/-- The sign of a bit: `1` for `0`, `-1` for `1`. -/
def bitSgn (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

/-- A sign is the sign of its bit. -/
theorem bitSgn_sgnBit {s : ℤ} (h : s = 1 ∨ s = -1) : bitSgn (sgnBit s) = s := by
  rcases h with rfl | rfl <;> decide

/-- The right side of the edge sum read through the bits of the two signs. -/
theorem edgeSum_rhs_bits (u v : ZMod 2) :
    (if -bitSgn u = -bitSgn v then - -bitSgn v else 0) = if u = v then bitSgn v else 0 := by
  revert u v
  decide

/-- **The edge sum on a table.** `S a b` is the bit of the sign of `A_a` against `B_b`, so
`-bitSgn (S y t)` is the sign of `B_t` against `A_y`; `oB s a a'` is `[A_a <_{B_s} A_a']`. At
every cut `A_x` off the hub and every vertex `b_l` with `B_{l-1}`, `B_l` off the hub:
`Σ_{A_x <_{B_{l-1}} A_y} σ_{l-1}(y) + Σ_{A_y <_{B_l} A_x} σ_l(y)` equals
`-σ_l(x) [σ_{l-1}(x) = σ_l(x)]`. -/
def EdgeSumTab (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oB : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ x, 1 ≤ x → x + 2 ≤ m → ∀ l, 2 ≤ l → l + 2 ≤ n →
    ∑ y ∈ Finset.range m, ((if oB (l - 1) x y = true then -bitSgn (S y (l - 1)) else 0) +
        (if oB l y x = true then -bitSgn (S y l) else 0)) =
      if S x (l - 1) = S x l then bitSgn (S x l) else 0

/-- `EdgeSumTab` reads the signs and the orders only at the B-edges off the hub. -/
theorem edgeSumTab_congr {S S' : ℕ → ℕ → ZMod 2} {o o' : ℕ → ℕ → ℕ → Bool}
    (hS : ∀ a < m, ∀ b, 1 ≤ b → b + 2 ≤ n → S a b = S' a b)
    (ho : ∀ s, 1 ≤ s → s + 2 ≤ n → ∀ a < m, ∀ a' < m, o s a a' = o' s a a')
    (h : EdgeSumTab m n S o) : EdgeSumTab m n S' o' := by
  intro x hx1 hx2 l hl1 hl2
  have e := h x hx1 hx2 l hl1 hl2
  have hs : ∑ y ∈ Finset.range m, ((if o (l - 1) x y = true then -bitSgn (S y (l - 1)) else 0) +
        (if o l y x = true then -bitSgn (S y l) else 0)) =
      ∑ y ∈ Finset.range m, ((if o' (l - 1) x y = true then -bitSgn (S' y (l - 1)) else 0) +
        (if o' l y x = true then -bitSgn (S' y l) else 0)) := by
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [Finset.mem_range] at hy
    rw [hS y hy (l - 1) (by omega) (by omega), hS y hy l (by omega) (by omega),
      ho (l - 1) (by omega) (by omega) x (by omega) y hy, ho l (by omega) (by omega) y hy x
        (by omega)]
  rw [← hs, ← hS x (by omega) (l - 1) (by omega) (by omega),
    ← hS x (by omega) l (by omega) (by omega)]
  exact e

section Pattern

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The sign bits of a pattern: the bit of `sgn(A_a, B_b)`. -/
def tabSgn (P : Pattern (eight hm hn)) (a b : ℕ) : ZMod 2 :=
  if h : a < m ∧ b < n then sgnBit (P.sgn (.inl ⟨a, h.1⟩) (.inr ⟨b, h.2⟩)) else 0

/-- The order bits of a pattern along the A-edges: `[B_b <_{A_d} B_b']`. -/
def tabOrdA (P : Pattern (eight hm hn)) (d b b' : ℕ) : Bool :=
  if h : d < m ∧ b < n ∧ b' < n then
    P.lt (.inl ⟨d, h.1⟩) (.inr ⟨b, h.2.1⟩) (.inr ⟨b', h.2.2⟩) else false

/-- The order bits of a pattern along the B-edges: `[A_a <_{B_s} A_a']`. -/
def tabOrdB (P : Pattern (eight hm hn)) (s a a' : ℕ) : Bool :=
  if h : s < n ∧ a < m ∧ a' < m then
    P.lt (.inr ⟨s, h.1⟩) (.inl ⟨a, h.2.1⟩) (.inl ⟨a', h.2.2⟩) else false

/-- **The edge sum on the table of a pattern.** Every pattern with (K2) whose A-edges see the
B-edges as one block meets `EdgeSumTab` on its own sign and order bits. -/
theorem edgeSumTab_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) : EdgeSumTab m n (tabSgn P) (tabOrdB P) := by
  intro x hx1 hx2 l hl1 hl2
  have hxm : x < m := by omega
  have hl : l < n := by omega
  have hl' : l - 1 < n := by omega
  have pl : prv (⟨l, hl⟩ : Fin n) = ⟨l - 1, hl'⟩ := by
    apply Fin.ext
    rw [prv_val]
    exact if_neg (show ¬ l = 0 by omega)
  have off : ∀ t (ht : t < n), 1 ≤ t → t + 2 ≤ n → ¬ AtHub (⟨t, ht⟩ : Fin n) := by
    intro t ht h1 h2
    rw [atHub_iff]
    change ¬ (t = 0 ∨ t + 1 = n)
    omega
  have hxA : ¬ AtHub (⟨x, hxm⟩ : Fin m) := by
    rw [atHub_iff]
    change ¬ (x = 0 ∨ x + 1 = m)
    omega
  have sB : ∀ t : Fin n, ¬ AtHub t → ∀ y : Fin m,
      P.sgn (.inr t) (.inl y) = -bitSgn (sgnBit (P.sgn (.inl y) (.inr t))) := by
    intro t ht y
    have i : (eight hm hn).Indep (.inl y) (.inr t) := (indep_lr _ _).mpr (fun h => ht h.2)
    rw [P.sgn_anti _ _ i, bitSgn_sgnBit (P.sgn_unit _ _ i)]
  have e := omg_edgeSum hm hn P hK hB ⟨x, hxm⟩ (fun h => hxA (Or.inl h))
    (fun h => hxA (Or.inr h)) ⟨l, hl⟩ (show l ≠ 0 by omega)
  unfold omg_esL omg_esR at e
  rw [pl] at e
  simp only [sB _ (off (l - 1) hl' (by omega) (by omega)), sB _ (off l hl (by omega) (by omega)),
    edgeSum_rhs_bits] at e
  have t1 : ∀ y : Fin m,
      tabOrdB P (l - 1) x y = P.lt (.inr ⟨l - 1, hl'⟩) (.inl ⟨x, hxm⟩) (.inl y) :=
    fun y => dif_pos ⟨hl', hxm, y.isLt⟩
  have t2 : ∀ y : Fin m, tabOrdB P l y x = P.lt (.inr ⟨l, hl⟩) (.inl y) (.inl ⟨x, hxm⟩) :=
    fun y => dif_pos ⟨hl, y.isLt, hxm⟩
  have s1 : ∀ y : Fin m, tabSgn P y (l - 1) = sgnBit (P.sgn (.inl y) (.inr ⟨l - 1, hl'⟩)) :=
    fun y => dif_pos ⟨y.isLt, hl'⟩
  have s2 : ∀ y : Fin m, tabSgn P y l = sgnBit (P.sgn (.inl y) (.inr ⟨l, hl⟩)) :=
    fun y => dif_pos ⟨y.isLt, hl⟩
  have s3 : tabSgn P x (l - 1) = sgnBit (P.sgn (.inl ⟨x, hxm⟩) (.inr ⟨l - 1, hl'⟩)) :=
    dif_pos ⟨hxm, hl'⟩
  have s4 : tabSgn P x l = sgnBit (P.sgn (.inl ⟨x, hxm⟩) (.inr ⟨l, hl⟩)) := dif_pos ⟨hxm, hl⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [t1, t2, s1, s2, s3, s4]
  exact e

/-- The sign bit of a B-edge against an A-edge off the hub is the flipped bit of the A-edge
against the B-edge. -/
theorem tabSgn_swapPat (P : Pattern (eight hm hn)) (a b : ℕ) (ha : a < n) (hb1 : 1 ≤ b)
    (hb2 : b + 2 ≤ m) : tabSgn (swapPat P) a b = 1 + tabSgn P b a := by
  have hb : b < m := by omega
  have hbA : ¬ AtHub (⟨b, hb⟩ : Fin m) := by
    rw [atHub_iff]
    change ¬ (b = 0 ∨ b + 1 = m)
    omega
  have i : (eight hm hn).Indep (.inl ⟨b, hb⟩) (.inr ⟨a, ha⟩) :=
    (indep_lr _ _).mpr (fun h => hbA h.1)
  unfold tabSgn
  rw [dif_pos ⟨ha, hb⟩, dif_pos ⟨hb, ha⟩]
  change sgnBit (P.sgn (.inr ⟨a, ha⟩) (.inl ⟨b, hb⟩)) =
    1 + sgnBit (P.sgn (.inl ⟨b, hb⟩) (.inr ⟨a, ha⟩))
  rw [P.sgn_anti _ _ i, sgnBit_neg _ (P.sgn_unit _ _ i), add_comm]

/-- **The edge sums of both cycles on one table**: the edge sum along the B-edges, and along the
A-edges with the flipped transposed sign bits. -/
def EdgeSums (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oA oB : ℕ → ℕ → ℕ → Bool) : Prop :=
  EdgeSumTab m n S oB ∧ EdgeSumTab n m (fun a b => 1 + S b a) oA

/-- **The edge sums of both cycles on the table of a pattern** with (K2) and a block table. -/
theorem edgeSums_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T) : EdgeSums m n (tabSgn P) (tabOrdA P) (tabOrdB P) :=
  ⟨edgeSumTab_pattern P hK hB.2,
    edgeSumTab_congr (fun a ha b hb1 hb2 => tabSgn_swapPat P a b ha hb1 hb2)
      (fun _ _ _ _ _ _ _ => rfl)
      (edgeSumTab_pattern (swapPat P) (condK2_swapPat P hK) (block_swapPat P hB.1))⟩

end Pattern

/-- **The cut laws, the hub cup law and the edge sums of both cycles on one table.** -/
def EdgeCutLaws (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2)
    (oA oB : ℕ → ℕ → ℕ → Bool) (β₀ β₁ : ℕ → Bool) : Prop :=
  HubCupCutLaws m n S πA hA₀ hA₁ πB hB₀ hB₁ oA oB β₀ β₁ ∧ EdgeSums m n S oA oB

/-- **The table of one pattern meets `EdgeCutLaws`.** Under (K2) and a block table, the sign and
order bits of the pattern, with its hub bits and side bits of `hubCupCutLaws_pattern`, meet the
cut laws, the hub cup law and the edge sums of both cycles. -/
theorem edgeCutLaws_pattern {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : BlockTable P xfc_S xfc_T) :
    ∃ (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2) (β₀ β₁ : ℕ → Bool),
      EdgeCutLaws m n (tabSgn P) πA hA₀ hA₁ πB hB₀ hB₁ (tabOrdA P) (tabOrdB P) β₀ β₁ :=
  ⟨_, _, _, _, _, _, _, _, hubCupCutLaws_pattern P hK hB, edgeSums_pattern P hK hB⟩

/-- **The table of `hubCupCutLaws_witness` violates the edge sum** (decide on one instance of
this one table): at `x = l = 2` the left side is `-7` and the right side `1`. -/
theorem edgeSumTab_hubCupWitness :
    ¬ EdgeSumTab 10 10
      (fun a b => if (b = 9 ∧ 1 ≤ a ∧ a ≤ 8) ∨ (a = 9 ∧ 1 ≤ b ∧ b ≤ 8) then 1 else 0)
      (fun _ a a' => decide (tablePos a < tablePos a')) := by
  intro h
  have e := h 2 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  revert e
  unfold bitSgn tablePos
  decide

/-- **The table of `hubCupCutLaws_witness` has no carrier**: no pattern on `C_10 ∨ C_10` with
(K2) and a block table has its sign bits and its orders along the B-edges. -/
theorem hubCupWitness_no_pattern
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T)
    (hS : ∀ a < 10, ∀ b < 10,
      tabSgn P a b = if (b = 9 ∧ 1 ≤ a ∧ a ≤ 8) ∨ (a = 9 ∧ 1 ≤ b ∧ b ≤ 8) then 1 else 0)
    (hO : ∀ s < 10, ∀ a < 10, ∀ a' < 10, tabOrdB P s a a' = decide (tablePos a < tablePos a')) :
    False :=
  edgeSumTab_hubCupWitness (edgeSumTab_congr (fun a ha b _ hb => hS a ha b (by omega))
    (fun s _ hs a ha a' ha' => hO s (by omega) a ha a' ha') (edgeSumTab_pattern P hK hB.2))

/-! ## The check table -/

/-- The places of the check table: `tablePos` along the edges of odd index, its reverse along
the edges of even index. -/
def checkPos (d b : ℕ) : ℕ := if d % 2 = 1 then tablePos b else 9 - tablePos b

/-- The orders of the check table. -/
def checkO (d b b' : ℕ) : Bool := decide (checkPos d b < checkPos d b')

/-- The sign bits of the check table: `a + b` modulo `2`. -/
def checkS (a b : ℕ) : ZMod 2 := if (a + b) % 2 = 0 then 0 else 1

/-- The side bits of the check table. -/
def checkBeta (j : ℕ) : Bool := decide (2 ≤ j ∧ j ≤ 7)

/-- The places of the check table are injective on `i < 10` (decide on this one object). -/
theorem checkPos_inj (d : ℕ) : ∀ a < 10, ∀ b < 10, a ≠ b → checkPos d a ≠ checkPos d b := by
  unfold checkPos
  by_cases hd : d % 2 = 1
  · simp only [if_pos hd]
    unfold tablePos
    decide
  · simp only [if_neg hd]
    unfold tablePos
    decide

/-- The orders of the check table are strict total orders. -/
theorem checkO_order (d : ℕ) : StrictOrderOn 10 (checkO d) :=
  strictOrderOn_of_pos 10 (checkPos d) (checkPos_inj d)

/-- The cut laws with all hub bits `0` hold on `C_10 ∨ C_10` for all sign and order bits. -/
theorem cutLaws_zero (σ c₀ c₁ : ℕ → ZMod 2) : CutLaws 10 10 0 0 0 σ c₀ c₁ := by
  unfold CutLaws
  refine ⟨fun _ _ _ _ => by simp only [zero_mul, add_zero], by simp only [zero_mul, add_zero,
    mul_zero], ?_⟩
  simp only [mul_zero]
  decide

/-- **The check table meets `TwoCutLaws`** (decide on this one object). -/
theorem twoCutLaws_check :
    TwoCutLaws 10 10 checkS (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) checkO checkO := by
  unfold TwoCutLaws
  refine ⟨⟨fun d _ _ _ => checkO_order d, fun s _ _ _ => checkO_order s⟩,
    fun _ _ _ _ => cutLaws_zero _ _ _, fun _ _ _ _ => cutLaws_zero _ _ _, ?_, ?_⟩
  · unfold checkO checkPos checkS tablePos
    decide
  · unfold checkO checkPos checkS tablePos
    decide

/-- **The side bits of the check table** (decide on this one object). -/
theorem hubSideBits_check :
    HubSideBits 10 (fun _ => 0) (fun _ => 0) checkBeta checkBeta := by
  unfold HubSideBits
  refine ⟨fun j h => ?_, fun j h => ?_, ?_⟩
  · unfold checkBeta at h
    rw [decide_eq_true_eq] at h
    omega
  · unfold checkBeta at h
    rw [decide_eq_true_eq] at h
    omega
  · unfold checkBeta
    decide

/-- **The hub cup law on the check table** (decide on this one object). -/
theorem hubCupLaw_check : HubCupLaw 10 10 checkS checkO checkBeta checkBeta := by
  unfold HubCupLaw hubPot checkS checkO checkPos checkBeta tablePos
  decide

/-- **The edge sum along the B-edges on the check table** (decide on this one object). -/
theorem edgeSumTab_check : EdgeSumTab 10 10 checkS checkO := by
  intro x hx1 hx2 l hl1 hl2
  have hx : x ≤ 8 := by omega
  have hl : l ≤ 8 := by omega
  unfold checkS checkO checkPos bitSgn tablePos
  interval_cases x <;> interval_cases l <;> decide

/-- **The edge sum along the A-edges on the check table** (decide on this one object). -/
theorem edgeSumTab_check_swap : EdgeSumTab 10 10 (fun a b => 1 + checkS b a) checkO := by
  intro x hx1 hx2 l hl1 hl2
  have hx : x ≤ 8 := by omega
  have hl : l ≤ 8 := by omega
  unfold checkS checkO checkPos bitSgn tablePos
  interval_cases x <;> interval_cases l <;> decide

/-- **The check table meets `EdgeCutLaws`**: the cut laws of both cycles, the side bits, the hub
cup law and the edge sums of both cycles hold on one table of `C_10 ∨ C_10`. -/
theorem edgeCutLaws_check :
    EdgeCutLaws 10 10 checkS (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) checkO checkO checkBeta checkBeta := by
  unfold EdgeCutLaws HubCupCutLaws EdgeSums
  exact ⟨⟨twoCutLaws_check, hubSideBits_check, hubCupLaw_check⟩, edgeSumTab_check,
    edgeSumTab_check_swap⟩

/-- **A carrier of the check table lies outside `ZigClass`**: the zigzag class fixes
`sgn(B_0, A_3) = -1`, the check table gives `sgn(A_3, B_0) = -1`, so `sgn(B_0, A_3) = 1`. -/
theorem check_not_zigClass
    (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hS : tabSgn P 3 0 = checkS 3 0) : ¬ ZigClass P := by
  intro hZ
  have hx : ¬ AtHub (⟨3, by norm_num⟩ : Fin 10) := by decide
  have z := hZ.1 ⟨0, by norm_num⟩ ⟨3, by norm_num⟩ hx
  have i : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl ⟨3, by norm_num⟩) (.inr ⟨0, by norm_num⟩) := (indep_lr _ _).mpr (fun h => hx h.1)
  rw [P.sgn_anti _ _ i] at z
  unfold tabSgn checkS at hS
  rw [dif_pos (by norm_num)] at hS
  rcases P.sgn_unit _ _ i with h | h
  · rw [h] at hS
    exact absurd hS (by decide)
  · rw [h] at z
    exact absurd z (by decide)

end ConwayThrackle.Gen.EightHub
