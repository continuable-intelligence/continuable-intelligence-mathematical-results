import ConwayThrackle.EightCutRankTable
import ConwayThrackle.EightCupConst

set_option autoImplicit false

/-!
# The hub cup law on the block class, on the table of both cycles

Cut the figure-eight `C_m ∨ C_n` along an A-edge `A_x` off the hub. The cup at `b_v` is the head
leg of `B_{v-1}` (after the cut) with the tail leg of `B_v` (before it); at `v = 0` it is the cup of
the two hub B-edges at the hub.

* **The leg sum** (`cupLegs_row`). For every pattern the signed meetings of the legs of the cup at
  `b_v` with the legs of all cups are the signed B-crossings of its two legs (`headLegCross`,
  `tailLegCross`): every B-edge is the union of its two legs. No (K2), no block law.
* **The hub cup law** (`hubCup_sides`). Under (K2) and the block of A-crossings along every B-edge,
  `τ_x(B_{n-1}) + τ_x(B_0)` is, modulo `2`, the number of B-edges after the A-block along `B_{n-1}`
  plus the number before it along `B_0`, for every `A_x` off the hub. Through the swap of the
  cycles this is the leg side of the cup law at the hub pair read by `arcTerm_hub_cross`.
* **The side bits on the table** (`HubSideBits`, `hubSide_closed`). With `β₀ j = [B_j <_{B_0} A_1]`
  and `β₁ j = [A_1 <_{B_{n-1}} B_j]`, at a cut `B_s` the side bits are `1 + h₀(s)` and `1 + h₁(s)`
  (`hubPlace`, `hubPlace_zero_bit`, `hubPlace_last_bit`), so the right side is
  `Σ_s (h₀(s) + h₁(s)) + β₀(n-2) + β₁(1)`: the side bit of `B_{n-2}` along `B_0` and of `B_1`
  along `B_{n-1}` enter beside the place bits of the cuts.
* **The table of one pattern** (`hubCupCutLaws_pattern`): every pattern with (K2) and a block
  table meets `TwoCutLaws`, the side bits and the hub cup law on its own bits.
* **The left side is fixed by the rank shift** (`hubPot_const`), and the law adds no condition
  (`hubCupCutLaws_extend`): for `n ≥ 4` every solution of `TwoCutLaws` meets the hub cup law with
  the side bit of `B_1` along `B_{n-1}` read off the law.
* **A table on `C_10 ∨ C_10`** (`hubCupCutLaws_witness`): the table of `twoCutLaws_witness` with
  `β₀ = 0` and `β₁ j = [2 ≤ j ≤ 7]`.

decide sites: `hubCupCutLaws_witness` (one fixed table); residues of `ZMod 2` (`bz_decide_zero`,
`hubPlace_zero_bit`, `hubPlace_last_bit`, `hubCupCutLaws_extend`).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv bz)

variable {m n : ℕ}

/-- A sum over the vertices of `C_n` read through `prv` is the same sum. -/
theorem sum_prv_comp (f : Fin n → ℤ) : ∑ w : Fin n, f (prv w) = ∑ j : Fin n, f j := by
  have e := (nxt_bijective (p := n)).sum_comp (fun w => f (prv w))
  simp only [prv_nxt] at e
  exact e.symm

/-- Two leg terms of one edge against one leg: the places of the cut and of the other edge along
the crossing edge are complementary. -/
theorem ite_pair_flip (p : Prop) [Decidable p] (b c d : Bool) (s : ℤ) (h : p → d = !c) :
    ((if p ∧ b = true ∧ c = true then s else 0) + if p ∧ b = true ∧ d = true then s else 0) =
      if p ∧ b = true then s else 0 := by
  by_cases hp : p
  · rw [h hp]
    cases b <;> cases c <;> simp [hp]
  · simp [hp]

/-- The bit of a conjunction with a true proposition is the bit of the other conjunct. -/
theorem bz_decide_and (p : Prop) [Decidable p] (hp : p) (b : Bool) :
    bz (decide (p ∧ b = true)) = bz b := by
  cases b
  · simp
  · simp [hp]

/-- The bit of a residue being `0` is its complement. -/
theorem bz_decide_zero (a : ZMod 2) : bz (decide (a = 0)) = 1 + a := by
  revert a
  decide

section Legs

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The signed B-crossings of the leg of `B_a` after the cut `A_x`. -/
def headLegCross (P : Pattern (eight hm hn)) (x : Fin m) (a : Fin n) : ℤ :=
  ∑ j : Fin n, if (eight hm hn).Indep (.inr a) (.inr j) ∧
      P.lt (.inr a) (.inl x) (.inr j) = true then P.sgn (.inr a) (.inr j) else 0

/-- The signed B-crossings of the leg of `B_a` before the cut `A_x`. -/
def tailLegCross (P : Pattern (eight hm hn)) (x : Fin m) (a : Fin n) : ℤ :=
  ∑ j : Fin n, if (eight hm hn).Indep (.inr a) (.inr j) ∧
      P.lt (.inr a) (.inr j) (.inl x) = true then P.sgn (.inr a) (.inr j) else 0

/-- **The leg sum.** For every pattern and a cut `A_x` off the hub, the signed meetings of the
legs of the cup at `b_v` with the legs of all cups are the signed B-crossings of the head leg of
`B_{v-1}` and of the tail leg of `B_v`. -/
theorem cupLegs_row (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n) :
    ∑ w : Fin n, cupLegs P x v w = headLegCross P x (prv v) + tailLegCross P x v := by
  have iX : ∀ c : Fin n, (eight hm hn).Indep (.inr c) (.inl x) :=
    fun c => (indep_rl _ _).mpr (fun h => hx h.1)
  have fl : ∀ a c : Fin n, (eight hm hn).Indep (.inr c) (.inr a) →
      P.lt (.inr c) (.inr a) (.inl x) = !P.lt (.inr c) (.inl x) (.inr a) :=
    fun a c h => lt_flip P (iX c) h (by simp)
  have r1 : (∑ w : Fin n, if (eight hm hn).Indep (.inr (prv v)) (.inr (prv w)) ∧
        P.lt (.inr (prv v)) (.inl x) (.inr (prv w)) = true ∧
        P.lt (.inr (prv w)) (.inl x) (.inr (prv v)) = true
      then P.sgn (.inr (prv v)) (.inr (prv w)) else 0) =
      ∑ j : Fin n, if (eight hm hn).Indep (.inr (prv v)) (.inr j) ∧
        P.lt (.inr (prv v)) (.inl x) (.inr j) = true ∧
        P.lt (.inr j) (.inl x) (.inr (prv v)) = true
      then P.sgn (.inr (prv v)) (.inr j) else 0 :=
    sum_prv_comp (fun j : Fin n => if (eight hm hn).Indep (.inr (prv v)) (.inr j) ∧
        P.lt (.inr (prv v)) (.inl x) (.inr j) = true ∧
        P.lt (.inr j) (.inl x) (.inr (prv v)) = true
      then P.sgn (.inr (prv v)) (.inr j) else 0)
  have r3 : (∑ w : Fin n, if (eight hm hn).Indep (.inr v) (.inr (prv w)) ∧
        P.lt (.inr v) (.inr (prv w)) (.inl x) = true ∧
        P.lt (.inr (prv w)) (.inl x) (.inr v) = true
      then P.sgn (.inr v) (.inr (prv w)) else 0) =
      ∑ j : Fin n, if (eight hm hn).Indep (.inr v) (.inr j) ∧
        P.lt (.inr v) (.inr j) (.inl x) = true ∧
        P.lt (.inr j) (.inl x) (.inr v) = true
      then P.sgn (.inr v) (.inr j) else 0 :=
    sum_prv_comp (fun j : Fin n => if (eight hm hn).Indep (.inr v) (.inr j) ∧
        P.lt (.inr v) (.inr j) (.inl x) = true ∧
        P.lt (.inr j) (.inl x) (.inr v) = true
      then P.sgn (.inr v) (.inr j) else 0)
  unfold cupLegs headLegCross tailLegCross
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, r1, r3, add_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ =>
      ite_pair_flip _ _ _ _ _ (fun h => fl _ _ (indep_comm.mp h)))
  · exact Finset.sum_congr rfl (fun j _ =>
      ite_pair_flip _ _ _ _ _ (fun h => fl _ _ (indep_comm.mp h)))

/-- The head leg crossings modulo `2`: the number of B-edges after `A_x` along `B_a`. -/
theorem headLegCross_mod_two (P : Pattern (eight hm hn)) (x : Fin m) (a : Fin n) :
    ((headLegCross P x a : ℤ) : ZMod 2) =
      ∑ j : Fin n, if (eight hm hn).Indep (.inr a) (.inr j) ∧
        P.lt (.inr a) (.inl x) (.inr j) = true then 1 else 0 := by
  unfold headLegCross
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl (fun j _ => zmodTwo_sign_ite _ _ (fun h => P.sgn_unit _ _ h.1))

/-- The tail leg crossings modulo `2`: the number of B-edges before `A_x` along `B_a`. -/
theorem tailLegCross_mod_two (P : Pattern (eight hm hn)) (x : Fin m) (a : Fin n) :
    ((tailLegCross P x a : ℤ) : ZMod 2) =
      ∑ j : Fin n, if (eight hm hn).Indep (.inr a) (.inr j) ∧
        P.lt (.inr a) (.inr j) (.inl x) = true then 1 else 0 := by
  unfold tailLegCross
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl (fun j _ => zmodTwo_sign_ite _ _ (fun h => P.sgn_unit _ _ h.1))

/-- On the block of A-crossings along every B-edge the head leg crossings do not depend on the
cut. -/
theorem headLegCross_cut_free (P : Pattern (eight hm hn)) (hB : Block P xfc_S xfc_T)
    (x y : Fin m) (hx : ¬ AtHub x) (hy : ¬ AtHub y) (a : Fin n) :
    headLegCross P x a = headLegCross P y a := by
  unfold headLegCross
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : (eight hm hn).Indep (.inr a) (.inr j)
  · rw [(lt_station_free P hB x y hx hy a j h).1]
  · simp [h]

/-- On the block of A-crossings along every B-edge the tail leg crossings do not depend on the
cut. -/
theorem tailLegCross_cut_free (P : Pattern (eight hm hn)) (hB : Block P xfc_S xfc_T)
    (x y : Fin m) (hx : ¬ AtHub x) (hy : ¬ AtHub y) (a : Fin n) :
    tailLegCross P x a = tailLegCross P y a := by
  unfold tailLegCross
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : (eight hm hn).Indep (.inr a) (.inr j)
  · rw [(lt_station_free P hB x y hx hy a j h).2]
  · simp [h]

/-- **The hub cup law.** Under (K2) and the block of A-crossings along every B-edge, along every
cut `A_x` off the hub the potentials of the two hub B-edges add up, modulo `2`, to the number of
B-edges after the A-block along `B_{n-1}` and before it along `B_0`, read at the station `A_1`. -/
theorem hubCup_sides (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_S xfc_T)
    (x : Fin m) (hx : ¬ AtHub x) :
    cutPot P x ⟨n - 1, by omega⟩ + cutPot P x ⟨0, by omega⟩ =
      (∑ j : Fin n, if (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inr j) ∧
          P.lt (.inr ⟨n - 1, by omega⟩) (.inl ⟨1, by omega⟩) (.inr j) = true then 1 else 0) +
        ∑ j : Fin n, if (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inr j) ∧
          P.lt (.inr ⟨0, by omega⟩) (.inr j) (.inl ⟨1, by omega⟩) = true then 1 else 0 := by
  have h1 := one_off_hub hm
  have e := cutPot_pair_eq_legs P hK x hx ⟨0, by omega⟩
  rw [cupLegs_row P x hx, Int.cast_add, headLegCross_cut_free P hB x ⟨1, by omega⟩ hx h1,
    tailLegCross_cut_free P hB x ⟨1, by omega⟩ hx h1, headLegCross_mod_two, tailLegCross_mod_two,
    prv_zero (show 0 < n by omega)] at e
  exact e

end Legs

/-- The potential sum of the two hub B-edges along `A_d` on a table: the ranks of `B_{n-1}` and
`B_0` along `A_d` and the bits of the signs of `A_d` against them. -/
def hubPot (n : ℕ) (S : ℕ → ℕ → ZMod 2) (oA : ℕ → ℕ → ℕ → Bool) (d : ℕ) : ZMod 2 :=
  boolCount (fun i => oA d i (n - 1)) n + boolCount (fun i => oA d i 0) n + S d (n - 1) + S d 0

/-- **The hub cup law on a table**: along every `A_d` off the hub the potential sum of the two hub
B-edges is the number of side bits `β₁` (B-edges after the A-block along `B_{n-1}`) and `β₀`
(B-edges before the A-block along `B_0`), modulo `2`. -/
def HubCupLaw (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oA : ℕ → ℕ → ℕ → Bool) (β₀ β₁ : ℕ → Bool) :
    Prop :=
  ∀ d < m, 1 ≤ d → d + 2 ≤ m → hubPot n S oA d = boolCount β₁ n + boolCount β₀ n

/-- **The side bits of the hub B-edges**: `β₀` lives on the B-edges crossing `B_0`, `β₁` on those
crossing `B_{n-1}`; at a cut `B_s` they are the complements of the place bits `h₀(s)`, `h₁(s)`. -/
def HubSideBits (n : ℕ) (hB₀ hB₁ : ℕ → ZMod 2) (β₀ β₁ : ℕ → Bool) : Prop :=
  (∀ j, β₀ j = true → 2 ≤ j ∧ j + 2 ≤ n) ∧ (∀ j, β₁ j = true → 1 ≤ j ∧ j + 3 ≤ n) ∧
    ∀ s < n, 2 ≤ s → s + 3 ≤ n → bz (β₀ s) = 1 + hB₀ s ∧ bz (β₁ s) = 1 + hB₁ s

/-- **The cut laws of both cycles with the hub cup law** on one table. -/
def HubCupCutLaws (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2)
    (oA oB : ℕ → ℕ → ℕ → Bool) (β₀ β₁ : ℕ → Bool) : Prop :=
  TwoCutLaws m n S πA hA₀ hA₁ πB hB₀ hB₁ oA oB ∧ HubSideBits n hB₀ hB₁ β₀ β₁ ∧
    HubCupLaw m n S oA β₀ β₁

/-- **The right side in closed form**: the place bits of the cuts, the side bit of `B_{n-2}` along
`B_0` and the side bit of `B_1` along `B_{n-1}`. -/
theorem hubSide_closed {hB₀ hB₁ : ℕ → ZMod 2} {β₀ β₁ : ℕ → Bool} (hn : 4 ≤ n)
    (h : HubSideBits n hB₀ hB₁ β₀ β₁) :
    boolCount β₁ n + boolCount β₀ n =
      (∑ i ∈ Finset.range n, if 2 ≤ i ∧ i + 3 ≤ n then hB₀ i + hB₁ i else 0) +
        bz (β₀ (n - 2)) + bz (β₁ 1) := by
  obtain ⟨s0, s1, c⟩ := h
  have h2 : (2 : ZMod 2) = 0 := by decide
  have f0 : ∀ j, ¬ (2 ≤ j ∧ j + 2 ≤ n) → β₀ j = false := fun j hj => by
    cases hb : β₀ j
    · rfl
    · exact absurd (s0 j hb) hj
  have f1 : ∀ j, ¬ (1 ≤ j ∧ j + 3 ≤ n) → β₁ j = false := fun j hj => by
    cases hb : β₁ j
    · rfl
    · exact absurd (s1 j hb) hj
  have pw : ∀ i ∈ Finset.range n,
      ((if β₁ i = true then (1 : ZMod 2) else 0) + if β₀ i = true then 1 else 0) =
        ((if 2 ≤ i ∧ i + 3 ≤ n then hB₀ i + hB₁ i else 0) +
          if i = n - 2 then bz (β₀ (n - 2)) else 0) + if i = 1 then bz (β₁ 1) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hc : 2 ≤ i ∧ i + 3 ≤ n
    · obtain ⟨c0, c1⟩ := c i hi hc.1 hc.2
      rw [if_pos hc, if_neg (show ¬ i = n - 2 by omega), if_neg (show ¬ i = 1 by omega)]
      change bz (β₁ i) + bz (β₀ i) = _
      rw [c0, c1]
      linear_combination h2
    · rw [if_neg hc]
      by_cases e2 : i = n - 2
      · rw [if_pos e2, if_neg (show ¬ i = 1 by omega), f1 i (by omega), e2]
        simp [bz]
      · by_cases e1 : i = 1
        · rw [if_neg e2, if_pos e1, f0 i (by omega), e1]
          simp [bz]
        · rw [if_neg e2, if_neg e1, f0 i (by omega), f1 i (by omega)]
          simp
  rw [boolCount_eq_sum, boolCount_eq_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl pw,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.mpr (show n - 2 < n by omega)),
    if_pos (Finset.mem_range.mpr (show 1 < n by omega))]

/-- **The left side is fixed by the rank shift.** On every solution of `TwoCutLaws` the potential
sum of the two hub B-edges is one value along all A-edges off the hub. -/
theorem hubPot_const {S : ℕ → ℕ → ZMod 2} {πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2}
    {oA oB : ℕ → ℕ → ℕ → Bool} (h : TwoCutLaws m n S πA hA₀ hA₁ πB hB₀ hB₁ oA oB)
    (hn : 1 ≤ n) : ∀ d, 1 ≤ d → d + 2 ≤ m → hubPot n S oA d = hubPot n S oA 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  obtain ⟨-, -, -, R, -⟩ := h
  intro d
  induction d with
  | zero => exact fun h1 => absurd h1 (by omega)
  | succ d ih =>
    intro _ h3
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rfl
    · rw [← ih hd (by omega)]
      have R0 := R d (by omega) hd (by omega) 0 (by omega)
      have R1 := R d (by omega) hd (by omega) (n - 1) (by omega)
      unfold hubPot
      linear_combination R0 + R1 + (S (d + 1) (n - 1) + S (d + 1) 0 -
        boolCount (fun i => oA d i (n - 1)) n - boolCount (fun i => oA d i 0) n + (n : ZMod 2)) * h2

/-- **The hub cup law adds no condition.** For `n ≥ 4` every solution of `TwoCutLaws` meets the
hub cup law with the side bits `1 + h₀(s)`, `1 + h₁(s)` at the cuts, `β₀ (n-2) = 0` and the side
bit `β₁ 1` of `B_1` along `B_{n-1}` read off the law. -/
theorem hubCupCutLaws_extend {S : ℕ → ℕ → ZMod 2} {πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2}
    {oA oB : ℕ → ℕ → ℕ → Bool} (h : TwoCutLaws m n S πA hA₀ hA₁ πB hB₀ hB₁ oA oB)
    (hn : 4 ≤ n) :
    ∃ β₀ β₁ : ℕ → Bool, HubCupCutLaws m n S πA hA₀ hA₁ πB hB₀ hB₁ oA oB β₀ β₁ := by
  have two : ∀ a b : ZMod 2, ¬ a = b → a = b + 1 := by decide
  let e : Bool := decide (hubPot n S oA 1 ≠
    ∑ i ∈ Finset.range n, if 2 ≤ i ∧ i + 3 ≤ n then hB₀ i + hB₁ i else 0)
  let β₀ : ℕ → Bool := fun j => if 2 ≤ j ∧ j + 3 ≤ n then decide (hB₀ j = 0) else false
  let β₁ : ℕ → Bool := fun j =>
    if j = 1 then e else if 2 ≤ j ∧ j + 3 ≤ n then decide (hB₁ j = 0) else false
  have sides : HubSideBits n hB₀ hB₁ β₀ β₁ := by
    unfold HubSideBits
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun s _ hs2 hs3 => ⟨?_, ?_⟩⟩
    · simp only [β₀] at hj
      by_cases hc : 2 ≤ j ∧ j + 3 ≤ n
      · omega
      · rw [if_neg hc] at hj
        exact absurd hj (by simp)
    · simp only [β₁] at hj
      by_cases h1 : j = 1
      · omega
      · rw [if_neg h1] at hj
        by_cases hc : 2 ≤ j ∧ j + 3 ≤ n
        · omega
        · rw [if_neg hc] at hj
          exact absurd hj (by simp)
    · simp only [β₀]
      rw [if_pos (show 2 ≤ s ∧ s + 3 ≤ n from ⟨hs2, hs3⟩)]
      exact bz_decide_zero (hB₀ s)
    · simp only [β₁]
      rw [if_neg (show ¬ s = 1 by omega), if_pos (show 2 ≤ s ∧ s + 3 ≤ n from ⟨hs2, hs3⟩)]
      exact bz_decide_zero (hB₁ s)
  refine ⟨β₀, β₁, ?_⟩
  unfold HubCupCutLaws HubCupLaw
  refine ⟨h, sides, fun d _ hd1 hd2 => ?_⟩
  have b0 : β₀ (n - 2) = false := by
    simp only [β₀]
    rw [if_neg (show ¬ (2 ≤ n - 2 ∧ n - 2 + 3 ≤ n) by omega)]
  have b1 : β₁ 1 = e := by
    simp only [β₁]
    rw [if_pos trivial]
  rw [hubSide_closed hn sides, hubPot_const h (by omega) d hd1 hd2, b0, b1]
  by_cases hc : hubPot n S oA 1 =
      ∑ i ∈ Finset.range n, if 2 ≤ i ∧ i + 3 ≤ n then hB₀ i + hB₁ i else 0
  · have he : e = false := decide_eq_false (fun h' => h' hc)
    rw [he, hc]
    simp [bz]
  · have he : e = true := decide_eq_true hc
    rw [he, two _ _ hc]
    simp [bz]

/-- **A table on `C_10 ∨ C_10`** (decide on this one object): the table of `twoCutLaws_witness`
with the side bits `β₀ = 0` (every B-crossing of `B_0` after its A-block) and `β₁ j = [2 ≤ j ≤ 7]`
(`B_1` before the A-block along `B_9`, the cuts after it) meets the hub cup law. -/
theorem hubCupCutLaws_witness :
    HubCupCutLaws 10 10
      (fun a b => if (b = 9 ∧ 1 ≤ a ∧ a ≤ 8) ∨ (a = 9 ∧ 1 ≤ b ∧ b ≤ 8) then 1 else 0)
      (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0)
      (fun _ b b' => decide (tablePos b < tablePos b'))
      (fun _ a a' => decide (tablePos a < tablePos a'))
      (fun _ => false) (fun j => decide (2 ≤ j ∧ j ≤ 7)) := by
  unfold HubCupCutLaws HubSideBits
  refine ⟨twoCutLaws_witness, ⟨fun j h => absurd h (by simp), fun j h => ?_, by decide⟩, ?_⟩
  · simp only [decide_eq_true_eq] at h
    omega
  · unfold HubCupLaw hubPot tablePos
    decide

section Pattern

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- A B-edge independent of `B_0` is one of `B_2, …, B_{n-2}`. -/
theorem indep_zero_range (j : Fin n)
    (h : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inr j)) : 2 ≤ j.val ∧ j.val + 2 ≤ n := by
  rw [indep_rr] at h
  obtain ⟨h1, -, h3, h4, -⟩ := h
  simp only [RankParity.tl, RankParity.hd, ne_eq, Fin.ext_iff, RankParity.nxt_val]
    at h1 h3 h4
  split_ifs at h3 h4 <;> omega

/-- A B-edge independent of `B_{n-1}` is one of `B_1, …, B_{n-3}`. -/
theorem indep_last_range (j : Fin n)
    (h : (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inr j)) :
    1 ≤ j.val ∧ j.val + 3 ≤ n := by
  rw [indep_rr] at h
  obtain ⟨h1, -, h3, h4, -⟩ := h
  simp only [RankParity.tl, RankParity.hd, ne_eq, Fin.ext_iff, RankParity.nxt_val]
    at h1 h3 h4
  split_ifs at h3 h4 <;> omega

/-- A cut `B_s`, `2 ≤ s ≤ n - 3`, crosses both hub B-edges. -/
theorem indep_hubB (s : Fin n) (hs2 : 2 ≤ s.val) (hs3 : s.val + 3 ≤ n) :
    (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inr s) ∧
      (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inr s) := by
  obtain ⟨i0, i1⟩ := indep_hubA (hm := hn) (hn := hm) s hs2 hs3
  exact ⟨indep_comm.mp ((indep_rr _ _).mpr ((indep_ll _ _).mp i0)),
    indep_comm.mp ((indep_rr _ _).mpr ((indep_ll _ _).mp i1))⟩

/-- The place bit of a cut `B_s` in the hub row `B_0` is the complement of its side bit:
`h₀(s) = 1 + [B_s <_{B_0} A_1]`. -/
theorem hubPlace_zero_bit (P : Pattern (eight hm hn)) (s : Fin n) (hs2 : 2 ≤ s.val)
    (hs3 : s.val + 3 ≤ n) :
    hubPlace (swapPat P) ⟨0, by omega⟩ s =
      1 + bz (P.lt (.inr ⟨0, by omega⟩) (.inr s) (.inl ⟨1, by omega⟩)) := by
  obtain ⟨i0, -⟩ := indep_hubA (hm := hn) (hn := hm) s hs2 hs3
  have ht : (eight hn hm).Indep (.inl (⟨0, by omega⟩ : Fin n)) (.inr (⟨1, by omega⟩ : Fin m)) :=
    (indep_lr _ _).mpr (fun h => one_off_hub hm h.2)
  have g := lt_gap_iff (swapPat P) ⟨0, by omega⟩ s ⟨1, by omega⟩ (indep_comm.mp i0) ht
  unfold hubPlace
  cases hl : P.lt (.inr ⟨0, by omega⟩) (.inr s) (.inl ⟨1, by omega⟩)
  · have hr : ¬ rankA (swapPat P) ⟨0, by omega⟩ s <
        gapA (swapPat P) ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      fun h' => Bool.noConfusion ((g.mpr h').symm.trans hl)
    have hh : hubHit (swapPat P) ⟨0, by omega⟩ s ⟨1, by omega⟩ := by
      unfold hubHit
      refine Or.inr ?_
      rw [decide_eq_decide]
      exact ⟨fun _ => rfl, fun _ => by omega⟩
    rw [if_pos hh]
    decide
  · have hr := g.mp hl
    have hh : ¬ hubHit (swapPat P) ⟨0, by omega⟩ s ⟨1, by omega⟩ := by
      unfold hubHit
      rintro (h' | h')
      · exact h' (indep_comm.mp i0)
      · rw [decide_eq_decide] at h'
        have := h'.mpr rfl
        omega
    rw [if_neg hh]
    decide

/-- The place bit of a cut `B_s` in the hub row `B_{n-1}` is its order against `A_1`:
`h₁(s) = [B_s <_{B_{n-1}} A_1]`. -/
theorem hubPlace_last_bit (P : Pattern (eight hm hn)) (s : Fin n) (hs2 : 2 ≤ s.val)
    (hs3 : s.val + 3 ≤ n) :
    hubPlace (swapPat P) ⟨n - 1, by omega⟩ s =
      bz (P.lt (.inr ⟨n - 1, by omega⟩) (.inr s) (.inl ⟨1, by omega⟩)) := by
  obtain ⟨-, i1⟩ := indep_hubA (hm := hn) (hn := hm) s hs2 hs3
  have ht : (eight hn hm).Indep (.inl (⟨n - 1, by omega⟩ : Fin n))
      (.inr (⟨1, by omega⟩ : Fin m)) :=
    (indep_lr _ _).mpr (fun h => one_off_hub hm h.2)
  have g := lt_gap_iff (swapPat P) ⟨n - 1, by omega⟩ s ⟨1, by omega⟩ (indep_comm.mp i1) ht
  have hv : ((⟨n - 1, by omega⟩ : Fin n).val = 0) ↔ False := by
    simp only [iff_false]
    omega
  unfold hubPlace
  cases hl : P.lt (.inr ⟨n - 1, by omega⟩) (.inr s) (.inl ⟨1, by omega⟩)
  · have hr : ¬ rankA (swapPat P) ⟨n - 1, by omega⟩ s <
        gapA (swapPat P) ⟨n - 1, by omega⟩ ⟨1, by omega⟩ :=
      fun h' => Bool.noConfusion ((g.mpr h').symm.trans hl)
    have hh : ¬ hubHit (swapPat P) ⟨n - 1, by omega⟩ s ⟨1, by omega⟩ := by
      unfold hubHit
      rintro (h' | h')
      · exact h' (indep_comm.mp i1)
      · rw [decide_eq_decide, hv] at h'
        exact h'.mp (by omega)
    rw [if_neg hh]
    decide
  · have hr := g.mp hl
    have hh : hubHit (swapPat P) ⟨n - 1, by omega⟩ s ⟨1, by omega⟩ := by
      unfold hubHit
      refine Or.inr ?_
      rw [decide_eq_decide, hv]
      exact ⟨fun h' => by omega, False.elim⟩
    rw [if_pos hh]
    decide

/-- **The table of one pattern with the hub cup law.** Under (K2) and a block table of the two
cycles, every pattern meets `TwoCutLaws` on its own bits, its side bits along the hub B-edges
read at `A_1` meet `HubSideBits` with its place bits, and the hub cup law holds. -/
theorem hubCupCutLaws_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : BlockTable P xfc_S xfc_T) :
    HubCupCutLaws m n
      (fun a b => if h : a < m ∧ b < n then sgnBit (P.sgn (.inl ⟨a, h.1⟩) (.inr ⟨b, h.2⟩))
        else 0)
      (fun x => if h : x < m then
          bz (P.lt (.inl ⟨x, h⟩) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
            bz (P.lt (.inl ⟨x, h⟩) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩)) else 0)
      (fun x => if h : x < m then hubPlace P ⟨0, by omega⟩ ⟨x, h⟩ else 0)
      (fun x => if h : x < m then hubPlace P ⟨m - 1, by omega⟩ ⟨x, h⟩ else 0)
      (fun s => if h : s < n then
          bz (P.lt (.inr ⟨s, h⟩) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩)) +
            bz (P.lt (.inr ⟨s, h⟩) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩)) else 0)
      (fun s => if h : s < n then hubPlace (swapPat P) ⟨0, by omega⟩ ⟨s, h⟩ else 0)
      (fun s => if h : s < n then hubPlace (swapPat P) ⟨n - 1, by omega⟩ ⟨s, h⟩ else 0)
      (fun d b b' => if h : d < m ∧ b < n ∧ b' < n then
          P.lt (.inl ⟨d, h.1⟩) (.inr ⟨b, h.2.1⟩) (.inr ⟨b', h.2.2⟩) else false)
      (fun s a a' => if h : s < n ∧ a < m ∧ a' < m then
          P.lt (.inr ⟨s, h.1⟩) (.inl ⟨a, h.2.1⟩) (.inl ⟨a', h.2.2⟩) else false)
      (fun j => if h : j < n then
          decide ((eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inr ⟨j, h⟩) ∧
            P.lt (.inr ⟨0, by omega⟩) (.inr ⟨j, h⟩) (.inl ⟨1, by omega⟩) = true) else false)
      (fun j => if h : j < n then
          decide ((eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inr ⟨j, h⟩) ∧
            P.lt (.inr ⟨n - 1, by omega⟩) (.inl ⟨1, by omega⟩) (.inr ⟨j, h⟩) = true)
        else false) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h1 := one_off_hub hm
  unfold HubCupCutLaws HubSideBits HubCupLaw
  refine ⟨twoCutLaws_pattern P hK hB, ⟨fun j hj => ?_, fun j hj => ?_, fun s hs hs2 hs3 => ?_⟩,
    fun d hd hd1 hd2 => ?_⟩
  · dsimp only at hj
    by_cases hjn : j < n
    · rw [dif_pos hjn, decide_eq_true_eq] at hj
      exact indep_zero_range ⟨j, hjn⟩ hj.1
    · rw [dif_neg hjn] at hj
      exact absurd hj (by simp)
  · dsimp only at hj
    by_cases hjn : j < n
    · rw [dif_pos hjn, decide_eq_true_eq] at hj
      exact indep_last_range ⟨j, hjn⟩ hj.1
    · rw [dif_neg hjn] at hj
      exact absurd hj (by simp)
  · obtain ⟨i0, i1⟩ := indep_hubB (hm := hm) (hn := hn) ⟨s, hs⟩ hs2 hs3
    have iA : (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inl ⟨1, by omega⟩) :=
      (indep_rl _ _).mpr (fun h => h1 h.1)
    have fl := lt_flip P i1 iA (by simp)
    dsimp only
    rw [dif_pos hs, dif_pos hs, dif_pos hs, dif_pos hs, hubPlace_zero_bit P ⟨s, hs⟩ hs2 hs3,
      hubPlace_last_bit P ⟨s, hs⟩ hs2 hs3, fl]
    have bb : ∀ b : Bool, bz b = 1 + (1 + bz b) ∧ bz (!b) = 1 + bz b := by decide
    rw [bz_decide_and _ i0, bz_decide_and _ i1]
    exact ⟨(bb _).1, (bb _).2⟩
  · have hx : ¬ AtHub (⟨d, hd⟩ : Fin m) := by
      rw [atHub_iff]
      change ¬ (d = 0 ∨ d + 1 = m)
      omega
    have E := hubCup_sides P hK hB.1 ⟨d, hd⟩ hx
    have c0 : boolCount (fun j => if h : j < n then
          decide ((eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inr ⟨j, h⟩) ∧
            P.lt (.inr ⟨0, by omega⟩) (.inr ⟨j, h⟩) (.inl ⟨1, by omega⟩) = true) else false) n =
        ∑ j : Fin n, if (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inr j) ∧
          P.lt (.inr ⟨0, by omega⟩) (.inr j) (.inl ⟨1, by omega⟩) = true then 1 else 0 := by
      rw [boolCount_eq_card, Finset.natCast_card_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [dif_pos j.isLt, Fin.eta, decide_eq_true_eq]
    have c1 : boolCount (fun j => if h : j < n then
          decide ((eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inr ⟨j, h⟩) ∧
            P.lt (.inr ⟨n - 1, by omega⟩) (.inl ⟨1, by omega⟩) (.inr ⟨j, h⟩) = true)
          else false) n =
        ∑ j : Fin n, if (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inr j) ∧
          P.lt (.inr ⟨n - 1, by omega⟩) (.inl ⟨1, by omega⟩) (.inr j) = true then 1 else 0 := by
      rw [boolCount_eq_card, Finset.natCast_card_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [dif_pos j.isLt, Fin.eta, decide_eq_true_eq]
    have iL : (eight hm hn).Indep (.inl ⟨d, hd⟩) (.inr ⟨n - 1, by omega⟩) :=
      (indep_lr _ _).mpr (fun h => hx h.1)
    have iZ : (eight hm hn).Indep (.inl ⟨d, hd⟩) (.inr ⟨0, by omega⟩) :=
      (indep_lr _ _).mpr (fun h => hx h.1)
    unfold cutPot at E
    rw [P.sgn_anti _ _ iL, P.sgn_anti _ _ iZ, sgnBit_neg _ (P.sgn_unit _ _ iL),
      sgnBit_neg _ (P.sgn_unit _ _ iZ)] at E
    unfold hubPot
    dsimp only
    rw [boolCount_cutRank P d hd (n - 1) (by omega), boolCount_cutRank P d hd 0 (by omega),
      dif_pos ⟨hd, (by omega : n - 1 < n)⟩, dif_pos ⟨hd, (by omega : 0 < n)⟩, c0, c1]
    linear_combination E - h2

end Pattern

end ConwayThrackle.Gen.EightHub
