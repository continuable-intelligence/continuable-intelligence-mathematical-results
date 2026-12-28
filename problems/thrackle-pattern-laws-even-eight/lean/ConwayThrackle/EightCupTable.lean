import ConwayThrackle.EightCupInterleave
import ConwayThrackle.EightHubCheckCarrier

set_option autoImplicit false

/-!
# The parity of interleaving cups on the table of both cycles

Along a cut `A_x` off the hub every B-edge is independent of the cut, so each of its two
leg ends lies on a side: the head leg end of `B_{v-1}` at `b_v` lies on the left exactly when the
sign bit `S x (v-1)` is `0`, the tail leg end of `B_v` at `b_v` exactly when `S x v` is `1`; the
left side is read in the order `oA x`, the right side in the opposite order. So the right
side `cupRhs` of (K2) for two cups, and with it the parity law `cupCount_parity_all`, read
only the row `(S x ·, oA x)` of the table.

* `tabPrec`, `tabBetween`, `cupTabRhs`: the order of the leg ends and the right side of (K2)
  for the cups at `b_v`, `b_w` on one row of a table.
* `CupTab`: at every cut off the hub the number of pairs of cups whose chords interleave has
  the parity of the number of independent pairs of edges of the cut cycle. `cupTab_pattern`:
  every pattern with (K2) meets it on its own bits; `cupTab_pattern_swap`: the same along the
  B-edges with the cups of the A-cycle; `hubCrossCutLaws_cupTabs_pattern`: together with
  `HubCrossCutLaws` under a block table.
* `not_cupTab_check`: the check table, which meets `EdgeCutLaws`, violates it.
* `transO`: the orders of the check table with the places of `B_3` and `B_4` exchanged.
  `hubCrossCutLaws_cupTabs_trans`: the corrected check table with these orders meets
  `HubCrossCutLaws` (so `EdgeCutLaws`) and the cup parity of both cycles.

decide sites: the one fixed check table in `not_cupTab_check`; the one fixed table with the
orders `transO` of size `10` in `twoCutLaws_trans`, `hubCupLaw_trans`, `edgeSumTab_trans`,
`edgeSumTab_trans_swap`, `hubCrossTab_trans`, `hubCrossTab_trans_swap`, `cupTab_trans`,
`cupTab_trans_swap`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (prv prv_val)

variable {m n : ℕ}

/-- The order of the leg ends along a cut on a table row: a leg end is a side (`true` for the
left one) and an edge; the left side in the order `o`, then the right side in the opposite
order. -/
def tabPrec (o : ℕ → ℕ → Bool) : Bool × ℕ → Bool × ℕ → Bool
  | (true, e), (true, f) => o e f
  | (false, e), (false, f) => o f e
  | (true, _), (false, _) => true
  | (false, _), (true, _) => false

/-- `X ∈ (P₁, P₂)` in the cyclic order of the leg ends on a table row. -/
def tabBetween (o : ℕ → ℕ → Bool) (X P₁ P₂ : Bool × ℕ) : Bool :=
  if tabPrec o P₁ P₂ then tabPrec o P₁ X && tabPrec o X P₂
  else tabPrec o P₁ X || tabPrec o X P₂

/-- The index before `v` on the cycle `C_n`. -/
def prvN (n v : ℕ) : ℕ := if v = 0 then n - 1 else v - 1

/-- The head leg end of `B_b` along the row `x`: on the left exactly when `S x b = 0`. -/
def tabHeadEnd (S : ℕ → ℕ → ZMod 2) (x b : ℕ) : Bool × ℕ := (decide (S x b = 0), b)

/-- The tail leg end of `B_b` along the row `x`: on the left exactly when `S x b = 1`. -/
def tabTailEnd (S : ℕ → ℕ → ZMod 2) (x b : ℕ) : Bool × ℕ := (decide (S x b = 1), b)

/-- **The right side of (K2) for two cups on a table row.** The cup at `b_v` joins the head leg
end of `B_{v-1}` with the tail leg end of `B_v`; the value is
`[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]` for the cups at `b_v` and `b_w`. -/
def cupTabRhs (n : ℕ) (S : ℕ → ℕ → ZMod 2) (oA : ℕ → ℕ → ℕ → Bool) (x v w : ℕ) : ℤ :=
  (if tabBetween (oA x) (tabHeadEnd S x (prvN n w)) (tabHeadEnd S x (prvN n v))
      (tabTailEnd S x v) then 1 else 0) -
    (if tabBetween (oA x) (tabTailEnd S x w) (tabHeadEnd S x (prvN n v)) (tabTailEnd S x v)
      then 1 else 0)

/-- **The parity of interleaving cups on a table.** At every cut `A_x` off the hub the number
of pairs of cups `v < w` of `C_n` whose chords interleave, read from the row `(S x ·, oA x)`,
has the parity of the number of independent pairs of edges of `C_n`. -/
def CupTab (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oA : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ x, 1 ≤ x → x + 2 ≤ m →
    ((∑ v ∈ Finset.range n, ∑ w ∈ Finset.range n,
        if v < w then |cupTabRhs n S oA x v w| else 0 : ℤ) : ZMod 2) =
      ((∑ a : Fin n, ∑ b : Fin n,
        if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0 : ℤ) : ZMod 2)

/-- **The cup parity of both cycles on one table**: along the A-edges with the cups of `B`, and
along the B-edges with the cups of `A` and the flipped transposed sign bits. -/
def CupTabs (m n : ℕ) (S : ℕ → ℕ → ZMod 2) (oA oB : ℕ → ℕ → ℕ → Bool) : Prop :=
  CupTab m n S oA ∧ CupTab n m (fun a b => 1 + S b a) oB

/-- `tabPrec` reads the order only on the edges of its two leg ends. -/
theorem tabPrec_congr {o o' : ℕ → ℕ → Bool} {k : ℕ} (h : ∀ e < k, ∀ f < k, o e f = o' e f)
    (X Y : Bool × ℕ) (hX : X.2 < k) (hY : Y.2 < k) : tabPrec o X Y = tabPrec o' X Y := by
  obtain ⟨c, e⟩ := X
  obtain ⟨c', f⟩ := Y
  cases c <;> cases c' <;> simp only [tabPrec]
  · exact h f hY e hX
  · exact h e hX f hY

/-- `tabBetween` reads the order only on the edges of its three leg ends. -/
theorem tabBetween_congr {o o' : ℕ → ℕ → Bool} {k : ℕ} (h : ∀ e < k, ∀ f < k, o e f = o' e f)
    (X P₁ P₂ : Bool × ℕ) (hX : X.2 < k) (h₁ : P₁.2 < k) (h₂ : P₂.2 < k) :
    tabBetween o X P₁ P₂ = tabBetween o' X P₁ P₂ := by
  unfold tabBetween
  rw [tabPrec_congr h P₁ P₂ h₁ h₂, tabPrec_congr h P₁ X h₁ hX, tabPrec_congr h X P₂ hX h₂]

/-- The index before `v < n` is below `n`. -/
theorem prvN_lt {n v : ℕ} (hv : v < n) : prvN n v < n := by
  unfold prvN
  split_ifs <;> omega

/-- `cupTabRhs` reads only the row `x` of the signs and of the orders below `n`. -/
theorem cupTabRhs_congr {S S' : ℕ → ℕ → ZMod 2} {o o' : ℕ → ℕ → ℕ → Bool} (x : ℕ)
    (hS : ∀ b < n, S x b = S' x b) (ho : ∀ e < n, ∀ f < n, o x e f = o' x e f) {v w : ℕ}
    (hv : v < n) (hw : w < n) : cupTabRhs n S o x v w = cupTabRhs n S' o' x v w := by
  have pv := prvN_lt hv
  have pw := prvN_lt hw
  have hh : ∀ b < n, tabHeadEnd S x b = tabHeadEnd S' x b := fun b hb => by
    unfold tabHeadEnd
    rw [hS b hb]
  have ht : ∀ b < n, tabTailEnd S x b = tabTailEnd S' x b := fun b hb => by
    unfold tabTailEnd
    rw [hS b hb]
  unfold cupTabRhs
  rw [hh _ pv, hh _ pw, ht _ hv, ht _ hw,
    tabBetween_congr ho (tabHeadEnd S' x (prvN n w)) (tabHeadEnd S' x (prvN n v))
      (tabTailEnd S' x v) pw pv hv,
    tabBetween_congr ho (tabTailEnd S' x w) (tabHeadEnd S' x (prvN n v)) (tabTailEnd S' x v)
      hw pv hv]

/-- `CupTab` reads the signs and the orders only on the rows off the hub, below `n`. -/
theorem cupTab_congr {S S' : ℕ → ℕ → ZMod 2} {o o' : ℕ → ℕ → ℕ → Bool}
    (hS : ∀ x, 1 ≤ x → x + 2 ≤ m → ∀ b < n, S x b = S' x b)
    (ho : ∀ x, 1 ≤ x → x + 2 ≤ m → ∀ e < n, ∀ f < n, o x e f = o' x e f)
    (h : CupTab m n S o) : CupTab m n S' o' := by
  intro x hx1 hx2
  rw [← h x hx1 hx2]
  congr 1
  refine Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun w hw => ?_))
  rw [Finset.mem_range] at hv hw
  rw [cupTabRhs_congr x (hS x hx1 hx2) (ho x hx1 hx2) hv hw]

section Pattern

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The order of two side leg ends of B-edges along an A-edge is the order of the table row. -/
theorem prec_sideEnd (P : Pattern (eight hm hn)) (x : Fin m) (c c' : Bool) (e f : Fin n) :
    prec P (.inl x) (sideEnd c (.inr e)) (sideEnd c' (.inr f)) =
      tabPrec (tabOrdA P x.val) (c, e.val) (c', f.val) := by
  have h : ∀ b b' : Fin n, tabOrdA P x.val b.val b'.val = P.lt (.inl x) (.inr b) (.inr b') := by
    intro b b'
    unfold tabOrdA
    rw [dif_pos ⟨x.isLt, b.isLt, b'.isLt⟩]
  cases c <;> cases c' <;> simp [sideEnd, prec, tabPrec, h, block]

/-- `between` of three side leg ends of B-edges along an A-edge is `tabBetween` on the row. -/
theorem between_sideEnd (P : Pattern (eight hm hn)) (x : Fin m) (c₁ c₂ c₃ : Bool)
    (e₁ e₂ e₃ : Fin n) :
    between P (.inl x) (sideEnd c₁ (.inr e₁)) (sideEnd c₂ (.inr e₂)) (sideEnd c₃ (.inr e₃)) =
      tabBetween (tabOrdA P x.val) (c₁, e₁.val) (c₂, e₂.val) (c₃, e₃.val) := by
  unfold between tabBetween
  simp only [prec_sideEnd]

/-- The side of the head leg end of `B_b` along `A_x` off the hub, read through the sign bit. -/
theorem sideBit_headV (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (b : Fin n) :
    decide (P.sgn (.inr b) (.inl x) ≠ 1) = decide (tabSgn P x.val b.val = 0) := by
  have i : (eight hm hn).Indep (.inl x) (.inr b) := (indep_lr _ _).mpr (fun h => hx h.1)
  have e : tabSgn P x.val b.val = sgnBit (P.sgn (.inl x) (.inr b)) := by
    unfold tabSgn
    rw [dif_pos ⟨x.isLt, b.isLt⟩]
  rw [P.sgn_anti _ _ i, e]
  rcases P.sgn_unit _ _ i with h | h <;> rw [h] <;> decide

/-- The side of the tail leg end of `B_b` along `A_x` off the hub, read through the sign bit. -/
theorem sideBit_tailV (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (b : Fin n) :
    decide (P.sgn (.inr b) (.inl x) = 1) = decide (tabSgn P x.val b.val = 1) := by
  have i : (eight hm hn).Indep (.inl x) (.inr b) := (indep_lr _ _).mpr (fun h => hx h.1)
  have e : tabSgn P x.val b.val = sgnBit (P.sgn (.inl x) (.inr b)) := by
    unfold tabSgn
    rw [dif_pos ⟨x.isLt, b.isLt⟩]
  rw [P.sgn_anti _ _ i, e]
  rcases P.sgn_unit _ _ i with h | h <;> rw [h] <;> decide

/-- **`cupRhs` is `cupTabRhs` on the table of the pattern.** -/
theorem cupTabRhs_pattern (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x)
    (v w : Fin n) :
    cupTabRhs n (tabSgn P) (tabOrdA P) x.val v.val w.val = cupRhs P x v w := by
  have pv : prvN n v.val = (prv v).val := by
    rw [prv_val]
    rfl
  have pw : prvN n w.val = (prv w).val := by
    rw [prv_val]
    rfl
  unfold cupTabRhs cupRhs tabHeadEnd tabTailEnd
  rw [legEnd_headV P x hx v, legEnd_tailV P x hx v, legEnd_headV P x hx w,
    legEnd_tailV P x hx w, pv, pw, sideBit_headV P x hx (prv v), sideBit_tailV P x hx v,
    sideBit_headV P x hx (prv w), sideBit_tailV P x hx w, between_sideEnd, between_sideEnd]

/-- **The cup parity on the table of a pattern.** Every pattern with (K2) on `C_m ∨ C_n` meets
`CupTab` on its own sign bits and its orders along the A-edges. -/
theorem cupTab_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P) :
    CupTab m n (tabSgn P) (tabOrdA P) := by
  intro x hx1 hx2
  have hxm : x < m := by omega
  have hX : ¬ AtHub (⟨x, hxm⟩ : Fin m) := by
    rw [atHub_iff]
    change ¬ (x = 0 ∨ x + 1 = m)
    omega
  rw [← cupCount_parity_all hm hn P hK ⟨x, hxm⟩ hX]
  congr 1
  simp only [Finset.sum_range]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
  have e := cupTabRhs_pattern P ⟨x, hxm⟩ hX v w
  by_cases h : v < w
  · rw [if_pos (Fin.lt_def.mp h), if_pos h, ← e]
  · rw [if_neg (fun k => h (Fin.lt_def.mpr k)), if_neg h]

/-- The sign bit of a B-edge off the hub against an A-edge, seen from the other cycle. -/
theorem tabSgn_swapPat_row (P : Pattern (eight hm hn)) (s a : ℕ) (hs1 : 1 ≤ s)
    (hs2 : s + 2 ≤ n) (ha : a < m) : tabSgn (swapPat P) s a = 1 + tabSgn P a s := by
  have hs : s < n := by omega
  have hsB : ¬ AtHub (⟨s, hs⟩ : Fin n) := by
    rw [atHub_iff]
    change ¬ (s = 0 ∨ s + 1 = n)
    omega
  have i : (eight hm hn).Indep (.inl ⟨a, ha⟩) (.inr ⟨s, hs⟩) :=
    (indep_lr _ _).mpr (fun h => hsB h.2)
  unfold tabSgn
  rw [dif_pos ⟨hs, ha⟩, dif_pos ⟨ha, hs⟩]
  change sgnBit (P.sgn (.inr ⟨s, hs⟩) (.inl ⟨a, ha⟩)) =
    1 + sgnBit (P.sgn (.inl ⟨a, ha⟩) (.inr ⟨s, hs⟩))
  rw [P.sgn_anti _ _ i, sgnBit_neg _ (P.sgn_unit _ _ i), add_comm]

/-- **The cup parity of the A-cycle on the table of a pattern**: along every B-edge off the hub,
with the flipped transposed sign bits and the orders along the B-edges. -/
theorem cupTab_pattern_swap (P : Pattern (eight hm hn)) (hK : CondK2 P) :
    CupTab n m (fun a b => 1 + tabSgn P b a) (tabOrdB P) :=
  cupTab_congr (fun s hs1 hs2 a ha => tabSgn_swapPat_row P s a hs1 hs2 ha)
    (fun _ _ _ _ _ _ _ => rfl) (cupTab_pattern (swapPat P) (condK2_swapPat P hK))

/-- **The cup parity of both cycles on the table of a pattern** with (K2). -/
theorem cupTabs_pattern (P : Pattern (eight hm hn)) (hK : CondK2 P) :
    CupTabs m n (tabSgn P) (tabOrdA P) (tabOrdB P) :=
  ⟨cupTab_pattern P hK, cupTab_pattern_swap P hK⟩

end Pattern

/-- **The table of one pattern meets the hub cross laws, the edge cut laws and the cup parity of
both cycles**, under (K2) and a block table. -/
theorem hubCrossCutLaws_cupTabs_pattern {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : BlockTable P xfc_S xfc_T) :
    ∃ (πA hA₀ hA₁ πB hB₀ hB₁ : ℕ → ZMod 2) (β₀ β₁ : ℕ → Bool),
      HubCrossCutLaws m n (tabSgn P) πA hA₀ hA₁ πB hB₀ hB₁ (tabOrdA P) (tabOrdB P) β₀ β₁ ∧
        CupTabs m n (tabSgn P) (tabOrdA P) (tabOrdB P) := by
  obtain ⟨πA, hA₀, hA₁, πB, hB₀, hB₁, β₀, β₁, h⟩ := hubCrossCutLaws_pattern P hK hB
  exact ⟨πA, hA₀, hA₁, πB, hB₀, hB₁, β₀, β₁, h, cupTabs_pattern P hK⟩

/-- **The check table violates the cup parity** (decide on this one object, at the cut `A_1`):
no pair of cups interleaves, against the `35` independent pairs of `C_10`. -/
theorem not_cupTab_check : ¬ CupTab 10 10 checkS checkO := by
  intro h
  have e := h 1 (by norm_num) (by norm_num)
  rw [indepPairs_ten] at e
  revert e
  unfold cupTabRhs tabHeadEnd tabTailEnd prvN checkO checkPos checkS tablePos
  decide

/-! ## The check orders with two places exchanged -/

/-- The exchange of the indices `3` and `4`. -/
def transThreeFour (b : ℕ) : ℕ := if b = 3 then 4 else if b = 4 then 3 else b

theorem transThreeFour_lt {b : ℕ} (hb : b < 10) : transThreeFour b < 10 := by
  unfold transThreeFour
  split_ifs <;> omega

theorem transThreeFour_inj {a b : ℕ} (h : a ≠ b) : transThreeFour a ≠ transThreeFour b := by
  unfold transThreeFour
  split_ifs <;> omega

/-- The places of the check table with the places of `B_3` and `B_4` exchanged. -/
def transPos (d b : ℕ) : ℕ := checkPos d (transThreeFour b)

/-- The orders of the check table with the places of `B_3` and `B_4` exchanged. -/
def transO (d b b' : ℕ) : Bool := decide (transPos d b < transPos d b')

theorem transPos_inj (d : ℕ) : ∀ a < 10, ∀ b < 10, a ≠ b → transPos d a ≠ transPos d b :=
  fun _ ha _ hb hab => checkPos_inj d _ (transThreeFour_lt ha) _ (transThreeFour_lt hb)
    (transThreeFour_inj hab)

/-- The exchanged orders are strict total orders. -/
theorem transO_order (d : ℕ) : StrictOrderOn 10 (transO d) :=
  strictOrderOn_of_pos 10 (transPos d) (transPos_inj d)

/-- **The exchanged table meets `TwoCutLaws`** with side bit `1` at every cut (decide on this
one object for the rank shifts). -/
theorem twoCutLaws_trans :
    TwoCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) transO transO := by
  unfold TwoCutLaws
  refine ⟨⟨fun d _ _ _ => transO_order d, fun s _ _ _ => transO_order s⟩,
    fun x _ _ _ => cutLaws_one _ _ _ (fun d => ?_), fun s _ _ _ => cutLaws_one _ _ _ (fun d => ?_),
    ?_, ?_⟩
  · rw [checkS_cast, checkS_cast]
    push_cast
    ring
  · rw [checkS_cast, checkS_cast]
    push_cast
    ring
  · unfold transO transPos transThreeFour checkPos checkS tablePos
    decide
  · unfold transO transPos transThreeFour checkPos checkS tablePos
    decide

/-- **The hub cup law on the exchanged table** (decide on this one object). -/
theorem hubCupLaw_trans : HubCupLaw 10 10 checkS transO hubCheckBeta0 hubCheckBeta1 := by
  unfold HubCupLaw hubPot checkS transO transPos transThreeFour checkPos hubCheckBeta0
    hubCheckBeta1 tablePos
  decide

/-- **The edge sum along the B-edges on the exchanged table** (decide on this one object). -/
theorem edgeSumTab_trans : EdgeSumTab 10 10 checkS transO := by
  intro x hx1 hx2 l hl1 hl2
  have hx : x ≤ 8 := by omega
  have hl : l ≤ 8 := by omega
  unfold checkS transO transPos transThreeFour checkPos bitSgn tablePos
  interval_cases x <;> interval_cases l <;> decide

/-- **The edge sum along the A-edges on the exchanged table** (decide on this one object). -/
theorem edgeSumTab_trans_swap : EdgeSumTab 10 10 (fun a b => 1 + checkS b a) transO := by
  intro x hx1 hx2 l hl1 hl2
  have hx : x ≤ 8 := by omega
  have hl : l ≤ 8 := by omega
  unfold checkS transO transPos transThreeFour checkPos bitSgn tablePos
  interval_cases x <;> interval_cases l <;> decide

/-- **The exchanged table meets `EdgeCutLaws`.** -/
theorem edgeCutLaws_trans :
    EdgeCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) transO transO hubCheckBeta0 hubCheckBeta1 :=
  ⟨⟨twoCutLaws_trans, hubSideBits_hubCheck, hubCupLaw_trans⟩, edgeSumTab_trans,
    edgeSumTab_trans_swap⟩

/-- **The hub cross law of the B-cycle on the exchanged table** (decide on this one object). -/
theorem hubCrossTab_trans :
    HubCrossTab 10 10 checkS (fun _ => 0) (fun _ => 0) (fun _ => 1) transO transO hubCheckBeta0
      hubCheckBeta1 hubCheckAfter (hubCheckSgn 1) := by
  refine ⟨fun t u => ?_, fun u h1 h2 => ?_, fun x hx2 hx3 v hv1 hv2 _ => ?_⟩
  · unfold hubCheckSgn
    split_ifs <;> simp
  · have hu : u ≤ 7 := by omega
    unfold hubCheckAfter
    interval_cases u <;> decide
  · have hx : x ≤ 7 := by omega
    have hv : v ≤ 9 := by omega
    unfold rowPairTab legPairTab cupArcTab hubCheckBeta0 hubCheckBeta1 hubCheckAfter hubCheckSgn
      checkS transO transPos transThreeFour checkPos bitSgn tablePos
    interval_cases x <;> interval_cases v <;> decide

/-- **The hub cross law of the A-cycle on the exchanged table** (decide on this one object). -/
theorem hubCrossTab_trans_swap :
    HubCrossTab 10 10 (fun a b => 1 + checkS b a) (fun _ => 0) (fun _ => 0) (fun _ => 1) transO
      transO hubCheckBeta0 hubCheckBeta1 hubCheckAfter (hubCheckSgn (-1)) := by
  refine ⟨fun t u => ?_, fun u h1 h2 => ?_, fun x hx2 hx3 v hv1 hv2 _ => ?_⟩
  · unfold hubCheckSgn
    split_ifs <;> simp
  · have hu : u ≤ 7 := by omega
    unfold hubCheckAfter
    interval_cases u <;> decide
  · have hx : x ≤ 7 := by omega
    have hv : v ≤ 9 := by omega
    unfold rowPairTab legPairTab cupArcTab hubCheckBeta0 hubCheckBeta1 hubCheckAfter hubCheckSgn
      checkS transO transPos transThreeFour checkPos bitSgn tablePos
    interval_cases x <;> interval_cases v <;> decide

/-- **The exchanged table meets `HubCrossCutLaws`**: the hub and side bits of the corrected
check table with the orders `transO`. -/
theorem hubCrossCutLaws_trans :
    HubCrossCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) transO transO hubCheckBeta0 hubCheckBeta1 :=
  ⟨edgeCutLaws_trans, ⟨_, _, hubCrossTab_trans⟩, ⟨_, _, _, _, hubCrossTab_trans_swap⟩⟩

/-- **The cup parity of the B-cycle on the exchanged table** (decide on this one object). -/
theorem cupTab_trans : CupTab 10 10 checkS transO := by
  intro x hx1 hx2
  rw [indepPairs_ten]
  have hx : x ≤ 8 := by omega
  unfold cupTabRhs tabHeadEnd tabTailEnd prvN transO transPos transThreeFour checkPos checkS
    tablePos
  interval_cases x <;> decide

/-- **The cup parity of the A-cycle on the exchanged table** (decide on this one object). -/
theorem cupTab_trans_swap : CupTab 10 10 (fun a b => 1 + checkS b a) transO := by
  intro x hx1 hx2
  rw [indepPairs_ten]
  have hx : x ≤ 8 := by omega
  unfold cupTabRhs tabHeadEnd tabTailEnd prvN transO transPos transThreeFour checkPos checkS
    tablePos
  interval_cases x <;> decide

/-- **The cup parity of both cycles on the exchanged table.** -/
theorem cupTabs_trans : CupTabs 10 10 checkS transO transO :=
  ⟨cupTab_trans, cupTab_trans_swap⟩

/-- **One table of `C_10 ∨ C_10` meets the hub cross laws, the edge cut laws and the cup parity
of both cycles.** -/
theorem hubCrossCutLaws_cupTabs_trans :
    HubCrossCutLaws 10 10 checkS (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) transO transO hubCheckBeta0 hubCheckBeta1 ∧
    CupTabs 10 10 checkS transO transO :=
  ⟨hubCrossCutLaws_trans, cupTabs_trans⟩

end ConwayThrackle.Gen.EightHub
