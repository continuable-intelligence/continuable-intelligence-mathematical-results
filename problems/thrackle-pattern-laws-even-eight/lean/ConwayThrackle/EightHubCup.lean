import ConwayThrackle.EightCupBound

set_option autoImplicit false

/-!
# The hub cup of a B-cut and the emptiness of the zigzag block class

Cut the figure-eight `C₁₀ ∨ C₁₀` along a B-edge `B_s` off the hub and read the A-cycle through the
swap of the cycles.

* **The hub cup meets nothing** (`rankTen_le`, `cupGap_hub_zero`). With the hub gaps `g₀ = 0`
  (the B-block first along `A₀`) and `g₉ = 7` (last along `A₉`) every leg term of the cup at the
  hub vertex `a₀` vanishes: `cupGap g 0 w = 0` for every `w`.
* **The hub cup is crossed** (`arcTerm_hub_cross`). In the zigzag class the two hub A-edges
  come first along an even B-row and the cut keeps its sign at both of them. So the chord of the
  cup at `a₀` joins the right leg end of `A₉` to the left leg end of `A₀`, and between them on the
  circle of leg ends lies exactly one other leg end: the right end of `A₀` when `A₀` comes before
  `A₉` (an end of the cup at `a₁`), the left end of `A₉` otherwise (an end of the cup at `a₉`).
  The right side of the cup law is `1` at `(0, 1)` or `-1` at `(0, 9)`, whatever the order of
  the stations.
* **The class is empty** (`zigBlock_false`, `oddClass_false`). The cup law `ε · cupGap = arcTerm`
  at the hub pair then reads `0 = ±1`: no pattern with (K2), the block law, the zigzag data and the
  orders of `P10` on `A` exists; `OddStation` is not used.
* **The gap laws alone admit a solution** (`gapCirc`, `gapCirc_laws`). The gaps
  `g° = (0, 5, 1, 7, 0, 2, 4, 3, 1, 7)` meet the hub gaps, every split-pair law, every adjacent-pair
  law in both readings, and `|cupGap g° v w| ≤ 1` at every pair: the emptiness is read at the hub
  pair, not in the gap system.

decide sites: `rankTen_le` (the fixed object `P10`); `gapCirc_laws` (one fixed gap vector and
`P10`); `nxtTen_zero` (the fixed size `10`); single values of `prv` and `AtHub`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- Along every A-edge at most six A-edges come before another one in `P10` (the fixed object). -/
theorem rankTen_le : ∀ a b : Fin 10, rankTen a b ≤ 6 := by
  unfold rankTen
  decide +kernel

/-- **The hub cup meets nothing.** With the B-block first along `A₀` and last along `A₉`, the cup
at the hub vertex `a₀` has no signed meetings with any cup. -/
theorem cupGap_hub_zero (g : Fin 10 → ℕ) (h0 : g 0 = 0) (h9 : 7 ≤ g 9) (w : Fin 10) :
    cupGap g 0 w = 0 := by
  have p0 : prv (0 : Fin 10) = 9 := by decide
  have r1 := rankTen_le 9 (prv w)
  have r2 := rankTen_le 9 w
  have n1 : ¬ (RankParity.Indep 9 (prv w) ∧ g 9 ≤ rankTen 9 (prv w) ∧
      g (prv w) ≤ rankTen (prv w) 9) := fun h => by have := h.2.1; omega
  have n2 : ¬ (RankParity.Indep 9 w ∧ g 9 ≤ rankTen 9 w ∧ rankTen w 9 < g w) :=
    fun h => by have := h.2.1; omega
  have n3 : ¬ (RankParity.Indep 0 (prv w) ∧ rankTen 0 (prv w) < g 0 ∧
      g (prv w) ≤ rankTen (prv w) 0) := fun h => by have := h.2.1; omega
  have n4 : ¬ (RankParity.Indep 0 w ∧ rankTen 0 w < g 0 ∧ rankTen w 0 < g w) :=
    fun h => by have := h.2.1; omega
  unfold cupGap
  rw [p0, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
  norm_num

/-- The successor of an index of `C₁₀` is `0` exactly at `9` (the fixed size `10`). -/
theorem nxtTen_zero : ∀ j : Fin 10, (nxt j).val = 0 ↔ j.val = 9 := by
  decide

/-- **The hub cup is crossed.** In the zigzag class, along an even cut `B_s` off the hub, the right
side of the cup law is `1` at the pair `(a₀, a₁)` or `-1` at the pair `(a₀, a₉)`, according to the
order of the two hub A-edges along the cut. -/
theorem arcTerm_hub_cross (P : Pattern G₁₀) (hZ : ZigClass P) (s : Fin 10) (hs : ¬ AtHub s)
    (he : s.val % 2 = 0) :
    arcTerm (swapPat P) s 0 1 = 1 ∨ arcTerm (swapPat P) s 0 9 = -1 := by
  have p0 : prv (0 : Fin 10) = 9 := by decide
  have p1 : prv (1 : Fin 10) = 0 := by decide
  have p9 : prv (9 : Fin 10) = 8 := by decide
  have h0 : AtHub (0 : Fin 10) := by decide
  have h9 : AtHub (9 : Fin 10) := by decide
  have c0 : cutSgn s 0 = 1 := by
    unfold cutSgn zigHubSgn
    rw [if_pos h0, if_pos he]
  have c9 : cutSgn s 9 = 1 := by
    unfold cutSgn zigHubSgn
    rw [if_pos h9, if_pos he]
  have iA : ∀ a : Fin 10, DGraph.Indep G₁₀ (.inl a) (.inr s) :=
    fun a => (indep_lr _ _).mpr (fun h => hs h.2)
  have hub : ∀ j x : Fin 10, AtHub j → ¬ AtHub x →
      P.lt (.inr s) (.inl j) (.inl x) = true ∧ P.lt (.inr s) (.inl x) (.inl j) = false := by
    intro j x hj hx
    obtain ⟨e1, e2⟩ := hZ.2.1 s j x hj hx (iA j)
    rw [e1, e2]
    unfold zigBef zigPlace
    rw [if_pos he, if_pos he]
    have hj' : j.val = 0 ∨ j.val = 9 := by
      rcases hj with h | h
      · exact Or.inl h
      · exact Or.inr ((nxtTen_zero j).mp h)
    have hx' : ¬ (x.val = 0 ∨ x.val = 9) := by
      rintro (h | h)
      · exact hx (Or.inl h)
      · exact hx (Or.inr ((nxtTen_zero x).mpr h))
    rw [if_pos hj', if_neg hx']
    simp
  have h1 : ¬ AtHub (1 : Fin 10) := by decide
  have h8 : ¬ AtHub (8 : Fin 10) := by decide
  obtain ⟨a01, a10⟩ := hub 0 1 h0 h1
  obtain ⟨a91, a19⟩ := hub 9 1 h9 h1
  obtain ⟨a08, a80⟩ := hub 0 8 h0 h8
  obtain ⟨a98, a89⟩ := hub 9 8 h9 h8
  have f09 : P.lt (.inr s) (.inl 9) (.inl 0) = !P.lt (.inr s) (.inl 0) (.inl 9) :=
    lt_flip P ((indep_rl _ _).mpr (fun h => hs h.2)) ((indep_rl _ _).mpr (fun h => hs h.2))
      (by simp)
  cases h : P.lt (.inr s) (.inl 0) (.inl 9)
  · right
    have h90 : P.lt (.inr s) (.inl 9) (.inl 0) = true := by rw [f09, h]; rfl
    unfold arcTerm
    rw [sgn_cut P hZ s (prv 9) hs, sgn_cut P hZ s (prv 0) hs, sgn_cut P hZ s 0 hs,
      sgn_cut P hZ s 9 hs, p9, p0, c0, c9]
    generalize decide (cutSgn s 8 ≠ 1) = q
    cases q <;> simp [between, prec, block, sideEnd, swapPat_lt, h90, a80, a89]
  · left
    unfold arcTerm
    rw [sgn_cut P hZ s (prv 1) hs, sgn_cut P hZ s (prv 0) hs, sgn_cut P hZ s 0 hs,
      sgn_cut P hZ s 1 hs, p1, p0, c0, c9]
    generalize decide (cutSgn s 1 = 1) = q
    cases q <;> simp [between, prec, block, sideEnd, swapPat_lt, h, a10, a19]

/-- **The zigzag block class is empty.** No pattern on `C₁₀ ∨ C₁₀` with (K2), the block law, the
zigzag data and the orders of `P10` on `A` exists: along the cut `B₂` the cup law at the hub pair
reads `0 = ±1`. -/
theorem zigBlock_false (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) : False := by
  have h2 : ¬ AtHub (2 : Fin 10) := by decide
  obtain ⟨ε, -, hε⟩ := cupGap_arc P hK hl
  have z : ∀ w : Fin 10, cupGap (fun a => gapA P a 2) 0 w = 0 := fun w =>
    cupGap_hub_zero _ (gapA_hubFirst P hB hZ 2 h2) (gapA_hubLast P hB hZ 2 h2).ge w
  rcases arcTerm_hub_cross P hZ 2 h2 (by decide) with e | e
  · have k := hε 2 h2 0 1 (by decide)
    rw [z 1, mul_zero, e] at k
    exact absurd k (by norm_num)
  · have k := hε 2 h2 0 9 (by decide)
    rw [z 9, mul_zero, e] at k
    exact absurd k (by norm_num)

/-- **The odd-hub class is empty**: the block-table branch `{CondK2, Block, P10 on A, ZigClass,
OddStation}` has no member. -/
theorem oddClass_false (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hD : OddClassData P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) : False :=
  zigBlock_false P hK hB hD.1 hl

/-- The gaps of the solution of the gap laws read off the branch `g₂ ≤ 2`, `g₃ = 7`, `g₈ = 1` of the
pair `(3, 9)`. -/
def gapCirc : Fin 10 → ℕ := ![0, 5, 1, 7, 0, 2, 4, 3, 1, 7]

/-- **The gap laws have a solution with the bound**: `g°` has the hub gaps, meets every split-pair
law and every adjacent-pair law of every cut off the hub, and `|cupGap g° v w| ≤ 1` at every pair
(one fixed gap vector and the fixed object `P10`). -/
theorem gapCirc_laws : gapCirc 0 = 0 ∧ gapCirc 9 = 7 ∧ ∀ s : Fin 10, ¬ AtHub s →
    (∀ v w : Fin 10, SplitCut s v w → cupGap gapCirc v w = 0) ∧
      (∀ v : Fin 10, AdjCut s v → cupGap gapCirc v (nxt v) = 0 ∧ cupGap gapCirc (nxt v) v = 0) ∧
      (∀ v w : Fin 10, v ≠ w → |cupGap gapCirc v w| ≤ 1) := by
  have six : ∀ v w : Fin 10, PairSix v w → cupGap gapCirc v w = 0 := by
    unfold PairSix cupGap gapCirc rankTen
    decide +kernel
  have adj : ∀ v : Fin 10, (v = 1 ∨ v = 7 ∨ v = 8) →
      cupGap gapCirc v (nxt v) = 0 ∧ cupGap gapCirc (nxt v) v = 0 := by
    unfold cupGap gapCirc rankTen
    decide +kernel
  have bd : ∀ v w : Fin 10, v ≠ w → |cupGap gapCirc v w| ≤ 1 := by
    unfold cupGap gapCirc rankTen
    decide +kernel
  refine ⟨rfl, rfl, fun s hs => ⟨fun v w h => ?_, fun v h => ?_, bd⟩⟩
  · exact six v w ((splitCut_six s hs v w).mp h)
  · exact adj v ((adjCut_three s hs v).mp h)

end ConwayThrackle.Gen.EightHub
