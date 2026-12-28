import ConwayThrackle.CycleTenSigns
import ConwayThrackle.EightOddSideA
import ConwayThrackle.EightHubRowClose
import ConwayThrackle.GenBridge

set_option autoImplicit false

/-!
# The cup laws at the split pairs of a B-cut, in the gaps of the cut along the A-edges

Cut the figure-eight `C₁₀ ∨ C₁₀` along a B-edge `B_s` off the hub and read the A-cycle through
the swap of the cycles.

* **The split-pair law** (`cupLegs_split`). For any sizes, (K2) makes the signed meetings of the
  legs of two cups vanish when the cut changes sign at both vertices and the two cups end on
  opposite sides of the cut (`cupCross_all` at its second branch).
* **The split pairs of the zigzag class** (`splitCut_six`, `adjCut_three`). In the zigzag class the
  cut sign of `A_v` along `B_s` is `(-1)^s τ(v)` with `τ = (1,-1,1,1,-1,-1,-1,1,-1,1)`; the
  cut changes sign at `a₁, a₂, a₄, a₇, a₈, a₉`, the cups at `a₁, a₄, a₈` end on one side and those
  at `a₂, a₇, a₉` on the other, so the split pairs with four different edges are exactly
  `{1,7}, {1,9}, {2,4}, {2,8}, {4,7}, {4,9}` and the adjacent changes are at `(1,2), (7,8), (8,9)`.
* **The signs on A** (`signsA_ten`). A pattern with (K2) whose A-orders are those of `P10` has
  A-signs `ε · sgn_P10` with `ε = ±1`: the A-cycle is a subgraph (`cycleA`) and
  `sgn_P10_or_neg` applies.
* **Gap form** (`cupLegs_gap`). With the orders of `P10` on `A` and A-signs `ε · sgn_P10`, the
  cup meetings are `ε · cupGap g v w`, where `g a = gapA P a s` and `cupGap` reads only the ranks
  and signs of `P10` and the indicators `[g a ≤ rank_a b]` (A_b after the B-block along A_a).
* **The laws in gap form** (`cupGap_split`, `cupGap_adj`). So the split-pair laws and the
  adjacent-pair laws of the class are equations `cupGap g v w = 0` in the gaps alone.
* **They have a common solution** (`gapStar_laws`). The gaps `g* = (0,0,1,7,0,0,4,3,4,7)` meet the
  hub gaps `g₀ = 0`, `g₉ = 7` (`gapA_hubFirst`, `gapA_hubLast`) and give `cupGap g* v w = 0` at
  every pair of change vertices: the split pairs, the adjacent pairs and the same-side pairs.
  The laws are not forced by the hub gaps nor by the pair `(a₁, a₉)` (`split_not_forced`).

decide sites: `splitCut_six`, `adjCut_three` (the fixed sign table of the zigzag class),
`gapStar_change`, `split_not_forced` (fixed gap vectors and the fixed object `P10`),
`hubNine_card`, `pairSix_change` (the fixed size `10`).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

variable {m n : ℕ}

/-- **The split-pair law.** Under (K2), for a cut `A_x` off the hub and vertices `b_v ≠ b_w`
whose cups have four different edges, with a sign change of the cut at both vertices and the two
cups on opposite sides of the cut, the signed meetings of the legs of the two cups vanish. -/
theorem cupLegs_split (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x) (v w : Fin n) (hvw : v ≠ w) (hvp : v ≠ prv w)
    (hwp : w ≠ prv v)
    (hσv : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x))
    (hσw : P.sgn (.inr (prv w)) (.inl x) = -P.sgn (.inr w) (.inl x))
    (hsp : decide (P.sgn (.inr w) (.inl x) = 1) ≠ decide (P.sgn (.inr v) (.inl x) = 1)) :
    cupLegs P x v w = 0 := by
  rw [cupCross_all hm hn P hK x hx v w hvw hvp hwp hσv hσw, if_neg hsp]

/-- The cut sign of `A_v` along `B_s` in the zigzag class. -/
def cutSgn (s v : Fin 10) : ℤ := if AtHub v then zigHubSgn v s else -zigSgn s v

/-- The split pairs of the cut `B_s`: four different edges, a sign change at both vertices, the
two cups on opposite sides. -/
def SplitCut (s v w : Fin 10) : Prop :=
  v ≠ w ∧ v ≠ prv w ∧ w ≠ prv v ∧ cutSgn s (prv v) = -cutSgn s v ∧
    cutSgn s (prv w) = -cutSgn s w ∧ decide (cutSgn s w = 1) ≠ decide (cutSgn s v = 1)

instance (s v w : Fin 10) : Decidable (SplitCut s v w) := by unfold SplitCut; infer_instance

/-- A sign change of the cut `B_s` at `a_v` and at `a_{v+1}`. -/
def AdjCut (s v : Fin 10) : Prop :=
  cutSgn s (prv v) = -cutSgn s v ∧ cutSgn s v = -cutSgn s (nxt v)

instance (s v : Fin 10) : Decidable (AdjCut s v) := by unfold AdjCut; infer_instance

/-- The six split pairs, in both orders. -/
def PairSix (v w : Fin 10) : Prop :=
  (v, w) ∈ [(1, 7), (7, 1), (1, 9), (9, 1), (2, 4), (4, 2), (2, 8), (8, 2), (4, 7), (7, 4),
    (4, 9), (9, 4)]

instance (v w : Fin 10) : Decidable (PairSix v w) := by unfold PairSix; infer_instance

/-- Two different vertices among the sign changes `a₁, a₂, a₄, a₇, a₈, a₉` of every cut. -/
def ChangePair (v w : Fin 10) : Prop :=
  v ∈ [1, 2, 4, 7, 8, 9] ∧ w ∈ [1, 2, 4, 7, 8, 9] ∧ v ≠ w

instance (v w : Fin 10) : Decidable (ChangePair v w) := by unfold ChangePair; infer_instance

/-- **The split pairs of every cut off the hub** (the fixed sign table of the zigzag class). -/
theorem splitCut_six :
    ∀ s : Fin 10, ¬ AtHub s → ∀ v w : Fin 10, SplitCut s v w ↔ PairSix v w := by
  unfold SplitCut PairSix cutSgn zigHubSgn zigSgn
  decide +kernel

/-- **The adjacent sign changes of every cut off the hub** (the fixed sign table of the zigzag
class). -/
theorem adjCut_three :
    ∀ s : Fin 10, ¬ AtHub s → ∀ v : Fin 10, AdjCut s v ↔ v = 1 ∨ v = 7 ∨ v = 8 := by
  unfold AdjCut cutSgn zigHubSgn zigSgn
  decide +kernel

/-- The cut sign along `B_s` read through the swap of the cycles. -/
theorem sgn_cut (P : Pattern G₁₀) (hZ : ZigClass P) (s v : Fin 10) (hs : ¬ AtHub s) :
    (swapPat P).sgn (.inr v) (.inl s) = cutSgn s v := by
  unfold cutSgn
  split_ifs with h
  · exact sgnA_hub P hZ v s h hs
  · exact sgnA_station P hZ v s h

/-- **The split-pair law of the zigzag class**: at a split pair of a cut `B_s` off the hub the
signed meetings of the two cups vanish. -/
theorem cupA_split (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P) (s : Fin 10)
    (hs : ¬ AtHub s) (v w : Fin 10) (h : SplitCut s v w) : cupLegs (swapPat P) s v w = 0 := by
  obtain ⟨hvw, hvp, hwp, cv, cw, op⟩ := h
  rw [← sgn_cut P hZ s (prv v) hs, ← sgn_cut P hZ s v hs] at cv
  rw [← sgn_cut P hZ s (prv w) hs, ← sgn_cut P hZ s w hs] at cw
  rw [← sgn_cut P hZ s v hs, ← sgn_cut P hZ s w hs] at op
  exact cupLegs_split (by norm_num) (by norm_num) (swapPat P) (condK2_swapPat P hK) s hs v w hvw
    hvp hwp cv cw op

/-- **The adjacent-pair law of the zigzag class**: at adjacent sign changes of a cut `B_s` off
the hub the signed meetings of the two cups vanish in both readings. -/
theorem cupA_adj (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P) (s : Fin 10)
    (hs : ¬ AtHub s) (v : Fin 10) (h : AdjCut s v) :
    cupLegs (swapPat P) s v (nxt v) = 0 ∧ cupLegs (swapPat P) s (nxt v) v = 0 := by
  obtain ⟨cv, cn⟩ := h
  rw [← sgn_cut P hZ s (prv v) hs, ← sgn_cut P hZ s v hs] at cv
  rw [← sgn_cut P hZ s v hs, ← sgn_cut P hZ s (nxt v) hs] at cn
  exact cupLegs_adj (by norm_num) (by norm_num) (swapPat P) (condK2_swapPat P hK) s hs v cv cn

/-- The A-cycle of the figure-eight as a subgraph. -/
def cycleA (hm : 3 ≤ m) (hn : 3 ≤ n) : DEmb (cycleGraph m hm) (eight hm hn) where
  fv := Sum.inl
  fe := Sum.inl
  fv_inj := Sum.inl_injective
  fe_inj := Sum.inl_injective
  tl_map _ := rfl
  hd_map _ := rfl

/-- **The A-signs are those of `P10` up to one sign.** A pattern on `C₁₀ ∨ C₁₀` with (K2) whose
A-orders are those of `P10` (`sgn_P10_or_neg` on the A-cycle). -/
theorem signsA_ten (P : Pattern G₁₀) (hK : CondK2 P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ i j : Fin 10, RankParity.Indep i j →
        P.sgn (.inl i) (.inl j) = ε * EvenTouch.P10.sgn i j := by
  have hQ : RankParity.CondK
      (toN1 ((cycleA (m := 10) (n := 10) (by norm_num) (by norm_num)).comap P)) :=
    (condK2_iff _).mp ((cycleA _ _).condK2_comap P hK)
  rcases RankParity.TenSigns.sgn_P10_or_neg _ hQ (fun a b c => hl a b c) with h | h
  · exact ⟨1, Or.inl rfl, fun i j hij => by rw [one_mul]; exact h i j hij⟩
  · exact ⟨-1, Or.inr rfl, fun i j hij => by rw [neg_one_mul]; exact h i j hij⟩

/-- The rank of `A_b` along `A_a` in `P10`: the number of A-edges before it. -/
def rankTen (a b : Fin 10) : ℕ :=
  (Finset.univ.filter fun i : Fin 10 => EvenTouch.P10.lt a i b = true).card

theorem rankA_ten (P : Pattern G₁₀)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (a b : Fin 10) : rankA P a b = rankTen a b := by
  unfold rankA rankTen
  simp only [hl]

/-- Along `A_a` the A-edge `A_b` comes before the cut `B_s` exactly below the gap. -/
theorem bef_ten (P : Pattern G₁₀)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (s a b : Fin 10) (hs : ¬ AtHub s) (hab : RankParity.Indep a b) :
    P.lt (.inl a) (.inl b) (.inr s) = true ↔ rankTen a b < gapA P a s := by
  rw [← rankA_ten P hl]
  exact lt_gap_iff P a b s ((indep_ll a b).mpr hab) ((indep_lr a s).mpr (fun h => hs h.2))

/-- Along `A_a` the A-edge `A_b` comes after the cut `B_s` exactly from the gap on. -/
theorem aft_ten (P : Pattern G₁₀)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (s a b : Fin 10) (hs : ¬ AtHub s) (hab : RankParity.Indep a b) :
    P.lt (.inl a) (.inr s) (.inl b) = true ↔ gapA P a s ≤ rankTen a b := by
  rw [lt_flip P ((indep_ll a b).mpr hab) ((indep_lr a s).mpr (fun h => hs h.2)) (by simp),
    ← not_lt, ← bef_ten P hl s a b hs hab]
  cases P.lt (.inl a) (.inl b) (.inr s) <;> simp

/-- **The cup meetings in the gaps of the cut.** The legs of the cup at `a_v` (the leg of
`A_{v-1}` after the cut and the leg of `A_v` before it) against those of the cup at `a_w`, with
the orders and signs of `P10` on `A` and the indicators `[g a ≤ rank_a b]`. -/
def cupGap (g : Fin 10 → ℕ) (v w : Fin 10) : ℤ :=
  (if RankParity.Indep (prv v) (prv w) ∧ g (prv v) ≤ rankTen (prv v) (prv w) ∧
        g (prv w) ≤ rankTen (prv w) (prv v)
      then EvenTouch.P10.sgn (prv v) (prv w) else 0) +
    (if RankParity.Indep (prv v) w ∧ g (prv v) ≤ rankTen (prv v) w ∧ rankTen w (prv v) < g w
      then EvenTouch.P10.sgn (prv v) w else 0) +
    (if RankParity.Indep v (prv w) ∧ rankTen v (prv w) < g v ∧ g (prv w) ≤ rankTen (prv w) v
      then EvenTouch.P10.sgn v (prv w) else 0) +
    (if RankParity.Indep v w ∧ rankTen v w < g v ∧ rankTen w v < g w
      then EvenTouch.P10.sgn v w else 0)

theorem ite_scale {c c' : Prop} [Decidable c] [Decidable c'] {x y ε : ℤ} (h : c ↔ c')
    (hx : c' → x = ε * y) : (if c then x else 0) = ε * (if c' then y else 0) := by
  by_cases hc : c'
  · rw [if_pos (h.mpr hc), if_pos hc, hx hc]
  · rw [if_neg (fun h' => hc (h.mp h')), if_neg hc, mul_zero]

/-- **The gap form of the cup meetings.** -/
theorem cupLegs_gap (P : Pattern G₁₀)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) (ε : ℤ)
    (hε : ∀ i j : Fin 10, RankParity.Indep i j →
      P.sgn (.inl i) (.inl j) = ε * EvenTouch.P10.sgn i j)
    (s : Fin 10) (hs : ¬ AtHub s) (v w : Fin 10) :
    cupLegs (swapPat P) s v w = ε * cupGap (fun a => gapA P a s) v w := by
  have I : ∀ a b : Fin 10, DGraph.Indep G₁₀ (.inr a) (.inr b) ↔ RankParity.Indep a b :=
    fun a b => indep_rr a b
  have A : ∀ a b : Fin 10, RankParity.Indep a b →
      ((swapPat P).lt (.inr a) (.inl s) (.inr b) = true ↔ gapA P a s ≤ rankTen a b) :=
    fun a b h => aft_ten P hl s a b hs h
  have B : ∀ a b : Fin 10, RankParity.Indep a b →
      ((swapPat P).lt (.inr a) (.inr b) (.inl s) = true ↔ rankTen a b < gapA P a s) :=
    fun a b h => bef_ten P hl s a b hs h
  have S : ∀ a b : Fin 10, RankParity.Indep a b →
      (swapPat P).sgn (.inr a) (.inr b) = ε * EvenTouch.P10.sgn a b :=
    fun a b h => hε a b h
  have C : ∀ a b : Fin 10, RankParity.Indep a b → RankParity.Indep b a :=
    fun a b h => (RankParity.indep_comm a b).mp h
  unfold cupLegs cupGap
  rw [mul_add, mul_add, mul_add]
  congr 1
  · congr 1
    · congr 1
      · refine ite_scale ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩ (fun h => S _ _ h.1)
        · have i := (I _ _).mp h1
          exact ⟨i, (A _ _ i).mp h2, (A _ _ (C _ _ i)).mp h3⟩
        · exact ⟨(I _ _).mpr h1, (A _ _ h1).mpr h2, (A _ _ (C _ _ h1)).mpr h3⟩
      · refine ite_scale ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩ (fun h => S _ _ h.1)
        · have i := (I _ _).mp h1
          exact ⟨i, (A _ _ i).mp h2, (B _ _ (C _ _ i)).mp h3⟩
        · exact ⟨(I _ _).mpr h1, (A _ _ h1).mpr h2, (B _ _ (C _ _ h1)).mpr h3⟩
    · refine ite_scale ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩ (fun h => S _ _ h.1)
      · have i := (I _ _).mp h1
        exact ⟨i, (B _ _ i).mp h2, (A _ _ (C _ _ i)).mp h3⟩
      · exact ⟨(I _ _).mpr h1, (B _ _ h1).mpr h2, (A _ _ (C _ _ h1)).mpr h3⟩
  · refine ite_scale ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩ (fun h => S _ _ h.1)
    · have i := (I _ _).mp h1
      exact ⟨i, (B _ _ i).mp h2, (B _ _ (C _ _ i)).mp h3⟩
    · exact ⟨(I _ _).mpr h1, (B _ _ h1).mpr h2, (B _ _ (C _ _ h1)).mpr h3⟩

/-- **The split-pair laws in the gaps.** On a pattern with (K2) in the zigzag class with the
orders of `P10` on `A`, the gaps of a cut `B_s` off the hub along the A-edges satisfy
`cupGap g v w = 0` at every split pair. -/
theorem cupGap_split (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (s : Fin 10) (hs : ¬ AtHub s) (v w : Fin 10) (h : SplitCut s v w) :
    cupGap (fun a => gapA P a s) v w = 0 := by
  obtain ⟨ε, hε1, hε⟩ := signsA_ten P hK hl
  have c := cupA_split P hK hZ s hs v w h
  rw [cupLegs_gap P hl ε hε s hs v w] at c
  rcases hε1 with rfl | rfl <;> linarith

/-- **The adjacent-pair laws in the gaps.** -/
theorem cupGap_adj (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (s : Fin 10) (hs : ¬ AtHub s) (v : Fin 10) (h : AdjCut s v) :
    cupGap (fun a => gapA P a s) v (nxt v) = 0 ∧ cupGap (fun a => gapA P a s) (nxt v) v = 0 := by
  obtain ⟨ε, hε1, hε⟩ := signsA_ten P hK hl
  obtain ⟨c1, c2⟩ := cupA_adj P hK hZ s hs v h
  rw [cupLegs_gap P hl ε hε s hs] at c1 c2
  rcases hε1 with rfl | rfl <;> constructor <;> linarith

/-- The hub gap along `A₀`: the B-block comes first. -/
theorem gapA_hubFirst (P : Pattern G₁₀) (hB : Block P xfc_T xfc_S) (hZ : ZigClass P)
    (s : Fin 10) (hs : ¬ AtHub s) : gapA P 0 s = 0 := by
  unfold gapA
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  have f := hubA_first P hB hZ s i ((indep_lr _ _).mpr (fun h' => hs h'.2)) (P.lt_dom _ _ _ h).1
  rw [lt_asymm P h] at f
  exact Bool.false_ne_true f

/-- Seven A-edges are independent of `A₉` (the fixed size `10`). -/
theorem hubNine_card :
    (Finset.univ.filter fun i : Fin 10 => RankParity.Indep (9 : Fin 10) i).card = 7 := by
  decide

/-- The hub gap along `A₉`: the B-block comes last. -/
theorem gapA_hubLast (P : Pattern G₁₀) (hB : Block P xfc_T xfc_S) (hZ : ZigClass P)
    (s : Fin 10) (hs : ¬ AtHub s) : gapA P 9 s = 7 := by
  unfold gapA
  rw [← hubNine_card]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact (indep_ll _ _).mp (P.lt_dom _ _ _ h).1
  · intro h
    exact hubA_last P hB hZ s i ((indep_lr _ _).mpr (fun h' => hs h'.2)) ((indep_ll _ _).mpr h)

/-- The gaps of the zero-meeting object. -/
def gapStar : Fin 10 → ℕ := ![0, 0, 1, 7, 0, 0, 4, 3, 4, 7]

/-- At `g*` the cups at every pair of change vertices have no signed meetings (one fixed gap
vector and the fixed object `P10`). -/
theorem gapStar_change : ∀ v w : Fin 10, ChangePair v w → cupGap gapStar v w = 0 := by
  unfold ChangePair cupGap gapStar rankTen
  decide +kernel

/-- The split pairs are pairs of change vertices (the fixed size `10`). -/
theorem pairSix_change : ∀ v w : Fin 10, PairSix v w → ChangePair v w := by
  decide

/-- **The split-pair and adjacent-pair laws have a common solution**: `g*` has the hub gaps
`g₀ = 0`, `g₉ = 7` and meets every split-pair law and every adjacent-pair law of every cut off
the hub. -/
theorem gapStar_laws : gapStar 0 = 0 ∧ gapStar 9 = 7 ∧ ∀ s : Fin 10, ¬ AtHub s →
    (∀ v w : Fin 10, SplitCut s v w → cupGap gapStar v w = 0) ∧
      (∀ v : Fin 10, AdjCut s v → cupGap gapStar v (nxt v) = 0 ∧ cupGap gapStar (nxt v) v = 0) := by
  refine ⟨rfl, rfl, fun s hs => ⟨fun v w h => ?_, fun v h => ?_⟩⟩
  · exact gapStar_change v w (pairSix_change v w ((splitCut_six s hs v w).mp h))
  · have h3 := (adjCut_three s hs v).mp h
    rcases h3 with rfl | rfl | rfl <;>
      exact ⟨gapStar_change _ _ (by decide), gapStar_change _ _ (by decide)⟩

/-- **The laws are not forced**: the hub gaps alone break the laws at `(4, 9)` and `(1, 7)`, and a
gap vector with the law at `(1, 9)` breaks the law at `(4, 9)` (fixed gap vectors and the fixed
object `P10`). -/
theorem split_not_forced :
    cupGap ![0, 0, 0, 0, 0, 0, 0, 0, 0, 7] 4 9 ≠ 0 ∧
      cupGap ![0, 0, 0, 0, 0, 0, 0, 0, 0, 7] 1 7 ≠ 0 ∧
      cupGap ![0, 0, 0, 0, 0, 0, 0, 0, 7, 7] 1 9 = 0 ∧
      cupGap ![0, 0, 0, 0, 0, 0, 0, 0, 7, 7] 4 9 ≠ 0 := by
  unfold cupGap rankTen
  decide +kernel

end ConwayThrackle.Gen.EightHub
