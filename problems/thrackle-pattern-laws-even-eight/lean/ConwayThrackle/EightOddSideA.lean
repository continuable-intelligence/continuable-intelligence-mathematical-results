import ConwayThrackle.EightHubLink
import ConwayThrackle.EightCycleSwap

set_option autoImplicit false

/-!
# The A side of the odd-hub class: block table, hub legs, hub order, the cup pair at a₁, a₉

On `C₁₀ ∨ C₁₀` take the zigzag class with the odd-hub station at every station off the hub
(`OddClassData`), with (K2), the block law along the A-edges and the orders of `P10` on `A`.
Cut along a B-edge `B_s` off the hub and read the A-cycle through the swap of the cycles.

* **Block table** (`oddClass_blockB`). The data alone put the A-crossings of every B-edge into one
  block: along an even `B_v` the hub A-edges come first, then the stations, then the B-edges;
  along an odd `B_v` the reverse. So the class lies in the block-table branch.
* **Hub legs on A** (`hubA_first`, `hubA_last`). The hub gaps put every A-crossing of `A₀`
  after its B-block and every A-crossing of `A₉` before it, so the cup of a B-cut at `a₀` is
  empty.
* **Hub order** (`hubOrderA`). The (K2) instance at the vertex `a₁` and the hub, with the hub
  B-edge `B₀` and the hub A-edge `A₉` (`crossRowB` read through the swap), fixes the order of
  the hub A-edges along every B-row: `A₀ <_{B_s} A₉` exactly for even `s`.
* **The cup pair `(a₁, a₉)`** (`cupA_one_nine`). The cut `B_s` changes sign at `a₁` and `a₉`
  with opposite signs, so the cup law (`cupCross_all` through the swap) makes the signed
  meetings of the two cups vanish; with the hub legs this is a law on three A-A signs and the
  gaps of `A₁`, `A₈`. The parity region bits `[A_b <_{A_a} B_s] = [a odd]` make it a sum of
  three units (`cupA_parity_excluded`): the A side cannot carry the region bits of the B side.

decide sites (fixed objects of size `10`): the sign and order values in `zigBef_hub`,
`signs_ten`, `oddLt_first_ten`, and single values (independence, `prv`, `epsIn`) in the proofs.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- **The data of the odd-hub class**: the zigzag class with the odd-hub station at every
station off the hub. -/
def OddClassData (P : Pattern G₁₀) : Prop :=
  ZigClass P ∧ ∀ x : Fin 10, ¬ AtHub x → OddStation P x

/-- The orders of the zigzag completion between a hub A-edge and the station `A₁` (one fixed
object, evaluated by `decide`). -/
theorem zigBef_hub : ∀ v j : Fin 10, AtHub j →
    zigBef v j 1 = decide (v.val % 2 = 0) ∧ zigBef v 1 j = decide (v.val % 2 = 1) := by
  unfold zigBef zigPlace
  decide +kernel

/-- The signs of the zigzag class used along a B-cut (one fixed object, evaluated by
`decide`). -/
theorem signs_ten : ∀ s : Fin 10, ¬ AtHub s →
    zigHubSgn 0 s = zigSgn s 1 ∧ zigSgn s 8 = zigHubSgn 9 s ∧ zigSgn 0 1 = 1 ∧
      (decide (zigHubSgn 9 s ≠ 1) = decide (-zigSgn s 1 = 1)) ∧
      (decide (zigHubSgn 9 s = 1) ≠ decide (-zigSgn s 1 = 1)) ∧
      zigSgn s 1 = (if s.val % 2 = 0 then 1 else -1) := by
  unfold zigHubSgn zigSgn
  decide +kernel

/-- Along the station `A₁` the hub B-edge `B₀` comes before every B-edge off the hub (one fixed
object, evaluated by `decide`). -/
theorem oddLt_first_ten : ∀ s : Fin 10, ¬ AtHub s → oddLt (-besideLastSgn 1) 0 s = true := by
  unfold oddLt pentaLt
  decide +kernel

/-- **The class is in the block-table branch**: along every B-edge the A-crossings form one
block. -/
theorem oddClass_blockB (P : Pattern G₁₀) (hD : OddClassData P) : Block P xfc_S xfc_T := by
  rintro e f g k ⟨v, rfl⟩ ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨b, rfl⟩ h1 h2
  have ib : RankParity.Indep v b := (indep_rr v b).mp (P.lt_dom _ _ _ h2).1
  have h1s : ¬ AtHub (1 : Fin 10) := by decide
  have st : ∀ x : Fin 10, ¬ AtHub x → P.lt (.inr v) (.inr b) (.inl x) = oddTau v :=
    fun x hx => (hD.2 x hx).2.1 v b ib
  have i1 : DGraph.Indep G₁₀ (.inr v) (.inl 1) := (indep_rl _ _).mpr (fun h => h1s h.1)
  by_cases hv : v.val % 2 = 0
  · have tv : oddTau v = false := by simp [oddTau]; omega
    by_cases hh : AtHub i'
    · have ii : DGraph.Indep G₁₀ (.inl i') (.inr v) := indep_comm.mp (P.lt_dom _ _ _ h2).2
      have z := (hD.1.2.1 v i' 1 hh h1s ii).1
      rw [(zigBef_hub v i' hh).1, decide_eq_true hv] at z
      have b1 : P.lt (.inr v) (.inl 1) (.inr b) = true := by
        have f := lt_flip P (P.lt_dom _ _ _ h2).1 i1 (by simp)
        rw [f, st 1 h1s, tv]
        rfl
      have t := P.lt_trans _ _ _ _ z b1
      rw [lt_asymm P h2] at t
      exact Bool.false_ne_true t
    · rw [st i' hh, tv] at h2
      exact Bool.false_ne_true h2
  · have tv : oddTau v = true := by simp [oddTau]; omega
    by_cases hh : AtHub i
    · have ii : DGraph.Indep G₁₀ (.inl i) (.inr v) := indep_comm.mp (P.lt_dom _ _ _ h1).1
      have z := (hD.1.2.1 v i 1 hh h1s ii).2
      rw [(zigBef_hub v i hh).2, decide_eq_true (by omega : v.val % 2 = 1)] at z
      have b1 : P.lt (.inr v) (.inr b) (.inl 1) = true := by rw [st 1 h1s, tv]
      have t := P.lt_trans _ _ _ _ b1 z
      rw [lt_asymm P h1] at t
      exact Bool.false_ne_true t
    · have t := st i hh
      rw [tv, lt_asymm P h1] at t
      exact Bool.false_ne_true t

/-- **The A-crossings of `A₀` come after its B-block** along `A₀`. -/
theorem hubA_first (P : Pattern G₁₀) (hB : Block P xfc_T xfc_S) (hZ : ZigClass P) (s y : Fin 10)
    (hs : DGraph.Indep G₁₀ (.inl 0) (.inr s)) (hy : DGraph.Indep G₁₀ (.inl 0) (.inl y)) :
    P.lt (.inl 0) (.inr s) (.inl y) = true := by
  have i1 : DGraph.Indep G₁₀ (.inl 0) (.inr ⟨1, by norm_num⟩) := by
    rw [indep_lr]
    decide
  have g : gapA P 0 s = 0 := by
    rw [gapA_block P hB 0 s ⟨1, by norm_num⟩ hs i1, hZ.2.2.2 0 (Or.inl rfl)]
    rfl
  have nl : P.lt (.inl 0) (.inl y) (.inr s) = false := by
    cases h : P.lt (.inl 0) (.inl y) (.inr s)
    · rfl
    · have := (lt_gap_iff P 0 y s hy hs).mp h
      omega
  rw [lt_flip P hy hs (by simp), nl]
  rfl

/-- The rank of an A-edge along `A₉` is at most `6`. -/
theorem rankA_nine_lt (P : Pattern G₁₀) (y : Fin 10) (hy : DGraph.Indep G₁₀ (.inl 9) (.inl y)) :
    rankA P 9 y < 7 := by
  unfold rankA
  have sub : (Finset.univ.filter fun i : Fin 10 => P.lt (.inl 9) (.inl i) (.inl y) = true) ⊆
      (Finset.univ.filter fun i : Fin 10 => RankParity.Indep 9 i).erase y := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi ⊢
    refine ⟨?_, (indep_ll 9 i).mp (P.lt_dom _ _ _ hi).1⟩
    rintro rfl
    rw [P.lt_irrefl] at hi
    exact Bool.false_ne_true hi
  have hyI : y ∈ Finset.univ.filter fun i : Fin 10 => RankParity.Indep 9 i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (indep_ll 9 y).mp hy
  have c7 : (Finset.univ.filter fun i : Fin 10 => RankParity.Indep 9 i).card = 7 := by decide
  calc _ ≤ ((Finset.univ.filter fun i : Fin 10 => RankParity.Indep 9 i).erase y).card :=
        Finset.card_le_card sub
    _ = 6 := by rw [Finset.card_erase_of_mem hyI, c7]
    _ < 7 := by norm_num

/-- **The A-crossings of `A₉` come before its B-block** along `A₉`. -/
theorem hubA_last (P : Pattern G₁₀) (hB : Block P xfc_T xfc_S) (hZ : ZigClass P) (s y : Fin 10)
    (hs : DGraph.Indep G₁₀ (.inl 9) (.inr s)) (hy : DGraph.Indep G₁₀ (.inl 9) (.inl y)) :
    P.lt (.inl 9) (.inl y) (.inr s) = true := by
  have i1 : DGraph.Indep G₁₀ (.inl 9) (.inr ⟨1, by norm_num⟩) := by
    rw [indep_lr]
    decide
  have g : gapA P 9 s = 7 := by
    rw [gapA_block P hB 9 s ⟨1, by norm_num⟩ hs i1, hZ.2.2.2 9 (by decide)]
    rfl
  exact (lt_gap_iff P 9 y s hy hs).mpr (g ▸ rankA_nine_lt P y hy)

/-- The sign of a station A-edge against a B-edge in the zigzag class. -/
theorem sgnA_station (P : Pattern G₁₀) (hZ : ZigClass P) (y s : Fin 10) (hy : ¬ AtHub y) :
    P.sgn (.inl y) (.inr s) = -zigSgn s y := by
  have i : DGraph.Indep G₁₀ (.inr s) (.inl y) := (indep_rl _ _).mpr (fun h => hy h.1)
  rw [P.sgn_anti _ _ i, hZ.1 s y hy]

/-- The sign of a hub A-edge against a B-edge off the hub in the zigzag class. -/
theorem sgnA_hub (P : Pattern G₁₀) (hZ : ZigClass P) (j s : Fin 10) (hj : AtHub j)
    (hs : ¬ AtHub s) : P.sgn (.inl j) (.inr s) = zigHubSgn j s :=
  hZ.2.2.1 j s hj ((indep_lr _ _).mpr (fun h => hs h.2))

/-- **The order of the hub A-edges along every B-row.** On the odd-hub class with (K2), the
(K2) instance at the vertex `a₁` and the hub with the hub B-edge `B₀` and the hub A-edge `A₉`
(`crossRowB` through the swap of the cycles) puts `A₀` before `A₉` along `B_s` exactly for
even `s`. -/
theorem hubOrderA (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hD : OddClassData P) (s : Fin 10) (hs : ¬ AtHub s) :
    P.lt (.inr s) (.inl 0) (.inl 9) = decide (s.val % 2 = 0) := by
  have hZ := hD.1
  have hK' : CondK2 (swapPat P) := condK2_swapPat P hK
  have hB' : Block (swapPat P) xfc_T xfc_S := block_swapPat P (oddClass_blockB P hD)
  have hs0 : s.val ≠ 0 := fun h => hs (Or.inl h)
  have hs1 : (nxt s).val ≠ 0 := fun h => hs (Or.inr h)
  have h0 : AtHub (0 : Fin 10) := by decide
  have h1 : ¬ AtHub (1 : Fin 10) := by decide
  have h9 : AtHub (9 : Fin 10) := by decide
  have p1 : prv (1 : Fin 10) = 0 := by decide
  obtain ⟨sg1, -, sg3, sg4, -, sg6⟩ := signs_ten s hs
  have q0 : (swapPat P).sgn (.inr 0) (.inl s) = zigHubSgn 0 s := sgnA_hub P hZ 0 s h0 hs
  have q1 : (swapPat P).sgn (.inr 1) (.inl s) = -zigSgn s 1 := sgnA_station P hZ 1 s h1
  have q9 : (swapPat P).sgn (.inr 9) (.inl s) = zigHubSgn 9 s := sgnA_hub P hZ 9 s h9 hs
  have hσ : (swapPat P).sgn (.inr (prv 1)) (.inl s) = -(swapPat P).sgn (.inr 1) (.inl s) := by
    rw [p1, q0, q1, sg1, neg_neg]
  have e := crossRowB (by norm_num) (by norm_num) (swapPat P) hK' hB' s hs0 hs1 1 (by decide)
    0 h0 9 h9 (by decide) (by decide) hσ _
    (hubEnd_last (by norm_num) (by norm_num) (swapPat P) s hs 9 (by decide))
  have eA : epsIn G₁₀ (.inl (0 : Fin 10)) (.inl ⟨0, by norm_num⟩) = -1 := by decide
  have eB : epsIn G₁₀ (.inr (9 : Fin 10)) (.inl ⟨0, by norm_num⟩) = 1 := epsIn_hub_ten.2
  have hA0 : hubAfter (swapPat P) s 0 (prv 1) = 0 := by
    unfold hubAfter
    rw [if_neg]
    rintro ⟨i, -⟩
    rw [p1, indep_lr] at i
    exact i ⟨h0, h0⟩
  have g0 : gapA (swapPat P) 0 1 = 0 := by
    unfold gapA
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    have hi' : P.lt (.inr 0) (.inr i) (.inl 1) = true := hi
    have ii : RankParity.Indep 0 i := (indep_rr 0 i).mp (P.lt_dom _ _ _ hi').1
    rw [(hD.2 1 h1).2.1 0 i ii] at hi'
    exact absurd hi' (by decide)
  have hit : hubHit (swapPat P) 0 s 1 := by
    unfold hubHit
    right
    rw [g0]
    simp
  have lt1 : (swapPat P).lt (.inr 1) (.inl 0) (.inl s) = true := by
    change P.lt (.inl 1) (.inr 0) (.inr s) = true
    rw [(hD.2 1 h1).2.2 0 s]
    exact oddLt_first_ten s hs
  have sg01 : (swapPat P).sgn (.inl 0) (.inr 1) = 1 := by
    change P.sgn (.inr 0) (.inl 1) = 1
    rw [hZ.1 0 1 h1, sg3]
  have i01 : DGraph.Indep G₁₀ (.inl (0 : Fin 10)) (.inr (1 : Fin 10)) := by
    rw [indep_lr]
    decide
  have hB1 : hubBefore (swapPat P) s 0 1 = 1 := by
    unfold hubBefore
    rw [if_pos ⟨i01, hit, lt1⟩, sg01]
  have n90 : ¬ DGraph.Indep G₁₀ (.inr (9 : Fin 10)) (.inr (prv 1)) := by
    rw [p1, indep_rr]
    decide
  have n9 : ¬ ((9 : Fin 10).val = 0) := by decide
  have f9 : (swapPat P).lt (.inr 9) (.inl s) (.inr 1) = false := by
    change P.lt (.inl 9) (.inr s) (.inl 1) = false
    have i9s : DGraph.Indep G₁₀ (.inl (9 : Fin 10)) (.inr s) :=
      (indep_lr _ _).mpr (fun h => hs h.2)
    have i91 : DGraph.Indep G₁₀ (.inl (9 : Fin 10)) (.inl (1 : Fin 10)) := by
      rw [indep_ll]
      decide
    exact lt_asymm P (hubA_last P hB hZ s 1 i9s i91)
  have hL : hubLegPair (swapPat P) s 1 9 = 0 := by
    unfold hubLegPair hubLegB
    rw [if_neg, if_neg]
    · norm_num
    · rintro ⟨-, h, -⟩
      rw [if_neg n9, f9] at h
      exact Bool.false_ne_true h
    · rintro ⟨h, -⟩
      exact n90 h
  rw [eA, eB, hA0, hB1, hL, q9, q1, if_pos sg4, p1, sg6] at e
  have hbeta : beta (swapPat P) (.inl s) (.inr 0) (.inr 9) (.inr 1) =
      (if P.lt (.inr s) (.inl 0) (.inl 9) = true ∧ P.lt (.inr s) (.inl 9) (.inl 1) = true
        then 1 else 0) -
      (if P.lt (.inr s) (.inl 1) (.inl 9) = true ∧ P.lt (.inr s) (.inl 9) (.inl 0) = true
        then 1 else 0) := rfl
  rw [hbeta] at e
  have i0 : DGraph.Indep G₁₀ (.inr s) (.inl (0 : Fin 10)) := (indep_rl _ _).mpr (fun h => hs h.2)
  have i9' : DGraph.Indep G₁₀ (.inr s) (.inl (9 : Fin 10)) :=
    (indep_rl _ _).mpr (fun h => hs h.2)
  have f09 : P.lt (.inr s) (.inl 9) (.inl 0) = !P.lt (.inr s) (.inl 0) (.inl 9) :=
    lt_flip P i0 i9' (by simp)
  by_cases hev : s.val % 2 = 0
  · rw [decide_eq_true hev]
    by_contra hne
    have ha : P.lt (.inr s) (.inl 0) (.inl 9) = false := by simpa using hne
    have hd : P.lt (.inr s) (.inl 9) (.inl 0) = true := by rw [f09, ha]; rfl
    rw [if_pos hev, ha, hd] at e
    cases hc : P.lt (.inr s) (.inl 1) (.inl 9) <;> rw [hc] at e <;> norm_num at e
  · rw [decide_eq_false hev]
    by_contra hne
    have ha : P.lt (.inr s) (.inl 0) (.inl 9) = true := by simpa using hne
    have hd : P.lt (.inr s) (.inl 9) (.inl 0) = false := by rw [f09, ha]; rfl
    rw [if_neg hev, ha, hd] at e
    cases hb : P.lt (.inr s) (.inl 9) (.inl 1) <;> rw [hb] at e <;> norm_num at e

/-- **The cup pair `(a₁, a₉)` along a B-cut.** On the odd-hub class with (K2) the cut `B_s`
changes sign at `a₁` and at `a₉` with opposite signs, so the signed meetings of the two cups
vanish (`cupCross_all` through the swap of the cycles). -/
theorem cupA_one_nine (P : Pattern G₁₀) (hK : CondK2 P) (hD : OddClassData P) (s : Fin 10)
    (hs : ¬ AtHub s) : cupLegs (swapPat P) s 1 9 = 0 := by
  have hZ := hD.1
  have hK' : CondK2 (swapPat P) := condK2_swapPat P hK
  have h0 : AtHub (0 : Fin 10) := by decide
  have h1 : ¬ AtHub (1 : Fin 10) := by decide
  have h8 : ¬ AtHub (8 : Fin 10) := by decide
  have h9 : AtHub (9 : Fin 10) := by decide
  have p1 : prv (1 : Fin 10) = 0 := by decide
  have p9 : prv (9 : Fin 10) = 8 := by decide
  obtain ⟨sg1, sg2, -, -, sg5, -⟩ := signs_ten s hs
  have q0 : (swapPat P).sgn (.inr 0) (.inl s) = zigHubSgn 0 s := sgnA_hub P hZ 0 s h0 hs
  have q1 : (swapPat P).sgn (.inr 1) (.inl s) = -zigSgn s 1 := sgnA_station P hZ 1 s h1
  have q8 : (swapPat P).sgn (.inr 8) (.inl s) = -zigSgn s 8 := sgnA_station P hZ 8 s h8
  have q9 : (swapPat P).sgn (.inr 9) (.inl s) = zigHubSgn 9 s := sgnA_hub P hZ 9 s h9 hs
  have hσv : (swapPat P).sgn (.inr (prv 1)) (.inl s) = -(swapPat P).sgn (.inr 1) (.inl s) := by
    rw [p1, q0, q1, sg1, neg_neg]
  have hσw : (swapPat P).sgn (.inr (prv 9)) (.inl s) = -(swapPat P).sgn (.inr 9) (.inl s) := by
    rw [p9, q8, q9, sg2]
  have c := cupCross_all (by norm_num) (by norm_num) (swapPat P) hK' s hs 1 9 (by decide)
    (by decide) (by decide) hσv hσw
  rw [q9, q1, if_neg sg5] at c
  exact c

/-- **The parity region bits are excluded on the A side.** On the odd-hub class with (K2), the
region bits `[A_b <_{A_a} B_s] = [a odd]` along a B-cut `B_s` off the hub (those of the B side
of the odd-hub station, read on `A`) make the signed meetings of the cups at `a₁` and `a₉` a
sum of three units, never `0`. -/
theorem cupA_parity_excluded (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hD : OddClassData P) (s : Fin 10) (hs : ¬ AtHub s)
    (hτ : ∀ a b : Fin 10, RankParity.Indep a b →
      P.lt (.inl a) (.inl b) (.inr s) = decide (a.val % 2 = 1)) : False := by
  have hZ := hD.1
  have c := cupA_one_nine P hK hD s hs
  have p1 : prv (1 : Fin 10) = 0 := by decide
  have p9 : prv (9 : Fin 10) = 8 := by decide
  have iS : ∀ a : Fin 10, ¬ AtHub s → DGraph.Indep G₁₀ (.inl a) (.inr s) :=
    fun a hs' => (indep_lr _ _).mpr (fun h => hs' h.2)
  have i08 : DGraph.Indep G₁₀ (.inr (0 : Fin 10)) (.inr (8 : Fin 10)) := by
    rw [indep_rr]
    decide
  have n09 : ¬ DGraph.Indep G₁₀ (.inr (0 : Fin 10)) (.inr (9 : Fin 10)) := by
    rw [indep_rr]
    decide
  have i18 : DGraph.Indep G₁₀ (.inr (1 : Fin 10)) (.inr (8 : Fin 10)) := by
    rw [indep_rr]
    decide
  have i19 : DGraph.Indep G₁₀ (.inr (1 : Fin 10)) (.inr (9 : Fin 10)) := by
    rw [indep_rr]
    decide
  have f08 : (swapPat P).lt (.inr 0) (.inl s) (.inr 8) = true :=
    hubA_first P hB hZ s 8 (iS 0 hs) (by rw [indep_ll]; decide)
  have f91 : (swapPat P).lt (.inr 9) (.inr 1) (.inl s) = true :=
    hubA_last P hB hZ s 1 (iS 9 hs) (by rw [indep_ll]; decide)
  have x80 : (swapPat P).lt (.inr 8) (.inl s) (.inr 0) = true := by
    change P.lt (.inl 8) (.inr s) (.inl 0) = true
    have i80 : DGraph.Indep G₁₀ (.inl (8 : Fin 10)) (.inl (0 : Fin 10)) := by
      rw [indep_ll]
      decide
    rw [lt_flip P i80 (iS 8 hs) (by simp), hτ 8 0 ((indep_ll 8 0).mp i80)]
    rfl
  have x18 : (swapPat P).lt (.inr 1) (.inr 8) (.inl s) = true := by
    change P.lt (.inl 1) (.inl 8) (.inr s) = true
    rw [hτ 1 8 (by decide)]
    rfl
  have x81 : (swapPat P).lt (.inr 8) (.inl s) (.inr 1) = true := by
    change P.lt (.inl 8) (.inr s) (.inl 1) = true
    have i81 : DGraph.Indep G₁₀ (.inl (8 : Fin 10)) (.inl (1 : Fin 10)) := by
      rw [indep_ll]
      decide
    rw [lt_flip P i81 (iS 8 hs) (by simp), hτ 8 1 ((indep_ll 8 1).mp i81)]
    rfl
  have x19 : (swapPat P).lt (.inr 1) (.inr 9) (.inl s) = true := by
    change P.lt (.inl 1) (.inl 9) (.inr s) = true
    rw [hτ 1 9 (by decide)]
    rfl
  unfold cupLegs at c
  rw [p1, p9] at c
  simp only [i08, n09, i18, i19, f08, f91, x80, x18, x81, x19, and_self, false_and,
    ↓reduceIte, add_zero] at c
  have u1 := (swapPat P).sgn_unit _ _ i08
  have u2 := (swapPat P).sgn_unit _ _ i18
  have u3 := (swapPat P).sgn_unit _ _ i19
  rcases u1 with a | a <;> rcases u2 with b | b <;> rcases u3 with d | d <;>
    rw [a, b, d] at c <;> norm_num at c

end ConwayThrackle.Gen.EightHub
