import ConwayThrackle.EightHubCross
import ConwayThrackle.EightHubRankSide

set_option autoImplicit false

/-!
# The hub cross law modulo 2: one potential along the other cycle

Cut the figure-eight `C_m ∨ C_n` along an A-edge `A_x` with `2 ≤ x ≤ m - 3` and let the
B-crossings form one block along every A-edge.

* **The law at one vertex** (`hubCross_parity`). `hubCross_hubA` read modulo `2`: for `v ≠ 0`,
  `kept_x(v) π_x = O_0(v) + O_{m-1}(v)`, where `kept_x(v)` is the bit of `B_{v-1}`, `B_v`
  crossing `A_x` with one sign, `π_x` the bit of `A_0`, `A_{m-1}` crossing `A_x` on two sides of
  its B-block and `O_j(v)` (`hubOrd`) the order term of the hub A-edge `A_j`. The two side bits
  `[rankA(x, j) < gapA(x, v)]` enter only through their sum `π_x`.
* **The order term** (`hubOrd_eq`). `O_j(v) = h_j ([2 ≤ v] c_j(v-1) + [v ≤ n-2] (1 + c_j(v)))`
  with `h_j` the place bit of `A_x` in the hub row `A_j` (`hubPlace`; the same at every non-hub
  B-edge, `hubHit_congr`) and `c_j(u) = [A_x <_{B_u} A_j]`.
* **The potential** (`hubCross_chain`, `hubCross_sum`). The `n - 1` laws are the differences of
  one potential along the path `B_0, …, B_{n-1}`:
  `π_x (d + σ(d) + σ(0)) = h_0 (d + c_0(d)) + h_{m-1} (d + c_{m-1}(d))` for `1 ≤ d ≤ n - 2`,
  `σ(u)` the sign bit of `B_u` against `A_x`, and
  `π_x (n + 1 + σ(0) + σ(n-1)) = n (h_0 + h_{m-1})`; on even `n` the last law is
  `kept_x π_x = 0`, the law `hubRank_parity` at even size.
* **Along a B-cut** (`hubCross_chain_swap`, `hubCross_sum_swap`): the same through the swap of
  the cycles, for a cut `B_s` with `2 ≤ s ≤ n - 3`.
* **The laws at one cut as a system** (`CutLaws`, `cutLaws_pattern`, `cutLaws_witness`): every
  block pattern with (K2) meets the system at every cut `2 ≤ x ≤ m - 3`; on `C_10 ∨ C_10` the
  fixed bits `π = 1`, `h_0 = 1`, `h_9 = 0`, `σ(u) = [u = 9]`, `c = 0` meet it.

Every size `m, n ≥ 3`. decide sites: closed residues modulo `2` (`crossArc_pair`,
`(2 : ZMod 2) = 0`, `(-1 : ZMod 2) = 1`, the bits of two signs) and the one fixed object of
`cutLaws_witness`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv prv_val bz bz_true bz_false)

variable {m n : ℕ}

section Arc

/-- The arc of a side end in closed form. -/
theorem crossArc_side {E : Type} (q₁ q₂ d b : Bool) (X : LegEnd E) (a : E)
    (hX : X = .left a ∨ X = .right a) :
    crossArc q₁ q₂ d b X =
      if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ = b then 0 else 1) := by
  rcases hX with rfl | rfl <;> rfl

/-- Two side ends against one pair of B-leg ends: modulo `2` their arcs differ by the sum of
their place bits when the two B-leg ends lie on unequal sides. -/
theorem crossArc_pair (q₁ q₂ d b₀ b₁ : Bool) :
    ((if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ = !b₀ then 0 else 1) : ℤ) :
        ZMod 2) =
      ((if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ = !b₁ then 0 else 1) : ℤ) :
          ZMod 2) +
        (if q₁ = q₂ then 0 else 1) * (bz b₀ + bz b₁) := by
  revert q₁ q₂ d b₀ b₁
  decide

end Arc

section Parity

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- **The order term** of a hub A-edge `A_j` at `b_v` along a cut `A_x`: its leg at the hub meets
`B_{v-1}` beyond `A_x` or `B_v` before it. -/
def hubOrd (P : Pattern (eight hm hn)) (x : Fin m) (v : Fin n) (j : Fin m) : ZMod 2 :=
  (if (eight hm hn).Indep (.inl j) (.inr (prv v)) ∧ hubHit P j x (prv v) ∧
      P.lt (.inr (prv v)) (.inl x) (.inl j) = true then 1 else 0) +
    (if (eight hm hn).Indep (.inl j) (.inr v) ∧ hubHit P j x v ∧
      P.lt (.inr v) (.inl j) (.inl x) = true then 1 else 0)

/-- **The place bit** of `A_x` in the hub row `A_j`, read at `B_1`. -/
def hubPlace (P : Pattern (eight hm hn)) (j x : Fin m) : ZMod 2 :=
  if hubHit P j x ⟨1, by omega⟩ then 1 else 0

/-- The potential of a hub A-edge modulo `2`: the order term plus the arc of its leg end. -/
theorem crossPotA_mod_two (P : Pattern (eight hm hn)) (x : Fin m) (v : Fin n) (j : Fin m) :
    ((crossPotA P x v j : ℤ) : ZMod 2) = hubOrd P x v j +
      ((crossArc (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1))
          (decide (P.sgn (.inr v) (.inl x) = 1)) (P.lt (.inl x) (.inr v) (.inr (prv v)))
          (decide (rankA P x j < gapA P x v)) (legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩)) :
        ℤ) : ZMod 2) := by
  have e : ((epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) : ℤ) : ZMod 2) = 1 := by
    unfold epsIn
    split_ifs
    · rw [Int.cast_one]
    · rw [Int.cast_neg, Int.cast_one]
      decide
  have s₁ : ((if (eight hm hn).Indep (.inl j) (.inr (prv v)) ∧ hubHit P j x (prv v) ∧
        P.lt (.inr (prv v)) (.inl x) (.inl j) = true
      then P.sgn (.inl j) (.inr (prv v)) else 0 : ℤ) : ZMod 2) =
      if (eight hm hn).Indep (.inl j) (.inr (prv v)) ∧ hubHit P j x (prv v) ∧
        P.lt (.inr (prv v)) (.inl x) (.inl j) = true then 1 else 0 :=
    zmodTwo_sign_ite _ _ (fun h => P.sgn_unit _ _ h.1)
  have s₂ : ((if (eight hm hn).Indep (.inl j) (.inr v) ∧ hubHit P j x v ∧
        P.lt (.inr v) (.inl j) (.inl x) = true
      then P.sgn (.inl j) (.inr v) else 0 : ℤ) : ZMod 2) =
      if (eight hm hn).Indep (.inl j) (.inr v) ∧ hubHit P j x v ∧
        P.lt (.inr v) (.inl j) (.inl x) = true then 1 else 0 :=
    zmodTwo_sign_ite _ _ (fun h => P.sgn_unit _ _ h.1)
  unfold crossPotA hubOrd
  rw [Int.cast_add, Int.cast_mul, Int.cast_add, e, one_mul, s₁, s₂]

/-- **The law at one vertex.** Under (K2) and the block law along the A-edges, for a cut `A_x`
with `2 ≤ x ≤ m - 3` and `v ≠ 0`: `kept_x(v) π_x = O_0(v) + O_{m-1}(v)` modulo `2`. -/
theorem hubCross_parity (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) (v : Fin n) (hv : v.val ≠ 0) :
    (if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then 1 else 0 : ZMod 2) *
        (bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
          bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩))) =
      hubOrd P x v ⟨0, by omega⟩ + hubOrd P x v ⟨m - 1, by omega⟩ := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hx : ¬ AtHub x := by
    rw [atHub_iff]
    omega
  have hx1 : (nxt x).val ≠ 0 := fun h => hx (Or.inr h)
  obtain ⟨j0, j1⟩ := indep_hubA (hm := hm) (hn := hn) x hx2 hx3
  have iv : (eight hm hn).Indep (.inl x) (.inr v) := (indep_lr _ _).mpr (fun h => hx h.1)
  have iz : (eight hm hn).Indep (.inl x) (.inr ⟨0, by omega⟩) :=
    (indep_lr _ _).mpr (fun h => hx h.1)
  have bit : ∀ j : Fin m, (eight hm hn).Indep (.inl x) (.inl j) →
      decide (rankA P x j < gapA P x v) = !P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl j) := by
    intro j hj
    have g := lt_gap_iff P x j v hj iv
    have bs : P.lt (.inl x) (.inr v) (.inl j) = P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl j) :=
      block_side P hB ⟨x, rfl⟩ ⟨v, rfl⟩ ⟨⟨0, by omega⟩, rfl⟩ ⟨j, rfl⟩ iv iz hj (by simp)
        (by simp)
    have fl : P.lt (.inl x) (.inl j) (.inr v) = !P.lt (.inl x) (.inr v) (.inl j) :=
      lt_flip P iv hj (by simp)
    rw [← bs, ← fl]
    by_cases h : rankA P x j < gapA P x v
    · rw [decide_eq_true h, g.mpr h]
    · rw [decide_eq_false h]
      cases hh : P.lt (.inl x) (.inl j) (.inr v)
      · rfl
      · exact absurd (g.mp hh) h
  have H : ((crossPotA P x v ⟨0, by omega⟩ : ℤ) : ZMod 2) =
      ((crossPotA P x v ⟨m - 1, by omega⟩ : ℤ) : ZMod 2) := by
    rw [hubCross_hubA hm hn P hK hB x (by omega) hx1 v hv]
  rw [crossPotA_mod_two, crossPotA_mod_two,
    crossArc_side _ _ _ _ _ _ (omg_legEnd_side P (indep_comm.mp j0)),
    crossArc_side _ _ _ _ _ _ (omg_legEnd_side P (indep_comm.mp j1)),
    bit _ j0, bit _ j1,
    crossArc_pair _ _ _ (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩))
      (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩))] at H
  have ip : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have iv' : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have kq : (if decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1) = decide (P.sgn (.inr v) (.inl x) = 1)
      then 0 else 1 : ZMod 2) =
      if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then 1 else 0 := by
    rcases P.sgn_unit _ _ ip with h | h <;> rcases P.sgn_unit _ _ iv' with h' | h' <;>
      rw [h, h'] <;> decide
  rw [kq] at H
  linear_combination H - hubOrd P x v ⟨0, by omega⟩ * h2

/-- The place bit of a hub row is the same at every non-hub B-edge. -/
theorem hubHit_congr (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) (j x : Fin m)
    (u u' : Fin n) (hu : (eight hm hn).Indep (.inl j) (.inr u))
    (hu' : (eight hm hn).Indep (.inl j) (.inr u')) :
    hubHit P j x u ↔ hubHit P j x u' := by
  unfold hubHit
  by_cases hi : (eight hm hn).Indep (.inl j) (.inl x)
  · have bs : P.lt (.inl j) (.inl x) (.inr u) = P.lt (.inl j) (.inl x) (.inr u') :=
      block_side' P hB ⟨j, rfl⟩ ⟨u, rfl⟩ ⟨u', rfl⟩ ⟨x, rfl⟩ hu hu' hi (by simp) (by simp)
    have g := lt_gap_iff P j x u hi hu
    have g' := lt_gap_iff P j x u' hi hu'
    have e : gapA P j u ≤ rankA P j x ↔ gapA P j u' ≤ rankA P j x := by
      rw [← not_lt, ← not_lt, ← g, ← g', bs]
    by_cases h1 : gapA P j u ≤ rankA P j x
    · simp [hi, h1, e.mp h1]
    · have h1' : ¬ gapA P j u' ≤ rankA P j x := fun h => h1 (e.mpr h)
      simp [hi, h1, h1']
  · simp [hi]

/-- **The order term in closed form**: `O_j(v) = h_j ([2 ≤ v] c_j(v-1) + [v ≤ n-2] (1 + c_j(v)))`
for a hub A-edge `A_j`, with `c_j(u) = [A_x <_{B_u} A_j]`. -/
theorem hubOrd_eq (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) (x : Fin m)
    (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) (v : Fin n) (hv : v.val ≠ 0) (j : Fin m)
    (hj : AtHub j) :
    hubOrd P x v j = hubPlace P j x *
      ((if 2 ≤ v.val then bz (P.lt (.inr (prv v)) (.inl x) (.inl j)) else 0) +
        (if v.val + 2 ≤ n then 1 + bz (P.lt (.inr v) (.inl x) (.inl j)) else 0)) := by
  have hx : ¬ AtHub x := by
    rw [atHub_iff]
    omega
  have hvl := v.isLt
  have hjv : ∀ u : Fin n, (eight hm hn).Indep (.inl j) (.inr u) ↔ ¬ AtHub u := by
    intro u
    rw [indep_lr]
    exact ⟨fun h hu => h ⟨hj, hu⟩, fun h hh => h hh.2⟩
  have i1 : (eight hm hn).Indep (.inl j) (.inr ⟨1, by omega⟩) := by
    rw [hjv, atHub_iff]
    change ¬ (1 = 0 ∨ 1 + 1 = n)
    omega
  have pv : (prv v).val = v.val - 1 := by
    rw [prv_val, if_neg hv]
  have hxj : (Sum.inl x : Fin m ⊕ Fin n) ≠ .inl j := by
    intro h
    rw [Sum.inl.inj h] at hx
    exact hx hj
  have c₁ : (if (eight hm hn).Indep (.inl j) (.inr (prv v)) ∧ hubHit P j x (prv v) ∧
        P.lt (.inr (prv v)) (.inl x) (.inl j) = true then 1 else 0 : ZMod 2) =
      hubPlace P j x * (if 2 ≤ v.val then bz (P.lt (.inr (prv v)) (.inl x) (.inl j)) else 0) := by
    unfold hubPlace
    by_cases hv2 : 2 ≤ v.val
    · have ip : (eight hm hn).Indep (.inl j) (.inr (prv v)) := by
        rw [hjv, atHub_iff]
        omega
      have e := hubHit_congr P hB j x (prv v) ⟨1, by omega⟩ ip i1
      rw [if_pos hv2]
      by_cases hh : hubHit P j x ⟨1, by omega⟩
      · cases P.lt (.inr (prv v)) (.inl x) (.inl j) <;> simp [ip, e.mpr hh, hh, bz]
      · have hh' : ¬ hubHit P j x (prv v) := fun h => hh (e.mp h)
        simp [hh, hh']
    · have ip : ¬ (eight hm hn).Indep (.inl j) (.inr (prv v)) := by
        rw [hjv, atHub_iff]
        omega
      simp [ip, hv2]
  have c₂ : (if (eight hm hn).Indep (.inl j) (.inr v) ∧ hubHit P j x v ∧
        P.lt (.inr v) (.inl j) (.inl x) = true then 1 else 0 : ZMod 2) =
      hubPlace P j x *
        (if v.val + 2 ≤ n then 1 + bz (P.lt (.inr v) (.inl x) (.inl j)) else 0) := by
    unfold hubPlace
    by_cases hv2 : v.val + 2 ≤ n
    · have ip : (eight hm hn).Indep (.inl j) (.inr v) := by
        rw [hjv, atHub_iff]
        omega
      have e := hubHit_congr P hB j x v ⟨1, by omega⟩ ip i1
      have ix : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
      have fl : P.lt (.inr v) (.inl j) (.inl x) = !P.lt (.inr v) (.inl x) (.inl j) :=
        lt_flip P ix (indep_comm.mp ip) hxj
      rw [if_pos hv2, fl]
      by_cases hh : hubHit P j x ⟨1, by omega⟩
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        cases P.lt (.inr v) (.inl x) (.inl j) <;> simp [ip, e.mpr hh, hh, bz, h11]
      · have hh' : ¬ hubHit P j x v := fun h => hh (e.mp h)
        simp [hh, hh']
    · have ip : ¬ (eight hm hn).Indep (.inl j) (.inr v) := by
        rw [hjv, atHub_iff]
        omega
      simp [ip, hv2]
  unfold hubOrd
  rw [c₁, c₂]
  ring

/-- **The law at one vertex in closed form**:
`(1 + σ(v-1) + σ(v)) π_x = h_0 O'_0(v) + h_{m-1} O'_{m-1}(v)` with the order terms of
`hubOrd_eq`. -/
theorem hubCross_vertex (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) (v : Fin n) (hv : v.val ≠ 0) :
    (1 + sgnBit (P.sgn (.inr (prv v)) (.inl x)) + sgnBit (P.sgn (.inr v) (.inl x))) *
        (bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
          bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩))) =
      hubPlace P ⟨0, by omega⟩ x *
          ((if 2 ≤ v.val then bz (P.lt (.inr (prv v)) (.inl x) (.inl ⟨0, by omega⟩)) else 0) +
            (if v.val + 2 ≤ n then 1 + bz (P.lt (.inr v) (.inl x) (.inl ⟨0, by omega⟩))
              else 0)) +
        hubPlace P ⟨m - 1, by omega⟩ x *
          ((if 2 ≤ v.val then bz (P.lt (.inr (prv v)) (.inl x) (.inl ⟨m - 1, by omega⟩))
              else 0) +
            (if v.val + 2 ≤ n then 1 + bz (P.lt (.inr v) (.inl x) (.inl ⟨m - 1, by omega⟩))
              else 0)) := by
  have hx : ¬ AtHub x := by
    rw [atHub_iff]
    omega
  have ip : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have iv : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have a9 : AtHub (⟨m - 1, by omega⟩ : Fin m) := by
    rw [atHub_iff]
    right
    change m - 1 + 1 = m
    omega
  have k : (if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then 1 else 0 : ZMod 2) =
      1 + sgnBit (P.sgn (.inr (prv v)) (.inl x)) + sgnBit (P.sgn (.inr v) (.inl x)) := by
    rw [add_assoc, ← sgnChange_bits _ _ (P.sgn_unit _ _ ip) (P.sgn_unit _ _ iv)]
    split_ifs <;> decide
  have L := hubCross_parity P hK hB x hx2 hx3 v hv
  rw [hubOrd_eq P hB x hx2 hx3 v hv ⟨0, by omega⟩ (Or.inl rfl),
    hubOrd_eq P hB x hx2 hx3 v hv ⟨m - 1, by omega⟩ a9, k] at L
  exact L

/-- **The potential along the other cycle.** Under (K2) and the block law along the A-edges, for
a cut `A_x` with `2 ≤ x ≤ m - 3` and `1 ≤ d ≤ n - 2`:
`π_x (d + σ(d) + σ(0)) = h_0 (d + c_0(d)) + h_{m-1} (d + c_{m-1}(d))` modulo `2`, with
`σ(u)` the sign bit of `B_u` against `A_x` and `c_j(d) = [A_x <_{B_d} A_j]`. -/
theorem hubCross_chain (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d + 2 ≤ n) :
    (bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
        bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩))) *
      ((d : ZMod 2) + sgnBit (P.sgn (.inr ⟨d, by omega⟩) (.inl x)) +
        sgnBit (P.sgn (.inr ⟨0, by omega⟩) (.inl x))) =
      hubPlace P ⟨0, by omega⟩ x *
          ((d : ZMod 2) + bz (P.lt (.inr ⟨d, by omega⟩) (.inl x) (.inl ⟨0, by omega⟩))) +
        hubPlace P ⟨m - 1, by omega⟩ x *
          ((d : ZMod 2) + bz (P.lt (.inr ⟨d, by omega⟩) (.inl x) (.inl ⟨m - 1, by omega⟩))) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  induction d with
  | zero => omega
  | succ k ih =>
    have L := hubCross_vertex P hK hB x hx2 hx3 ⟨k + 1, by omega⟩ (by simp)
    have hq : prv (⟨k + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := by
      ext
      rw [prv_val, if_neg (show ¬ (k + 1 = 0) by omega)]
      change k + 1 - 1 = k
      omega
    rw [hq] at L
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [if_neg (show ¬ (2 ≤ 0 + 1) by omega), if_neg (show ¬ (2 ≤ 0 + 1) by omega),
        if_pos (show 0 + 1 + 2 ≤ n by omega), if_pos (show 0 + 1 + 2 ≤ n by omega)] at L
      push_cast at L ⊢
      linear_combination L
    · rw [if_pos (show 2 ≤ k + 1 by omega), if_pos (show 2 ≤ k + 1 by omega),
        if_pos (show k + 1 + 2 ≤ n by omega), if_pos (show k + 1 + 2 ≤ n by omega)] at L
      have I := ih hk (by omega)
      push_cast
      linear_combination I + L +
        (hubPlace P ⟨0, by omega⟩ x *
            bz (P.lt (.inr ⟨k, by omega⟩) (.inl x) (.inl ⟨0, by omega⟩)) +
          hubPlace P ⟨m - 1, by omega⟩ x *
            bz (P.lt (.inr ⟨k, by omega⟩) (.inl x) (.inl ⟨m - 1, by omega⟩)) -
          (bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
              bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩))) *
            sgnBit (P.sgn (.inr ⟨k, by omega⟩) (.inl x))) * h2

/-- **The closing law.** Under (K2) and the block law along the A-edges, for a cut `A_x` with
`2 ≤ x ≤ m - 3`: `π_x (n + 1 + σ(0) + σ(n-1)) = n (h_0 + h_{m-1})` modulo `2`. -/
theorem hubCross_sum (P : Pattern (eight hm hn)) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) :
    (bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
        bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩))) *
      ((n : ZMod 2) + 1 + sgnBit (P.sgn (.inr ⟨0, by omega⟩) (.inl x)) +
        sgnBit (P.sgn (.inr ⟨n - 1, by omega⟩) (.inl x))) =
      (n : ZMod 2) * (hubPlace P ⟨0, by omega⟩ x + hubPlace P ⟨m - 1, by omega⟩ x) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have C := hubCross_chain P hK hB x hx2 hx3 (n - 2) (by omega) (by omega)
  have L := hubCross_vertex P hK hB x hx2 hx3 ⟨n - 1, by omega⟩ (by change n - 1 ≠ 0; omega)
  have hq : prv (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
    ext
    rw [prv_val, if_neg (show ¬ (n - 1 = 0) by omega)]
    change n - 1 - 1 = n - 2
    omega
  rw [hq, if_pos (show 2 ≤ n - 1 by omega), if_pos (show 2 ≤ n - 1 by omega),
    if_neg (show ¬ (n - 1 + 2 ≤ n) by omega), if_neg (show ¬ (n - 1 + 2 ≤ n) by omega)] at L
  have cn : ((n - 2 : ℕ) : ZMod 2) = (n : ZMod 2) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [cn] at C
  linear_combination C + L +
    ((bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
          bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩))) *
        (1 - sgnBit (P.sgn (.inr ⟨n - 2, by omega⟩) (.inl x))) -
      hubPlace P ⟨0, by omega⟩ x *
        (1 - bz (P.lt (.inr ⟨n - 2, by omega⟩) (.inl x) (.inl ⟨0, by omega⟩))) -
      hubPlace P ⟨m - 1, by omega⟩ x *
        (1 - bz (P.lt (.inr ⟨n - 2, by omega⟩) (.inl x) (.inl ⟨m - 1, by omega⟩)))) * h2

/-- **The potential along a B-cut.** Under (K2) and the block law along the B-edges, for a cut
`B_s` with `2 ≤ s ≤ n - 3` and `1 ≤ d ≤ m - 2`: the potential law with the cycles exchanged,
`π_s` the bit of `B_0`, `B_{n-1}` crossing `B_s` on two sides of its A-block. -/
theorem hubCross_chain_swap {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_S xfc_T) (s : Fin n) (hs2 : 2 ≤ s.val)
    (hs3 : s.val + 3 ≤ n) (d : ℕ) (hd1 : 1 ≤ d) (hd : d + 2 ≤ m) :
    (bz (P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩)) +
        bz (P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩))) *
      ((d : ZMod 2) + sgnBit (P.sgn (.inl ⟨d, by omega⟩) (.inr s)) +
        sgnBit (P.sgn (.inl ⟨0, by omega⟩) (.inr s))) =
      hubPlace (swapPat P) ⟨0, by omega⟩ s *
          ((d : ZMod 2) + bz (P.lt (.inl ⟨d, by omega⟩) (.inr s) (.inr ⟨0, by omega⟩))) +
        hubPlace (swapPat P) ⟨n - 1, by omega⟩ s *
          ((d : ZMod 2) + bz (P.lt (.inl ⟨d, by omega⟩) (.inr s) (.inr ⟨n - 1, by omega⟩))) :=
  hubCross_chain (swapPat P) (condK2_swapPat P hK) (block_swapPat P hB) s hs2 hs3 d hd1 hd

/-- **The closing law along a B-cut**: `π_s (m + 1 + σ'(0) + σ'(m-1)) = m (h'_0 + h'_{n-1})`,
`σ'(a)` the sign bit of `A_a` against `B_s`. -/
theorem hubCross_sum_swap {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (hK : CondK2 P) (hB : Block P xfc_S xfc_T) (s : Fin n) (hs2 : 2 ≤ s.val)
    (hs3 : s.val + 3 ≤ n) :
    (bz (P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨n - 1, by omega⟩)) +
        bz (P.lt (.inr s) (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩))) *
      ((m : ZMod 2) + 1 + sgnBit (P.sgn (.inl ⟨0, by omega⟩) (.inr s)) +
        sgnBit (P.sgn (.inl ⟨m - 1, by omega⟩) (.inr s))) =
      (m : ZMod 2) *
        (hubPlace (swapPat P) ⟨0, by omega⟩ s + hubPlace (swapPat P) ⟨n - 1, by omega⟩ s) :=
  hubCross_sum (swapPat P) (condK2_swapPat P hK) (block_swapPat P hB) s hs2 hs3

end Parity

/-- **The laws at one cut as a system over `ZMod 2`**: the bit `π`, the place bits `h₀, h₁`,
the sign bits `σ` and the order bits `c₀, c₁` meet the potential law at every
`1 ≤ d ≤ n - 2`, its closing law and `m n = kept π`. -/
def CutLaws (m n : ℕ) (π h₀ h₁ : ZMod 2) (σ c₀ c₁ : ℕ → ZMod 2) : Prop :=
  (∀ d < n, 1 ≤ d → d + 2 ≤ n →
      π * ((d : ZMod 2) + σ d + σ 0) = h₀ * ((d : ZMod 2) + c₀ d) + h₁ * ((d : ZMod 2) + c₁ d)) ∧
    π * ((n : ZMod 2) + 1 + σ 0 + σ (n - 1)) = (n : ZMod 2) * (h₀ + h₁) ∧
    ((m * n : ℕ) : ZMod 2) = (1 + σ 0 + σ (n - 1)) * π

/-- **Every block pattern with (K2) meets the system at every cut** `2 ≤ x ≤ m - 3`, with its own
bits. -/
theorem cutLaws_pattern {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) :
    CutLaws m n
      (bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩)) +
        bz (P.lt (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩)))
      (hubPlace P ⟨0, by omega⟩ x) (hubPlace P ⟨m - 1, by omega⟩ x)
      (fun d => if h : d < n then sgnBit (P.sgn (.inr ⟨d, h⟩) (.inl x)) else 0)
      (fun d => if h : d < n then bz (P.lt (.inr ⟨d, h⟩) (.inl x) (.inl ⟨0, by omega⟩)) else 0)
      (fun d => if h : d < n then bz (P.lt (.inr ⟨d, h⟩) (.inl x) (.inl ⟨m - 1, by omega⟩))
        else 0) := by
  have hx : ¬ AtHub x := by
    rw [atHub_iff]
    omega
  refine ⟨fun d hd hd1 hd2 => ?_, ?_, ?_⟩
  · simp only [dif_pos hd, dif_pos (show 0 < n by omega)]
    exact hubCross_chain P hK hB x hx2 hx3 d hd1 hd2
  · simp only [dif_pos (show 0 < n by omega), dif_pos (show n - 1 < n by omega)]
    exact hubCross_sum P hK hB x hx2 hx3
  · have R := hubRank_parity P hK hB x hx2 hx3
    have i₀ : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl x) :=
      (indep_rl _ _).mpr (fun h => hx h.1)
    have i₁ : (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inl x) :=
      (indep_rl _ _).mpr (fun h => hx h.1)
    rw [P.sgn_anti _ _ i₀, P.sgn_anti _ _ i₁, ← bz_add_bz] at R
    have kk : (if -P.sgn (.inr ⟨n - 1, by omega⟩) (.inl x) = -P.sgn (.inr ⟨0, by omega⟩) (.inl x)
        then 1 else 0 : ZMod 2) =
        1 + sgnBit (P.sgn (.inr ⟨0, by omega⟩) (.inl x)) +
          sgnBit (P.sgn (.inr ⟨n - 1, by omega⟩) (.inl x)) := by
      rcases P.sgn_unit _ _ i₀ with h | h <;> rcases P.sgn_unit _ _ i₁ with h' | h' <;>
        rw [h, h'] <;> decide
    simp only [dif_pos (show 0 < n by omega), dif_pos (show n - 1 < n by omega)]
    rw [R, kk]

/-- **A fixed solution on `C_10 ∨ C_10`** (decide on this one object): `π = 1`, `h₀ = 1`,
`h₁ = 0`, `σ(u) = [u = 9]`, `c₀ = c₁ = 0`. The laws at distinct cuts carry distinct bits, so the
same bits at each of the cuts `x = 2, …, 7` meet the system on all six. -/
theorem cutLaws_witness :
    CutLaws 10 10 1 1 0 (fun d => if d = 9 then 1 else 0) (fun _ => 0) (fun _ => 0) := by
  unfold CutLaws
  decide

end ConwayThrackle.Gen.EightHub
