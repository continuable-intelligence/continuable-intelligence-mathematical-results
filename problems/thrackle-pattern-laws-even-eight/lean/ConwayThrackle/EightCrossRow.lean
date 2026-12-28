import ConwayThrackle.EightHubCross

set_option autoImplicit false

/-!
# The cross-row law: the hub equations at the vertices of the B-cycle, row by row

At a vertex `b_v` of the B-cycle (`v ≠ 0`) the four hub edges have one potential against the pair
`(B_{v-1}, B_v)` (`hubCross_eq`). This module reads that system as a recurrence along the rows of
the B-edges.

**The hub terms of a row** (`hubAfter`, `hubBefore`). The potential of a hub A-edge `A_j` at `b_v`
is `ε(A_j, a₀)` times the term of the row `B_{v-1}` (`A_j` after the cut along it) plus the term
of the row `B_v` (`A_j` before the cut along it), plus the arc `crossArc` (`crossPotA_eq`).

**The hub-A step** (`crossRow_hubA`). For a cut `A_x` independent of both hub A-edges, the terms
of the two hub A-edges at `b_v` satisfy `after(B_{v-1}) + before(B_v) = [σ_{v-1} = σ_v] σ_v Δ_x`,
summed over `A₀` and `A_{m-1}`, with `σ_s = sgn(B_s, A_x)` and
`Δ_x = [A₀ before the block] - [A_{m-1} before the block]` along `A_x`: at a sign change of the cut
the arcs cancel, without one they read the places of the hub edges against the B-block.

**The first link** (`crossRow_first`). At `b_1`, against the hub B-edge `B₀` and without a sign
change of the cut: `[rankA(x, j) < g_x] - [B₀ <_{A_x} B₁] = σ_x T_j(x)` with
`T_j(x) = -ε(A_j, a₀) before_j(B₁)`, i.e. `T₀ = [Π(0, x)] [A₀ <_{B₁} A_x] sgn(A₀, B₁)` and
`T_{m-1} = -[¬Π(m-1, x)] [A_{m-1} <_{B₁} A_x] sgn(A_{m-1}, B₁)`.

Every size `m, n ≥ 3`. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

section Terms

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The term of the hub A-edge `A_j` in the row of `B_s` at the head of `B_s`: `A_j` crosses
`B_s` after the cut `A_x` and the leg of `A_j` at `a₀` meets `B_s`. -/
def hubAfter (P : Pattern (eight hm hn)) (x j : Fin m) (s : Fin n) : ℤ :=
  if (eight hm hn).Indep (.inl j) (.inr s) ∧ hubHit P j x s ∧
      P.lt (.inr s) (.inl x) (.inl j) = true
    then P.sgn (.inl j) (.inr s) else 0

/-- The term of the hub A-edge `A_j` in the row of `B_s` at the tail of `B_s`: `A_j` crosses
`B_s` before the cut `A_x` and the leg of `A_j` at `a₀` meets `B_s`. -/
def hubBefore (P : Pattern (eight hm hn)) (x j : Fin m) (s : Fin n) : ℤ :=
  if (eight hm hn).Indep (.inl j) (.inr s) ∧ hubHit P j x s ∧
      P.lt (.inr s) (.inl j) (.inl x) = true
    then P.sgn (.inl j) (.inr s) else 0

/-- The potential of a hub A-edge at `b_v` through the two rows `B_{v-1}`, `B_v`. -/
theorem crossPotA_eq (P : Pattern (eight hm hn)) (x : Fin m) (v : Fin n) (j : Fin m) :
    crossPotA P x v j =
      epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) *
          (hubAfter P x j (prv v) + hubBefore P x j v) +
        crossArc (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1))
          (decide (P.sgn (.inr v) (.inl x) = 1))
          (P.lt (.inl x) (.inr v) (.inr (prv v))) (decide (rankA P x j < gapA P x v))
          (legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩)) := rfl

end Terms

/-- The arc of a side leg end: on one side it reads the block order, across the sides the place
of the edge before the block. -/
theorem crossArc_sideEnd {E : Type} (q₁ q₂ d b : Bool) (X : LegEnd E) (a : E)
    (hX : X = .left a ∨ X = .right a) :
    crossArc q₁ q₂ d b X =
      if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ = b then 0 else 1) := by
  rcases hX with rfl | rfl <;> rfl

section Hub

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

theorem epsIn_hubA0 :
    epsIn (eight hm hn) (.inl ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = -1 := by
  unfold epsIn
  rw [if_neg]
  intro h
  have h1 := congrArg Fin.val (Sum.inl.inj h)
  change (0 + 1) % m = 0 at h1
  rw [Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem epsIn_hubALast :
    epsIn (eight hm hn) (.inl ⟨m - 1, by omega⟩) (.inl ⟨0, by omega⟩) = 1 := by
  unfold epsIn
  rw [if_pos]
  change (Sum.inl (nxt (⟨m - 1, by omega⟩ : Fin m)) : Fin m ⊕ Fin n) = Sum.inl ⟨0, by omega⟩
  congr 1
  ext
  change (m - 1 + 1) % m = 0
  rw [Nat.sub_add_cancel (by omega), Nat.mod_self]

/-- A cut `A_x` with `2 ≤ x ≤ m - 3` is independent of both hub A-edges. -/
theorem indep_hub_cut (j x : Fin m) (hj : AtHub j) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m) :
    (eight hm hn).Indep (.inl j) (.inl x) := by
  rw [indep_ll]
  have ex : (nxt x).val = x.val + 1 := by
    change (x.val + 1) % m = _
    exact Nat.mod_eq_of_lt (by omega)
  have ej : (nxt j).val = (j.val + 1) % m := rfl
  have hjl := j.isLt
  have hj' : (j.val = 0 ∧ (nxt j).val = 1) ∨ (j.val = m - 1 ∧ (nxt j).val = 0) := by
    rcases hj with h | h
    · left
      refine ⟨h, ?_⟩
      rw [ej, h]
      exact Nat.mod_eq_of_lt (by omega)
    · right
      refine ⟨?_, h⟩
      rw [ej] at h
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  unfold RankParity.Indep RankParity.tl RankParity.hd
  simp only [ne_eq, Fin.ext_iff]
  rcases hj' with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-- The leg end of a hub B-edge leaving `a₀` along a cut off the hub: on the left exactly when
its sign against the cut is `1`. -/
theorem hubEnd_first (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (t : Fin n)
    (ht : t.val = 0) :
    hubEnd P x t = sideEnd (decide (P.sgn (.inr t) (.inl x) = 1)) (.inr t) := by
  have it : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have d0 : decide ((Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) = (eight hm hn).tl (.inr t)) =
      true := by
    apply decide_eq_true
    change (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) = vB _ t
    simp [vB, ht]
  unfold hubEnd legEnd
  rw [if_pos it, d0]
  by_cases h : P.sgn (.inr t) (.inl x) = 1 <;> simp [h, sideEnd]

end Hub

/-- **The hub-A step of the cross-row law.**
On a block pattern with (K2), for a cut `A_x` independent of
both hub A-edges and a vertex `b_v` (`v ≠ 0`): the hub terms of the rows `B_{v-1}` (after the cut)
and `B_v` (before the cut), summed over `A₀` and `A_{m-1}`, vanish at a sign change of the cut and
otherwise equal `σ_v` times the difference of the places of `A₀` and `A_{m-1}` before the B-block
along `A_x`. -/
theorem crossRow_hubA (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m)
    (v : Fin n) (hv : v.val ≠ 0) :
    (hubAfter P x ⟨0, by omega⟩ (prv v) + hubBefore P x ⟨0, by omega⟩ v) +
        (hubAfter P x ⟨m - 1, by omega⟩ (prv v) + hubBefore P x ⟨m - 1, by omega⟩ v) =
      if P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x) then
        P.sgn (.inr v) (.inl x) *
          ((if rankA P x ⟨0, by omega⟩ < gapA P x v then 1 else 0) -
            (if rankA P x ⟨m - 1, by omega⟩ < gapA P x v then 1 else 0))
      else 0 := by
  have hx0 : x.val ≠ 0 := by omega
  have hx1 : (nxt x).val ≠ 0 := by
    change (x.val + 1) % m ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have a0 : AtHub (⟨0, by omega⟩ : Fin m) := Or.inl rfl
  have a9 : AtHub (⟨m - 1, by omega⟩ : Fin m) := by
    right
    change (m - 1 + 1) % m = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have i0 := indep_hub_cut (hm := hm) (hn := hn) ⟨0, by omega⟩ x a0 hx2 hx3
  have i9 := indep_hub_cut (hm := hm) (hn := hn) ⟨m - 1, by omega⟩ x a9 hx2 hx3
  have e := hubCross_hubA hm hn P hK hB x hx0 hx1 v hv
  rw [crossPotA_eq, crossPotA_eq, epsIn_hubA0, epsIn_hubALast,
    crossArc_sideEnd _ _ _ _ _ _ (legEnd_sideOf P _ i0),
    crossArc_sideEnd _ _ _ _ _ _ (legEnd_sideOf P _ i9)] at e
  have iP : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have iV : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  rcases P.sgn_unit _ _ iP with hp | hp <;> rcases P.sgn_unit _ _ iV with hq | hq <;>
    by_cases b0 : rankA P x ⟨0, by omega⟩ < gapA P x v <;>
    by_cases b9 : rankA P x ⟨m - 1, by omega⟩ < gapA P x v <;>
    simp [hp, hq, b0, b9] at e ⊢ <;> linarith

/-- **The first link of the cross-row law.**
On a block pattern with (K2), for a cut `A_x` independent of
both hub A-edges, at `b_1` (`prv v = 0`) against the hub B-edge `B₀`, for a hub A-edge `A_j` and
without a sign change of the cut: `[rankA(x, j) < g_x] - [B₀ <_{A_x} B₁] = σ_x T_j(x)` with
`T_j(x) = -ε(A_j, a₀) before_j(B₁)`. -/
theorem crossRow_first (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx2 : 2 ≤ x.val) (hx3 : x.val + 3 ≤ m)
    (v : Fin n) (hv : v.val ≠ 0) (hv1 : (prv v).val = 0) (j : Fin m) (hj : AtHub j)
    (hσ : P.sgn (.inr (prv v)) (.inl x) = P.sgn (.inr v) (.inl x)) :
    (if rankA P x j < gapA P x v then (1 : ℤ) else 0) -
        (if P.lt (.inl x) (.inr (prv v)) (.inr v) = true then 1 else 0) =
      P.sgn (.inr v) (.inl x) *
        (-epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) * hubBefore P x j v) := by
  have hx0 : x.val ≠ 0 := by omega
  have hx1 : (nxt x).val ≠ 0 := by
    change (x.val + 1) % m ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have ij := indep_hub_cut (hm := hm) (hn := hn) j x hj hx2 hx3
  have e := hubCross_eq hm hn P hK hB x hx0 hx1 v hv j hj (prv v) (Or.inl hv1)
  have hA : hubAfter P x j (prv v) = 0 := by
    unfold hubAfter
    rw [if_neg]
    rintro ⟨h, -⟩
    exact (indep_lr _ _).mp h ⟨hj, Or.inl hv1⟩
  have n1 : ¬ (eight hm hn).Indep (.inr (prv v)) (.inr (prv v)) := fun h => h.1 rfl
  have n2 : ¬ (eight hm hn).Indep (.inr (prv v)) (.inr v) := fun h =>
    h.2.2.2.1 ((hd_prvB v hv).trans (tl_vtxB v hv).symm)
  have iP : (eight hm hn).Indep (.inl x) (.inr (prv v)) := (indep_lr _ _).mpr (fun h => hxh h.1)
  have iV : (eight hm hn).Indep (.inl x) (.inr v) := (indep_lr _ _).mpr (fun h => hxh h.1)
  have hne : (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠ .inr v := fun h =>
    prv_ne_self (by omega) v (Sum.inr.inj h)
  have f := lt_flip P iP iV hne
  have iVr : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  rw [crossPotA_eq, hA, zero_add, crossArc_sideEnd _ _ _ _ _ _ (legEnd_sideOf P _ ij)] at e
  unfold crossPotB at e
  rw [hubEnd_first P x hxh (prv v) hv1, hσ] at e
  have hT : -epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) * hubBefore P x j v =
      -(epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) * hubBefore P x j v) := by ring
  rw [hT]
  generalize epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) * hubBefore P x j v = T at e ⊢
  rcases P.sgn_unit _ _ iVr with hq | hq <;>
    by_cases b : rankA P x j < gapA P x v <;>
    cases hd : P.lt (.inl x) (.inr (prv v)) (.inr v) <;>
    simp [hq, b, hd, f, n1, n2, between, prec, block, sideEnd] at e ⊢ <;> linarith

end ConwayThrackle.Gen.EightHub
