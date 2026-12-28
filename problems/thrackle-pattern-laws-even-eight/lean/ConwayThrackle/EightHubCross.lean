import ConwayThrackle.EightHubLastRow

set_option autoImplicit false

/-!
# The hub-cross law: (K2) at the hub against a vertex of the other cycle

Cut the figure-eight along an A-edge `A_x` off the hub and take `z = a₀`, `w = b_v` (`v ≠ 0`)
with the pair `(B_{v-1}, B_v)` at `b_v`. By `vtxPot_eq` the four edges at the hub have one
potential against this pair; this module writes the potentials of a hub A-edge and of a hub
B-edge in closed form.

**The arc of an A-leg end against two B-leg ends** (`between_cross`, `crossArc`). Along a cut
whose B-crossings form one block, the arc indicator `[E ∈ (Q₁, Q₂)]` of a leg end `E` of an
A-edge against two B-leg ends reads only the sides `q₁, q₂` of `Q₁, Q₂`, the order
`d = [B_v <_{A_x} B_{v-1}]` inside the block and, for a side end, the bit
`[rankA(x, j) < g_x]`: on one side it is `[q₁ = d]` for every `E`; from left to right it is `1`
on the corner at the head of the cut and on the side ends after the block; from right to left
on the corner at the tail and on the side ends before the block.

**The hub A-edge** (`vtxPot_crossA`, `crossPotA`). The leg of `A_j` at `a₀` meets a B-edge
crossing it exactly when `A_j` is adjacent to the cut or `[g_j ≤ rankA(j, x)] = [j = 0]`
(`hubHit`, the place bit of the hub row through its gap); the legs of `B_{v-1}`, `B_v` at `b_v`
meet `A_j` exactly when `A_x <_{B_{v-1}} A_j`, resp. `A_j <_{B_v} A_x`.

**The hub B-edge** (`vtxPot_crossB`, `crossPotB`). Its leg at `a₀` meets `B_s` exactly when
`B_s <_{B_t} A_x` (the edge leaving the hub) or `A_x <_{B_t} B_s` (the edge entering it)
(`hubLegB`); its arc reads the order of `B_{v-1}, B_v, B_t` inside the B-block along `A_x`.

**The hub-cross law** (`hubCross_eq`): under (K2) and the block law,
`crossPotA P x v j = crossPotB P x v t` for every cut off the hub, every `v ≠ 0`, every hub
A-edge and every hub B-edge; `hubCross_hubA` is its A-side, the two hub A-edges against each
other.

Every size `m, n ≥ 3`; no parity and no sign pattern is assumed. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

/-- The side leg end of an edge: on the left for `q = true`, on the right otherwise. -/
def sideEnd {E : Type} (q : Bool) (e : E) : LegEnd E := if q then .left e else .right e

/-- **The arc indicator of an A-leg end against two B-leg ends**, in closed form: `q₁, q₂` the
sides of the B-leg ends, `d` the order of their edges inside the block, `b` the place of the
A-edge of a side end before the block. -/
def crossArc {E : Type} (q₁ q₂ d b : Bool) : LegEnd E → ℤ
  | .left _ => if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ = b then 0 else 1)
  | .right _ => if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ = b then 0 else 1)
  | .cornerY _ => if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ then 1 else 0)
  | .cornerX _ => if q₁ = q₂ then (if q₁ = d then 1 else 0) else (if q₁ then 0 else 1)

section Arc

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- **The arc of an A-leg end against two B-leg ends** along a cut whose B-crossings form one
block. -/
theorem between_cross (P : Pattern (eight hm hn)) (hB : Block P xfc_T xfc_S) (x j : Fin m)
    (hx : ¬ AtHub x) (s u : Fin n) (hsu : s ≠ u) (E : LegEnd (Fin m ⊕ Fin n))
    (hE : ∀ a, (E = .left a ∨ E = .right a) →
      a = .inl j ∧ (eight hm hn).Indep (.inl x) (.inl j))
    (q₁ q₂ : Bool) :
    (if between P (.inl x) E (sideEnd q₁ (.inr s)) (sideEnd q₂ (.inr u)) then 1 else 0 : ℤ) =
      crossArc q₁ q₂ (P.lt (.inl x) (.inr u) (.inr s)) (decide (rankA P x j < gapA P x u)) E := by
  have iS : (eight hm hn).Indep (.inl x) (.inr s) := (indep_lr _ _).mpr (fun h => hx h.1)
  have iU : (eight hm hn).Indep (.inl x) (.inr u) := (indep_lr _ _).mpr (fun h => hx h.1)
  have f4 : P.lt (.inl x) (.inr s) (.inr u) = !P.lt (.inl x) (.inr u) (.inr s) :=
    lt_flip P iU iS (by simp [Ne.symm hsu])
  have side : ∀ a, (E = .left a ∨ E = .right a) →
      P.lt (.inl x) a (.inr s) = decide (rankA P x j < gapA P x u) ∧
      P.lt (.inl x) a (.inr u) = decide (rankA P x j < gapA P x u) ∧
      P.lt (.inl x) (.inr s) a = !decide (rankA P x j < gapA P x u) ∧
      P.lt (.inl x) (.inr u) a = !decide (rankA P x j < gapA P x u) := by
    intro a ha
    obtain ⟨rfl, hj⟩ := hE a ha
    have gu := lt_gap_iff P x j u hj iU
    have bu : P.lt (.inl x) (.inl j) (.inr u) = decide (rankA P x j < gapA P x u) := by
      by_cases h : rankA P x j < gapA P x u
      · rw [decide_eq_true h]
        exact gu.mpr h
      · rw [decide_eq_false h]
        cases hh : P.lt (.inl x) (.inl j) (.inr u)
        · rfl
        · exact absurd (gu.mp hh) h
    have bs : P.lt (.inl x) (.inl j) (.inr s) = P.lt (.inl x) (.inl j) (.inr u) :=
      block_side' P hB ⟨x, rfl⟩ ⟨s, rfl⟩ ⟨u, rfl⟩ ⟨j, rfl⟩ iS iU hj (by simp) (by simp)
    refine ⟨bs.trans bu, bu, ?_, ?_⟩
    · rw [lt_flip P hj iS (by simp), bs, bu]
    · rw [lt_flip P hj iU (by simp), bu]
  cases E with
  | left a =>
    obtain ⟨e1, e2, e3, e4⟩ := side a (Or.inl rfl)
    cases q₁ <;> cases q₂ <;>
      cases hb : decide (rankA P x j < gapA P x u) <;>
      cases hd : P.lt (.inl x) (.inr u) (.inr s) <;>
      simp_all [between, prec, block, crossArc, sideEnd]
  | right a =>
    obtain ⟨e1, e2, e3, e4⟩ := side a (Or.inr rfl)
    cases q₁ <;> cases q₂ <;>
      cases hb : decide (rankA P x j < gapA P x u) <;>
      cases hd : P.lt (.inl x) (.inr u) (.inr s) <;>
      simp_all [between, prec, block, crossArc, sideEnd]
  | cornerY a =>
    cases q₁ <;> cases q₂ <;>
      cases hd : P.lt (.inl x) (.inr u) (.inr s) <;>
      simp_all [between, prec, block, crossArc, sideEnd]
  | cornerX a =>
    cases q₁ <;> cases q₂ <;>
      cases hd : P.lt (.inl x) (.inr u) (.inr s) <;>
      simp_all [between, prec, block, crossArc, sideEnd]

end Arc

section Legs

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

theorem tl_vtxB (v : Fin n) (hv : v.val ≠ 0) : (eight hm hn).tl (.inr v) = .inr v := by
  change vB _ v = _
  rw [vB_of_ne _ hv]

theorem hd_prvB (v : Fin n) (hv : v.val ≠ 0) : (eight hm hn).hd (.inr (prv v)) = .inr v := by
  change vB _ (nxt (prv v)) = _
  rw [nxt_prv, vB_of_ne _ hv]

theorem tl_prvB_ne (v : Fin n) : (Sum.inr v : Fin m ⊕ Fin n) ≠ (eight hm hn).tl (.inr (prv v)) := by
  change (Sum.inr v : Fin m ⊕ Fin n) ≠ vB _ (prv v)
  rw [Ne, inr_eq_vB]
  exact fun h => prv_ne_self (by omega) v h.2.symm

/-- The leg end of `B_{v-1}` at its head `b_v` along a cut off the hub. -/
theorem legEnd_headB (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n) :
    legEnd P (.inl x) (.inr (prv v)) (.inr v) =
      sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)) := by
  have i1 : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have d : decide ((Sum.inr v : Fin m ⊕ Fin n) = (eight hm hn).tl (.inr (prv v))) = false :=
    decide_eq_false (tl_prvB_ne v)
  unfold legEnd
  rw [if_pos i1, d]
  by_cases h : P.sgn (.inr (prv v)) (.inl x) = 1 <;> simp [h, sideEnd]

/-- The leg end of `B_v` at its tail `b_v` along a cut off the hub. -/
theorem legEnd_tailB (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n)
    (hv : v.val ≠ 0) :
    legEnd P (.inl x) (.inr v) (.inr v) =
      sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v) := by
  have i1 : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have d : decide ((Sum.inr v : Fin m ⊕ Fin n) = (eight hm hn).tl (.inr v)) = true :=
    decide_eq_true (tl_vtxB v hv).symm
  unfold legEnd
  rw [if_pos i1, d]
  by_cases h : P.sgn (.inr v) (.inl x) = 1 <;> simp [h, sideEnd]

/-- The leg of `B_{v-1}` at its head `b_v` meets `f` exactly when `A_x <_{B_{v-1}} f`. -/
theorem meetsLeg_headB (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n)
    (hv : v.val ≠ 0) (f : Fin m ⊕ Fin n) :
    MeetsLeg P (.inl x) (.inr (prv v)) (.inr v) f ↔ P.lt (.inr (prv v)) (.inl x) f = true := by
  have i1 : (eight hm hn).Indep (.inr (prv v)) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd i1 h
    · exact absurd h (tl_prvB_ne v)
    · exact h
  · intro h
    exact Or.inr (Or.inr ⟨(hd_prvB v hv).symm, h⟩)

/-- The leg of `B_v` at its tail `b_v` meets `f` exactly when `f <_{B_v} A_x`. -/
theorem meetsLeg_tailB (P : Pattern (eight hm hn)) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n)
    (hv : v.val ≠ 0) (f : Fin m ⊕ Fin n) :
    MeetsLeg P (.inl x) (.inr v) (.inr v) f ↔ P.lt (.inr v) f (.inl x) = true := by
  have i1 : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have hne : (Sum.inr v : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inr v) := by
    intro h
    have h' : (eight hm hn).tl (.inr v) = (eight hm hn).hd (.inr v) := (tl_vtxB v hv).trans h
    exact (eight hm hn).tl_ne_hd _ h'
  unfold MeetsLeg
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd i1 h
    · exact h
    · exact absurd h hne
  · intro h
    exact Or.inr (Or.inl ⟨(tl_vtxB v hv).symm, h⟩)

/-- **The hub hit**: the leg of the hub A-edge `A_j` at `a₀` (cut `A_x`) meets the B-edge `B_s`
crossing it: `A_j` is adjacent to the cut, or `[g_j ≤ rankA(j, x)] = [j = 0]`. -/
def hubHit (P : Pattern (eight hm hn)) (j x : Fin m) (s : Fin n) : Prop :=
  ¬ (eight hm hn).Indep (.inl j) (.inl x) ∨
    decide (gapA P j s ≤ rankA P j x) = decide (j.val = 0)

instance (P : Pattern (eight hm hn)) (j x : Fin m) (s : Fin n) : Decidable (hubHit P j x s) := by
  unfold hubHit
  infer_instance

/-- The leg of a hub B-edge at `a₀` against `B_s`: `B_s <_{B_t} A_x` for the edge leaving the
hub, `A_x <_{B_t} B_s` for the edge entering it. -/
def hubLegB (P : Pattern (eight hm hn)) (x : Fin m) (t s : Fin n) : Bool :=
  if t.val = 0 then P.lt (.inr t) (.inr s) (.inl x) else P.lt (.inr t) (.inl x) (.inr s)

end Legs

section Cross

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- **The potential of a hub A-edge at `a₀` against `(B_{v-1}, B_v)` at `b_v`**, closed form: the
place bit of the hub row `A_j` through its gap, the order of `A_j`, `A_x` along `B_{v-1}` and
`B_v`, and the arc `crossArc`. -/
def crossPotA (P : Pattern (eight hm hn)) (x : Fin m) (v : Fin n) (j : Fin m) : ℤ :=
  epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) *
      ((if (eight hm hn).Indep (.inl j) (.inr (prv v)) ∧ hubHit P j x (prv v) ∧
            P.lt (.inr (prv v)) (.inl x) (.inl j) = true
          then P.sgn (.inl j) (.inr (prv v)) else 0) +
        (if (eight hm hn).Indep (.inl j) (.inr v) ∧ hubHit P j x v ∧
            P.lt (.inr v) (.inl j) (.inl x) = true
          then P.sgn (.inl j) (.inr v) else 0)) +
    crossArc (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (decide (P.sgn (.inr v) (.inl x) = 1))
      (P.lt (.inl x) (.inr v) (.inr (prv v))) (decide (rankA P x j < gapA P x v))
      (legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩))

/-- **The potential of a hub B-edge at `a₀` against `(B_{v-1}, B_v)` at `b_v`**: the legs of
`B_t` against `B_{v-1}`, `B_v` through the rows `B_t`, `B_{v-1}`, `B_v` and the order of
`B_{v-1}, B_v, B_t` inside the B-block along `A_x`. -/
def crossPotB (P : Pattern (eight hm hn)) (x : Fin m) (v t : Fin n) : ℤ :=
  epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
      ((if (eight hm hn).Indep (.inr t) (.inr (prv v)) ∧ hubLegB P x t (prv v) = true ∧
            P.lt (.inr (prv v)) (.inl x) (.inr t) = true
          then P.sgn (.inr t) (.inr (prv v)) else 0) +
        (if (eight hm hn).Indep (.inr t) (.inr v) ∧ hubLegB P x t v = true ∧
            P.lt (.inr v) (.inr t) (.inl x) = true
          then P.sgn (.inr t) (.inr v) else 0)) +
    (if between P (.inl x) (hubEnd P x t)
        (sideEnd (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (.inr (prv v)))
        (sideEnd (decide (P.sgn (.inr v) (.inl x) = 1)) (.inr v)) then 1 else 0)

theorem epsIn_prvB (v : Fin n) (hv : v.val ≠ 0) :
    epsIn (eight hm hn) (.inr (prv v)) (.inr v) = 1 := by
  unfold epsIn
  rw [if_pos (hd_prvB v hv)]

theorem epsOut_vtxB (v : Fin n) (hv : v.val ≠ 0) :
    epsOut (eight hm hn) (.inr v) (.inr v) = 1 := by
  unfold epsOut
  rw [if_pos (tl_vtxB v hv)]

end Cross

/-- The leg of a hub A-edge at `a₀` against a B-edge crossing it, through the gap law. -/
theorem meetsLeg_hubHit (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x j : Fin m) (hj : AtHub j) (s : Fin n)
    (hjs : (eight hm hn).Indep (.inl j) (.inr s)) :
    MeetsLeg P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) (.inr s) ↔ hubHit P j x s := by
  unfold hubHit
  rcases hj with h0 | h1
  · rw [meetsLeg_hubOut hm hn P hB x j h0 s hjs]
    by_cases hi : (eight hm hn).Indep (.inl j) (.inl x)
    · rw [omg_Pi_gap P hB j x s hi hjs]
      simp [hi, h0]
    · simp [hi]
  · have hj0 : j.val ≠ 0 := fun h => nxt_ne_zero_of_zero (by omega) h h1
    rw [meetsLeg_hubIn hm hn P hB x j h1 s hjs]
    by_cases hi : (eight hm hn).Indep (.inl j) (.inl x)
    · rw [omg_Pi_gap P hB j x s hi hjs]
      simp [hi, hj0]
    · simp [hi]

theorem meetsLeg_hubLegB (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (ht : AtHub t) (s : Fin n) :
    MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inr s) ↔ hubLegB P x t s = true := by
  have it : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  unfold hubLegB MeetsLeg
  by_cases h0 : t.val = 0
  · have htl : (eight hm hn).tl (.inr t) = .inl ⟨0, by omega⟩ := by
      change vB _ t = _
      simp [vB, h0]
    have hhd : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ (eight hm hn).hd (.inr t) := by
      change (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ vB _ (nxt t)
      rw [vB_of_ne _ (nxt_ne_zero_of_zero (by omega) h0)]
      simp
    rw [if_pos h0]
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd it h
      · exact h
      · exact absurd h hhd
    · intro h
      exact Or.inr (Or.inl ⟨htl.symm, h⟩)
  · have h1 : (nxt t).val = 0 := by
      rcases ht with h | h
      · exact absurd h h0
      · exact h
    rw [if_neg h0]
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd it h
      · exact absurd h.symm (tl_last hm hn t h1)
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨(hd_last hm hn t h1).symm, h⟩)

/-- The potential of a hub A-edge against `(B_{v-1}, B_v)` in closed form. -/
theorem vtxPot_crossA (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx : ¬ AtHub x) (v : Fin n) (hv : v.val ≠ 0)
    (j : Fin m) (hj : AtHub j) :
    vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inr v) (.inr (prv v)) (.inr v) (.inl j) =
      crossPotA P x v j := by
  have c1 : ((eight hm hn).Indep (.inl j) (.inr (prv v)) ∧
        MeetsLeg P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) (.inr (prv v)) ∧
        MeetsLeg P (.inl x) (.inr (prv v)) (.inr v) (.inl j)) ↔
      ((eight hm hn).Indep (.inl j) (.inr (prv v)) ∧ hubHit P j x (prv v) ∧
        P.lt (.inr (prv v)) (.inl x) (.inl j) = true) := by
    rw [meetsLeg_headB P x hx v hv]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, (meetsLeg_hubHit hm hn P hB x j hj _ a).mp b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, (meetsLeg_hubHit hm hn P hB x j hj _ a).mpr b, c⟩
  have c2 : ((eight hm hn).Indep (.inl j) (.inr v) ∧
        MeetsLeg P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) (.inr v) ∧
        MeetsLeg P (.inl x) (.inr v) (.inr v) (.inl j)) ↔
      ((eight hm hn).Indep (.inl j) (.inr v) ∧ hubHit P j x v ∧
        P.lt (.inr v) (.inl j) (.inl x) = true) := by
    rw [meetsLeg_tailB P x hx v hv]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, (meetsLeg_hubHit hm hn P hB x j hj _ a).mp b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, (meetsLeg_hubHit hm hn P hB x j hj _ a).mpr b, c⟩
  have hE : ∀ a, (legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) = .left a ∨
      legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩) = .right a) →
      a = .inl j ∧ (eight hm hn).Indep (.inl x) (.inl j) := by
    intro a ha
    obtain ⟨h1, h2⟩ := legEnd_side_inv P _ _ _ a ha
    exact ⟨h1, indep_comm.mp h2⟩
  have arc := between_cross P hB x j hx (prv v) v (prv_ne_self (by omega) v)
    (legEnd P (.inl x) (.inl j) (.inl ⟨0, by omega⟩)) hE
    (decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1)) (decide (P.sgn (.inr v) (.inl x) = 1))
  unfold vtxPot term crossPotA
  rw [epsIn_prvB v hv, epsOut_vtxB v hv, legEnd_headB P x hx v, legEnd_tailB P x hx v hv,
    arc, if_congr c1 rfl rfl, if_congr c2 rfl rfl]
  split_ifs <;> ring

/-- The potential of a hub B-edge against `(B_{v-1}, B_v)` in closed form. -/
theorem vtxPot_crossB (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (v : Fin n) (hv : v.val ≠ 0) (t : Fin n) (ht : AtHub t) :
    vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inr v) (.inr (prv v)) (.inr v) (.inr t) =
      crossPotB P x v t := by
  have c1 : ((eight hm hn).Indep (.inr t) (.inr (prv v)) ∧
        MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inr (prv v)) ∧
        MeetsLeg P (.inl x) (.inr (prv v)) (.inr v) (.inr t)) ↔
      ((eight hm hn).Indep (.inr t) (.inr (prv v)) ∧ hubLegB P x t (prv v) = true ∧
        P.lt (.inr (prv v)) (.inl x) (.inr t) = true) := by
    rw [meetsLeg_headB P x hx v hv, meetsLeg_hubLegB hm hn P x hx t ht]
  have c2 : ((eight hm hn).Indep (.inr t) (.inr v) ∧
        MeetsLeg P (.inl x) (.inr t) (.inl ⟨0, by omega⟩) (.inr v) ∧
        MeetsLeg P (.inl x) (.inr v) (.inr v) (.inr t)) ↔
      ((eight hm hn).Indep (.inr t) (.inr v) ∧ hubLegB P x t v = true ∧
        P.lt (.inr v) (.inr t) (.inl x) = true) := by
    rw [meetsLeg_tailB P x hx v hv, meetsLeg_hubLegB hm hn P x hx t ht]
  unfold vtxPot term crossPotB hubEnd
  rw [epsIn_prvB v hv, epsOut_vtxB v hv, legEnd_headB P x hx v, legEnd_tailB P x hx v hv,
    if_congr c1 rfl rfl, if_congr c2 rfl rfl]
  split_ifs <;> ring

/-- **The hub-cross law.** On a block pattern with (K2), for a cut `A_x` off the hub, a vertex `b_v`
(`v ≠ 0`), a hub A-edge `A_j` and a hub B-edge `B_t`: the closed potential of `A_j` equals
that of `B_t` against the pair `(B_{v-1}, B_v)`. -/
theorem hubCross_eq (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (v : Fin n) (hv : v.val ≠ 0) (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) :
    crossPotA P x v j = crossPotB P x v t := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have hz : Off (eight hm hn) (.inl x) (.inl ⟨0, by omega⟩) := by
    constructor
    · change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl x
      intro h
      exact hx0 (congrArg Fin.val (Sum.inl.inj h)).symm
    · change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      intro h
      exact hx1 (congrArg Fin.val (Sum.inl.inj h)).symm
  have hw : Off (eight hm hn) (.inl x) (.inr v) := by
    constructor
    · change (Sum.inr v : Fin m ⊕ Fin n) ≠ Sum.inl x
      simp
    · change (Sum.inr v : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      simp
  have hzw : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) ≠ Sum.inr v := by simp
  have incj : (eight hm hn).Incident (.inl j) (.inl ⟨0, by omega⟩) := by
    rcases hj with h | h
    · left
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl j
      exact congrArg Sum.inl (Fin.ext h.symm)
    · right
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = Sum.inl (nxt j)
      exact congrArg Sum.inl (Fin.ext h.symm)
  have inct : (eight hm hn).Incident (.inr t) (.inl ⟨0, by omega⟩) := by
    rcases ht with h | h
    · left
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ t
      simp [vB, h]
    · right
      change (Sum.inl ⟨0, _⟩ : Fin m ⊕ Fin n) = vB _ (nxt t)
      simp [vB, h]
  have incp : (eight hm hn).Incident (.inr (prv v)) (.inr v) := Or.inr (hd_prvB v hv).symm
  have incv : (eight hm hn).Incident (.inr v) (.inr v) := Or.inl (tl_vtxB v hv).symm
  have e := vtxPot_eq P hK hzw hz hw (e₁ := .inl j) (e₂ := .inr t) (by simp) incj inct
    (fun h => prv_ne_self (by omega) v (Sum.inr.inj h)) incp incv
  rw [vtxPot_crossA hm hn P hB x hxh v hv j hj, vtxPot_crossB hm hn P x hxh v hv t ht] at e
  exact e

/-- **The two hub A-edges against one vertex of the B-cycle.** -/
theorem hubCross_hubA (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (v : Fin n) (hv : v.val ≠ 0) :
    crossPotA P x v ⟨0, by omega⟩ = crossPotA P x v ⟨m - 1, by omega⟩ := by
  have a0 : AtHub (⟨0, by omega⟩ : Fin m) := Or.inl rfl
  have a9 : AtHub (⟨m - 1, by omega⟩ : Fin m) := by
    right
    change (m - 1 + 1) % m = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [hubCross_eq hm hn P hK hB x hx0 hx1 v hv _ a0 ⟨0, by omega⟩ (Or.inl rfl),
    hubCross_eq hm hn P hK hB x hx0 hx1 v hv _ a9 ⟨0, by omega⟩ (Or.inl rfl)]


end ConwayThrackle.Gen.EightHub
