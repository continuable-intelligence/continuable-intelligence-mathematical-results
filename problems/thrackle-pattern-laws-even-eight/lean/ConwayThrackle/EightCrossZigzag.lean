import ConwayThrackle.EightCrossRow

set_option autoImplicit false

/-!
# The hub-A side of the cross-row law on the doubled pentagram, and the zigzag completion

**The hub-A system in row data** (`rowPotA`, `HubRow`, `hubRow_of_pattern`). On `C₁₀ ∨ C₁₀` with the
doubled pentagram on `A`, the potential of a hub A-edge at a vertex `b_v` of the B-cycle reads
only row data: the signs `σ v x = sgn(B_v, A_x)`, the orders `bef v k x = [A_k <_{B_v} A_x]`, the
signs `ε j v = sgn(A_j, B_v)` of the hub A-edges, the gaps `gh j` of the B-block along the hub
A-edges, the gaps `g x` along the cuts and the block orders `d x v = [B_v <_{A_x} B_{v-1}]`.
Every block pattern with (K2) meets the system `HubRow` of the equations `hubCross_hubA` for every
cut `A_x` off the hub and every vertex `b_v`, `v ≠ 0`.

**The zigzag completion of the pendant row** (`zigBef`, `zigSgn`, `zigHubSgn`, `zigHubGap`). Every
`B_v` runs through the stations of the pendant row beside `A₉` (`besideLastPos`), in its order for
even `v` and reversed for odd `v`, with `sgn(B_v, A_x) = (-1)^v besideLastSgn(x)`; the hub A-edges
are crossed at the hub end of the bundle, with sign `(-1)^v`; the B-block sits first along `A₀`
and last along `A₉`. Its rows `B₀` and `B₉` are, off the hub, the rows
`rowPlace_besideLast` and `rowPlaceLast_antiparallel` (`zig_ends`).

**The zigzag completion meets the hub-A system** (`hubRow_zigzag`): at every cut the sign changes
at every vertex `b_v`, the two arcs coincide, and the hub terms of consecutive rows cancel. So no
law on the hub-A data alone excludes the closing pair `(B₈, B₉)` with `B₉` antiparallel to `B₀`.

decide sites (fixed size `10`, one fixed object): `zig_ends`, `hubRow_zigzag`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

section Pentagram

/-- The leg of a hub A-edge `A_j` at `a₀` meets a B-edge crossing it, in row data: `A_j` is
adjacent to the cut, or the gap `gh j` of the B-block along `A_j` against the rank of `A_x`
along `A_j` on the doubled pentagram. -/
def hitRow (gh : Fin 10 → ℕ) (j x : Fin 10) : Prop :=
  ¬ (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inl x) ∨
    decide (gh j ≤ rankA pentaGlue j x) = decide (j.val = 0)

instance (gh : Fin 10 → ℕ) (j x : Fin 10) : Decidable (hitRow gh j x) := by
  unfold hitRow
  infer_instance

/-- **The potential of a hub A-edge at `b_v` in row data**, the closed form `crossPotA` with the
A data of the doubled pentagram. -/
def rowPotA (σ : Fin 10 → Fin 10 → ℤ) (bef : Fin 10 → Fin 10 → Fin 10 → Bool)
    (ε : Fin 10 → Fin 10 → ℤ) (gh g : Fin 10 → ℕ) (d : Fin 10 → Fin 10 → Bool)
    (x v j : Fin 10) : ℤ :=
  epsIn (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) (.inl j)
      (.inl ⟨0, by norm_num⟩) *
      ((if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
            (.inr (prv v)) ∧ hitRow gh j x ∧ bef (prv v) x j = true then ε j (prv v) else 0) +
        (if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
            (.inr v) ∧ hitRow gh j x ∧ bef v j x = true then ε j v else 0)) +
    crossArc (decide (σ (prv v) x ≠ 1)) (decide (σ v x = 1)) (d x v)
      (decide (rankA pentaGlue x j < g x))
      (legEnd pentaGlue (.inl x) (.inl j) (.inl ⟨0, by norm_num⟩))

/-- **The hub-A system of the cross-row law**
on the doubled pentagram: for every cut `A_x` off the hub
and every vertex `b_v`, `v ≠ 0`, the two hub A-edges have one potential. -/
def HubRow (σ : Fin 10 → Fin 10 → ℤ) (bef : Fin 10 → Fin 10 → Fin 10 → Bool)
    (ε : Fin 10 → Fin 10 → ℤ) (gh g : Fin 10 → ℕ) (d : Fin 10 → Fin 10 → Bool) : Prop :=
  ∀ x : Fin 10, x.val ≠ 0 → (nxt x).val ≠ 0 → ∀ v : Fin 10, v.val ≠ 0 →
    rowPotA σ bef ε gh g d x v ⟨0, by norm_num⟩ = rowPotA σ bef ε gh g d x v ⟨9, by norm_num⟩

/-- The closed potential of a hub A-edge of a block pattern with the doubled pentagram on `A` is
its row form. -/
theorem crossPotA_row (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = EvenTouch.P10.sgn i j)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (x : Fin 10) (hx : ¬ AtHub x) (v j : Fin 10) :
    crossPotA P x v j =
      rowPotA (fun v x => P.sgn (.inr v) (.inl x)) (fun v k x => P.lt (.inr v) (.inl k) (.inl x))
        (fun j v => P.sgn (.inl j) (.inr v)) (fun j => gapA P j ⟨1, by norm_num⟩)
        (fun x => gapA P x ⟨0, by norm_num⟩) (fun x v => P.lt (.inl x) (.inr v) (.inr (prv v)))
        x v j := by
  have hs' : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = pentaGlue.sgn (.inl i) (.inl j) :=
    fun i j h => hs i j h
  have hl' : ∀ i j k : Fin 10,
      P.lt (.inl i) (.inl j) (.inl k) = pentaGlue.lt (.inl i) (.inl j) (.inl k) :=
    fun i j k => hl i j k
  have i1 : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
      (.inr ⟨1, by norm_num⟩) := (indep_lr _ _).mpr (fun h => by
        have h2 := h.2
        revert h2
        decide)
  have hit : ∀ s : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl j) (.inr s) → (hubHit P j x s ↔ hitRow (fun j => gapA P j ⟨1, by norm_num⟩) j x) := by
    intro s hjs
    unfold hubHit hitRow
    rw [gapA_block P hB j s ⟨1, by norm_num⟩ hjs i1, rankA_transfer P pentaGlue hl' j x]
  have gx : gapA P x v = gapA P x ⟨0, by norm_num⟩ :=
    gapA_block P hB x v ⟨0, by norm_num⟩ ((indep_lr _ _).mpr (fun h => hx h.1))
      ((indep_lr _ _).mpr (fun h => hx h.1))
  have c1 : ((eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
        (.inr (prv v)) ∧ hubHit P j x (prv v) ∧ P.lt (.inr (prv v)) (.inl x) (.inl j) = true) ↔
      ((eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
        (.inr (prv v)) ∧ hitRow (fun j => gapA P j ⟨1, by norm_num⟩) j x ∧
          P.lt (.inr (prv v)) (.inl x) (.inl j) = true) := by
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, (hit _ a).mp b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, (hit _ a).mpr b, c⟩
  have c2 : ((eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
        (.inr v) ∧ hubHit P j x v ∧ P.lt (.inr v) (.inl j) (.inl x) = true) ↔
      ((eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
        (.inr v) ∧ hitRow (fun j => gapA P j ⟨1, by norm_num⟩) j x ∧
          P.lt (.inr v) (.inl j) (.inl x) = true) := by
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, (hit _ a).mp b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, (hit _ a).mpr b, c⟩
  unfold crossPotA rowPotA
  dsimp only
  rw [rankA_transfer P pentaGlue hl' x j, gx, legEnd_transfer P pentaGlue hs' x j,
    if_congr c1 rfl rfl, if_congr c2 rfl rfl]

/-- **Every block pattern with (K2) and the doubled pentagram on `A` meets the hub-A system of
the cross-row law** for its rows. -/
theorem hubRow_of_pattern (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hs : ∀ i j : Fin 10, (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep
      (.inl i) (.inl j) → P.sgn (.inl i) (.inl j) = EvenTouch.P10.sgn i j)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    HubRow (fun v x => P.sgn (.inr v) (.inl x)) (fun v k x => P.lt (.inr v) (.inl k) (.inl x))
      (fun j v => P.sgn (.inl j) (.inr v)) (fun j => gapA P j ⟨1, by norm_num⟩)
      (fun x => gapA P x ⟨0, by norm_num⟩) (fun x v => P.lt (.inl x) (.inr v) (.inr (prv v))) := by
  intro x hx0 hx1 v hv
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have e := hubCross_hubA (m := 10) (n := 10) (by norm_num) (by norm_num) P hK hB x hx0 hx1 v hv
  rw [crossPotA_row P hB hs hl x hxh v, crossPotA_row P hB hs hl x hxh v] at e
  exact e

/-- The place along a row of the zigzag completion: the hub A-edges at the hub end of the bundle,
then the stations of the pendant row beside `A₉`. -/
def zigPlace (k : Fin 10) : ℕ := if k.val = 0 ∨ k.val = 9 then 0 else besideLastPos k + 1

/-- The orders of the zigzag completion: `A_k <_{B_v} A_x` along the stations for even `v` and
against them for odd `v`. -/
def zigBef (v k x : Fin 10) : Bool :=
  if v.val % 2 = 0 then decide (zigPlace k < zigPlace x) else decide (zigPlace x < zigPlace k)

/-- The signs `sgn(B_v, A_x) = (-1)^v besideLastSgn(x)` of the zigzag completion. -/
def zigSgn (v x : Fin 10) : ℤ := (if v.val % 2 = 0 then 1 else -1) * besideLastSgn x

/-- The signs `sgn(A_j, B_v) = (-1)^v` of the hub A-edges in the zigzag completion. -/
def zigHubSgn (_j v : Fin 10) : ℤ := if v.val % 2 = 0 then 1 else -1

/-- The gaps of the B-block along the hub A-edges: first along `A₀`, last along `A₉`. -/
def zigHubGap (j : Fin 10) : ℕ := if j.val = 0 then 0 else 7

/-- The rows `B₀` and `B₉` of the zigzag completion are, off the hub, the pendant row beside `A₉`
and its antiparallel partner (one fixed object, evaluated by `decide`). -/
theorem zig_ends :
    (∀ k x : Fin 10, ¬ AtHub k → ¬ AtHub x →
      zigBef ⟨0, by norm_num⟩ k x = decide (besideLastPos k < besideLastPos x) ∧
        zigBef ⟨9, by norm_num⟩ x k = decide (besideLastPos k < besideLastPos x)) ∧
    ∀ x : Fin 10, zigSgn ⟨0, by norm_num⟩ x = besideLastSgn x ∧
      zigSgn ⟨9, by norm_num⟩ x = -besideLastSgn x := by
  unfold zigBef zigSgn zigPlace
  decide +kernel

/-- **The zigzag completion of the pendant row meets the hub-A system of the cross-row law**
(one fixed
object, evaluated by `decide`; the block orders are not read at a sign change and are set to
`false`). -/
theorem hubRow_zigzag :
    HubRow zigSgn zigBef zigHubSgn zigHubGap besideLastGap (fun _ _ => false) := by
  unfold HubRow rowPotA hitRow zigSgn zigBef zigHubSgn zigHubGap zigPlace
  decide +kernel

end Pentagram

end ConwayThrackle.Gen.EightHub
