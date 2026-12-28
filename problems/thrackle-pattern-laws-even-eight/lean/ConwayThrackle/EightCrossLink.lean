import ConwayThrackle.EightCrossZigzag

set_option autoImplicit false

/-!
# The hub B-edge at a vertex of the B-cycle, and the linking law of the zigzag class

**The arc of one side** (`between_side`). Three edges `e, f, g` independent of a cut `r`, with
the leg end of `e` on the side `p` and those of `f, g` on one side `q`:
`[E_e ∈ (E_f, E_g)] = [q = (g <_r f)] + [p = q] (q ? 1 : -1) β(f; e; g)`, with `β` the signed
strict-between indicator along `r`. Across the sides the arc reads the order of `f, g` only; on one
side it reads whether `e` lies strictly between them.

**The B-row law** (`crossRowB`). At a vertex `b_v` where the cut `A_x` changes sign, the A-arc and
the B-arc carry the same term `[q = d]` and cancel: under (K2) and the block law
`ε(A_j, a₀) (after_j(B_{v-1}) + before_j(B_v))` equals
`ε(B_t, a₀) L_t(x, v) + [p = q] σ_v β(B_{v-1}; B_t; B_v)`, with `L_t` the two leg terms of the
hub B-edge `B_t` (`hubLegPair`), `p` the side of its leg end at `a₀`, `q` the side of the two leg
ends at `b_v`, `σ_v = sgn(B_v, A_x)`.

**The linking law of the zigzag class** (`ZigClass`, `linkRow_zigzag`). On `C₁₀ ∨ C₁₀` with the
doubled pentagram on `A` and the hub-A data of the zigzag completion, the hub A-terms vanish at
every vertex (`zig_hub_zero`), the hub leg ends of `B₀` and `B₉` lie on the side of the cups at the
even vertices and across it at the odd ones (`zig_side`), so every block pattern with (K2) in the
class has
`ε(B_t, a₀) L_t(x, v) + [v even] sgn(B₀, A_x) β(B_{v-1}; B_t; B_v) = 0`: the leg of a hub
B-edge at `a₀` meets the legs of the cup `(B_{v-1}, B_v)` at `b_v` exactly as often, with sign, as
the hub B-edge lies strictly inside the cup along the cut.

decide sites (fixed size `10`, one fixed object, the zigzag completion): `zig_hub_zero`, `zig_side`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

section Side

variable {V E : Type} {G : DGraph V E}

/-- **The arc of a side leg end against two side leg ends of one side**, in closed form. -/
theorem between_side (P : Pattern G) (r e f g : E) (he : G.Indep r e) (hf : G.Indep r f)
    (hg : G.Indep r g) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (p q : Bool) :
    (if between P r (sideEnd p e) (sideEnd q f) (sideEnd q g) then 1 else 0 : ℤ) =
      (if q = P.lt r g f then 1 else 0) +
        (if p = q then (if q then 1 else -1) * beta P r f e g else 0) := by
  have t1 : P.lt r e f = true → P.lt r f g = true → P.lt r e g = true := P.lt_trans r e f g
  have t2 : P.lt r g f = true → P.lt r f e = true → P.lt r g e = true := P.lt_trans r g f e
  have fe := lt_flip P he hf hef
  have ge := lt_flip P he hg heg
  have gf := lt_flip P hf hg hfg
  rw [gf, fe, ge] at t2
  unfold beta
  rw [gf, fe, ge]
  cases p <;> cases q <;> cases ha : P.lt r e f <;> cases hb : P.lt r e g <;>
    cases hc : P.lt r f g <;> simp_all [between, prec, block, sideEnd]

end Side

/-- At a sign change of the cut the arc of an A-leg end reads the block order alone. -/
theorem crossArc_same {E : Type} (q d b : Bool) (X : LegEnd E) :
    crossArc q q d b X = if q = d then 1 else 0 := by
  cases X <;> simp [crossArc]

variable {m n : ℕ}

section Legs

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The two leg terms of the hub B-edge `B_t` against `(B_{v-1}, B_v)` at `b_v`: `B_{v-1}` crosses
the leg of `B_t` at `a₀` after the cut along `B_{v-1}`, resp. `B_v` before the cut along `B_v`. -/
def hubLegPair (P : Pattern (eight hm hn)) (x : Fin m) (v t : Fin n) : ℤ :=
  (if (eight hm hn).Indep (.inr t) (.inr (prv v)) ∧ hubLegB P x t (prv v) = true ∧
        P.lt (.inr (prv v)) (.inl x) (.inr t) = true
      then P.sgn (.inr t) (.inr (prv v)) else 0) +
    (if (eight hm hn).Indep (.inr t) (.inr v) ∧ hubLegB P x t v = true ∧
        P.lt (.inr v) (.inr t) (.inl x) = true
      then P.sgn (.inr t) (.inr v) else 0)

end Legs

/-- The leg end of the hub B-edge into `a₀` along a cut off the hub: on the left exactly when
its sign against the cut is not `1`. -/
theorem hubEnd_last (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (ht : (nxt t).val = 0) :
    hubEnd P x t = sideEnd (decide (P.sgn (.inr t) (.inl x) ≠ 1)) (.inr t) := by
  have i9 : (eight hm hn).Indep (.inr t) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have d9 : decide ((Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) = (eight hm hn).tl (.inr t)) =
      false := decide_eq_false (fun h => tl_last hm hn t ht h.symm)
  unfold hubEnd legEnd
  rw [if_pos i9, d9]
  rcases P.sgn_unit _ _ i9 with h | h <;> simp [h, sideEnd]

/-- **The B-row law.**
On a block pattern with (K2), for a cut `A_x` off the hub that changes sign at
`b_v` (`v ≠ 0`), a hub A-edge `A_j` and a hub B-edge `B_t ∉ {B_{v-1}, B_v}` whose leg end at `a₀`
lies on the side `p`: the hub A-terms equal the leg terms of `B_t` plus, when `B_t` ends on the
side of the cup `(B_{v-1}, B_v)`, `σ_v` times its signed place strictly inside the cup along
`A_x`. -/
theorem crossRowB (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx1 : (nxt x).val ≠ 0)
    (v : Fin n) (hv : v.val ≠ 0) (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t)
    (htp : t ≠ prv v) (htv : t ≠ v)
    (hσ : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x))
    (p : Bool) (hp : hubEnd P x t = sideEnd p (.inr t)) :
    epsIn (eight hm hn) (.inl j) (.inl ⟨0, by omega⟩) *
        (hubAfter P x j (prv v) + hubBefore P x j v) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) * hubLegPair P x v t +
        (if p = decide (P.sgn (.inr v) (.inl x) = 1) then
          P.sgn (.inr v) (.inl x) * beta P (.inl x) (.inr (prv v)) (.inr t) (.inr v) else 0) := by
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have e := hubCross_eq hm hn P hK hB x hx0 hx1 v hv j hj t ht
  have iV : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hxh h.1)
  have hq : decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1) = decide (P.sgn (.inr v) (.inl x) = 1) := by
    rw [hσ]
    rcases P.sgn_unit _ _ iV with h | h <;> simp [h]
  rw [crossPotA_eq, hq, crossArc_same] at e
  unfold crossPotB at e
  rw [hp, hq] at e
  have iT : (eight hm hn).Indep (.inl x) (.inr t) := (indep_lr _ _).mpr (fun h => hxh h.1)
  have iP : (eight hm hn).Indep (.inl x) (.inr (prv v)) := (indep_lr _ _).mpr (fun h => hxh h.1)
  have iV' : (eight hm hn).Indep (.inl x) (.inr v) := (indep_lr _ _).mpr (fun h => hxh h.1)
  have n1 : (Sum.inr t : Fin m ⊕ Fin n) ≠ .inr (prv v) := fun h => htp (Sum.inr.inj h)
  have n2 : (Sum.inr t : Fin m ⊕ Fin n) ≠ .inr v := fun h => htv (Sum.inr.inj h)
  have n3 : (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠ .inr v := fun h =>
    prv_ne_self (by omega) v (Sum.inr.inj h)
  rw [between_side P _ _ _ _ iT iP iV' n1 n2 n3] at e
  have hs : (if decide (P.sgn (.inr v) (.inl x) = 1) = true then (1 : ℤ) else -1) =
      P.sgn (.inr v) (.inl x) := by
    rcases P.sgn_unit _ _ iV with h | h <;> simp [h]
  rw [hs] at e
  unfold hubLegPair
  linarith

section Pentagram

/-- **The zigzag class**: block patterns on `C₁₀ ∨ C₁₀` whose hub-A data are those of the zigzag
completion of the pendant row: the signs of the B-edges against the cuts off the hub, the orders of
the hub A-edges against those cuts along the B-edges, the signs of the hub A-edges against the
B-edges, and the gaps of the B-block along the hub A-edges. -/
def ZigClass (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num))) : Prop :=
  (∀ v x : Fin 10, ¬ AtHub x → P.sgn (.inr v) (.inl x) = zigSgn v x) ∧
  (∀ v j x : Fin 10, AtHub j → ¬ AtHub x →
    (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inr v) →
      P.lt (.inr v) (.inl j) (.inl x) = zigBef v j x ∧
        P.lt (.inr v) (.inl x) (.inl j) = zigBef v x j) ∧
  (∀ j v : Fin 10, AtHub j →
    (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inr v) →
      P.sgn (.inl j) (.inr v) = zigHubSgn j v) ∧
  (∀ j : Fin 10, AtHub j → gapA P j ⟨1, by norm_num⟩ = zigHubGap j)

/-- The term of a hub A-edge in the row of `B_s` after the cut, in the zigzag completion. -/
def zigAfter (x j s : Fin 10) : ℤ :=
  if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inr s) ∧
      hitRow zigHubGap j x ∧ zigBef s x j = true then zigHubSgn j s else 0

/-- The term of a hub A-edge in the row of `B_s` before the cut, in the zigzag completion. -/
def zigBefore (x j s : Fin 10) : ℤ :=
  if (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inr s) ∧
      hitRow zigHubGap j x ∧ zigBef s j x = true then zigHubSgn j s else 0

theorem hitRow_zig (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (x j s : Fin 10) (hj : AtHub j)
    (hI : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inr s)) :
    hubHit P j x s ↔ hitRow zigHubGap j x := by
  have hl' : ∀ i j k : Fin 10,
      P.lt (.inl i) (.inl j) (.inl k) = pentaGlue.lt (.inl i) (.inl j) (.inl k) :=
    fun i j k => hl i j k
  have i1 : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j)
      (.inr ⟨1, by norm_num⟩) := (indep_lr _ _).mpr (fun h => by
        have h2 := h.2
        revert h2
        decide)
  unfold hubHit hitRow
  rw [gapA_block P hB j s ⟨1, by norm_num⟩ hI i1, hZ.2.2.2 j hj, rankA_transfer P pentaGlue hl' j x]

theorem hubAfter_zig (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (x j s : Fin 10) (hx : ¬ AtHub x) (hj : AtHub j) :
    hubAfter P x j s = zigAfter x j s := by
  unfold hubAfter zigAfter
  by_cases hI : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inr s)
  · rw [(hZ.2.1 s j x hj hx hI).2, hZ.2.2.1 j s hj hI]
    exact if_congr (and_congr_right (fun _ => and_congr (hitRow_zig P hB hl hZ x j s hj hI)
      Iff.rfl)) rfl rfl
  · rw [if_neg (fun h => hI h.1), if_neg (fun h => hI h.1)]

theorem hubBefore_zig (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (x j s : Fin 10) (hx : ¬ AtHub x) (hj : AtHub j) :
    hubBefore P x j s = zigBefore x j s := by
  unfold hubBefore zigBefore
  by_cases hI : (eight (m := 10) (n := 10) (by norm_num) (by norm_num)).Indep (.inl j) (.inr s)
  · rw [(hZ.2.1 s j x hj hx hI).1, hZ.2.2.1 j s hj hI]
    exact if_congr (and_congr_right (fun _ => and_congr (hitRow_zig P hB hl hZ x j s hj hI)
      Iff.rfl)) rfl rfl
  · rw [if_neg (fun h => hI h.1), if_neg (fun h => hI h.1)]

/-- In the zigzag completion the hub A-terms of consecutive rows cancel at every vertex and cut
(one fixed object, evaluated by `decide`). -/
theorem zig_hub_zero : ∀ x v j : Fin 10, ¬ AtHub x → v.val ≠ 0 → AtHub j →
    zigAfter x j (prv v) + zigBefore x j v = 0 := by
  unfold zigAfter zigBefore hitRow zigBef zigHubSgn zigHubGap zigPlace
  decide +kernel

/-- The sides in the zigzag completion: every cut changes sign at every vertex; the hub leg ends of
`B₀` and `B₉` lie on the side of the cup at `b_v` exactly for even `v`, where `σ_v` is the sign of
the pendant row (one fixed object, evaluated by `decide`). -/
theorem zig_side : ∀ x v : Fin 10, ¬ AtHub x →
    zigSgn (prv v) x = -zigSgn v x ∧
    ((decide (zigSgn ⟨0, by norm_num⟩ x = 1) = decide (zigSgn v x = 1)) ↔ v.val % 2 = 0) ∧
    ((decide (zigSgn ⟨9, by norm_num⟩ x ≠ 1) = decide (zigSgn v x = 1)) ↔ v.val % 2 = 0) ∧
    (v.val % 2 = 0 → zigSgn v x = besideLastSgn x) := by
  unfold zigSgn
  decide +kernel

/-- **The linking law of the zigzag class.** For every block pattern with (K2), the doubled
pentagram on `A` and the hub-A data of the zigzag completion, every cut `A_x` off the hub, every
vertex `b_v` (`v ≠ 0`) and every hub B-edge `B_t ∉ {B_{v-1}, B_v}`: the leg terms of `B_t`
against the cup `(B_{v-1}, B_v)` vanish at odd `v` and at even `v` equal the signed place of `B_t`
strictly inside the cup along `A_x`, times the sign of the pendant row. -/
theorem linkRow_zigzag (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hZ : ZigClass P) (x : Fin 10) (hx : ¬ AtHub x) (v : Fin 10) (hv : v.val ≠ 0)
    (t : Fin 10) (ht : AtHub t) (htp : t ≠ prv v) (htv : t ≠ v) :
    epsIn (eight (m := 10) (n := 10) (by norm_num) (by norm_num)) (.inr t)
          (.inl ⟨0, by norm_num⟩) * hubLegPair P x v t +
        (if v.val % 2 = 0 then
          besideLastSgn x * beta P (.inl x) (.inr (prv v)) (.inr t) (.inr v) else 0) = 0 := by
  have hx0 : x.val ≠ 0 := fun h => hx (Or.inl h)
  have hx1 : (nxt x).val ≠ 0 := fun h => hx (Or.inr h)
  have j0 : AtHub (⟨0, by norm_num⟩ : Fin 10) := Or.inl rfl
  obtain ⟨z1, z2, z3, z4⟩ := zig_side x v hx
  have hσ : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x) := by
    rw [hZ.1 _ _ hx, hZ.1 _ _ hx, z1]
  have hpq : ∃ p : Bool, hubEnd P x t = sideEnd p (.inr t) ∧
      (p = decide (zigSgn v x = 1) ↔ v.val % 2 = 0) := by
    rcases ht with h0 | h9
    · have tt : t = ⟨0, by norm_num⟩ := Fin.ext h0
      refine ⟨_, hubEnd_first P x hx t h0, ?_⟩
      rw [hZ.1 _ _ hx, tt]
      exact z2
    · have t9 : t.val = 9 := by
        have := t.isLt
        change (t.val + 1) % 10 = 0 at h9
        omega
      have tt : t = ⟨9, by norm_num⟩ := Fin.ext t9
      refine ⟨_, hubEnd_last (by norm_num) (by norm_num) P x hx t h9, ?_⟩
      rw [hZ.1 _ _ hx, tt]
      exact z3
  obtain ⟨p, hp, hpv⟩ := hpq
  have e := crossRowB (by norm_num) (by norm_num) P hK hB x hx0 hx1 v hv ⟨0, by norm_num⟩ j0
    t ht htp htv hσ p hp
  rw [hubAfter_zig P hB hl hZ x _ _ hx j0, hubBefore_zig P hB hl hZ x _ _ hx j0,
    zig_hub_zero x v _ hx hv j0, mul_zero, hZ.1 _ _ hx] at e
  by_cases hev : v.val % 2 = 0
  · rw [if_pos (hpv.mpr hev), z4 hev] at e
    rw [if_pos hev]
    linarith
  · rw [if_neg (fun h => hev (hpv.mp h))] at e
    rw [if_neg hev]
    linarith

end Pentagram

end ConwayThrackle.Gen.EightHub
