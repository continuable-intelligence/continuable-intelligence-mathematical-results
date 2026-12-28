import ConwayThrackle.EightCrossLink

set_option autoImplicit false

/-!
# The cup law along a cut, and the parity of interleaving chords of a cycle

**The cup law** (`cupLegs`, `cupCross_eq`). Cut the figure-eight along an A-edge `A_x` off the hub
and take two vertices `b_v`, `b_w` of the B-cycle (`v, w ≠ 0`) whose cups `(B_{v-1}, B_v)` and
`(B_{w-1}, B_w)` have four different edges, with a sign change of the cut at both vertices.
Then (K2) reads: the signed number of meetings of the legs of one cup at `b_v` with the legs of
the other at `b_w` is `0` when the two cups end on different sides of the cut, and otherwise
`σ_v (β(B_{v-1}; B_{w-1}; B_v) - β(B_{v-1}; B_w; B_v))` along `A_x`: it counts, with sign, how
the ends of the second cup separate the ends of the first. Every size `m, n ≥ 3`; no block law.

**The zigzag reading** (`cupRow_zigzag`). In the zigzag class every cut changes sign at every
vertex, so the cup law holds at every pair of vertices with four different edges: cups at vertices
of different parity have no signed meetings, cups at vertices of one parity meet as their ends
separate along every station.

**The parity of interleaving chords** (`inArc`, `Interleave`, `odd_of_chord_interleave`). Place the
vertices `0, …, n-1` of `C_n` (`n ≥ 4`) at different points of a line read as a circle. If
the chord `{0, 1}` interleaves every chord `{k, k+1}`, `2 ≤ k ≤ n-2`, and the chord `{1, 2}`
interleaves `{n-1, 0}`, then `n` is odd: the path `2, …, n-1` alternates the sides of `{0, 1}`
and the closing pair puts `n-1` on the side of `2`. So no cyclic order of the vertices of an even
cycle makes every two independent edges interleave.

decide sites (fixed size `10`, one fixed object, the zigzag completion): `zig_parity`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

section Cup

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The signed meetings of the legs of the cup `(B_{v-1}, B_v)` at `b_v` with the legs of the cup
`(B_{w-1}, B_w)` at `b_w`, cut along `A_x`: the leg of `B_{v-1}` at its head is the part after
the cut, the leg of `B_v` at its tail the part before it. -/
def cupLegs (P : Pattern (eight hm hn)) (x : Fin m) (v w : Fin n) : ℤ :=
  (if (eight hm hn).Indep (.inr (prv v)) (.inr (prv w)) ∧
        P.lt (.inr (prv v)) (.inl x) (.inr (prv w)) = true ∧
        P.lt (.inr (prv w)) (.inl x) (.inr (prv v)) = true
      then P.sgn (.inr (prv v)) (.inr (prv w)) else 0) +
    (if (eight hm hn).Indep (.inr (prv v)) (.inr w) ∧
        P.lt (.inr (prv v)) (.inl x) (.inr w) = true ∧
        P.lt (.inr w) (.inr (prv v)) (.inl x) = true
      then P.sgn (.inr (prv v)) (.inr w) else 0) +
    (if (eight hm hn).Indep (.inr v) (.inr (prv w)) ∧
        P.lt (.inr v) (.inr (prv w)) (.inl x) = true ∧
        P.lt (.inr (prv w)) (.inl x) (.inr v) = true
      then P.sgn (.inr v) (.inr (prv w)) else 0) +
    (if (eight hm hn).Indep (.inr v) (.inr w) ∧
        P.lt (.inr v) (.inr w) (.inl x) = true ∧
        P.lt (.inr w) (.inr v) (.inl x) = true
      then P.sgn (.inr v) (.inr w) else 0)

end Cup

/-- **The cup law.** Under (K2), for a cut `A_x` off the hub and vertices `b_v ≠ b_w` (`v, w ≠ 0`)
whose cups have four different edges, with a sign change of the cut at both vertices: the signed
meetings of the legs of the two cups vanish across the sides and otherwise are `σ_v` times the
signed separation of the ends of the first cup by the ends of the second along `A_x`. -/
theorem cupCross_eq (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x) (v w : Fin n) (hv : v.val ≠ 0) (hw : w.val ≠ 0) (hvw : v ≠ w)
    (hvp : v ≠ prv w) (hwp : w ≠ prv v)
    (hσv : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x))
    (hσw : P.sgn (.inr (prv w)) (.inl x) = -P.sgn (.inr w) (.inl x)) :
    cupLegs P x v w =
      if decide (P.sgn (.inr w) (.inl x) = 1) = decide (P.sgn (.inr v) (.inl x) = 1) then
        P.sgn (.inr v) (.inl x) *
          (beta P (.inl x) (.inr (prv v)) (.inr (prv w)) (.inr v) -
            beta P (.inl x) (.inr (prv v)) (.inr w) (.inr v))
      else 0 := by
  have iV : (eight hm hn).Indep (.inr v) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have iW : (eight hm hn).Indep (.inr w) (.inl x) := (indep_rl _ _).mpr (fun h => hx h.1)
  have hqv : decide (P.sgn (.inr (prv v)) (.inl x) ≠ 1) = decide (P.sgn (.inr v) (.inl x) = 1) := by
    rw [hσv]
    rcases P.sgn_unit _ _ iV with h | h <;> simp [h]
  have hqw : decide (P.sgn (.inr (prv w)) (.inl x) ≠ 1) = decide (P.sgn (.inr w) (.inl x) = 1) := by
    rw [hσw]
    rcases P.sgn_unit _ _ iW with h | h <;> simp [h]
  have hz : Off (eight hm hn) (.inl x) (.inr v) := by
    constructor
    · change (Sum.inr v : Fin m ⊕ Fin n) ≠ Sum.inl x
      simp
    · change (Sum.inr v : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      simp
  have hz' : Off (eight hm hn) (.inl x) (.inr w) := by
    constructor
    · change (Sum.inr w : Fin m ⊕ Fin n) ≠ Sum.inl x
      simp
    · change (Sum.inr w : Fin m ⊕ Fin n) ≠ Sum.inl (nxt x)
      simp
  have hzw : (Sum.inr v : Fin m ⊕ Fin n) ≠ Sum.inr w := fun h => hvw (Sum.inr.inj h)
  have nv : (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠ .inr v := fun h =>
    prv_ne_self (by omega) v (Sum.inr.inj h)
  have nw : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr w := fun h =>
    prv_ne_self (by omega) w (Sum.inr.inj h)
  have npp : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr (prv v) := fun h =>
    hvw (by
      have e := congrArg nxt (Sum.inr.inj h)
      rw [nxt_prv, nxt_prv] at e
      exact e.symm)
  have npv : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr v := fun h => hvp (Sum.inr.inj h).symm
  have nwp : (Sum.inr w : Fin m ⊕ Fin n) ≠ .inr (prv v) := fun h => hwp (Sum.inr.inj h)
  have nwv : (Sum.inr w : Fin m ⊕ Fin n) ≠ .inr v := fun h => hvw (Sum.inr.inj h).symm
  have incp : (eight hm hn).Incident (.inr (prv v)) (.inr v) := Or.inr (hd_prvB v hv).symm
  have incv : (eight hm hn).Incident (.inr v) (.inr v) := Or.inl (tl_vtxB v hv).symm
  have incp' : (eight hm hn).Incident (.inr (prv w)) (.inr w) := Or.inr (hd_prvB w hw).symm
  have incw : (eight hm hn).Incident (.inr w) (.inr w) := Or.inl (tl_vtxB w hw).symm
  have k := hK (.inl x) (.inr v) (.inr w) hzw hz.1 hz.2 hz'.1 hz'.2 (.inr (prv v)) (.inr v)
    (.inr (prv w)) (.inr w) nv incp incv nw incp' incw
  have xP : (eight hm hn).Indep (.inl x) (.inr (prv v)) := (indep_lr _ _).mpr (fun h => hx h.1)
  have xV : (eight hm hn).Indep (.inl x) (.inr v) := (indep_lr _ _).mpr (fun h => hx h.1)
  have xQ : (eight hm hn).Indep (.inl x) (.inr (prv w)) := (indep_lr _ _).mpr (fun h => hx h.1)
  have xW : (eight hm hn).Indep (.inl x) (.inr w) := (indep_lr _ _).mpr (fun h => hx h.1)
  rw [epsIn_prvB v hv, epsOut_vtxB v hv, epsIn_prvB w hw, epsOut_vtxB w hw,
    legEnd_headB P x hx v, legEnd_tailB P x hx v hv, legEnd_headB P x hx w,
    legEnd_tailB P x hx w hw, hqv, hqw,
    between_side P _ _ _ _ xQ xP xV npp npv nv, between_side P _ _ _ _ xW xP xV nwp nwv nv] at k
  have hs : (if decide (P.sgn (.inr v) (.inl x) = 1) = true then (1 : ℤ) else -1) =
      P.sgn (.inr v) (.inl x) := by
    rcases P.sgn_unit _ _ iV with h | h <;> simp [h]
  rw [hs] at k
  unfold term at k
  simp only [meetsLeg_headB P x hx v hv, meetsLeg_tailB P x hx v hv, meetsLeg_headB P x hx w hw,
    meetsLeg_tailB P x hx w hw, one_mul] at k
  unfold cupLegs
  rw [k]
  split_ifs <;> ring

section Pentagram

/-- In the zigzag completion two vertices carry cups on one side of every cut exactly when they
have one parity (one fixed object, evaluated by `decide`). -/
theorem zig_parity : ∀ x v w : Fin 10, ¬ AtHub x →
    ((decide (zigSgn w x = 1) = decide (zigSgn v x = 1)) ↔ v.val % 2 = w.val % 2) := by
  unfold zigSgn
  decide +kernel

/-- **The cup law on the zigzag class.** For every pattern with (K2) on `C₁₀ ∨ C₁₀` in the zigzag
class, every cut off the hub and every two vertices `b_v ≠ b_w` (`v, w ≠ 0`) whose cups have four
different edges: the cups meet with sign `0` when `v, w` have different parity, and as their ends
separate along the cut when they have one parity. -/
theorem cupRow_zigzag (P : Pattern (eight (m := 10) (n := 10) (by norm_num) (by norm_num)))
    (hK : CondK2 P) (hZ : ZigClass P) (x : Fin 10) (hx : ¬ AtHub x) (v w : Fin 10)
    (hv : v.val ≠ 0) (hw : w.val ≠ 0) (hvw : v ≠ w) (hvp : v ≠ prv w) (hwp : w ≠ prv v) :
    cupLegs P x v w =
      if v.val % 2 = w.val % 2 then
        zigSgn v x *
          (beta P (.inl x) (.inr (prv v)) (.inr (prv w)) (.inr v) -
            beta P (.inl x) (.inr (prv v)) (.inr w) (.inr v))
      else 0 := by
  have hσv : P.sgn (.inr (prv v)) (.inl x) = -P.sgn (.inr v) (.inl x) := by
    rw [hZ.1 _ _ hx, hZ.1 _ _ hx, (zig_side x v hx).1]
  have hσw : P.sgn (.inr (prv w)) (.inl x) = -P.sgn (.inr w) (.inl x) := by
    rw [hZ.1 _ _ hx, hZ.1 _ _ hx, (zig_side x w hx).1]
  rw [cupCross_eq (by norm_num) (by norm_num) P hK x hx v w hv hw hvw hvp hwp hσv hσw,
    hZ.1 _ _ hx, hZ.1 _ _ hx]
  by_cases h : v.val % 2 = w.val % 2
  · rw [if_pos ((zig_parity x v w hx).mpr h), if_pos h]
  · rw [if_neg (fun e => h ((zig_parity x v w hx).mp e)), if_neg h]

end Pentagram

section Chords

/-- `y` lies strictly between `a` and `b` on the line. -/
def inArc (a b y : ℕ) : Prop := (a < y ∧ y < b) ∨ (b < y ∧ y < a)

/-- The chord `{a, b}` separates `c` from `d`: exactly one of them lies between `a` and `b`
(the chords `{a, b}`, `{c, d}` interleave on the circle obtained by closing the line). -/
def Interleave (a b c d : ℕ) : Prop := (inArc a b c ∧ ¬ inArc a b d) ∨ (¬ inArc a b c ∧ inArc a b d)

/-- Four different points: if the chord `{b, c}` separates `d` from `a`, then `c` and `d` lie on
one side of the chord `{a, b}`. -/
theorem chord_close (a b c d : ℕ) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h : Interleave b c d a) : (inArc a b c ↔ inArc a b d) := by
  unfold Interleave inArc at *
  omega

/-- **The parity of interleaving chords of a cycle.** Place the vertices `0, …, n-1` of `C_n`
(`n ≥ 4`) at different points. If the chord `{0, 1}` interleaves every chord `{k, k+1}` with
`2 ≤ k ≤ n-2` and the chord `{1, 2}` interleaves the chord `{n-1, 0}`, then `n` is odd. -/
theorem odd_of_chord_interleave (n : ℕ) (hn : 4 ≤ n) (pos : ℕ → ℕ)
    (hinj : ∀ i j, i < n → j < n → pos i = pos j → i = j)
    (hpath : ∀ k, 2 ≤ k → k + 2 ≤ n → Interleave (pos 0) (pos 1) (pos k) (pos (k + 1)))
    (hclose : Interleave (pos 1) (pos 2) (pos (n - 1)) (pos 0)) : n % 2 = 1 := by
  have side : ∀ i, 2 + i ≤ n - 1 →
      (inArc (pos 0) (pos 1) (pos (2 + i)) ↔
        (inArc (pos 0) (pos 1) (pos 2) ↔ i % 2 = 0)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ i ih =>
      intro hi
      have h := hpath (2 + i) (by omega) (by omega)
      have e := ih (by omega)
      have hp : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      rw [show 2 + (i + 1) = 2 + i + 1 by omega, hp]
      unfold Interleave at h
      by_cases hA : inArc (pos 0) (pos 1) (pos (2 + i)) <;>
        by_cases hC : inArc (pos 0) (pos 1) (pos 2) <;> by_cases hD : i % 2 = 0 <;> simp_all
  have d02 : pos 0 ≠ pos 2 := fun h => absurd (hinj 0 2 (by omega) (by omega) h) (by omega)
  have d0l : pos 0 ≠ pos (n - 1) := fun h =>
    absurd (hinj 0 (n - 1) (by omega) (by omega) h) (by omega)
  have d12 : pos 1 ≠ pos 2 := fun h => absurd (hinj 1 2 (by omega) (by omega) h) (by omega)
  have d1l : pos 1 ≠ pos (n - 1) := fun h =>
    absurd (hinj 1 (n - 1) (by omega) (by omega) h) (by omega)
  have d2l : pos 2 ≠ pos (n - 1) := fun h =>
    absurd (hinj 2 (n - 1) (by omega) (by omega) h) (by omega)
  have hc := chord_close (pos 0) (pos 1) (pos 2) (pos (n - 1)) d02 d0l d12 d1l d2l hclose
  have hs := side (n - 3) (by omega)
  rw [show 2 + (n - 3) = n - 1 by omega] at hs
  by_contra hodd
  have hf : ¬ (n - 3) % 2 = 0 := by omega
  rw [iff_false_intro hf, iff_false] at hs
  exact iff_not_self (hc.trans hs)

end Chords

end ConwayThrackle.Gen.EightHub
