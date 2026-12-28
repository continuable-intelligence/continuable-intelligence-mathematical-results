import ConwayThrackle.EightCupCount

set_option autoImplicit false

/-!
# The parity of interleaving cups along every cut

Cut the figure-eight `C_m ∨ C_n` along an A-edge `A_x` off the hub. The cup at `b_v` (the hub
`b_0 = a_0` included) is the head leg of `B_{v-1}` with the tail leg of `B_v`; its two leg ends
lie on the boundary of the cut, on one side or on both.

* `cupRhs`: the right side of (K2) for the cups at `b_v` and `b_w`,
  `[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]`; its absolute value is `1` exactly when the chords of the
  two cups interleave in the cyclic order of the leg ends.
* `cupLegs_rhs`: (K2) reads `cupLegs P x v w = cupRhs P x v w` for every `v ≠ w`, adjacent cups
  and the hub cup included, with no condition on the signs of the cut.
* `cupCount_parity_all`: the number of pairs of cups `v < w` whose chords interleave has the
  parity of the number of independent pairs of edges of `C_n`; this is `cupCount_parity`
  without its hypothesis that the cut changes sign at every vertex.
* `cupCount_odd_ten`: for `n = 10` this number is odd along every cut off the hub.

decide sites: the residue of `35` modulo `2` in `cupCount_odd_ten`.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_ne_self)

variable {m n : ℕ}

section Rhs

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The right side of (K2) for the cups at `b_v` and `b_w`, cut along `A_x`: with the leg ends
`P₁, P₂` of the cup at `b_v` and `Q₁, Q₂` of the cup at `b_w`, the value
`[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]`. -/
def cupRhs (P : Pattern (eight hm hn)) (x : Fin m) (v w : Fin n) : ℤ :=
  (if between P (.inl x) (legEnd P (.inl x) (.inr (prv w)) ((eight hm hn).tl (.inr w)))
      (legEnd P (.inl x) (.inr (prv v)) ((eight hm hn).tl (.inr v)))
      (legEnd P (.inl x) (.inr v) ((eight hm hn).tl (.inr v))) then 1 else 0) -
    (if between P (.inl x) (legEnd P (.inl x) (.inr w) ((eight hm hn).tl (.inr w)))
      (legEnd P (.inl x) (.inr (prv v)) ((eight hm hn).tl (.inr v)))
      (legEnd P (.inl x) (.inr v) ((eight hm hn).tl (.inr v))) then 1 else 0)

end Rhs

/-- **The cup law at every pair of cups.** Under (K2), for a cut `A_x` off the hub and two
different vertices `b_v`, `b_w` of `B`, the signed meetings of the legs of their cups are the
right side of (K2), whatever the sides of the leg ends. -/
theorem cupLegs_rhs (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (x : Fin m) (hx : ¬ AtHub x) (v w : Fin n) (hvw : v ≠ w) :
    cupLegs P x v w = cupRhs P x v w := by
  have hz := off_tl (hm := hm) (hn := hn) x hx v
  have hz' := off_tl (hm := hm) (hn := hn) x hx w
  have hzw : (eight hm hn).tl (.inr v) ≠ (eight hm hn).tl (.inr w) := by
    change vB _ v ≠ vB _ w
    exact fun h => hvw (vB_injective _ h)
  have nv : (Sum.inr (prv v) : Fin m ⊕ Fin n) ≠ .inr v := fun h =>
    prv_ne_self (by omega) v (Sum.inr.inj h)
  have nw : (Sum.inr (prv w) : Fin m ⊕ Fin n) ≠ .inr w := fun h =>
    prv_ne_self (by omega) w (Sum.inr.inj h)
  have incp : (eight hm hn).Incident (.inr (prv v)) ((eight hm hn).tl (.inr v)) :=
    Or.inr (hd_prv_eq_tl v).symm
  have incv : (eight hm hn).Incident (.inr v) ((eight hm hn).tl (.inr v)) := Or.inl rfl
  have incp' : (eight hm hn).Incident (.inr (prv w)) ((eight hm hn).tl (.inr w)) :=
    Or.inr (hd_prv_eq_tl w).symm
  have incw : (eight hm hn).Incident (.inr w) ((eight hm hn).tl (.inr w)) := Or.inl rfl
  have k := hK (.inl x) _ _ hzw hz.1 hz.2 hz'.1 hz'.2 (.inr (prv v)) (.inr v)
    (.inr (prv w)) (.inr w) nv incp incv nw incp' incw
  rw [epsIn_prvV v, epsOut_vtxV v, epsIn_prvV w, epsOut_vtxV w] at k
  unfold term at k
  simp only [meetsLeg_headV P x hx v, meetsLeg_tailV P x hx v, meetsLeg_headV P x hx w,
    meetsLeg_tailV P x hx w, one_mul] at k
  unfold cupLegs cupRhs
  rw [k]

/-- **The parity law of interleaving cups along every cut.** For every `m, n ≥ 3`, every pattern
with (K2) on `C_m ∨ C_n` and every cut `A_x` off the hub: the number of pairs of cups `v < w`
whose chords interleave along the cut has the parity of the number of independent pairs of edges
of `C_n`. No condition on the signs of the cut. -/
theorem cupCount_parity_all (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn))
    (hK : CondK2 P) (x : Fin m) (hx : ¬ AtHub x) :
    ((∑ v : Fin n, ∑ w : Fin n, if v < w then |cupRhs P x v w| else 0 : ℤ) : ZMod 2) =
      ((∑ a : Fin n, ∑ b : Fin n, if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0 : ℤ) :
        ZMod 2) := by
  have e3 : (∑ a : Fin n, ∑ b : Fin n,
        if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
          (1 : ℤ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if RankParity.Indep a b ∧ a < b then (1 : ℤ) else 0 := by
    refine pair_swap_sum _ _ (fun a b => ?_)
    by_cases h : RankParity.Indep a b
    · have h' : (eight hm hn).Indep (.inr a) (.inr b) := (indep_rr a b).mpr h
      have hs : (eight hm hn).Indep (.inr b) (.inr a) := Gen.indep_comm.mp h'
      have hr : RankParity.Indep b a := (indep_rr b a).mp hs
      have hne := cupOf_ne P x a b h'
      have hab : a ≠ b := h.1
      rcases lt_or_gt_of_ne hne with c | c <;> rcases lt_or_gt_of_ne hab with d | d <;>
        simp [h, h', hs, hr, c, d, _root_.lt_asymm c, _root_.lt_asymm d]
    · have h' : ¬ (eight hm hn).Indep (.inr a) (.inr b) := fun k => h ((indep_rr a b).mp k)
      have hs : ¬ (eight hm hn).Indep (.inr b) (.inr a) := fun k => h' (Gen.indep_comm.mp k)
      have hr : ¬ RankParity.Indep b a := fun k => hs ((indep_rr b a).mpr k)
      simp [h, h', hs, hr]
  calc ((∑ v : Fin n, ∑ w : Fin n, if v < w then |cupRhs P x v w| else 0 : ℤ) : ZMod 2)
      = ((∑ v : Fin n, ∑ w : Fin n, if v < w then cupLegs P x v w else 0 : ℤ) : ZMod 2) := by
        refine cast_sum2_congr _ _ (fun v w => ?_)
        split_ifs with h
        · rw [zmod2_abs, cupLegs_rhs hm hn P hK x hx v w (ne_of_lt h)]
        · rfl
    _ = ((∑ a : Fin n, ∑ b : Fin n,
          if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
            P.sgn (.inr a) (.inr b) else 0 : ℤ) : ZMod 2) := by
        rw [cupLegs_total P x hx]
    _ = ((∑ a : Fin n, ∑ b : Fin n,
          if (eight hm hn).Indep (.inr a) (.inr b) ∧ cupOf P x a b < cupOf P x b a then
            (1 : ℤ) else 0 : ℤ) : ZMod 2) := by
        refine cast_sum2_congr _ _ (fun a b => ?_)
        split_ifs with h
        · exact zmod2_unit _ (P.sgn_unit _ _ h.1)
        · rfl
    _ = _ := by rw [e3]

/-- **Along every cut of `C_m ∨ C_10` off the hub an odd number of pairs of cups interleave**
(the residue of `35` modulo `2` by `decide`). -/
theorem cupCount_odd_ten (hm : 3 ≤ m) (P : Pattern (eight (n := 10) hm (by norm_num)))
    (hK : CondK2 P) (x : Fin m) (hx : ¬ AtHub x) :
    ((∑ v : Fin 10, ∑ w : Fin 10, if v < w then |cupRhs P x v w| else 0 : ℤ) : ZMod 2) = 1 := by
  rw [cupCount_parity_all hm (by norm_num) P hK x hx, indepPairs_ten]
  decide

end ConwayThrackle.Gen.EightHub
