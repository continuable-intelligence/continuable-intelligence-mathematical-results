import ConwayThrackle.EightHubChainVacuous

set_option autoImplicit false

/-!
# The place recurrence at one hub B-edge, closed on both sides of the cut

Cut `A_x` off the hub, a hub A-edge `A_j`, a hub B-edge `B_t` and its leg end
`X_t = E(B_t, a₀)` along `A_x` (`hubEnd`). The potentials `vtxPot` of `A_j` at the vertices of
one path of `A - A_x` from the hub to the cut add up (`hubSame_segment`); at the hub end the
place term of the hub A-edge is `0` (`legTerm_hub`), at the cut end the edge next to the cut
enters whole and its leg end is a corner. So:

* `hubClose_left` (`2 ≤ x`): the sum over `a_1, …, a_{x-1}` is `ε(B_t, a₀)` times the leg terms
  of `A_1, …, A_{x-1}` against `B_t`, plus `[E(A_0, a_1) ≺ X_t]`, the descents of the path and
  minus the edge arcs of `A_1, …, A_{x-2}` at `X_t`;
* `hubClose_right` (`x + 3 ≤ m`): the sum over `a_{x+2}, …, a_{m-1}` is `ε(B_t, a₀)` times the leg
  terms of `A_{x+1}, …, A_{m-2}`, plus `1 - [X_t left]`, minus `[E(A_{m-1}, a_{m-1}) ≺ X_t]`, plus
  the descents and minus the edge arcs of `A_{x+2}, …, A_{m-2}` at `X_t`.

The left sides read the cycle `A` only. The right sides read the row of `B_t` (which A-edges meet
the leg of `B_t` at the hub, with their signs) and the block point `X_t` along `A_x`. Their sum is
the gap height law (`gapHeight`); their differences between the two hub B-edges are the closing
equations of the place chain (`chainClose_left`, `chainClose_right`), which vanish on the
antiparallel hub class (`chainCoef_antiparallel`); these two equations at one hub edge do not.

Every size `m, n ≥ 3`; no parity and no sign pattern is assumed. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv nxt_prv prv_val)

variable {m n : ℕ}

/-- The corner `x` precedes no hub leg end. -/
theorem prec_cornerX_hubEnd {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (e : Fin m ⊕ Fin n) :
    prec P (.inl x) (.cornerX e) (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) = false := by
  rcases hubEnd_side P x hx t with h | h <;> unfold hubEnd at h <;> rw [h] <;> simp [prec, block]

/-- The corner `y` precedes a hub leg end exactly when that leg end is on the right side. -/
theorem prec_cornerY_hubEnd {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (t : Fin n) (e : Fin m ⊕ Fin n) :
    (if prec P (.inl x) (.cornerY e) (legEnd P (.inl x) (.inr t) (.inl ⟨0, by omega⟩)) then
        (1 : ℤ) else 0) = 1 - leftBit (hubEnd P x t) := by
  unfold hubEnd
  rcases hubEnd_side P x hx t with h | h <;> unfold hubEnd at h <;> rw [h] <;>
    simp [prec, block, leftBit]

/-- **Left closing equation at one hub B-edge.** For a cut `A_x` with `2 ≤ x` off the hub, the
potentials of the hub A-edge `A_j` at `a_1, …, a_{x-1}` against the hub B-edge `B_t`. -/
theorem hubClose_left (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx2 : 2 ≤ x.val) (hx1 : (nxt x).val ≠ 0)
    (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) :
    (∑ i ∈ Finset.range (x.val - 1),
        vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl (nxt^[i] (⟨1, by omega⟩ : Fin m)))
          (.inl (prv (nxt^[i] (⟨1, by omega⟩ : Fin m))))
          (.inl (nxt^[i] (⟨1, by omega⟩ : Fin m))) (.inl j)) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
          (∑ i ∈ Finset.range (x.val - 1), legTerm P x t (nxt^[i] (⟨1, by omega⟩ : Fin m))) +
        ((if prec P (.inl x) (legEnd P (.inl x) (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩))
            (hubEnd P x t) then 1 else 0) +
          (∑ i ∈ Finset.range (x.val - 1), vtxDesc P x (nxt^[i] (⟨1, by omega⟩ : Fin m))) +
          (∑ i ∈ Finset.range (x.val - 2), edgeDesc P x (nxt^[i] (⟨1, by omega⟩ : Fin m))) -
          (∑ i ∈ Finset.range (x.val - 2),
            edgeArc P x (nxt^[i] (⟨1, by omega⟩ : Fin m)) (hubEnd P x t))) := by
  have hx0 : x.val ≠ 0 := by omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have v : ∀ i, i ≤ x.val - 2 →
      ((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m)).val = 1 + i := by
    intro i hi
    rw [nxt_iterate_val]
    exact Nat.mod_eq_of_lt (by simp only; omega)
  have hseg : ∀ i ≤ x.val - 2, ((nxt : Fin m → Fin m)^[i] (⟨1, by omega⟩ : Fin m)).val ≠ 0 ∧
      (nxt : Fin m → Fin m)^[i] ⟨1, by omega⟩ ≠ x ∧
      (nxt : Fin m → Fin m)^[i] ⟨1, by omega⟩ ≠ nxt x := by
    intro i hi
    have vi := v i hi
    have nx := nxt_val_succ hx1
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h
      omega
    · have := congrArg Fin.val h
      omega
  have hp : (prv (⟨1, by omega⟩ : Fin m)).val = 0 := by
    rw [prv_val]
    simp
  have p0 : prv (⟨1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hp
  have hend : (nxt : Fin m → Fin m)^[x.val - 2] (⟨1, by omega⟩ : Fin m) = prv x := by
    apply Fin.ext
    rw [v _ le_rfl, prv_val, if_neg hx0]
    omega
  have ni : ¬ (eight hm hn).Indep (.inl (prv x)) (.inl x) := by
    intro h
    exact h.2.2.2.1 (by
      change (Sum.inl (nxt (prv x)) : Fin m ⊕ Fin n) = Sum.inl x
      rw [nxt_prv])
  have cx : legEnd P (.inl x) (.inl (prv x)) (.inl (prv x)) = .cornerX (.inl (prv x)) := by
    unfold legEnd
    rw [if_neg ni, if_neg]
    rintro (h | h)
    · change (Sum.inl (nxt x) : Fin m ⊕ Fin n) = Sum.inl (prv x) at h
      have h' := congrArg nxt (Sum.inl.inj h)
      rw [nxt_prv] at h'
      exact nxt_nxt_ne hm x h'
    · change (Sum.inl (nxt x) : Fin m ⊕ Fin n) = Sum.inl (nxt (prv x)) at h
      rw [nxt_prv] at h
      exact nxt_ne_self (by omega) x (Sum.inl.inj h)
  have pin : placeIn P x t ⟨1, by omega⟩ = 0 := by
    rw [placeIn_eq, p0, legTerm_hub P x (Or.inl rfl) ht, ite_self]
  have pout : placeOut P x t (prv x) = legTerm P x t (prv x) := by
    rw [placeOut_eq, if_pos (Or.inl ni)]
  have c := hubSame_segment hm hn P hK hB x hx0 hx1 j hj t ht ⟨1, by omega⟩ (x.val - 2) hseg
  rw [hend, pin, pout, cx, prec_cornerX_hubEnd P x hxh t, p0] at c
  have hL1 : x.val - 1 = (x.val - 2) + 1 := by omega
  unfold hubEnd
  rw [hL1, Finset.sum_range_succ (fun i => legTerm P x t (nxt^[i] (⟨1, by omega⟩ : Fin m))), hend]
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at c
  linear_combination c

/-- **Right closing equation at one hub B-edge.** For a cut `A_x` off the hub with `x + 3 ≤ m`, the
potentials of the hub A-edge `A_j` at `a_{x+2}, …, a_{m-1}` against the hub B-edge `B_t`. -/
theorem hubClose_right (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (hK : CondK2 P)
    (hB : Block P xfc_T xfc_S) (x : Fin m) (hx0 : x.val ≠ 0) (hx3 : x.val + 3 ≤ m)
    (j : Fin m) (hj : AtHub j) (t : Fin n) (ht : AtHub t) :
    (∑ i ∈ Finset.range (m - 2 - x.val),
        vtxPot P (.inl x) (.inl ⟨0, by omega⟩) (.inl (nxt^[i] (nxt (nxt x))))
          (.inl (prv (nxt^[i] (nxt (nxt x))))) (.inl (nxt^[i] (nxt (nxt x)))) (.inl j)) =
      epsIn (eight hm hn) (.inr t) (.inl ⟨0, by omega⟩) *
          (∑ i ∈ Finset.range (m - 2 - x.val), legTerm P x t (nxt^[i] (nxt x))) +
        ((1 - leftBit (hubEnd P x t)) -
          (if prec P (.inl x) (legEnd P (.inl x) (.inl ⟨m - 1, by omega⟩) (.inl ⟨m - 1, by omega⟩))
            (hubEnd P x t) then 1 else 0) +
          (∑ i ∈ Finset.range (m - 2 - x.val), vtxDesc P x (nxt^[i] (nxt (nxt x)))) +
          (∑ i ∈ Finset.range (m - 3 - x.val), edgeDesc P x (nxt^[i] (nxt (nxt x)))) -
          (∑ i ∈ Finset.range (m - 3 - x.val),
            edgeArc P x (nxt^[i] (nxt (nxt x))) (hubEnd P x t))) := by
  have nx : (nxt x).val = x.val + 1 := by
    change (x.val + 1) % m = _
    exact Nat.mod_eq_of_lt (by omega)
  have hx1 : (nxt x).val ≠ 0 := by omega
  have hxh : ¬ AtHub x := by
    unfold AtHub
    omega
  have v : ∀ i, i ≤ m - 3 - x.val →
      ((nxt : Fin m → Fin m)^[i] (nxt (nxt x))).val = x.val + 2 + i := by
    intro i hi
    rw [nxt_iterate_val]
    have nnx : (nxt (nxt x)).val = x.val + 2 := by
      change ((nxt x).val + 1) % m = _
      rw [nx]
      exact Nat.mod_eq_of_lt (by omega)
    rw [nnx]
    exact Nat.mod_eq_of_lt (by omega)
  have hseg : ∀ i ≤ m - 3 - x.val, ((nxt : Fin m → Fin m)^[i] (nxt (nxt x))).val ≠ 0 ∧
      (nxt : Fin m → Fin m)^[i] (nxt (nxt x)) ≠ x ∧
      (nxt : Fin m → Fin m)^[i] (nxt (nxt x)) ≠ nxt x := by
    intro i hi
    have vi := v i hi
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h
      omega
    · have := congrArg Fin.val h
      omega
  have hend : (nxt : Fin m → Fin m)^[m - 3 - x.val] (nxt (nxt x)) = ⟨m - 1, by omega⟩ := by
    apply Fin.ext
    rw [v _ le_rfl]
    simp only
    omega
  have hlast : AtHub (⟨m - 1, by omega⟩ : Fin m) := by
    right
    change (m - 1 + 1) % m = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have ni : ¬ (eight hm hn).Indep (.inl (nxt x)) (.inl x) := by
    intro h
    exact h.2.2.1 rfl
  have cy : legEnd P (.inl x) (.inl (nxt x)) (.inl (nxt (nxt x))) = .cornerY (.inl (nxt x)) := by
    unfold legEnd
    rw [if_neg ni, if_pos (show (eight hm hn).Incident (.inl (nxt x)) ((eight hm hn).hd (.inl x))
      from Or.inl rfl)]
  have pin : placeIn P x t (nxt (nxt x)) = legTerm P x t (nxt x) := by
    rw [placeIn_eq, prv_nxt, if_pos (Or.inl ni)]
  have pout : placeOut P x t ⟨m - 1, by omega⟩ = 0 := by
    rw [placeOut_eq, legTerm_hub P x hlast ht, ite_self]
  have c := hubSame_segment hm hn P hK hB x hx0 hx1 j hj t ht (nxt (nxt x)) (m - 3 - x.val) hseg
  rw [hend, pin, pout, prv_nxt, cy, prec_cornerY_hubEnd P x hxh t] at c
  have hL1 : m - 2 - x.val = (m - 3 - x.val) + 1 := by omega
  unfold hubEnd at c ⊢
  rw [hL1, Finset.sum_range_succ' (fun i => legTerm P x t (nxt^[i] (nxt x)))]
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id] at c ⊢
  linear_combination c

end ConwayThrackle.Gen.EightHub
