import ConwayThrackle.EightHubChainClose

set_option autoImplicit false

/-!
# The antiparallel hub class: the place chain reads `0 = 0`

Take the two hub B-edges `B_0` (leaving the hub) and `B_{n-1}` (entering it) and suppose they
cross every A-edge `A_k` off the hub with opposite signs,
`sgn(B_{n-1}, A_k) = -sgn(B_0, A_k)`, and in opposite orders, `A_x <_{B_{n-1}} A_k` exactly when
`A_k <_{B_0} A_x` (the antiparallel hub class: near the hub the cycle `B` leaves and returns along
one corridor). Then on every cut `A_x` off the hub

* the two hub leg ends lie on one side, `σ_x = 0` (`hubSide_antiparallel`);
* every chain coefficient vanishes, `c_k = 0` (`chainCoef_antiparallel`): the leg of `B_0` at
  the hub meets `A_k` exactly when `A_k <_{B_0} A_x`, the leg of `B_{n-1}` exactly when
  `A_x <_{B_{n-1}} A_k`, and the two signed terms cancel.

So on this class the place chain, its closed form and both closing equations hold as `0 = 0`:
they fix no place bit. The chessboard cross signs `sgn(A_k, B_t) = (-1)^(k+t)` with `n` even and
cross orders reversed between edges of opposite parity lie in this class.

Every size `m, n ≥ 3`. No decide sites.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

variable {m n : ℕ}

theorem tl_hubFirst (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (eight hm hn).tl (.inr ⟨0, by omega⟩) = .inl ⟨0, by omega⟩ := by
  change vB _ (⟨0, by omega⟩ : Fin n) = _
  simp [vB]

theorem hd_hubFirst (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (eight hm hn).hd (.inr ⟨0, by omega⟩) ≠ .inl ⟨0, by omega⟩ := by
  change vB _ (nxt (⟨0, by omega⟩ : Fin n)) ≠ _
  have h : (nxt (⟨0, by omega⟩ : Fin n)).val = 1 := by
    change (0 + 1) % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [vB_of_ne _ (by omega)]
  simp

theorem tl_hubLast (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (eight hm hn).tl (.inr ⟨n - 1, by omega⟩) ≠ .inl ⟨0, by omega⟩ := by
  change vB _ (⟨n - 1, by omega⟩ : Fin n) ≠ _
  rw [vB_of_ne _ (by simp only; omega)]
  simp

theorem hd_hubLast (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (eight hm hn).hd (.inr ⟨n - 1, by omega⟩) = .inl ⟨0, by omega⟩ := by
  change vB _ (nxt (⟨n - 1, by omega⟩ : Fin n)) = _
  have h : (nxt (⟨n - 1, by omega⟩ : Fin n)).val = 0 := by
    change (n - 1 + 1) % n = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  simp [vB, h]

/-- **One side.** If `B_{n-1}` crosses `A_x` with the sign opposite to that of `B_0`, the two hub
leg ends lie on one side of the cut. -/
theorem hubSide_antiparallel (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x)
    (hs : P.sgn (.inr ⟨n - 1, by omega⟩) (.inl x) = -P.sgn (.inr ⟨0, by omega⟩) (.inl x)) :
    hubSide P x ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 0 := by
  have i0 : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have i9 : (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have d0 : decide ((Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) =
      (eight hm hn).tl (.inr ⟨0, by omega⟩)) = true :=
    decide_eq_true (tl_hubFirst hm hn).symm
  have d9 : decide ((Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin n) =
      (eight hm hn).tl (.inr ⟨n - 1, by omega⟩)) = false :=
    decide_eq_false (fun h => tl_hubLast hm hn h.symm)
  unfold hubSide hubEnd legEnd
  rw [if_pos i0, if_pos i9, d0, d9, hs]
  rcases P.sgn_unit _ _ i0 with h | h <;> simp [h, leftBit]

/-- **No chain coefficient.** In the antiparallel hub class the chain coefficient of every A-edge
vanishes on every cut off the hub. -/
theorem chainCoef_antiparallel (hm : 3 ≤ m) (hn : 3 ≤ n) (P : Pattern (eight hm hn)) (x : Fin m)
    (hx : ¬ AtHub x) (k : Fin m)
    (hs : P.sgn (.inr ⟨n - 1, by omega⟩) (.inl k) = -P.sgn (.inr ⟨0, by omega⟩) (.inl k))
    (ho : P.lt (.inr ⟨n - 1, by omega⟩) (.inl x) (.inl k) =
      P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x)) :
    chainCoef P x ⟨0, by omega⟩ ⟨n - 1, by omega⟩ k = 0 := by
  have i0 : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have i9 : (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inl x) :=
    (indep_rl _ _).mpr (fun h => hx h.1)
  have e0 : epsIn (eight hm hn) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) = -1 := by
    unfold epsIn
    rw [if_neg (hd_hubFirst hm hn)]
  have e9 : epsIn (eight hm hn) (.inr ⟨n - 1, by omega⟩) (.inl ⟨0, by omega⟩) = 1 := by
    unfold epsIn
    rw [if_pos (hd_hubLast hm hn)]
  have m0 : MeetsLeg P (.inl x) (.inr ⟨0, by omega⟩) (.inl ⟨0, by omega⟩) (.inl k) ↔
      P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x) = true := by
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd i0 h
      · exact h
      · exact absurd h.symm (hd_hubFirst hm hn)
    · intro h
      exact Or.inr (Or.inl ⟨(tl_hubFirst hm hn).symm, h⟩)
  have m9 : MeetsLeg P (.inl x) (.inr ⟨n - 1, by omega⟩) (.inl ⟨0, by omega⟩) (.inl k) ↔
      P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x) = true := by
    rw [← ho]
    unfold MeetsLeg
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd i9 h
      · exact absurd h.symm (tl_hubLast hm hn)
      · exact h
    · intro h
      exact Or.inr (Or.inr ⟨(hd_hubLast hm hn).symm, h⟩)
  have a0 : AtHub (⟨0, by omega⟩ : Fin n) := Or.inl rfl
  have a9 : AtHub (⟨n - 1, by omega⟩ : Fin n) := by
    right
    change (n - 1 + 1) % n = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have ii : (eight hm hn).Indep (.inr ⟨n - 1, by omega⟩) (.inl k) ↔
      (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl k) := by
    rw [indep_rl, indep_rl]
    unfold CrossI
    exact ⟨fun h h' => h ⟨h'.1, a9⟩, fun h h' => h ⟨h'.1, a0⟩⟩
  unfold chainCoef legTerm
  rw [e0, e9, hs]
  by_cases hk : (eight hm hn).Indep (.inr ⟨0, by omega⟩) (.inl k)
  · by_cases hl : P.lt (.inr ⟨0, by omega⟩) (.inl k) (.inl x) = true
    · rw [if_pos ⟨hk, m0.mpr hl⟩, if_pos ⟨ii.mpr hk, m9.mpr hl⟩]
      ring
    · rw [if_neg (fun h => hl (m0.mp h.2)), if_neg (fun h => hl (m9.mp h.2))]
      ring
  · rw [if_neg (fun h => hk h.1), if_neg (fun h => hk (ii.mp h.1))]
    ring

end ConwayThrackle.Gen.EightHub
