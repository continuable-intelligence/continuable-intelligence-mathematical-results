import ConwayThrackle.EightCplCTau
import ConwayThrackle.EightXFCons

set_option autoImplicit false

/-!
# The cross form of the touching rotation: the touching rotation at the hub as cross data along an interior cut of `A`

* `cplc_b1_eq_between`, `cplc_b2_eq_between` (laws in every size, under (K1) only): on `Glue.eight
  hm hn`, for a cut `A_i` with `2 ≤ i ≤ m - 3`, the hub bits `β₁ = rot(a₀; A_{m-1}, B_{n-1}, A₀)`
  and `β₂ = rot(a₀; A_{m-1}, B₀, A₀)` are the arc bits `[E(B_x, a₀) ∈ (E(A_{m-1}, a₀), E(A₀, a₀))]`
  along `A_i`, `x = n - 1` and `x = 0` (the rotation-arc law `cplc_rot_eq_between` at `z = a₀`).
* `cplc_rho0X` (the cross form of the touching rotation): under (K1) and `xfc_rho0`, both arc bits
  are `false`: neither hub end of `B` lies on the arc from `E(A_{m-1}, a₀)` to `E(A₀, a₀)` along
  `A_i`.

Side conditions, exact: `a₀` is off `A_i` and `A_{m-1}`, `A₀`, `B₀`, `B_{n-1}` are independent of
`A_i` exactly when `2 ≤ i ≤ m - 3` (non-empty for `m ≥ 5`, so on every F-eight, `m = 2p ≥ 6`).
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

/-- The edge `A_{m-1}` of the eight, the edge of `A` entering the hub. -/
def cplc_Al {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : Fin m ⊕ Fin n := .inl ⟨m - 1, by omega⟩

section Eight

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

theorem cplc_inc_Al :
    (eight hm hn).Incident (cplc_Al hm n) ((eight hm hn).tl (xfAlt_A0 hm n)) := by
  right
  have h : (RankParity.nxt (⟨m - 1, by omega⟩ : Fin m)).val = 0 := by
    simp [RankParity.nxt, Nat.sub_add_cancel (show 1 ≤ m by omega)]
  simp only [eight, tlE, hdE, xfAlt_A0, cplc_Al, Sum.inl.injEq]
  exact Fin.ext h.symm

theorem cplc_indep_Al {i : Fin m} (hi : 2 ≤ i.val) (hi3 : i.val + 3 ≤ m) :
    (eight hm hn).Indep (cplc_Al hm n) (.inl i) := by
  have h1 : (RankParity.nxt i).val = i.val + 1 := by
    simp [RankParity.nxt, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
  have h0 : (RankParity.nxt (⟨m - 1, by omega⟩ : Fin m)).val = 0 := by
    simp [RankParity.nxt, Nat.sub_add_cancel (show 1 ≤ m by omega)]
  simp only [Gen.DGraph.Indep, eight, tlE, hdE, cplc_Al, ne_eq, Sum.inl.injEq, Fin.ext_iff,
    h1, h0]
  omega

theorem cplc_off_hub {i : Fin m} (hi : 2 ≤ i.val) (hi3 : i.val + 3 ≤ m) :
    Off (eight hm hn) (.inl i) ((eight hm hn).tl (xfAlt_A0 hm n)) := by
  have h1 : (RankParity.nxt i).val = i.val + 1 := by
    simp [RankParity.nxt, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
  refine ⟨?_, ?_⟩
  · simp only [eight, tlE, xfAlt_A0, ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega
  · simp only [eight, tlE, hdE, xfAlt_A0, ne_eq, Sum.inl.injEq, Fin.ext_iff, h1]
    omega

/-- `β₁` read along `A_i`. -/
theorem cplc_b1_eq_between (P : Pattern (eight hm hn)) (hK1 : CondK1 P) (i : Fin m)
    (hi : 2 ≤ i.val) (hi3 : i.val + 3 ≤ m) :
    xfc_b1 hm hn P =
      between P (.inl i)
        (legEnd P (.inl i) (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (cplc_Al hm n) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_A0 hm n))) := by
  have hi0 : i.val ≠ 0 := by omega
  have hi' := cplc_nxt_ne (show i.val + 2 ≤ m by omega)
  have e : xfc_b1 hm hn P = P.rot ((eight hm hn).tl (xfAlt_A0 hm n)) (cplc_Al hm n)
      (xfAlt_B m hn (n - 1)) (xfAlt_A0 hm n) := by
    rw [xfAlt_B_eq (by omega)]
    rfl
  rw [e, cplc_rot_eq_between P hK1 (cplc_off_hub hi hi3) cplc_inc_Al cplc_inc_Bl cplc_inc_A0
    ?hab ?hbc ?hac (cplc_indep_Al hi hi3) (cplc_indep_Bl hi0 hi')
    (cplc_indep_A0 hi (by omega))]
  case hab => simp [xfAlt_B, cplc_Al]
  case hbc => simp [xfAlt_B, xfAlt_A0]
  case hac =>
    simp only [cplc_Al, xfAlt_A0, ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega

/-- `β₂` read along `A_i`. -/
theorem cplc_b2_eq_between (P : Pattern (eight hm hn)) (hK1 : CondK1 P) (i : Fin m)
    (hi : 2 ≤ i.val) (hi3 : i.val + 3 ≤ m) :
    xfc_b2 hm hn P =
      between P (.inl i)
        (legEnd P (.inl i) (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (cplc_Al hm n) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_A0 hm n))) := by
  have hi0 : i.val ≠ 0 := by omega
  have hi' := cplc_nxt_ne (show i.val + 2 ≤ m by omega)
  have e : xfc_b2 hm hn P = P.rot ((eight hm hn).tl (xfAlt_A0 hm n)) (cplc_Al hm n)
      (xfAlt_B m hn 0) (xfAlt_A0 hm n) := by
    rw [xfAlt_B_eq (by omega)]
    rfl
  rw [e, cplc_rot_eq_between P hK1 (cplc_off_hub hi hi3) cplc_inc_Al cplc_inc_B0 cplc_inc_A0
    ?hab ?hbc ?hac (cplc_indep_Al hi hi3) (xfAlt_indep_B0 hi0 hi')
    (cplc_indep_A0 hi (by omega))]
  case hab => simp [xfAlt_B, cplc_Al]
  case hbc => simp [xfAlt_B, xfAlt_A0]
  case hac =>
    simp only [cplc_Al, xfAlt_A0, ne_eq, Sum.inl.injEq, Fin.ext_iff]
    omega

/-- **The cross form of the touching rotation.** Under (K1) and `ρ₀`, for `2 ≤ i ≤ m - 3`: neither hub
 end of `B` lies on the arc from `E(A_{m-1}, a₀)` to `E(A₀, a₀)` along `A_i`. -/
theorem cplc_rho0X (P : Pattern (eight hm hn)) (hK1 : CondK1 P) (hρ : xfc_rho0 hm hn P)
    (i : Fin m) (hi : 2 ≤ i.val) (hi3 : i.val + 3 ≤ m) :
    between P (.inl i)
        (legEnd P (.inl i) (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (cplc_Al hm n) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_A0 hm n))) = false ∧
      between P (.inl i)
        (legEnd P (.inl i) (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (cplc_Al hm n) ((eight hm hn).tl (xfAlt_A0 hm n)))
        (legEnd P (.inl i) (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_A0 hm n))) = false :=
  ⟨(cplc_b1_eq_between P hK1 i hi hi3).symm.trans hρ.1,
    (cplc_b2_eq_between P hK1 i hi hi3).symm.trans hρ.2⟩

end Eight

end ConwayThrackle.Gen.EightHub
