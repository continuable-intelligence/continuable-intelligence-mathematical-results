import ConwayThrackle.EightCplCHub
import ConwayThrackle.O6TieSym

set_option autoImplicit false

/-!
# The twist law and the double-corner law without the rotation: the hub twist read by (K1), and the double-corner law without the rotation

* `cplc_rot_eq_between` (the rotation-arc law, every graph): under (K1), for a cut `r`, a vertex `z`
  off `r` and three different edges `a, b, c` at `z` independent of `r`, `rot z a b c = [E(b, z) ∈
  (E(a, z), E(c, z))]` along `r`: "true" is (K1), "false" is (K1) for `(c, b, a)` with
  `between_swap`.
* `cplc_tauX`, `cplc_tau_eq` (the twist law): on `Glue.eight hm hn`, for a cut `A_i` with `2 ≤ i ≤ m
  - 2`, `[τ] = [E(B_{n-1}, a₀) ∈ (E(A₀, a₀), E(B₀, a₀))]` along `A_i`, `τ = rot(a₀; A₀, B_{n-1},
  B₀)`.
* `cplc_dc_tau` (the double-corner law without the rotation): under `CondK` and `Block P S T`, `n ≥
  5`, `2 ≤ i ≤ m - 2`: `ρ(B_{n-2}, b_{n-1}) = cplc_IDC P i + cplc_tauX P i`; the hub rotation drops
  out.

Laws in every size; no hypothesis on `ρ₀`, (c) or the span of the cross per-vertex family.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

section Law

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- **The rotation-arc law.** Under (K1): for a cut `r`, a vertex `z` off `r` and three different edges
 `a, b, c` at `z`, all independent of `r`, the rotation bit `rot z a b c` is the arc bit `[E(b, z) ∈
 (E(a, z), E(c, z))]` along `r`. -/
theorem cplc_rot_eq_between (P : Pattern G) (hK1 : CondK1 P) {r a b c : E} {z : V}
    (hz : Off G r z) (ha : G.Incident a z) (hb : G.Incident b z) (hc : G.Incident c z)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) :
    P.rot z a b c = between P r (legEnd P r b z) (legEnd P r a z) (legEnd P r c z) := by
  cases h : P.rot z a b c
  · have h' : P.rot z c b a = true :=
      (P.rot_total z a b c ha hb hc hab hbc hac).resolve_left (by rw [h]; exact Bool.false_ne_true)
    have k := hK1 r z hz.1 hz.2 c b a h'
    rw [O6Tie.between_swap P r (piR_valid P r ib) (piR_valid P r ia) (piR_valid P r ic)
      (piR_ne P r ia ib (Ne.symm hab)) (piR_ne P r ic ib hbc) (piR_ne P r ic ia hac)] at k
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at k
    exact k.symm
  · exact (hK1 r z hz.1 hz.2 a b c h).symm

end Law

section Eight

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- The cross reading of the twist law along `A_i`: `[E(B_{n-1}, a₀) ∈ (E(A₀, a₀), E(B₀, a₀))]`. -/
def cplc_tauX (P : Pattern (eight hm hn)) (i : Fin m) : ℤ :=
  if between P (.inl i)
      (legEnd P (.inl i) (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_A0 hm n)))
      (legEnd P (.inl i) (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_A0 hm n)))
      (legEnd P (.inl i) (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_A0 hm n))) = true then 1
  else 0

theorem cplc_hub_eq : (eight hm hn).tl (xfAlt_A0 hm n) = .inl ⟨0, by omega⟩ := rfl

theorem cplc_nxt_ne {i : Fin m} (hi2 : i.val + 2 ≤ m) : (RankParity.nxt i).val ≠ 0 := by
  simp [RankParity.nxt, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]

theorem cplc_indep_A0 {i : Fin m} (hi : 2 ≤ i.val) (hi2 : i.val + 2 ≤ m) :
    (eight hm hn).Indep (xfAlt_A0 hm n) (.inl i) := by
  have h1 : (RankParity.nxt i).val = i.val + 1 := by
    simp [RankParity.nxt, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]
  have h0 : (RankParity.nxt (⟨0, by omega⟩ : Fin m)).val = 1 := by
    simp [RankParity.nxt, Nat.mod_eq_of_lt (show 1 < m by omega)]
  simp only [Gen.DGraph.Indep, eight, tlE, hdE, xfAlt_A0, ne_eq, Sum.inl.injEq, Fin.ext_iff,
    h1, h0]
  omega

theorem cplc_inc_A0 : (eight hm hn).Incident (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_A0 hm n)) :=
  Or.inl rfl

theorem cplc_inc_B0 :
    (eight hm hn).Incident (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_A0 hm n)) := by
  left
  rw [xfAlt_B_eq (by omega)]
  simp [eight, tlE, vB, xfAlt_A0]

theorem cplc_inc_Bl :
    (eight hm hn).Incident (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_A0 hm n)) := by
  right
  rw [xfAlt_B_eq (by omega)]
  have h : (RankParity.nxt (⟨n - 1, by omega⟩ : Fin n)).val = 0 := by
    simp [RankParity.nxt, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  simp [eight, tlE, hdE, vB, xfAlt_A0, h]

/-- **The twist law.** Under (K1), for `2 ≤ i ≤ m - 2`: `[τ] = cplc_tauX P i`. -/
theorem cplc_tau_eq (P : Pattern (eight hm hn)) (hK1 : CondK1 P) (i : Fin m) (hi : 2 ≤ i.val)
    (hi2 : i.val + 2 ≤ m) : cplc_tau P = cplc_tauX P i := by
  have hi0 : i.val ≠ 0 := by omega
  have hi' := cplc_nxt_ne hi2
  unfold cplc_tau cplc_tauX
  rw [cplc_rot_eq_between P hK1 ?hz cplc_inc_A0 cplc_inc_Bl cplc_inc_B0 ?hab ?hbc ?hac
    (cplc_indep_A0 hi hi2) (cplc_indep_Bl hi0 hi') (xfAlt_indep_B0 hi0 hi')]
  case hz =>
    refine ⟨?_, ?_⟩
    · simp [eight, tlE, xfAlt_A0, Fin.ext_iff]
      omega
    · simp only [eight, tlE, hdE, xfAlt_A0, ne_eq, Sum.inl.injEq, Fin.ext_iff]
      exact fun h => hi' h.symm
  case hab => simp [xfAlt_B, xfAlt_A0]
  case hbc => exact piR_B_ne (by omega) (by omega) (by omega)
  case hac => simp [xfAlt_B, xfAlt_A0]

/-- **The double-corner law without the rotation.** Under `CondK` and `Block P S T` (`S` the edges of
 `B`, `T` the edges of `A`), `n ≥ 5`, `2 ≤ i ≤ m - 2`: `ρ(B_{n-2}, b_{n-1}) = cplc_IDC P i +
 cplc_tauX P i`. -/
theorem cplc_dc_tau (P : Pattern (eight hm hn)) {S T : Fin m ⊕ Fin n → Prop} (hK : CondK P)
    (hB : Block P S T) (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) (i : Fin m)
    (hi : 2 ≤ i.val) (hi2 : i.val + 2 ≤ m) (h5 : 5 ≤ n) :
    xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn (n - 1))) (n - 2) =
      cplc_IDC P i + cplc_tauX P i := by
  have h := cplc_dc P hK.2 hB hS hT (i := i) (by omega) (cplc_nxt_ne hi2) h5
  rw [cplc_tau_eq P hK.1 i hi hi2] at h
  linarith

end Eight

end ConwayThrackle.Gen.EightHub
