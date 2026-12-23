import ConwayThrackle.EightCplCMirror

set_option autoImplicit false

/-!
# The double-corner law: the double-corner instance at the hub, the first (K2) equation reading the hub rotation

* `cplc_term_sub_F`, `cplc_term_sub_2`: one term at the hub cut when the second edge, or both edges,
  share an end with the cut (the mirrors of `term_hub_sub`).
* `cplc_hub_cf2` (the double hub correction): under (K2) on `Block P S T`, with `e₁` and `f₂`
  adjacent to the hub cut `r₀` and `e₂, f₁` independent of it, `k2Rhs P r₀ = selfInv P r + H₁ + H₂ +
  H₁₂`.
* `cplc_dc_read` (the double-corner reading, every pattern, `n ≥ 5`): `k2Rhs P A₀ ι_DC = ρ(B_{n-2},
  b_{n-1}) - [τ]`, `ρ = xfAlt_rho`, `τ = rot(a₀; A₀, B_{n-1}, B₀)` (`cplc_tau`).
* `cplc_dc` (the double-corner law): under `CondK2` and `Block P S T`, interior `A_i`: `ρ(B_{n-2},
  b_{n-1}) - [τ] = cplc_IDC P i` (self data of `B` and three hub terms along `A_i`): the hub twist
  `τ`, which `ρ₀` leaves free, is fixed by the self data of `B` and one bit of the order along `A₀`.

Laws in every size; no hypothesis on `ρ₀`, (c) or the span of the cross per-vertex family.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

section Laws

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}
variable (P : Pattern G) {S T : E → Prop}

/-- The hub term of a pair `(e, f)` with `f` adjacent to the hub cut: along `r` the leg of `e`
meets `f` while the leg of `f` misses `e`. -/
def cplc_hubTermF (P : Pattern G) (r : E) (z w : V) (e f : E) (εe εf : ℤ) : ℤ :=
  if G.Indep e f ∧ MeetsLeg P r e z f ∧ ¬ MeetsLeg P r f w e then εe * εf * P.sgn e f else 0

/-- The hub term of a pair `(e, f)` with both edges adjacent to the hub cut: along `r` the two
legs do not both meet. -/
def cplc_hubTerm2 (P : Pattern G) (r : E) (z w : V) (e f : E) (εe εf : ℤ) : ℤ :=
  if G.Indep e f ∧ ¬ (MeetsLeg P r e z f ∧ MeetsLeg P r f w e) then εe * εf * P.sgn e f else 0

/-- **One term at the hub cut, second edge adjacent.** -/
theorem cplc_term_sub_F (hB : Block P S T) {r₀ r e f : E} {z w : V} (εe εf : ℤ) (se : S e)
    (sf : S f) (tr₀ : T r₀) (tr : T r) (nf₀ : ¬ G.Indep f r₀) (nfr₀ : f ≠ r₀)
    (ifr : G.Indep f r) (ier₀ : G.Indep e r₀) (ier : G.Indep e r) :
    term P r₀ z w e f εe εf - term P r z w e f εe εf = cplc_hubTermF P r z w e f εe εf := by
  unfold term cplc_hubTermF
  by_cases hef : G.Indep e f
  · have hm : MeetsLeg P r₀ f w e := Or.inl nf₀
    have h1 : P.lt e f r₀ = P.lt e f r :=
      block_side' P hB se tr₀ tr sf ier₀ ier hef (fun h => nfr₀ h.symm) (fun h => ifr.1 h.symm)
    have h2 : P.lt e r₀ f = P.lt e r f :=
      block_side P hB se tr₀ tr sf ier₀ ier hef (fun h => nfr₀ h.symm) (fun h => ifr.1 h.symm)
    have hc : MeetsLeg P r₀ e z f ↔ MeetsLeg P r e z f := by
      unfold MeetsLeg
      rw [h1, h2]
      constructor
      · rintro (h | h)
        · exact absurd ier₀ h
        · exact Or.inr h
      · rintro (h | h)
        · exact absurd ier h
        · exact Or.inr h
    by_cases hb : MeetsLeg P r e z f <;> by_cases hd : MeetsLeg P r f w e <;>
      simp [hef, hm, hc, hb, hd]
  · simp [hef]

/-- **One term at the hub cut, both edges adjacent.** -/
theorem cplc_term_sub_2 {r₀ r e f : E} {z w : V} (εe εf : ℤ) (ne₀ : ¬ G.Indep e r₀)
    (nf₀ : ¬ G.Indep f r₀) :
    term P r₀ z w e f εe εf - term P r z w e f εe εf = cplc_hubTerm2 P r z w e f εe εf := by
  have hm₁ : MeetsLeg P r₀ e z f := Or.inl ne₀
  have hm₂ : MeetsLeg P r₀ f w e := Or.inl nf₀
  unfold term cplc_hubTerm2
  by_cases hef : G.Indep e f <;> by_cases hb : MeetsLeg P r e z f <;>
    by_cases hd : MeetsLeg P r f w e <;> simp [hef, hm₁, hm₂, hb, hd]

/-- **The double hub correction.** Under (K2) on `Block P S T`: `e₁` and `f₂` share an end with the
 cut `r₀ ∈ T`, `e₂`, `f₁` are independent of it, and `r ∈ T` is independent of the four edges:
 `k2Rhs P r₀ = I + H₁ + H₂ + H₁₂`. -/
theorem cplc_hub_cf2 (hK : CondK2 P) (hB : Block P S T) {r₀ r e₁ e₂ f₁ f₂ : E} {z w : V}
    (tr₀ : T r₀) (tr : T r) (s₁ : S e₁) (s₂ : S e₂) (t₁ : S f₁) (t₂ : S f₂) (hzw : z ≠ w)
    (hz₀ : Off G r₀ z) (hw₀ : Off G r₀ w) (h12 : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (k12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w)
    (n₁ : ¬ G.Indep e₁ r₀) (ne₁ : e₁ ≠ r₀) (m₂ : ¬ G.Indep f₂ r₀) (nf₂ : f₂ ≠ r₀)
    (i₁ : G.Indep e₁ r) (i₂₀ : G.Indep e₂ r₀) (i₂ : G.Indep e₂ r) (j₁₀ : G.Indep f₁ r₀)
    (j₁ : G.Indep f₁ r) (j₂ : G.Indep f₂ r) :
    k2Rhs P r₀ z w e₁ e₂ f₁ f₂ = selfInv P r z w e₁ e₂ f₁ f₂
      + (hubTerm P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
        + cplc_hubTermF P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
        + cplc_hubTerm2 P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)) := by
  rw [← selfInv_eq_rhs P hK hzw hz₀ hw₀ h12 he₁ he₂ k12 hf₁ hf₂,
    ← term_hub_sub P hB _ _ s₁ t₁ tr₀ tr n₁ ne₁ i₁ j₁₀ j₁,
    ← cplc_term_sub_F P hB _ _ s₂ t₂ tr₀ tr m₂ nf₂ j₂ i₂₀ i₂,
    ← cplc_term_sub_2 P _ _ n₁ m₂]
  unfold selfInv
  rw [term_cut_free P hB _ _ s₂ t₁ tr₀ tr i₂₀ i₂ j₁₀ j₁]
  ring

end Laws

section Eight

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- `[τ]`, `τ = rot(a₀; A₀, B_{n-1}, B₀)`: the order of the two hub edges of `B` in the
rotation at the hub, read from `A₀` (the datum that `ρ₀` leaves free). -/
def cplc_tau (P : Pattern (eight hm hn)) : ℤ :=
  if P.rot ((eight hm hn).tl (xfAlt_A0 hm n)) (xfAlt_A0 hm n) (xfAlt_B m hn (n - 1))
      (xfAlt_B m hn 0) = true then 1 else 0

/-- The right side of the double-corner law along the cut `A_i`: the invariant of `ι_DC` and its three
 hub terms. -/
def cplc_IDC (P : Pattern (eight hm hn)) (i : Fin m) : ℤ :=
  selfInv P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 1)) ((eight hm hn).tl (xfAlt_B m hn (n - 1)))
      (xfAlt_B m hn 0) (xfAlt_B m hn 1) (xfAlt_B m hn (n - 2)) (xfAlt_B m hn (n - 1))
    + (hubTerm P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 1))
        ((eight hm hn).tl (xfAlt_B m hn (n - 1))) (xfAlt_B m hn 0) (xfAlt_B m hn (n - 2))
        (epsIn (eight hm hn) (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_B m hn 1)))
        (epsIn (eight hm hn) (xfAlt_B m hn (n - 2)) ((eight hm hn).tl (xfAlt_B m hn (n - 1))))
      + cplc_hubTermF P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 1))
        ((eight hm hn).tl (xfAlt_B m hn (n - 1))) (xfAlt_B m hn 1) (xfAlt_B m hn (n - 1))
        (epsOut (eight hm hn) (xfAlt_B m hn 1) ((eight hm hn).tl (xfAlt_B m hn 1)))
        (epsOut (eight hm hn) (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_B m hn (n - 1))))
      + cplc_hubTerm2 P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 1))
        ((eight hm hn).tl (xfAlt_B m hn (n - 1))) (xfAlt_B m hn 0) (xfAlt_B m hn (n - 1))
        (epsIn (eight hm hn) (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_B m hn 1)))
        (epsOut (eight hm hn) (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_B m hn (n - 1)))))

/-- **The double-corner reading.** Along `A₀`, for every pattern on the eight with `n ≥ 5`: `k2Rhs P A₀
 ι_DC = ρ(B_{n-2}, b_{n-1}) - [τ]`. -/
theorem cplc_dc_read (P : Pattern (eight hm hn)) (h5 : 5 ≤ n) :
    k2Rhs P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 1))
        ((eight hm hn).tl (xfAlt_B m hn (n - 1))) (xfAlt_B m hn 0) (xfAlt_B m hn 1)
        (xfAlt_B m hn (n - 2)) (xfAlt_B m hn (n - 1)) =
      xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn (n - 1))) (n - 2) - cplc_tau P := by
  have i1 := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < 1 by omega) (show 1 + 1 < n by omega)
  have i2 := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < n - 2 by omega)
    (show n - 2 + 1 < n by omega)
  unfold k2Rhs xfAlt_rho cplc_tau
  rw [hubR_legEnd_cornerX P xfAlt_not_indep_B0 xfAlt_not_inc_B0,
    hubR_legEnd_cornerX P cplc_not_indep_Bl cplc_not_inc_Bl, hubR_legEnd P i1, hubR_legEnd P i2]
  unfold hubR_rho
  by_cases a : hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn 1) ((eight hm hn).tl (xfAlt_B m hn 1)) <;>
    by_cases b : hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn (n - 2))
      ((eight hm hn).tl (xfAlt_B m hn (n - 1))) <;>
    simp [a, b, between, prec, block]

/-- **The double-corner law.** Under `CondK2` and `Block P S T` (`S` the edges of `B`, `T` the edges of
 `A`), `n ≥ 5`, an interior cut `A_i`: `ρ(B_{n-2}, b_{n-1}) - [τ] = cplc_IDC P i`. -/
theorem cplc_dc (P : Pattern (eight hm hn)) {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P)
    (hB : Block P S T) (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) {i : Fin m}
    (hi : i.val ≠ 0) (hi' : (RankParity.nxt i).val ≠ 0) (h5 : 5 ≤ n) :
    xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn (n - 1))) (n - 2) - cplc_tau P =
      cplc_IDC P i := by
  have hz : (eight hm hn).tl (xfAlt_B m hn 1) = .inr ⟨1, by omega⟩ :=
    xfAlt_tl_B (by omega) (by omega)
  have hw : (eight hm hn).tl (xfAlt_B m hn (n - 1)) = .inr ⟨n - 1, by omega⟩ :=
    xfAlt_tl_B (by omega) (by omega)
  rw [← cplc_dc_read P h5]
  unfold cplc_IDC
  refine cplc_hub_cf2 P hK hB (hT _) (hT _) (hS _) (hS _) (hS _) (hS _) ?hzw ?hz₀ ?hw₀ ?h12
    ?he₁ ?he₂ ?k12 ?hf₁ ?hf₂ xfAlt_not_indep_B0 ?ne₁ cplc_not_indep_Bl ?nf₂
    (xfAlt_indep_B0 hi hi') ?i₂₀ (xfAlt_indep_B (by omega) (by omega) i) ?j₁₀
    (xfAlt_indep_B (by omega) (by omega) i) (cplc_indep_Bl hi hi')
  case hzw =>
    rw [hz, hw]
    simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
    omega
  case hz₀ =>
    rw [hz]
    simp [Off, xfAlt_A0, eight, tlE, hdE]
  case hw₀ =>
    rw [hw]
    simp [Off, xfAlt_A0, eight, tlE, hdE]
  case h12 => exact piR_B_ne (by omega) (by omega) (by omega)
  case he₁ => right; exact (cpl_hd_tl (t := 0) (by omega)).symm
  case he₂ => left; rfl
  case k12 => exact piR_B_ne (by omega) (by omega) (by omega)
  case hf₁ => right; exact cplc_tl_Bl
  case hf₂ => left; rfl
  case ne₁ => simp [xfAlt_B, xfAlt_A0]
  case nf₂ => simp [xfAlt_B, xfAlt_A0]
  case i₂₀ => exact xfAlt_indep_B (t := 1) (by omega) (by omega) _
  case j₁₀ => exact xfAlt_indep_B (by omega) (by omega) _

end Eight

end ConwayThrackle.Gen.EightHub
