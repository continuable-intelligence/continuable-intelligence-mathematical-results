import ConwayThrackle.EightCpl

set_option autoImplicit false

/-!
# The vertex-chord law: the (K2) family of vertex chords of `B` along the hub cut, and the free bits

* `cplc_Phi`: the place reading value of `ι(k, l)` along `A₀`, `ρ(B_{k+1}, B_l) - ρ(B_k, B_l) -
  ρ(B_{k+1}, B_{l+1}) + ρ(B_k, B_{l+1})`, `ρ = hubR_rho`.
* `cplc_read`: `k2Rhs` of `ι(k, l)` along `A₀` equals `cplc_Phi` (every pattern).
* `cplc_all` (the vertex-chord law): under `CondK2` and `Block P S T`, the self invariant of `ι(k,
  l)` read along any cut `A_i` equals `cplc_Phi P k l`; `cpl_K` is the case `k = 1`.
* `cplc_rho_congr`, `cplc_Phi_congr` (FREE): `cplc_Phi P k l` reads only the sides of the four edges
  and the order of `A₀` between an edge of the left pair and an edge of the right pair.
* `cplc_free`: two patterns with equal sides of `B₁, ..., B_{n-2}` along `A₀` and equal order of
  `A₀` on every pair of these edges other than `{B₁, B₂}` and `{B_{n-3}, B_{n-2}}` have equal
  `cplc_Phi` at every `ι(k, l)`: no equation of the vertex-chord law reads these two bits.

Laws in every size `m ≥ 3`, `n`; no hypothesis on `ρ₀`, (c) or the span of the cross per-vertex
family.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

section Congr

variable {V E : Type} [DecidableEq V] {G : DGraph V E}

/-- **One reading is local.** `hubR_rho P r z w e f` reads only the sides of `e`, `f` against
`r` and the order of `r` between `e` and `f`. -/
theorem cplc_rho_congr (P P' : Pattern G) (r : E) (z w : V) {e f : E}
    (he : P.sgn e r = P'.sgn e r) (hf : P.sgn f r = P'.sgn f r)
    (h₁ : P.lt r f e = P'.lt r f e) (h₂ : P.lt r e f = P'.lt r e f) :
    hubR_rho P r z w e f = hubR_rho P' r z w e f := by
  have hL₁ : hubR_Left P r e z ↔ hubR_Left P' r e z := by
    unfold hubR_Left
    rw [he]
  have hL₂ : hubR_Left P r f w ↔ hubR_Left P' r f w := by
    unfold hubR_Left
    rw [hf]
  unfold hubR_rho
  by_cases a : hubR_Left P' r e z <;> by_cases b : hubR_Left P' r f w <;>
    simp [a, b, hL₁, hL₂, h₁, h₂]

end Congr

section Eight

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- `Φ(k, l)`: the place reading value of `ι(k, l)` along `A₀`. -/
def cplc_Phi (P : Pattern (eight hm hn)) (k l : ℕ) : ℤ :=
  hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn (k + 1)))
      ((eight hm hn).tl (xfAlt_B m hn (l + 1))) (xfAlt_B m hn (k + 1)) (xfAlt_B m hn l)
    - hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn (k + 1)))
      ((eight hm hn).tl (xfAlt_B m hn (l + 1))) (xfAlt_B m hn k) (xfAlt_B m hn l)
    - hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn (k + 1)))
      ((eight hm hn).tl (xfAlt_B m hn (l + 1))) (xfAlt_B m hn (k + 1)) (xfAlt_B m hn (l + 1))
    + hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn (k + 1)))
      ((eight hm hn).tl (xfAlt_B m hn (l + 1))) (xfAlt_B m hn k) (xfAlt_B m hn (l + 1))

/-- The self invariant of `ι(k, l)` read along the cut `A_i`. -/
def cplc_I (P : Pattern (eight hm hn)) (i : Fin m) (k l : ℕ) : ℤ :=
  selfInv P (.inl i) ((eight hm hn).tl (xfAlt_B m hn (k + 1)))
    ((eight hm hn).tl (xfAlt_B m hn (l + 1))) (xfAlt_B m hn k) (xfAlt_B m hn (k + 1))
    (xfAlt_B m hn l) (xfAlt_B m hn (l + 1))

/-- **The place reading at `ι(k, l)`.** For `1 ≤ k`, `k + 2 ≤ l`, `l + 3 ≤ n`, every pattern. -/
theorem cplc_read (P : Pattern (eight hm hn)) {k l : ℕ} (hk : 1 ≤ k) (hkl : k + 2 ≤ l)
    (hl : l + 3 ≤ n) :
    k2Rhs P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn (k + 1)))
      ((eight hm hn).tl (xfAlt_B m hn (l + 1))) (xfAlt_B m hn k) (xfAlt_B m hn (k + 1))
      (xfAlt_B m hn l) (xfAlt_B m hn (l + 1)) = cplc_Phi P k l :=
  piR_read P _ (piR_indep_A0 (by omega) (by omega)) (piR_indep_A0 (by omega) (by omega))
    (piR_indep_A0 (by omega) (by omega)) (piR_indep_A0 (by omega) (by omega))
    (piR_B_ne (by omega) (by omega) (by omega)) (piR_B_ne (by omega) (by omega) (by omega))
    (piR_B_ne (by omega) (by omega) (by omega)) (piR_B_ne (by omega) (by omega) (by omega))
    (piR_B_ne (by omega) (by omega) (by omega))

/-- **The vertex-chord law.** Under `CondK2` and `Block P S T` (`S` the edges of `B`, `T` the edges of
 `A`), for `1 ≤ k`, `k + 2 ≤ l`, `l + 3 ≤ n`: the self invariant of `ι(k, l)` along any cut `A_i`
 equals `Φ(k, l)`, the reading of the vertex chords at `b_{k+1}` and `b_{l+1}` along `A₀`. -/
theorem cplc_all (P : Pattern (eight hm hn)) {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P)
    (hB : Block P S T) (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) (i : Fin m) {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k + 2 ≤ l) (hl : l + 3 ≤ n) : cplc_I P i k l = cplc_Phi P k l := by
  have ik := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < k by omega) (show k + 1 < n by omega)
  have ik' := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < k + 1 by omega)
    (show k + 1 + 1 < n by omega)
  have il := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < l by omega) (show l + 1 < n by omega)
  have il' := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < l + 1 by omega)
    (show l + 1 + 1 < n by omega)
  have hzw : (eight hm hn).tl (xfAlt_B m hn (k + 1)) ≠
      (eight hm hn).tl (xfAlt_B m hn (l + 1)) := by
    rw [xfAlt_tl_B (by omega) (by omega), xfAlt_tl_B (by omega) (by omega)]
    simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
    omega
  rw [← cplc_read P hk hkl hl, ← selfInv_eq_rhs P hK hzw ⟨ik'.2.1, ik'.2.2.1⟩
    ⟨il'.2.1, il'.2.2.1⟩ (piR_B_ne (by omega) (by omega) (by omega))
    (Or.inr (cpl_hd_tl (by omega)).symm) (Or.inl rfl) (piR_B_ne (by omega) (by omega) (by omega))
    (Or.inr (cpl_hd_tl (by omega)).symm) (Or.inl rfl)]
  unfold cplc_I
  exact selfInv_cut_free P hB (hT i) (hT _) (hS _) (hS _) (hS _) (hS _)
    (xfAlt_indep_B (by omega) (by omega) i) ik (xfAlt_indep_B (by omega) (by omega) i) ik'
    (xfAlt_indep_B (by omega) (by omega) i) il (xfAlt_indep_B (by omega) (by omega) i) il'

/-- **FREE, local form.** `Φ(k, l)` reads only the sides of `B_k, B_{k+1}, B_l, B_{l+1}` against
`A₀` and the order of `A₀` between an edge of `{B_k, B_{k+1}}` and an edge of
`{B_l, B_{l+1}}`. -/
theorem cplc_Phi_congr (P P' : Pattern (eight hm hn)) (k l : ℕ)
    (hs : ∀ a, (a = k ∨ a = k + 1 ∨ a = l ∨ a = l + 1) →
      P.sgn (xfAlt_B m hn a) (xfAlt_A0 hm n) = P'.sgn (xfAlt_B m hn a) (xfAlt_A0 hm n))
    (ho : ∀ a b, (a = k ∨ a = k + 1) → (b = l ∨ b = l + 1) →
      P.lt (xfAlt_A0 hm n) (xfAlt_B m hn a) (xfAlt_B m hn b) =
          P'.lt (xfAlt_A0 hm n) (xfAlt_B m hn a) (xfAlt_B m hn b) ∧
        P.lt (xfAlt_A0 hm n) (xfAlt_B m hn b) (xfAlt_B m hn a) =
          P'.lt (xfAlt_A0 hm n) (xfAlt_B m hn b) (xfAlt_B m hn a)) :
    cplc_Phi P k l = cplc_Phi P' k l := by
  have r : ∀ a b, (a = k ∨ a = k + 1) → (b = l ∨ b = l + 1) → ∀ z w,
      hubR_rho P (xfAlt_A0 hm n) z w (xfAlt_B m hn a) (xfAlt_B m hn b) =
        hubR_rho P' (xfAlt_A0 hm n) z w (xfAlt_B m hn a) (xfAlt_B m hn b) := by
    intro a b ha hb z w
    have hab := ho a b ha hb
    exact cplc_rho_congr P P' _ z w (hs a (by omega)) (hs b (by omega)) hab.2 hab.1
  unfold cplc_Phi
  rw [r (k + 1) l (by omega) (by omega), r k l (by omega) (by omega),
    r (k + 1) (l + 1) (by omega) (by omega), r k (l + 1) (by omega) (by omega)]

/-- **Free bits.** If two patterns on the eight have equal sides of `B₁, ..., B_{n-2}` against `A₀` and
 equal order of `A₀` on every pair of these edges except `{B₁, B₂}` and `{B_{n-3}, B_{n-2}}`, then
 every vertex-chord law reading `Φ(k, l)` (`1 ≤ k`, `k + 2 ≤ l`, `l + 3 ≤ n`) is the same for
 both: the bits `[B₁ <_{A₀} B₂]` and `[B_{n-3} <_{A₀} B_{n-2}]` are read by no equation of the vertex-chord law. -/
theorem cplc_free (P P' : Pattern (eight hm hn))
    (hs : ∀ a, 1 ≤ a → a + 2 ≤ n →
      P.sgn (xfAlt_B m hn a) (xfAlt_A0 hm n) = P'.sgn (xfAlt_B m hn a) (xfAlt_A0 hm n))
    (ho : ∀ a b, 1 ≤ a → a + 2 ≤ n → 1 ≤ b → b + 2 ≤ n →
      ¬ (min a b = 1 ∧ max a b = 2) → ¬ (min a b + 3 = n ∧ max a b + 2 = n) →
      P.lt (xfAlt_A0 hm n) (xfAlt_B m hn a) (xfAlt_B m hn b) =
        P'.lt (xfAlt_A0 hm n) (xfAlt_B m hn a) (xfAlt_B m hn b))
    {k l : ℕ} (hk : 1 ≤ k) (hkl : k + 2 ≤ l) (hl : l + 3 ≤ n) :
    cplc_Phi P k l = cplc_Phi P' k l := by
  apply cplc_Phi_congr
  · intro a ha
    exact hs a (by omega) (by omega)
  · intro a b ha hb
    refine ⟨ho a b (by omega) (by omega) (by omega) (by omega) ?_ ?_,
      ho b a (by omega) (by omega) (by omega) (by omega) ?_ ?_⟩ <;> omega

end Eight

end ConwayThrackle.Gen.EightHub
