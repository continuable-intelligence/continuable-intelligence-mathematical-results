import ConwayThrackle.GenTwoReg

set_option autoImplicit false

/-!
# The cross-last law of (K2)

Let `r` be an edge and `z ≠ w` vertices, with an edge `e₁` into `z` and an edge `e₂` out of `z`, an
edge `f₁` into `w` and an edge `f₂` out of `w`, all four independent of `r`, all four with the same
sign against `r`, and on each of the four edges every crossing with another of the four comes before
the crossing with `r` ("`r` is crossed last"). Then on the left-hand side of (K2) at `(r; z, w)` the
legs attached to the heads meet nothing and the legs attached to the tails meet everything, so the
left-hand side is the single sign `sgn(e₂, f₂)` (or `0` when `e₂, f₂` touch), while the right-hand
side reads two comparisons in the order `<ᵣ` (`cross_last_law`, `cross_last_law_neg`):

* `sgn(eᵢ, r) = +1`: `[e₂ ∥ f₂] sgn(e₂, f₂) = [f₁ <ᵣ e₁] - [f₂ <ᵣ e₂]`;
* `sgn(eᵢ, r) = -1`: `[e₂ ∥ f₂] sgn(e₂, f₂) = [e₁ <ᵣ f₁] - [e₂ <ᵣ f₂]`.

So an order along `r` that compares the in-edges as it compares the out-edges forces a touching pair
`e₂, f₂` (`not_condK2_of_cross_last`, `not_condK2_of_cross_last_neg`).
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Law

variable (P : Pattern G) {r e₁ e₂ f₁ f₂ : E} {z w : V}

omit [DecidableEq V] [DecidableEq E] in
theorem off_of_head_indep (h : G.hd e₁ = z) (hi : G.Indep e₁ r) : Off G r z :=
  ⟨fun h' => hi.2.2.2.1 (h.trans h'), fun h' => hi.2.2.2.2 (h.trans h')⟩

omit [DecidableEq V] [DecidableEq E] in
theorem ne_of_head_tail (h₁ : G.hd e₁ = z) (h₂ : G.tl e₂ = z) : e₁ ≠ e₂ := by
  rintro rfl
  exact G.tl_ne_hd e₁ (h₂.trans h₁.symm)

omit [DecidableEq V] [DecidableEq E] in
/-- The leg of `e` attached to its head meets no edge crossed before `r`. -/
theorem not_meetsLeg_head {e f : E} (he : G.hd e = z) (hi : G.Indep e r)
    (hlast : G.Indep e f → P.lt e f r = true) : ¬ (G.Indep e f ∧ MeetsLeg P r e z f) := by
  rintro ⟨hef, hm | ⟨hm, -⟩ | ⟨-, hm⟩⟩
  · exact hm hi
  · exact G.tl_ne_hd e (hm.symm.trans he.symm)
  · rw [lt_asymm P (hlast hef)] at hm
    exact Bool.false_ne_true hm

/-- The four leg ends: an independent edge with `sgn(e, r) = s` ends on the left side at its tail
when `s = +1`, and on the right side when `s = -1`. -/
theorem legEnd_tail {e : E} (he : G.tl e = z) (hi : G.Indep e r) :
    legEnd P r e z = if P.sgn e r = 1 then .left e else .right e := by
  unfold legEnd
  rw [if_pos hi]
  by_cases hs : P.sgn e r = 1 <;> simp [hs, he]

theorem legEnd_head {e : E} (he : G.hd e = z) (hi : G.Indep e r) :
    legEnd P r e z = if P.sgn e r = 1 then .right e else .left e := by
  unfold legEnd
  rw [if_pos hi]
  have hz : z ≠ G.tl e := fun h => G.tl_ne_hd e (h.symm.trans he.symm)
  by_cases hs : P.sgn e r = 1 <;> simp [hs, hz]

/-- The left-hand side of (K2) at `(r; z, w)` when `r` is crossed last on the four edges. -/
theorem lhs_cross_last (he₁ : G.hd e₁ = z) (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w)
    (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r) (if₁ : G.Indep f₁ r)
    (last : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e g r = true) :
    term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
        + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
        + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
        + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
      = if G.Indep e₂ f₂ then P.sgn e₂ f₂ else 0 := by
  have t11 : term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w) = 0 := by
    unfold term
    rw [if_neg]
    rintro ⟨hi, hm, -⟩
    exact not_meetsLeg_head P he₁ ie₁ (last e₁ f₁ (by simp) (by simp)) ⟨hi, hm⟩
  have t12 : term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w) = 0 := by
    unfold term
    rw [if_neg]
    rintro ⟨hi, hm, -⟩
    exact not_meetsLeg_head P he₁ ie₁ (last e₁ f₂ (by simp) (by simp)) ⟨hi, hm⟩
  have t21 : term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w) = 0 := by
    unfold term
    rw [if_neg]
    rintro ⟨hi, -, hm⟩
    exact not_meetsLeg_head P hf₁ if₁ (last f₁ e₂ (by simp) (by simp))
      ⟨indep_comm.mp hi, hm⟩
  have t22 : term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w) =
      if G.Indep e₂ f₂ then P.sgn e₂ f₂ else 0 := by
    have o1 : epsOut G e₂ z = 1 := by unfold epsOut; rw [if_pos he₂]
    have o2 : epsOut G f₂ w = 1 := by unfold epsOut; rw [if_pos hf₂]
    unfold term
    rw [o1, o2, one_mul, one_mul]
    by_cases hi : G.Indep e₂ f₂
    · rw [if_pos hi, if_pos ⟨hi, Or.inr (Or.inl ⟨he₂.symm, last e₂ f₂ (by simp) (by simp) hi⟩),
        Or.inr (Or.inl ⟨hf₂.symm, last f₂ e₂ (by simp) (by simp) (indep_comm.mp hi)⟩)⟩]
    · rw [if_neg hi, if_neg (fun h => hi h.1)]
  rw [t11, t12, t21, t22, zero_add, zero_add, zero_add]

/-- **Cross-last law, sign `+1`.** If `r` is crossed last on the four edges and
`sgn(e, r) = +1` for all four, (K2) at `(r; z, w)` reads
`[e₂ ∥ f₂] sgn(e₂, f₂) = [f₁ <ᵣ e₁] - [f₂ <ᵣ e₂]`. -/
theorem cross_last_law (hK : CondK2 P) (hzw : z ≠ w) (he₁ : G.hd e₁ = z)
    (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r)
    (ie₂ : G.Indep e₂ r) (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se₁ : P.sgn e₁ r = 1)
    (se₂ : P.sgn e₂ r = 1) (sf₁ : P.sgn f₁ r = 1) (sf₂ : P.sgn f₂ r = 1)
    (last : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e g r = true) :
    (if G.Indep e₂ f₂ then P.sgn e₂ f₂ else 0) =
      (if P.lt r f₁ e₁ = true then 1 else 0) - (if P.lt r f₂ e₂ = true then 1 else 0) := by
  have hz := off_of_head_indep he₁ ie₁
  have hw := off_of_head_indep hf₁ if₁
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ (ne_of_head_tail he₁ he₂)
    (Or.inr he₁.symm) (Or.inl he₂.symm) (ne_of_head_tail hf₁ hf₂) (Or.inr hf₁.symm)
    (Or.inl hf₂.symm)
  rw [lhs_cross_last P he₁ he₂ hf₁ hf₂ ie₁ if₁ last, legEnd_head P he₁ ie₁,
    legEnd_tail P he₂ ie₂, legEnd_head P hf₁ if₁, legEnd_tail P hf₂ if₂] at k
  rw [k]
  simp [se₁, se₂, sf₁, sf₂, between, prec, block]

/-- **Cross-last law, sign `-1`.** If `r` is crossed last on the four edges and
`sgn(e, r) = -1` for all four, (K2) at `(r; z, w)` reads
`[e₂ ∥ f₂] sgn(e₂, f₂) = [e₁ <ᵣ f₁] - [e₂ <ᵣ f₂]`. -/
theorem cross_last_law_neg (hK : CondK2 P) (hzw : z ≠ w) (he₁ : G.hd e₁ = z)
    (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r)
    (ie₂ : G.Indep e₂ r) (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se₁ : P.sgn e₁ r = -1)
    (se₂ : P.sgn e₂ r = -1) (sf₁ : P.sgn f₁ r = -1) (sf₂ : P.sgn f₂ r = -1)
    (last : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e g r = true) :
    (if G.Indep e₂ f₂ then P.sgn e₂ f₂ else 0) =
      (if P.lt r e₁ f₁ = true then 1 else 0) - (if P.lt r e₂ f₂ = true then 1 else 0) := by
  have hz := off_of_head_indep he₁ ie₁
  have hw := off_of_head_indep hf₁ if₁
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ (ne_of_head_tail he₁ he₂)
    (Or.inr he₁.symm) (Or.inl he₂.symm) (ne_of_head_tail hf₁ hf₂) (Or.inr hf₁.symm)
    (Or.inl hf₂.symm)
  rw [lhs_cross_last P he₁ he₂ hf₁ hf₂ ie₁ if₁ last, legEnd_head P he₁ ie₁,
    legEnd_tail P he₂ ie₂, legEnd_head P hf₁ if₁, legEnd_tail P hf₂ if₂] at k
  rw [k]
  simp [se₁, se₂, sf₁, sf₂, between, prec, block]

/-- **Monotone order along `r` refutes (K2), sign `+1`.** Under the hypotheses of `cross_last_law`,
an order along `r` with `f₁ <ᵣ e₁ ↔ f₂ <ᵣ e₂` and independent `e₂, f₂` is impossible. -/
theorem not_condK2_of_cross_last (hzw : z ≠ w) (he₁ : G.hd e₁ = z)
    (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r)
    (ie₂ : G.Indep e₂ r) (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se₁ : P.sgn e₁ r = 1)
    (se₂ : P.sgn e₂ r = 1) (sf₁ : P.sgn f₁ r = 1) (sf₂ : P.sgn f₂ r = 1)
    (last : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e g r = true)
    (hmono : P.lt r f₁ e₁ = P.lt r f₂ e₂) (hind : G.Indep e₂ f₂) : ¬ CondK2 P := by
  intro hK
  have k := cross_last_law P hK hzw he₁ he₂ hf₁ hf₂ ie₁ ie₂ if₁ if₂ se₁ se₂ sf₁ sf₂ last
  rw [if_pos hind, hmono, sub_self] at k
  rcases P.sgn_unit e₂ f₂ hind with h | h <;> rw [h] at k <;> norm_num at k

/-- **Monotone order along `r` refutes (K2), sign `-1`.** -/
theorem not_condK2_of_cross_last_neg (hzw : z ≠ w) (he₁ : G.hd e₁ = z)
    (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r)
    (ie₂ : G.Indep e₂ r) (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se₁ : P.sgn e₁ r = -1)
    (se₂ : P.sgn e₂ r = -1) (sf₁ : P.sgn f₁ r = -1) (sf₂ : P.sgn f₂ r = -1)
    (last : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e g r = true)
    (hmono : P.lt r e₁ f₁ = P.lt r e₂ f₂) (hind : G.Indep e₂ f₂) : ¬ CondK2 P := by
  intro hK
  have k := cross_last_law_neg P hK hzw he₁ he₂ hf₁ hf₂ ie₁ ie₂ if₁ if₂ se₁ se₂ sf₁ sf₂ last
  rw [if_pos hind, hmono, sub_self] at k
  rcases P.sgn_unit e₂ f₂ hind with h | h <;> rw [h] at k <;> norm_num at k

end Law

end ConwayThrackle.Gen
