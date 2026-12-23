import ConwayThrackle.GenPathLast

set_option autoImplicit false

/-!
# Regime laws of (K2): an edge against an independent cycle

Cut along an edge `r`. For a vertex `z` with an edge `e₁` into `z` and an edge `e₂` out of `z`, both
independent of `r`, the *chord* at `z` is the head leg of `e₁` followed by the tail leg of `e₂`; its
ends are `E(e₁, z)` and `E(e₂, z)`. With `sᵢ = sgn(eᵢ, r)`, the chord is a *left chord* when `(s₁,
s₂) = (-1, +1)` (both ends on the left side of `r`) and a *right chord* when `(+1, -1)`.

* `rhs_opposite`: for a left chord at `z` and a right chord at `w` (or the other way round), the
  right-hand side of (K2) at `(r; z, w)` is `0`: the two ends at `w` lie on the other side, so both
  are inside or both outside the arc between the two ends at `z`.
* `not_condK2_of_opposite_last`: if moreover `r` is crossed last on the four edges, the left-hand
  side is `sgn(e₂, f₂) = ±1` (`Gen.lhs_cross_last`), so (K2) fails.
* `lhs_cross_first`, `cross_first_law`, `cross_first_law_neg`, `not_condK2_of_opposite_first`,
  `not_condK2_of_path_first`: the mirror statements when `r` is crossed first; the left-hand side is
  then `[e₁ ∥ f₁] sgn(e₁, f₁)`.
* `word_law`: a cyclic word of signs `±1` of length `n ≥ 5` has four consecutive equal letters, or a
  change `(-1, +1)` at `j` and a change `(+1, -1)` at `l` with the edges `nxt j`, `nxt l` at cyclic
  distance at least `2` (`FarIdx`). Proof by a law, not by words: from any change, four consecutive
  letters without a run force the next change one step further and of the other type; three steps
  give two changes of opposite type at distance `3`.
* `last_regime_false`, `first_regime_false`: for every pattern with (K2), every edge `r` and every
  consistently directed cycle `B` of length `n ≥ 5` whose edges are all independent of `r`, it is
  false that on every edge of `B` the crossing with `r` comes after all its crossings with other
  edges of `B`, and false that it comes before all of them, whatever the signs and the orders.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt nxt_val nxt_inj)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Chord

variable (P : Pattern G) {r e₁ e₂ f₁ f₂ : E} {z w : V}

/-- **Opposite chords.** A left chord at `z` and a right chord at `w` (or the other way round):
the right-hand side of (K2) at `(r; z, w)` vanishes. -/
theorem rhs_opposite (he₁ : G.hd e₁ = z) (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w)
    (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r) (ie₂ : G.Indep e₂ r) (if₁ : G.Indep f₁ r)
    (if₂ : G.Indep f₂ r) (se : P.sgn e₁ r = -P.sgn e₂ r) (sf : P.sgn f₁ r = -P.sgn f₂ r)
    (sef : P.sgn e₂ r = -P.sgn f₂ r) :
    ((if between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0 : ℤ)
      - (if between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0))
      = 0 := by
  rw [legEnd_head P he₁ ie₁, legEnd_tail P he₂ ie₂, legEnd_head P hf₁ if₁,
    legEnd_tail P hf₂ if₂]
  rcases P.sgn_unit e₂ r ie₂ with h | h
  · have h2 : P.sgn f₂ r = -1 := by linarith
    have h1 : P.sgn e₁ r = -1 := by rw [se, h]
    have h3 : P.sgn f₁ r = 1 := by rw [sf, h2]; norm_num
    cases hc : P.lt r e₁ e₂ <;> simp [h, h1, h2, h3, between, prec, block, hc]
  · have h2 : P.sgn f₂ r = 1 := by linarith
    have h1 : P.sgn e₁ r = 1 := by rw [se, h]; norm_num
    have h3 : P.sgn f₁ r = -1 := by rw [sf, h2]
    cases hc : P.lt r e₂ e₁ <;> simp [h, h1, h2, h3, between, prec, block, hc]

theorem not_condK2_of_opposite_last (hzw : z ≠ w) (he₁ : G.hd e₁ = z) (he₂ : G.tl e₂ = z)
    (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r) (ie₂ : G.Indep e₂ r)
    (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se : P.sgn e₁ r = -P.sgn e₂ r)
    (sf : P.sgn f₁ r = -P.sgn f₂ r) (sef : P.sgn e₂ r = -P.sgn f₂ r)
    (last : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e g r = true)
    (hind : G.Indep e₂ f₂) : ¬ CondK2 P := by
  intro hK
  have hz := off_of_head_indep he₁ ie₁
  have hw := off_of_head_indep hf₁ if₁
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ (ne_of_head_tail he₁ he₂)
    (Or.inr he₁.symm) (Or.inl he₂.symm) (ne_of_head_tail hf₁ hf₂) (Or.inr hf₁.symm)
    (Or.inl hf₂.symm)
  rw [lhs_cross_last P he₁ he₂ hf₁ hf₂ ie₁ if₁ last,
    rhs_opposite P he₁ he₂ hf₁ hf₂ ie₁ ie₂ if₁ if₂ se sf sef, if_pos hind] at k
  rcases P.sgn_unit e₂ f₂ hind with h | h <;> rw [h] at k <;> norm_num at k

omit [DecidableEq V] [DecidableEq E] in
/-- The leg of `e` attached to its tail meets no edge crossed after `r`. -/
theorem not_meetsLeg_tail {e f : E} (he : G.tl e = z) (hi : G.Indep e r)
    (hfirst : G.Indep e f → P.lt e r f = true) : ¬ (G.Indep e f ∧ MeetsLeg P r e z f) := by
  rintro ⟨hef, hm | ⟨-, hm⟩ | ⟨hm, -⟩⟩
  · exact hm hi
  · rw [lt_asymm P (hfirst hef)] at hm
    exact Bool.false_ne_true hm
  · exact G.tl_ne_hd e (he.trans hm)

/-- The left-hand side of (K2) at `(r; z, w)` when `r` is crossed first on the four edges. -/
theorem lhs_cross_first (he₁ : G.hd e₁ = z) (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w)
    (hf₂ : G.tl f₂ = w) (ie₂ : G.Indep e₂ r) (if₂ : G.Indep f₂ r)
    (first : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e r g = true) :
    term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
        + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
        + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
        + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
      = if G.Indep e₁ f₁ then P.sgn e₁ f₁ else 0 := by
  have t11 : term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w) =
      if G.Indep e₁ f₁ then P.sgn e₁ f₁ else 0 := by
    have o1 : epsIn G e₁ z = 1 := by unfold epsIn; rw [if_pos he₁]
    have o2 : epsIn G f₁ w = 1 := by unfold epsIn; rw [if_pos hf₁]
    unfold term
    rw [o1, o2, one_mul, one_mul]
    by_cases hi : G.Indep e₁ f₁
    · rw [if_pos hi, if_pos ⟨hi, Or.inr (Or.inr ⟨he₁.symm, first e₁ f₁ (by simp) (by simp) hi⟩),
        Or.inr (Or.inr ⟨hf₁.symm, first f₁ e₁ (by simp) (by simp) (indep_comm.mp hi)⟩)⟩]
    · rw [if_neg hi, if_neg (fun h => hi h.1)]
  have t12 : term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w) = 0 := by
    unfold term
    rw [if_neg]
    rintro ⟨hi, -, hm⟩
    exact not_meetsLeg_tail P hf₂ if₂ (first f₂ e₁ (by simp) (by simp))
      ⟨indep_comm.mp hi, hm⟩
  have t21 : term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w) = 0 := by
    unfold term
    rw [if_neg]
    rintro ⟨hi, hm, -⟩
    exact not_meetsLeg_tail P he₂ ie₂ (first e₂ f₁ (by simp) (by simp)) ⟨hi, hm⟩
  have t22 : term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w) = 0 := by
    unfold term
    rw [if_neg]
    rintro ⟨hi, hm, -⟩
    exact not_meetsLeg_tail P he₂ ie₂ (first e₂ f₂ (by simp) (by simp)) ⟨hi, hm⟩
  rw [t11, t12, t21, t22, add_zero, add_zero, add_zero]

theorem not_condK2_of_opposite_first (hzw : z ≠ w) (he₁ : G.hd e₁ = z) (he₂ : G.tl e₂ = z)
    (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r) (ie₂ : G.Indep e₂ r)
    (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se : P.sgn e₁ r = -P.sgn e₂ r)
    (sf : P.sgn f₁ r = -P.sgn f₂ r) (sef : P.sgn e₂ r = -P.sgn f₂ r)
    (first : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e r g = true)
    (hind : G.Indep e₁ f₁) : ¬ CondK2 P := by
  intro hK
  have hz := off_of_head_indep he₁ ie₁
  have hw := off_of_head_indep hf₁ if₁
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ (ne_of_head_tail he₁ he₂)
    (Or.inr he₁.symm) (Or.inl he₂.symm) (ne_of_head_tail hf₁ hf₂) (Or.inr hf₁.symm)
    (Or.inl hf₂.symm)
  rw [lhs_cross_first P he₁ he₂ hf₁ hf₂ ie₂ if₂ first,
    rhs_opposite P he₁ he₂ hf₁ hf₂ ie₁ ie₂ if₁ if₂ se sf sef, if_pos hind] at k
  rcases P.sgn_unit e₁ f₁ hind with h | h <;> rw [h] at k <;> norm_num at k

/-- **Cross-first law, sign `+1`.** -/
theorem cross_first_law (hK : CondK2 P) (hzw : z ≠ w) (he₁ : G.hd e₁ = z)
    (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r)
    (ie₂ : G.Indep e₂ r) (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se₁ : P.sgn e₁ r = 1)
    (se₂ : P.sgn e₂ r = 1) (sf₁ : P.sgn f₁ r = 1) (sf₂ : P.sgn f₂ r = 1)
    (first : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e r g = true) :
    (if G.Indep e₁ f₁ then P.sgn e₁ f₁ else 0) =
      (if P.lt r f₁ e₁ = true then 1 else 0) - (if P.lt r f₂ e₂ = true then 1 else 0) := by
  have hz := off_of_head_indep he₁ ie₁
  have hw := off_of_head_indep hf₁ if₁
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ (ne_of_head_tail he₁ he₂)
    (Or.inr he₁.symm) (Or.inl he₂.symm) (ne_of_head_tail hf₁ hf₂) (Or.inr hf₁.symm)
    (Or.inl hf₂.symm)
  rw [lhs_cross_first P he₁ he₂ hf₁ hf₂ ie₂ if₂ first, legEnd_head P he₁ ie₁,
    legEnd_tail P he₂ ie₂, legEnd_head P hf₁ if₁, legEnd_tail P hf₂ if₂] at k
  rw [k]
  simp [se₁, se₂, sf₁, sf₂, between, prec, block]

/-- **Cross-first law, sign `-1`.** -/
theorem cross_first_law_neg (hK : CondK2 P) (hzw : z ≠ w) (he₁ : G.hd e₁ = z)
    (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (ie₁ : G.Indep e₁ r)
    (ie₂ : G.Indep e₂ r) (if₁ : G.Indep f₁ r) (if₂ : G.Indep f₂ r) (se₁ : P.sgn e₁ r = -1)
    (se₂ : P.sgn e₂ r = -1) (sf₁ : P.sgn f₁ r = -1) (sf₂ : P.sgn f₂ r = -1)
    (first : ∀ e g : E, (e = e₁ ∨ e = e₂ ∨ e = f₁ ∨ e = f₂) →
      (g = e₁ ∨ g = e₂ ∨ g = f₁ ∨ g = f₂) → G.Indep e g → P.lt e r g = true) :
    (if G.Indep e₁ f₁ then P.sgn e₁ f₁ else 0) =
      (if P.lt r e₁ f₁ = true then 1 else 0) - (if P.lt r e₂ f₂ = true then 1 else 0) := by
  have hz := off_of_head_indep he₁ ie₁
  have hw := off_of_head_indep hf₁ if₁
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ (ne_of_head_tail he₁ he₂)
    (Or.inr he₁.symm) (Or.inl he₂.symm) (ne_of_head_tail hf₁ hf₂) (Or.inr hf₁.symm)
    (Or.inl hf₂.symm)
  rw [lhs_cross_first P he₁ he₂ hf₁ hf₂ ie₂ if₂ first, legEnd_head P he₁ ie₁,
    legEnd_tail P he₂ ie₂, legEnd_head P hf₁ if₁, legEnd_tail P hf₂ if₂] at k
  rw [k]
  simp [se₁, se₂, sf₁, sf₂, between, prec, block]

end Chord

section PathFirst

variable (P : Pattern G) {r e₀ e₁ e₂ e₃ : E}

/-- **Path-first law, sign `-1`.** -/
theorem not_condK2_of_path_first_neg (h01 : G.hd e₀ = G.tl e₁) (h12 : G.hd e₁ = G.tl e₂)
    (h23 : G.hd e₂ = G.tl e₃) (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r) (i₂ : G.Indep e₂ r)
    (i₃ : G.Indep e₃ r) (s₀ : P.sgn e₀ r = -1) (s₁ : P.sgn e₁ r = -1) (s₂ : P.sgn e₂ r = -1)
    (s₃ : P.sgn e₃ r = -1)
    (first : ∀ e g : E, OnPath e₀ e₁ e₂ e₃ e → OnPath e₀ e₁ e₂ e₃ g → G.Indep e g →
      P.lt e r g = true)
    (h02 : G.Indep e₀ e₂) : ¬ CondK2 P := by
  intro hK
  have p₀ : OnPath e₀ e₁ e₂ e₃ e₀ := Or.inl rfl
  have p₁ : OnPath e₀ e₁ e₂ e₃ e₁ := Or.inr (Or.inl rfl)
  have p₂ : OnPath e₀ e₁ e₂ e₃ e₂ := Or.inr (Or.inr (Or.inl rfl))
  have p₃ : OnPath e₀ e₁ e₂ e₃ e₃ := Or.inr (Or.inr (Or.inr rfl))
  have A := cross_first_law_neg P hK (z := G.hd e₀) (w := G.hd e₁)
    (by rw [h01]; exact G.tl_ne_hd e₁) rfl h01.symm rfl h12.symm i₀ i₁ i₁ i₂ s₀ s₁ s₁ s₂
    (fun e g he hg => first e g (onPath_of_sub p₀ p₁ p₁ p₂ e he) (onPath_of_sub p₀ p₁ p₁ p₂ g hg))
  rw [if_neg (not_indep_of_head_tail h01)] at A
  have B := cross_first_law_neg P hK (z := G.hd e₁) (w := G.hd e₂)
    (by rw [h12]; exact G.tl_ne_hd e₂) rfl h12.symm rfl h23.symm i₁ i₂ i₂ i₃ s₁ s₂ s₂ s₃
    (fun e g he hg => first e g (onPath_of_sub p₁ p₂ p₂ p₃ e he) (onPath_of_sub p₁ p₂ p₂ p₃ g hg))
  rw [if_neg (not_indep_of_head_tail h12)] at B
  have C := cross_first_law_neg P hK (z := G.hd e₀) (w := G.hd e₂)
    h02.2.2.2.2 rfl h01.symm rfl h23.symm i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃
    (fun e g he hg => first e g (onPath_of_sub p₀ p₁ p₂ p₃ e he) (onPath_of_sub p₀ p₁ p₂ p₃ g hg))
  rw [if_pos h02] at C
  have hch := lt_chain P (indep_comm.mp i₀) (indep_comm.mp i₁) (indep_comm.mp i₂)
    (indep_comm.mp i₃) (ne_of_head_tail rfl h01.symm) (ne_of_head_tail rfl h12.symm)
    (ne_of_head_tail rfl h23.symm) (bool_eq_of_ite_sub A) (bool_eq_of_ite_sub B)
  rw [hch, ite_sub_self] at C
  rcases P.sgn_unit e₀ e₂ h02 with h | h <;> rw [h] at C <;> norm_num at C

/-- **Path-first law, sign `+1`.** -/
theorem not_condK2_of_path_first_pos (h01 : G.hd e₀ = G.tl e₁) (h12 : G.hd e₁ = G.tl e₂)
    (h23 : G.hd e₂ = G.tl e₃) (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r) (i₂ : G.Indep e₂ r)
    (i₃ : G.Indep e₃ r) (s₀ : P.sgn e₀ r = 1) (s₁ : P.sgn e₁ r = 1) (s₂ : P.sgn e₂ r = 1)
    (s₃ : P.sgn e₃ r = 1)
    (first : ∀ e g : E, OnPath e₀ e₁ e₂ e₃ e → OnPath e₀ e₁ e₂ e₃ g → G.Indep e g →
      P.lt e r g = true)
    (h02 : G.Indep e₀ e₂) : ¬ CondK2 P := by
  intro hK
  have p₀ : OnPath e₀ e₁ e₂ e₃ e₀ := Or.inl rfl
  have p₁ : OnPath e₀ e₁ e₂ e₃ e₁ := Or.inr (Or.inl rfl)
  have p₂ : OnPath e₀ e₁ e₂ e₃ e₂ := Or.inr (Or.inr (Or.inl rfl))
  have p₃ : OnPath e₀ e₁ e₂ e₃ e₃ := Or.inr (Or.inr (Or.inr rfl))
  have A := cross_first_law P hK (z := G.hd e₀) (w := G.hd e₁)
    (by rw [h01]; exact G.tl_ne_hd e₁) rfl h01.symm rfl h12.symm i₀ i₁ i₁ i₂ s₀ s₁ s₁ s₂
    (fun e g he hg => first e g (onPath_of_sub p₀ p₁ p₁ p₂ e he) (onPath_of_sub p₀ p₁ p₁ p₂ g hg))
  rw [if_neg (not_indep_of_head_tail h01)] at A
  have B := cross_first_law P hK (z := G.hd e₁) (w := G.hd e₂)
    (by rw [h12]; exact G.tl_ne_hd e₂) rfl h12.symm rfl h23.symm i₁ i₂ i₂ i₃ s₁ s₂ s₂ s₃
    (fun e g he hg => first e g (onPath_of_sub p₁ p₂ p₂ p₃ e he) (onPath_of_sub p₁ p₂ p₂ p₃ g hg))
  rw [if_neg (not_indep_of_head_tail h12)] at B
  have C := cross_first_law P hK (z := G.hd e₀) (w := G.hd e₂)
    h02.2.2.2.2 rfl h01.symm rfl h23.symm i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃
    (fun e g he hg => first e g (onPath_of_sub p₀ p₁ p₂ p₃ e he) (onPath_of_sub p₀ p₁ p₂ p₃ g hg))
  rw [if_pos h02] at C
  -- the chain is read backwards: `[e₁ <ᵣ e₀] = [e₂ <ᵣ e₁] = [e₃ <ᵣ e₂]`
  have hch := lt_chain P (indep_comm.mp i₃) (indep_comm.mp i₂) (indep_comm.mp i₁)
    (indep_comm.mp i₀) (ne_of_head_tail rfl h23.symm).symm (ne_of_head_tail rfl h12.symm).symm
    (ne_of_head_tail rfl h01.symm).symm (bool_eq_of_ite_sub B).symm (bool_eq_of_ite_sub A).symm
  rw [← hch, ite_sub_self] at C
  rcases P.sgn_unit e₀ e₂ h02 with h | h <;> rw [h] at C <;> norm_num at C

/-- **Path-first law** (mirror of `not_condK2_of_path_last`). If `r` is crossed first on a
directed path `e₀ → e₁ → e₂ → e₃` with independent `e₀, e₂`, all four independent of `r` and with
one sign `s = ±1` against `r`, then (K2) fails, whatever the order along `r`. -/
theorem not_condK2_of_path_first (s : ℤ) (hs : s = 1 ∨ s = -1) (h01 : G.hd e₀ = G.tl e₁)
    (h12 : G.hd e₁ = G.tl e₂) (h23 : G.hd e₂ = G.tl e₃) (i₀ : G.Indep e₀ r) (i₁ : G.Indep e₁ r)
    (i₂ : G.Indep e₂ r) (i₃ : G.Indep e₃ r) (s₀ : P.sgn e₀ r = s) (s₁ : P.sgn e₁ r = s)
    (s₂ : P.sgn e₂ r = s) (s₃ : P.sgn e₃ r = s)
    (first : ∀ e g : E, OnPath e₀ e₁ e₂ e₃ e → OnPath e₀ e₁ e₂ e₃ g → G.Indep e g →
      P.lt e r g = true)
    (h02 : G.Indep e₀ e₂) : ¬ CondK2 P := by
  rcases hs with rfl | rfl
  · exact not_condK2_of_path_first_pos P h01 h12 h23 i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃ first h02
  · exact not_condK2_of_path_first_neg P h01 h12 h23 i₀ i₁ i₂ i₃ s₀ s₁ s₂ s₃ first h02

end PathFirst

/-! ## Cyclic words of signs -/

section Word

variable {n : ℕ}

/-- The places `m`, `m'` of a cycle are at cyclic distance at least `2`: the edges `a m`, `a m'`
of a cycle are then independent (`indep_of_far`). -/
def FarIdx (m m' : Fin n) : Prop := m ≠ m' ∧ m ≠ nxt m' ∧ nxt m ≠ m'

theorem farIdx_symm {m m' : Fin n} (h : FarIdx m m') : FarIdx m' m :=
  ⟨Ne.symm h.1, Ne.symm h.2.2, Ne.symm h.2.1⟩

theorem farIdx_of_nxt {m m' : Fin n} (h : FarIdx (nxt m) (nxt m')) : FarIdx m m' :=
  ⟨fun e => h.1 (congrArg nxt e), fun e => h.2.1 (congrArg nxt e),
    fun e => h.2.2 (congrArg nxt e)⟩

theorem farIdx_two (hn : 4 ≤ n) (j : Fin n) : FarIdx j (nxt (nxt j)) := by
  have := j.isLt
  have v1 := nxt_val j
  have v2 := nxt_val (nxt j)
  have v3 := nxt_val (nxt (nxt j))
  have v0 := nxt_val (nxt (nxt (nxt j)))
  unfold FarIdx
  simp only [ne_eq, Fin.ext_iff]
  split_ifs at v1 v2 v3 v0 <;> omega

theorem farIdx_three (hn : 5 ≤ n) (j : Fin n) : FarIdx j (nxt (nxt (nxt j))) := by
  have := j.isLt
  have v1 := nxt_val j
  have v2 := nxt_val (nxt j)
  have v3 := nxt_val (nxt (nxt j))
  have v4 := nxt_val (nxt (nxt (nxt j)))
  unfold FarIdx
  simp only [ne_eq, Fin.ext_iff]
  split_ifs at v1 v2 v3 v4 <;> omega

/-- A change of type `t` at `j`: `s j = -t` and `s (nxt j) = t` (type `+1`: a change `(-1, +1)`). -/
def Chg (s : Fin n → ℤ) (t : ℤ) (j : Fin n) : Prop := s j = -t ∧ s (nxt j) = t

/-- Four consecutive equal letters. -/
def Run4 (s : Fin n → ℤ) : Prop :=
  ∃ k, s k = s (nxt k) ∧ s (nxt k) = s (nxt (nxt k)) ∧ s (nxt (nxt k)) = s (nxt (nxt (nxt k)))

/-- **Law of cyclic sign words.** A cyclic word `s` of signs `±1` of length `n ≥ 5` has four
consecutive equal letters, or a change `(-1, +1)` at `j` and a change `(+1, -1)` at `l` with
`nxt j`, `nxt l` at cyclic distance at least `2`. -/
theorem word_law (hn : 5 ≤ n) (s : Fin n → ℤ) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    Run4 s ∨ ∃ j l, Chg s 1 j ∧ Chg s (-1) l ∧ FarIdx (nxt j) (nxt l) := by
  by_contra hc
  obtain ⟨hrun, hfar⟩ := not_or.mp hc
  have far' : ∀ t j l, (t = 1 ∨ t = -1) → Chg s t j → Chg s (-t) l →
      ¬ FarIdx (nxt j) (nxt l) := by
    rintro t j l (rfl | rfl) hj hl hf
    · exact hfar ⟨j, l, hj, hl, hf⟩
    · rw [neg_neg] at hl
      exact hfar ⟨l, j, hl, hj, farIdx_symm hf⟩
  have bin : ∀ t k, (t = 1 ∨ t = -1) → s k ≠ t → s k = -t := by
    rintro t k (rfl | rfl) h <;> rcases hs k with h' | h' <;> omega
  have bin' : ∀ t k, (t = 1 ∨ t = -1) → s k ≠ -t → s k = t := by
    rintro t k (rfl | rfl) h <;> rcases hs k with h' | h' <;> omega
  have step : ∀ t j, (t = 1 ∨ t = -1) → Chg s t j → Chg s (-t) (nxt j) := by
    intro t j ht hj
    refine ⟨by rw [neg_neg]; exact hj.2, ?_⟩
    by_contra h2
    have h2' := bin' t _ ht h2
    by_cases h3 : s (nxt (nxt (nxt j))) = t
    · by_cases h4 : s (nxt (nxt (nxt (nxt j)))) = t
      · exact hrun ⟨nxt j, by rw [hj.2, h2'], by rw [h2', h3], by rw [h3, h4]⟩
      · exact far' t j (nxt (nxt (nxt j))) ht hj ⟨by rw [neg_neg]; exact h3, bin t _ ht h4⟩
          (farIdx_three hn (nxt j))
    · exact far' t j (nxt (nxt j)) ht hj ⟨by rw [neg_neg]; exact h2', bin t _ ht h3⟩
        (farIdx_two (by omega) (nxt j))
  have chg : ∀ j, s j ≠ s (nxt j) → Chg s (s (nxt j)) j := by
    intro j h
    exact ⟨by rcases hs j with h1 | h1 <;> rcases hs (nxt j) with h2 | h2 <;> omega, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, s j ≠ s (nxt j) := by
    by_contra hall
    push Not at hall
    let j₀ : Fin n := ⟨0, by omega⟩
    exact hrun ⟨j₀, hall j₀, hall (nxt j₀), hall (nxt (nxt j₀))⟩
  have ht := hs (nxt j)
  have c₀ := chg j hj
  have c₁ := step _ j ht c₀
  have ht' : -s (nxt j) = 1 ∨ -s (nxt j) = -1 := by rcases ht with h | h <;> rw [h] <;> norm_num
  have c₂ := step _ (nxt j) ht' c₁
  rw [neg_neg] at c₂
  have c₃ := step _ (nxt (nxt j)) ht c₂
  exact far' _ j (nxt (nxt (nxt j))) ht c₀ c₃ (farIdx_three hn (nxt j))

end Word

/-! ## An edge against an independent directed cycle -/

section Cycle

variable (P : Pattern G) {n : ℕ}

/-- The cycle `B` is consistently directed: `B.a k` goes from `B.v k` to `B.v (k + 1)`. -/
def Directed (B : GCycle G n) : Prop :=
  ∀ k, G.tl (B.a k) = B.v k ∧ G.hd (B.a k) = B.v (nxt k)

omit [DecidableEq V] [DecidableEq E] in
theorem indep_of_far (B : GCycle G n) (hB : Directed B) {m m' : Fin n} (h : FarIdx m m') :
    G.Indep (B.a m) (B.a m') := by
  obtain ⟨t1, h1⟩ := hB m
  obtain ⟨t2, h2⟩ := hB m'
  refine ⟨fun e => ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg G.tl e
    rw [t1, t2] at this
    exact h.1 (B.v_inj this)
  · rw [t1, t2]; exact fun e => h.1 (B.v_inj e)
  · rw [t1, h2]; exact fun e => h.2.1 (B.v_inj e)
  · rw [h1, t2]; exact fun e => h.2.2 (B.v_inj e)
  · rw [h1, h2]; exact fun e => h.1 (nxt_inj (B.v_inj e))

/-- **Last-regime law.** For a pattern with (K2), an edge `r` and a directed cycle `B` of length `n ≥
 5` whose edges are all independent of `r`, it is impossible that on every edge of `B` the crossing
 with `r` comes after all its crossings with other edges of `B`, whatever the signs `sgn(B_k, r)`
 and the orders. -/
theorem last_regime_false (hK : CondK2 P) (hn : 5 ≤ n) (B : GCycle G n) (hB : Directed B)
    (r : E) (hr : ∀ k, G.Indep (B.a k) r)
    (last : ∀ k l, G.Indep (B.a k) (B.a l) → P.lt (B.a k) (B.a l) r = true) : False := by
  rcases word_law hn (fun k => P.sgn (B.a k) r) (fun k => P.sgn_unit _ _ (hr k)) with
    ⟨k, h1, h2, h3⟩ | ⟨j, l, hj, hl, hf⟩
  · refine not_condK2_of_path_last P (P.sgn (B.a k) r) (P.sgn_unit _ _ (hr k))
      (e₀ := B.a k) (e₁ := B.a (nxt k)) (e₂ := B.a (nxt (nxt k)))
      (e₃ := B.a (nxt (nxt (nxt k))))
      ((hB k).2.trans (hB (nxt k)).1.symm) ((hB (nxt k)).2.trans (hB (nxt (nxt k))).1.symm)
      ((hB (nxt (nxt k))).2.trans (hB (nxt (nxt (nxt k)))).1.symm) (hr _) (hr _) (hr _) (hr _)
      rfl h1.symm (h1.trans h2).symm (h1.trans (h2.trans h3)).symm ?_
      (indep_of_far B hB (farIdx_two (by omega) (nxt k))) hK
    rintro e g (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hi <;> exact last _ _ hi
  · have a1 : P.sgn (B.a j) r = -1 := hj.1
    have a2 : P.sgn (B.a (nxt j)) r = 1 := hj.2
    have b1 : P.sgn (B.a l) r = 1 := by have := hl.1; simp only [neg_neg] at this; exact this
    have b2 : P.sgn (B.a (nxt l)) r = -1 := hl.2
    refine not_condK2_of_opposite_last P (z := B.v (nxt j)) (w := B.v (nxt l))
      (fun e => hf.1 (B.v_inj e)) (hB j).2 (hB (nxt j)).1 (hB l).2 (hB (nxt l)).1
      (hr _) (hr _) (hr _) (hr _) (by rw [a1, a2]) (by rw [b1, b2]; norm_num)
      (by rw [a2, b2]; norm_num) ?_ (indep_of_far B hB hf) hK
    rintro e g (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hi <;> exact last _ _ hi

/-- **First-regime law.** Under the hypotheses of `last_regime_false`, it is impossible that on every
 edge of `B` the crossing with `r` comes before all its crossings with other edges of `B`. -/
theorem first_regime_false (hK : CondK2 P) (hn : 5 ≤ n) (B : GCycle G n) (hB : Directed B)
    (r : E) (hr : ∀ k, G.Indep (B.a k) r)
    (first : ∀ k l, G.Indep (B.a k) (B.a l) → P.lt (B.a k) r (B.a l) = true) : False := by
  rcases word_law hn (fun k => P.sgn (B.a k) r) (fun k => P.sgn_unit _ _ (hr k)) with
    ⟨k, h1, h2, h3⟩ | ⟨j, l, hj, hl, hf⟩
  · refine not_condK2_of_path_first P (P.sgn (B.a k) r) (P.sgn_unit _ _ (hr k))
      (e₀ := B.a k) (e₁ := B.a (nxt k)) (e₂ := B.a (nxt (nxt k)))
      (e₃ := B.a (nxt (nxt (nxt k))))
      ((hB k).2.trans (hB (nxt k)).1.symm) ((hB (nxt k)).2.trans (hB (nxt (nxt k))).1.symm)
      ((hB (nxt (nxt k))).2.trans (hB (nxt (nxt (nxt k)))).1.symm) (hr _) (hr _) (hr _) (hr _)
      rfl h1.symm (h1.trans h2).symm (h1.trans (h2.trans h3)).symm ?_
      (indep_of_far B hB (farIdx_two (by omega) k)) hK
    rintro e g (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hi <;> exact first _ _ hi
  · have a1 : P.sgn (B.a j) r = -1 := hj.1
    have a2 : P.sgn (B.a (nxt j)) r = 1 := hj.2
    have b1 : P.sgn (B.a l) r = 1 := by have := hl.1; simp only [neg_neg] at this; exact this
    have b2 : P.sgn (B.a (nxt l)) r = -1 := hl.2
    refine not_condK2_of_opposite_first P (z := B.v (nxt j)) (w := B.v (nxt l))
      (fun e => hf.1 (B.v_inj e)) (hB j).2 (hB (nxt j)).1 (hB l).2 (hB (nxt l)).1
      (hr _) (hr _) (hr _) (hr _) (by rw [a1, a2]) (by rw [b1, b2]; norm_num)
      (by rw [a2, b2]; norm_num) ?_ (indep_of_far B hB (farIdx_of_nxt hf)) hK
    rintro e g (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hi <;> exact first _ _ hi

end Cycle

end ConwayThrackle.Gen
