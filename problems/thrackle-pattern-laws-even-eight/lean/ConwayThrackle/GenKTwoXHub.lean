import ConwayThrackle.GenBlock

set_option autoImplicit false

/-!
# Condition (K2) at a pair of non-adjacent vertices, in closed form

* `k2x_hub`: with `σ = sgn(e₂, r)`, `τ = sgn(f₂, r)`, (K2) reads `sgn(e₁, f₁) + [e₁ <_{f₂} r]
  sgn(e₁, f₂) + [f₁ <_{e₂} r] sgn(e₂, f₁) + [f₂ <_{e₂} r][e₂ <_{f₂} r] sgn(e₂, f₂) = [σ = 1] - I`,
  `I = [f₂ <_r e₂]` (`σ = τ = 1`), `1` (`σ = 1`, `τ = -1`), `0` (`σ = -1`, `τ = 1`), `[e₂ <_r f₂]`
  (`σ = τ = -1`). The term of `(e₁, f₁)` is unconditional (both legs meet every edge, both edges
  touch the cut) and the first indicator `[E(f₁, w) ∈ (E(e₁, z), E(e₂, z))]` is `[σ = 1]` whatever
  the order along `r` (the corner `x` follows the corner `y`).
* `k2x_hub_range`: hence the left side lies in `{[σ = 1] - 1, [σ = 1]}`; in particular every order
  along the cut leaves it at most two values.
* `k2x_hub_block`: on a block table (`Block P S T`, `e₂, r ∈ S`, `f₁, f₂ ∈ T`) the two windows along
  `e₂` coincide (BT1): `[f₁ <_{e₂} r] = [f₂ <_{e₂} r]`.

All statements are laws for every pattern with (K2) and every such configuration of edges; no size
parameter.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

section Hub

variable (P : Pattern G) {r e₁ e₂ f₁ f₂ : E} {z w : V}

/-- The right side of the cross instance at the hub family, as a function of the two signs against the
 cut and the order along the cut. -/
def k2xRhs (P : Pattern G) (r e₂ f₂ : E) : ℤ :=
  (if P.sgn e₂ r = 1 then 1 else 0) -
    (if P.sgn e₂ r = 1 then (if P.sgn f₂ r = 1 then (if P.lt r f₂ e₂ = true then 1 else 0) else 1)
      else (if P.sgn f₂ r = 1 then 0 else (if P.lt r e₂ f₂ = true then 1 else 0)))

/-- **The cross instance at the hub family (closed form).** -/
theorem k2x_hub (hK : CondK2 P) (hzw : z ≠ w) (hz1 : z ≠ G.tl r) (hz2 : z ≠ G.hd r)
    (hw1 : w ≠ G.tl r) (hw2 : w ≠ G.hd r) (he₁ : G.hd e₁ = z) (he₂ : G.tl e₂ = z)
    (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (c₁ : G.tl e₁ = G.hd r) (d₁ : G.tl f₁ = G.tl r)
    (ie₂ : G.Indep e₂ r) (if₂ : G.Indep f₂ r) (i11 : G.Indep e₁ f₁) (i12 : G.Indep e₁ f₂)
    (i21 : G.Indep e₂ f₁) (i22 : G.Indep e₂ f₂) :
    P.sgn e₁ f₁ + (if P.lt f₂ e₁ r = true then P.sgn e₁ f₂ else 0)
      + (if P.lt e₂ f₁ r = true then P.sgn e₂ f₁ else 0)
      + (if P.lt e₂ f₂ r = true ∧ P.lt f₂ e₂ r = true then P.sgn e₂ f₂ else 0)
      = k2xRhs P r e₂ f₂ := by
  have ne12 : e₁ ≠ e₂ := by
    rintro rfl
    exact G.tl_ne_hd e₁ (by rw [he₂, he₁])
  have nf12 : f₁ ≠ f₂ := by
    rintro rfl
    exact G.tl_ne_hd f₁ (by rw [hf₂, hf₁])
  have k := hK r z w hzw hz1 hz2 hw1 hw2 e₁ e₂ f₁ f₂ ne12 (Or.inr he₁.symm)
    (Or.inl he₂.symm) nf12 (Or.inr hf₁.symm) (Or.inl hf₂.symm)
  have nie₁ : ¬ G.Indep e₁ r := fun h => h.2.2.1 c₁
  have nif₁ : ¬ G.Indep f₁ r := fun h => h.2.1 d₁
  have L1 : legEnd P r e₁ z = .cornerY e₁ := by
    unfold legEnd
    rw [if_neg nie₁, if_pos (show G.Incident e₁ (G.hd r) from Or.inl c₁.symm)]
  have L2 : legEnd P r f₁ w = .cornerX f₁ := by
    unfold legEnd
    rw [if_neg nif₁, if_neg]
    rintro (h | h)
    · exact G.tl_ne_hd r (d₁ ▸ h).symm
    · exact hw2 (hf₁ ▸ h).symm
  have L3 : legEnd P r e₂ z = if P.sgn e₂ r = 1 then .left e₂ else .right e₂ := by
    unfold legEnd
    rw [if_pos ie₂]
    by_cases hs : P.sgn e₂ r = 1 <;> simp [hs, he₂]
  have L4 : legEnd P r f₂ w = if P.sgn f₂ r = 1 then .left f₂ else .right f₂ := by
    unfold legEnd
    rw [if_pos if₂]
    by_cases hs : P.sgn f₂ r = 1 <;> simp [hs, hf₂]
  have E1 : epsIn G e₁ z = 1 := by simp [epsIn, he₁]
  have E2 : epsOut G e₂ z = 1 := by simp [epsOut, he₂]
  have E3 : epsIn G f₁ w = 1 := by simp [epsIn, hf₁]
  have E4 : epsOut G f₂ w = 1 := by simp [epsOut, hf₂]
  have zne : z ≠ G.hd e₂ := fun h => G.tl_ne_hd e₂ (he₂.trans h)
  have wne : w ≠ G.hd f₂ := fun h => G.tl_ne_hd f₂ (hf₂.trans h)
  have T1 : term P r z w e₁ f₁ 1 1 = P.sgn e₁ f₁ := by
    unfold term
    rw [if_pos ⟨i11, Or.inl nie₁, Or.inl nif₁⟩]
    ring
  have T2 : term P r z w e₁ f₂ 1 1 = if P.lt f₂ e₁ r = true then P.sgn e₁ f₂ else 0 := by
    unfold term MeetsLeg
    by_cases h : P.lt f₂ e₁ r = true
    · rw [if_pos ⟨i12, Or.inl nie₁, Or.inr (Or.inl ⟨hf₂.symm, h⟩)⟩, if_pos h]
      ring
    · rw [if_neg, if_neg h]
      rintro ⟨-, -, h' | ⟨-, h'⟩ | ⟨h', -⟩⟩
      · exact h' if₂
      · exact h h'
      · exact (wne h').elim
  have T3 : term P r z w e₂ f₁ 1 1 = if P.lt e₂ f₁ r = true then P.sgn e₂ f₁ else 0 := by
    unfold term MeetsLeg
    by_cases h : P.lt e₂ f₁ r = true
    · rw [if_pos ⟨i21, Or.inr (Or.inl ⟨he₂.symm, h⟩), Or.inl nif₁⟩, if_pos h]
      ring
    · rw [if_neg, if_neg h]
      rintro ⟨-, h' | ⟨-, h'⟩ | ⟨h', -⟩, -⟩
      · exact h' ie₂
      · exact h h'
      · exact (zne h').elim
  have T4 : term P r z w e₂ f₂ 1 1 =
      if P.lt e₂ f₂ r = true ∧ P.lt f₂ e₂ r = true then P.sgn e₂ f₂ else 0 := by
    unfold term MeetsLeg
    by_cases h : P.lt e₂ f₂ r = true ∧ P.lt f₂ e₂ r = true
    · rw [if_pos ⟨i22, Or.inr (Or.inl ⟨he₂.symm, h.1⟩), Or.inr (Or.inl ⟨hf₂.symm, h.2⟩)⟩,
        if_pos h]
      ring
    · rw [if_neg, if_neg h]
      rintro ⟨-, h1 | ⟨-, h1⟩ | ⟨h1, -⟩, h2 | ⟨-, h2⟩ | ⟨h2, -⟩⟩
      all_goals first
        | exact h1 ie₂ | exact h2 if₂ | exact zne h1 | exact wne h2 | exact h ⟨h1, h2⟩
  rw [L1, L2, L3, L4, E1, E2, E3, E4, T1, T2, T3, T4] at k
  rw [k]
  unfold k2xRhs
  by_cases hs : P.sgn e₂ r = 1 <;> by_cases ht : P.sgn f₂ r = 1 <;>
    simp [hs, ht, between, prec, block]

omit [DecidableEq V] [DecidableEq E] in
/-- **The range of the right side.** Whatever the order along the cut, the right side of the cross
 instance at the hub family takes one of the two values `[σ = 1]`, `[σ = 1] - 1`. -/
theorem k2x_hub_range (r e₂ f₂ : E) :
    k2xRhs P r e₂ f₂ = (if P.sgn e₂ r = 1 then 1 else 0) ∨
      k2xRhs P r e₂ f₂ = (if P.sgn e₂ r = 1 then 1 else 0) - 1 := by
  unfold k2xRhs
  split_ifs <;> simp

/-- **The cross instance at the hub family on a block table.** With `e₂, r ∈ S` and `f₁, f₂ ∈ T` for a
 block `Block P S T`, BT1 merges the two windows along `e₂`: `sgn(e₁, f₁) + [e₁ <_{f₂} r] sgn(e₁,
 f₂) + [f₂ <_{e₂} r] (sgn(e₂, f₁) + [e₂ <_{f₂} r] sgn(e₂, f₂))` equals the right side `k2xRhs`. -/
theorem k2x_hub_block (hK : CondK2 P) {S T : E → Prop} (hB : Block P S T) (se₂ : S e₂)
    (sr : S r) (tf₁ : T f₁) (tf₂ : T f₂) (hzw : z ≠ w) (hz1 : z ≠ G.tl r)
    (hz2 : z ≠ G.hd r) (hw1 : w ≠ G.tl r) (hw2 : w ≠ G.hd r) (he₁ : G.hd e₁ = z)
    (he₂ : G.tl e₂ = z) (hf₁ : G.hd f₁ = w) (hf₂ : G.tl f₂ = w) (c₁ : G.tl e₁ = G.hd r)
    (d₁ : G.tl f₁ = G.tl r) (ie₂ : G.Indep e₂ r) (if₂ : G.Indep f₂ r) (i11 : G.Indep e₁ f₁)
    (i12 : G.Indep e₁ f₂) (i21 : G.Indep e₂ f₁) (i22 : G.Indep e₂ f₂) :
    P.sgn e₁ f₁ + (if P.lt f₂ e₁ r = true then P.sgn e₁ f₂ else 0)
      + (if P.lt e₂ f₂ r = true then
          P.sgn e₂ f₁ + (if P.lt f₂ e₂ r = true then P.sgn e₂ f₂ else 0) else 0)
      = k2xRhs P r e₂ f₂ := by
  have k := k2x_hub P hK hzw hz1 hz2 hw1 hw2 he₁ he₂ hf₁ hf₂ c₁ d₁ ie₂ if₂ i11 i12 i21 i22
  have nf₁ : f₁ ≠ r := fun h => hw2 (by rw [← hf₁, h])
  have hs : P.lt e₂ f₁ r = P.lt e₂ f₂ r :=
    block_side P hB se₂ tf₁ tf₂ sr i21 i22 ie₂ nf₁ if₂.1
  rw [hs] at k
  rw [← k]
  by_cases h1 : P.lt e₂ f₂ r = true <;> by_cases h2 : P.lt f₂ e₂ r = true <;>
    simp [h1, h2, add_assoc]

end Hub

end ConwayThrackle.Gen
