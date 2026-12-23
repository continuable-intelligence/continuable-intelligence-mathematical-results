import ConwayThrackle.EightHubInv

set_option autoImplicit false

/-!
# The hub reading of class (b): the right side of (K2) along a cut with a corner end (the hub reading)

* `hubR_Left`: the leg end `E(f, w)` of an edge independent of `r` lies on the left side of `r` (`w
  = tl f` exactly when `sgn(f, r) = 1`); `hubR_legEnd` is the reading of `legEnd`.
* `hubR_between_cornerX`: an arc that starts at a corner end of block 3 contains exactly the side
  ends before its last end: `between P r X (cornerX e) Y = prec P r X Y`.
* `hubR_read` (law the hub reading): `k2Rhs P r z w e₁ e₂ f₁ f₂ = ρ(f₁) - ρ(f₂)` with `ρ =
  hubR_rho`, a closed form in the three sides `L(e₂, z)`, `L(fᵢ, w)` and the order `<_r`: if `E(e₂,
  z)` is on the left, `ρ(f) = [L(f, w)] [f <_r e₂]`; if it is on the right, `ρ(f) = [L(f, w)] + [¬
  L(f, w)] [e₂ <_r f]`.
* `hubR_readY`: the mirror at the corner `y` with `ρ' = hubR_rhoY`.
* `hubR_term_hub` (hub freeness): along a cut adjacent to `e` the term of `(e, f)` does not read the
  order along `e`; `hubR_hub_eq`: the hub equation `χ_{r₀} = I + H` of `hub_cf` with its left side
  in the closed form of the hub reading.

All statements are laws for every pattern and every graph; no size parameter.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The leg end `E(f, w)` (cut along `r`) of an edge independent of `r` is on the left side. -/
def hubR_Left (P : Pattern G) (r f : E) (w : V) : Prop :=
  decide (w = G.tl f) = decide (P.sgn f r = 1)

instance (P : Pattern G) (r f : E) (w : V) : Decidable (hubR_Left P r f w) := by
  unfold hubR_Left; infer_instance

/-- The contribution of `Q = E(f, w)` to the right side of (K2) when the arc starts at the
corner end `cornerX e₁` and ends at `E(e, z)`. -/
def hubR_rho (P : Pattern G) (r : E) (z w : V) (e f : E) : ℤ :=
  if hubR_Left P r e z then (if hubR_Left P r f w ∧ P.lt r f e = true then 1 else 0)
  else (if hubR_Left P r f w then 1 else if P.lt r e f = true then 1 else 0)

/-- The mirror contribution, the arc starting at the corner end `cornerY e₁`. -/
def hubR_rhoY (P : Pattern G) (r : E) (z w : V) (e f : E) : ℤ :=
  if hubR_Left P r e z then
    (if hubR_Left P r f w then (if P.lt r f e = true then 1 else 0) else 1)
  else (if hubR_Left P r f w then 0 else if P.lt r e f = true then 1 else 0)

section Laws

variable (P : Pattern G)

/-- The leg end of an edge independent of the cut, by its side. -/
theorem hubR_legEnd {r f : E} {w : V} (h : G.Indep f r) :
    legEnd P r f w = if hubR_Left P r f w then .left f else .right f := by
  unfold legEnd hubR_Left
  simp only [h, if_true]

/-- The leg end of `e` adjacent to `r` at the tail of `r` is the corner end `cornerX e`. -/
theorem hubR_legEnd_cornerX {r e : E} {z : V} (n : ¬ G.Indep e r)
    (nY : ¬ G.Incident e (G.hd r)) : legEnd P r e z = .cornerX e := by
  unfold legEnd
  simp only [n, nY, if_false]

/-- The leg end of `e` adjacent to `r` at the head of `r` is the corner end `cornerY e`. -/
theorem hubR_legEnd_cornerY {r e : E} {z : V} (n : ¬ G.Indep e r)
    (hY : G.Incident e (G.hd r)) : legEnd P r e z = .cornerY e := by
  unfold legEnd
  simp only [n, hY, if_false, if_true]

omit [DecidableEq V] [DecidableEq E] in
/-- **The arc from a corner end of block 3.** For ends `X`, `Y` before the corner `x`,
`X ∈ (cornerX e, Y)` exactly when `X` precedes `Y`. -/
theorem hubR_between_cornerX (r e : E) {X Y : LegEnd E} (hX : block X < 3)
    (hY : block Y < 3) : between P r X (.cornerX e) Y = prec P r X Y := by
  have key : ∀ Z : LegEnd E, block Z < 3 → prec P r (.cornerX e) Z = false := by
    intro Z hZ
    cases h : prec P r (.cornerX e) Z
    · rfl
    · have h3 := block_le_of_prec P r h
      have hb : block (LegEnd.cornerX e : LegEnd E) = 3 := rfl
      omega
  unfold between
  rw [key Y hY, key X hX]
  simp

/-- **The hub reading.** With `e₁` adjacent to the cut at its tail and `e₂, f₁, f₂` independent of
 the cut, the right side of (K2) is `ρ(f₁) - ρ(f₂)`, a closed form in the sides and `<_r`. -/
theorem hubR_read {r e₁ e₂ f₁ f₂ : E} {z w : V} (n₁ : ¬ G.Indep e₁ r)
    (nY : ¬ G.Incident e₁ (G.hd r)) (i₂ : G.Indep e₂ r) (j₁ : G.Indep f₁ r)
    (j₂ : G.Indep f₂ r) :
    k2Rhs P r z w e₁ e₂ f₁ f₂ = hubR_rho P r z w e₂ f₁ - hubR_rho P r z w e₂ f₂ := by
  unfold k2Rhs hubR_rho
  rw [hubR_legEnd_cornerX P n₁ nY, hubR_legEnd P i₂, hubR_legEnd P j₁, hubR_legEnd P j₂]
  by_cases a : hubR_Left P r e₂ z <;> by_cases b : hubR_Left P r f₁ w <;>
    by_cases c : hubR_Left P r f₂ w <;> simp [a, b, c, between, prec, block]

/-- **The hub reading, mirror at the corner `y`.** With `e₁` adjacent to the cut at its head. -/
theorem hubR_readY {r e₁ e₂ f₁ f₂ : E} {z w : V} (n₁ : ¬ G.Indep e₁ r)
    (hY : G.Incident e₁ (G.hd r)) (i₂ : G.Indep e₂ r) (j₁ : G.Indep f₁ r)
    (j₂ : G.Indep f₂ r) :
    k2Rhs P r z w e₁ e₂ f₁ f₂ = hubR_rhoY P r z w e₂ f₁ - hubR_rhoY P r z w e₂ f₂ := by
  unfold k2Rhs hubR_rhoY
  rw [hubR_legEnd_cornerY P n₁ hY, hubR_legEnd P i₂, hubR_legEnd P j₁, hubR_legEnd P j₂]
  by_cases a : hubR_Left P r e₂ z <;> by_cases b : hubR_Left P r f₁ w <;>
    by_cases c : hubR_Left P r f₂ w <;> simp [a, b, c, between, prec, block]

/-- **Hub freeness.** Along a cut adjacent to `e` the leg of `e` meets every edge, so the term of `(e,
 f)` reads only the order along `f`, not the order along `e`. -/
theorem hubR_term_hub {r₀ e f : E} {z w : V} (εe εf : ℤ) (ne : ¬ G.Indep e r₀) :
    term P r₀ z w e f εe εf =
      if G.Indep e f ∧ MeetsLeg P r₀ f w e then εe * εf * P.sgn e f else 0 := by
  have hm : MeetsLeg P r₀ e z f := Or.inl ne
  unfold term
  simp only [hm, true_and]

/-- **The hub equation in closed form.** Under (K2) on `Block P S T`, with the hypotheses of
`hub_cf` and `e₁` at the tail of the hub cut `r₀`: `ρ(f₁) - ρ(f₂) = I + H`. -/
theorem hubR_hub_eq {S T : E → Prop} (hK : CondK2 P) (hB : Block P S T)
    {r₀ r e₁ e₂ f₁ f₂ : E} {z w : V}
    (tr₀ : T r₀) (tr : T r) (s₁ : S e₁) (s₂ : S e₂) (t₁ : S f₁) (t₂ : S f₂) (hzw : z ≠ w)
    (hz₀ : Off G r₀ z) (hw₀ : Off G r₀ w) (h12 : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (k12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w)
    (n₁ : ¬ G.Indep e₁ r₀) (nY : ¬ G.Incident e₁ (G.hd r₀)) (ne₁ : e₁ ≠ r₀)
    (i₁ : G.Indep e₁ r) (i₂₀ : G.Indep e₂ r₀) (i₂ : G.Indep e₂ r) (j₁₀ : G.Indep f₁ r₀)
    (j₁ : G.Indep f₁ r) (j₂₀ : G.Indep f₂ r₀) (j₂ : G.Indep f₂ r) :
    hubR_rho P r₀ z w e₂ f₁ - hubR_rho P r₀ z w e₂ f₂ = selfInv P r z w e₁ e₂ f₁ f₂
      + (hubTerm P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
        + hubTerm P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)) := by
  rw [← hubR_read P n₁ nY i₂₀ j₁₀ j₂₀]
  exact hub_cf P hK hB tr₀ tr s₁ s₂ t₁ t₂ hzw hz₀ hw₀ h12 he₁ he₂ k12 hf₁ hf₂ n₁ ne₁ i₁ i₂₀ i₂
    j₁₀ j₁ j₂₀ j₂

end Laws

end ConwayThrackle.Gen.EightHub
