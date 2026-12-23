import ConwayThrackle.GenEight

set_option autoImplicit false

/-!
# The formal hub instance of (K2)

At a vertex `z` off the cut edge `r` with four different edges `e₁, e₂, f₁, f₂`, put `w = z` in the
formula of (K2) (this is not an instance of `CondK2`, which asks `z ≠ w`). Every pair shares `z`, so
the left-hand side is `0` (`hub_lhs_zero`); by (K1) as an equation (`k1_between`) the right-hand
side is `[rot z e₁ f₁ e₂] - [rot z e₁ f₂ e₂]` (`hub_rhs`). Hence:

* under the rotation `ρ₀` (`e₁, e₂, f₁, f₂` in this cyclic order: the two cycles touch) both sides
  are `0` and the formal instance holds (`hub_formal_rho0`);
* under `ρ₁` (`e₁, f₁, e₂, f₂`: the cycles cross) the right-hand side is `1` and the formal instance
  fails by exactly `1` (`hub_formal_rho1`).

For the figure-eight `C_{2p} ∨ C_{2q}` with hub `h`, `(e₁, e₂) = (A_{2p-1}, A₀)`, `(f₁, f₂) =
(B_{2q-1}, B₀)`.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The left-hand side of the formula of (K2) at `w = z` vanishes: every pair of edges at `z`
shares `z`. -/
theorem hub_lhs_zero (P : Pattern G) (r : E) {z : V} {e₁ e₂ f₁ f₂ : E}
    (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z) (hf₁ : G.Incident f₁ z)
    (hf₂ : G.Incident f₂ z) :
    term P r z z e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ z)
        + term P r z z e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ z)
        + term P r z z e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ z)
        + term P r z z e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ z) = 0 := by
  have t : ∀ e f : E, G.Incident e z → G.Incident f z → ∀ εe εf : ℤ,
      term P r z z e f εe εf = 0 := by
    intro e f he hf εe εf
    unfold term
    rw [if_neg (fun h => not_indep_of_common he hf h.1)]
  rw [t _ _ he₁ hf₁, t _ _ he₁ hf₂, t _ _ he₂ hf₁, t _ _ he₂ hf₂]
  norm_num

/-- The right-hand side of the formula of (K2) at `w = z`, by (K1):
`[E(f₁) ∈ (E(e₁), E(e₂))] - [E(f₂) ∈ (E(e₁), E(e₂))] = [rot z e₁ f₁ e₂] - [rot z e₁ f₂ e₂]`. -/
theorem hub_rhs (P : Pattern G) (hK1 : CondK1 P) {r : E} {z : V} (hz : Off G r z)
    {e₁ e₂ f₁ f₂ : E} (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z) (hf₁ : G.Incident f₁ z)
    (hf₂ : G.Incident f₂ z) (h12 : e₁ ≠ e₂) (h1f₁ : e₁ ≠ f₁) (h1f₂ : e₁ ≠ f₂) (h2f₁ : e₂ ≠ f₁)
    (h2f₂ : e₂ ≠ f₂) :
    ((if between P r (legEnd P r f₁ z) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
        - (if between P r (legEnd P r f₂ z) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
        : ℤ) =
      (if P.rot z e₁ f₁ e₂ then 1 else 0) - (if P.rot z e₁ f₂ e₂ then 1 else 0) := by
  rw [k1_between P hK1 hz he₁ hf₁ he₂ h1f₁ (Ne.symm h2f₁) h12,
    k1_between P hK1 hz he₁ hf₂ he₂ h1f₂ (Ne.symm h2f₂) h12]

/-- **The hub instance under `ρ₀`.** If `e₁, e₂, f₁, f₂` occur in this cyclic order in `rot(z)` (`rot z
 e₁ e₂ f₁` and `rot z e₁ f₁ f₂`), the formal hub instance of (K2) holds: both sides are `0`. -/
theorem hub_formal_rho0 (P : Pattern G) (hK1 : CondK1 P) {r : E} {z : V} (hz : Off G r z)
    {e₁ e₂ f₁ f₂ : E} (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z) (hf₁ : G.Incident f₁ z)
    (hf₂ : G.Incident f₂ z) (h12 : e₁ ≠ e₂) (h1f₁ : e₁ ≠ f₁) (h1f₂ : e₁ ≠ f₂) (h2f₁ : e₂ ≠ f₁)
    (h2f₂ : e₂ ≠ f₂) (hρ₁ : P.rot z e₁ e₂ f₁ = true) (hρ₂ : P.rot z e₁ f₁ f₂ = true) :
    term P r z z e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ z)
        + term P r z z e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ z)
        + term P r z z e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ z)
        + term P r z z e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ z)
      = (if between P r (legEnd P r f₁ z) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
        - (if between P r (legEnd P r f₂ z) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
        := by
  rw [hub_lhs_zero P r he₁ he₂ hf₁ hf₂,
    hub_rhs P hK1 hz he₁ he₂ hf₁ hf₂ h12 h1f₁ h1f₂ h2f₁ h2f₂]
  have a1 : P.rot z e₁ f₁ e₂ = false := by
    cases h : P.rot z e₁ f₁ e₂
    · rfl
    · have := P.rot_asymm _ _ _ _ hρ₁
      rw [P.rot_cyc _ _ _ _ h] at this
      exact Bool.noConfusion this
  have a2 : P.rot z e₁ f₂ e₂ = false := by
    have h3 := P.rot_trans _ _ _ _ _ hρ₁ hρ₂
    cases h : P.rot z e₁ f₂ e₂
    · rfl
    · have := P.rot_asymm _ _ _ _ h3
      rw [P.rot_cyc _ _ _ _ h] at this
      exact Bool.noConfusion this
  rw [a1, a2]
  norm_num

/-- **The hub instance under `ρ₁`.** If `e₁, f₁, e₂, f₂` occur in this cyclic order in `rot(z)` (`rot z
 e₁ f₁ e₂` and `rot z e₁ e₂ f₂`), the right-hand side of the formal hub instance is `1` and its
 left-hand side `0`. -/
theorem hub_formal_rho1 (P : Pattern G) (hK1 : CondK1 P) {r : E} {z : V} (hz : Off G r z)
    {e₁ e₂ f₁ f₂ : E} (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z) (hf₁ : G.Incident f₁ z)
    (hf₂ : G.Incident f₂ z) (h12 : e₁ ≠ e₂) (h1f₁ : e₁ ≠ f₁) (h1f₂ : e₁ ≠ f₂) (h2f₁ : e₂ ≠ f₁)
    (h2f₂ : e₂ ≠ f₂) (hρ₁ : P.rot z e₁ f₁ e₂ = true) (hρ₂ : P.rot z e₁ e₂ f₂ = true) :
    (if between P r (legEnd P r f₁ z) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
        - (if between P r (legEnd P r f₂ z) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
      = (1 : ℤ) := by
  rw [hub_rhs P hK1 hz he₁ he₂ hf₁ hf₂ h12 h1f₁ h1f₂ h2f₁ h2f₂]
  have a2 : P.rot z e₁ f₂ e₂ = false := by
    cases h : P.rot z e₁ f₂ e₂
    · rfl
    · have := P.rot_asymm _ _ _ _ hρ₂
      rw [P.rot_cyc _ _ _ _ h] at this
      exact Bool.noConfusion this
  rw [hρ₁, a2]
  norm_num

end ConwayThrackle.Gen
