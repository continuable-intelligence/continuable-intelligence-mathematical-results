import ConwayThrackle.EightXFAlt

set_option autoImplicit false

/-!
# The place reading: the right side of (K2) as a bilinear form in the order of leg ends

* `piR_core`, `piR_between_int` (integer arc law): for pairwise different valid leg ends `X, P₁, P₂`
  along a cut `r`, `[X ∈ (P₁, P₂)] = [X ≺ P₂] - [X ≺ P₁] + [P₂ ≺ P₁]` in `ℤ` (`≺` is `prec P r`);
  the integer form of `between_bz`.
* `piR_k2Rhs` (bilinear right side): for `P₁ ≠ P₂` and `Qᵢ ∉ {P₁, P₂}`, `k2Rhs = [Q₁ ≺ P₂] - [Q₁ ≺
  P₁] - [Q₂ ≺ P₂] + [Q₂ ≺ P₁]`; the term `[P₂ ≺ P₁]` cancels.
* `piR_prec_rho`: for edges independent of `r`, `[E(f, w) ≺ E(e, z)] = hubR_rho P r z w e f`.
* `piR_read` (law the place reading): four pairwise different edges independent of `r` give `k2Rhs P
  r z w e₁ e₂ f₁ f₂ = ρ(e₂, f₁) - ρ(e₁, f₁) - ρ(e₂, f₂) + ρ(e₁, f₂)`, `ρ = hubR_rho P r z w`, a
  closed form in the four sides and four bits of `<_r`.
* `piR_eight` (the place reading on the eight): at `ι(2, t + 1) = (b₂, b_{t+1}; B₁, B₂; B_t,
  B_{t+1})` along `A₀`, `3 ≤ t`, `t + 3 ≤ n`.

Laws for every pattern; the eight statement for every `m ≥ 3`, `n` and `t` in range.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

/-- The arc law on six Booleans: `y₁ = [P₁ ≺ X]`, `x₁ = [X ≺ P₁]`, `x₂ = [X ≺ P₂]`,
`y₂ = [P₂ ≺ X]`, `c = [P₁ ≺ P₂]`, `d = [P₂ ≺ P₁]` of a strict total order. -/
theorem piR_core (x₁ y₁ x₂ y₂ c d : Bool) (t₁ : x₁ = true ∨ y₁ = true)
    (t₂ : x₂ = true ∨ y₂ = true) (t₃ : c = true ∨ d = true) (a₁ : x₁ = true → y₁ = false)
    (a₂ : x₂ = true → y₂ = false) (a₃ : c = true → d = false)
    (k₁ : y₁ = true → x₂ = true → c = true) (k₂ : y₂ = true → x₁ = true → d = true) :
    (if (if c then y₁ && x₂ else y₁ || x₂) = true then (1 : ℤ) else 0) =
      (if x₂ = true then 1 else 0) - (if x₁ = true then 1 else 0)
        + (if d = true then 1 else 0) := by
  revert t₁ t₂ t₃ a₁ a₂ a₃ k₁ k₂
  cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> cases c <;> cases d <;> simp

section Law

variable {V E : Type} {G : DGraph V E} (P : Pattern G) (r : E)

/-- **Integer arc law.** For pairwise different valid leg ends,
`[X ∈ (P₁, P₂)] = [X ≺ P₂] - [X ≺ P₁] + [P₂ ≺ P₁]`. -/
theorem piR_between_int {X P₁ P₂ : LegEnd E} (hX : Valid G r X) (h₁ : Valid G r P₁)
    (h₂ : Valid G r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    (if between P r X P₁ P₂ = true then (1 : ℤ) else 0) =
      (if prec P r X P₂ = true then 1 else 0) - (if prec P r X P₁ = true then 1 else 0)
        + (if prec P r P₂ P₁ = true then 1 else 0) := by
  unfold between
  refine piR_core _ _ _ _ _ _ (prec_total P r hX h₁ hX1) (prec_total P r hX h₂ hX2)
    (prec_total P r h₁ h₂ h12) (prec_asymm P r) (prec_asymm P r) (prec_asymm P r)
    (fun h1 h2 => prec_trans P r h1 h2) (fun h1 h2 => prec_trans P r h1 h2)

end Law

section Read

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E} (P : Pattern G) (r : E)

/-- **Bilinear right side of (K2).** For different valid ends `P₁ = E(e₁, z)`,
`P₂ = E(e₂, z)` and valid ends `Qᵢ = E(fᵢ, w)` off them,
`k2Rhs = [Q₁ ≺ P₂] - [Q₁ ≺ P₁] - [Q₂ ≺ P₂] + [Q₂ ≺ P₁]`. -/
theorem piR_k2Rhs {z w : V} {e₁ e₂ f₁ f₂ : E} (v₁ : Valid G r (legEnd P r e₁ z))
    (v₂ : Valid G r (legEnd P r e₂ z)) (u₁ : Valid G r (legEnd P r f₁ w))
    (u₂ : Valid G r (legEnd P r f₂ w)) (h12 : legEnd P r e₁ z ≠ legEnd P r e₂ z)
    (q₁₁ : legEnd P r f₁ w ≠ legEnd P r e₁ z) (q₁₂ : legEnd P r f₁ w ≠ legEnd P r e₂ z)
    (q₂₁ : legEnd P r f₂ w ≠ legEnd P r e₁ z) (q₂₂ : legEnd P r f₂ w ≠ legEnd P r e₂ z) :
    k2Rhs P r z w e₁ e₂ f₁ f₂ =
      (if prec P r (legEnd P r f₁ w) (legEnd P r e₂ z) = true then 1 else 0)
        - (if prec P r (legEnd P r f₁ w) (legEnd P r e₁ z) = true then 1 else 0)
        - (if prec P r (legEnd P r f₂ w) (legEnd P r e₂ z) = true then 1 else 0)
        + (if prec P r (legEnd P r f₂ w) (legEnd P r e₁ z) = true then 1 else 0) := by
  unfold k2Rhs
  rw [piR_between_int P r u₁ v₁ v₂ q₁₁ q₁₂ h12, piR_between_int P r u₂ v₁ v₂ q₂₁ q₂₂ h12]
  ring

/-- The end of an edge independent of the cut is valid. -/
theorem piR_valid {e : E} {z : V} (h : G.Indep e r) : Valid G r (legEnd P r e z) := by
  rw [hubR_legEnd P h]
  split_ifs
  · exact indep_comm.mp h
  · exact indep_comm.mp h

/-- The end of an edge independent of the cut carries that edge. -/
theorem piR_lab {e : E} {z : V} (h : G.Indep e r) : lab (legEnd P r e z) = e := by
  rw [hubR_legEnd P h]
  split_ifs <;> rfl

/-- Ends of two different edges independent of the cut are different. -/
theorem piR_ne {e f : E} {z w : V} (he : G.Indep e r) (hf : G.Indep f r) (hne : f ≠ e) :
    legEnd P r f w ≠ legEnd P r e z := by
  intro h
  apply hne
  rw [← piR_lab P r (z := w) hf, h, piR_lab P r he]

/-- For edges independent of the cut, `[E(f, w) ≺ E(e, z)] = hubR_rho P r z w e f`. -/
theorem piR_prec_rho {e f : E} {z w : V} (he : G.Indep e r) (hf : G.Indep f r) :
    (if prec P r (legEnd P r f w) (legEnd P r e z) = true then (1 : ℤ) else 0) =
      hubR_rho P r z w e f := by
  rw [hubR_legEnd P he, hubR_legEnd P hf]
  unfold hubR_rho
  by_cases a : hubR_Left P r e z <;> by_cases b : hubR_Left P r f w <;>
    simp [a, b, prec, block]

/-- **The place reading.** Four pairwise different edges independent of the cut: `k2Rhs P r z w e₁
 e₂ f₁ f₂ = ρ(e₂, f₁) - ρ(e₁, f₁) - ρ(e₂, f₂) + ρ(e₁, f₂)`, `ρ = hubR_rho P r z w`. -/
theorem piR_read {e₁ e₂ f₁ f₂ : E} {z w : V} (i₁ : G.Indep e₁ r) (i₂ : G.Indep e₂ r)
    (j₁ : G.Indep f₁ r) (j₂ : G.Indep f₂ r) (h12 : e₁ ≠ e₂) (n₁₁ : f₁ ≠ e₁)
    (n₁₂ : f₁ ≠ e₂) (n₂₁ : f₂ ≠ e₁) (n₂₂ : f₂ ≠ e₂) :
    k2Rhs P r z w e₁ e₂ f₁ f₂ =
      hubR_rho P r z w e₂ f₁ - hubR_rho P r z w e₁ f₁ - hubR_rho P r z w e₂ f₂
        + hubR_rho P r z w e₁ f₂ := by
  rw [piR_k2Rhs P r (piR_valid P r i₁) (piR_valid P r i₂) (piR_valid P r j₁)
    (piR_valid P r j₂) (piR_ne P r i₂ i₁ h12) (piR_ne P r i₁ j₁ n₁₁)
    (piR_ne P r i₂ j₁ n₁₂) (piR_ne P r i₁ j₂ n₂₁) (piR_ne P r i₂ j₂ n₂₂),
    piR_prec_rho P r i₂ j₁, piR_prec_rho P r i₁ j₁, piR_prec_rho P r i₂ j₂,
    piR_prec_rho P r i₁ j₂]

omit [DecidableEq E] in
/-- The side of the end at the tail: `E(f, tl f)` is on the left iff `sgn(f, r) = 1`. -/
theorem piR_left_tl (f : E) : hubR_Left P r f (G.tl f) ↔ P.sgn f r = 1 := by
  unfold hubR_Left
  simp

omit [DecidableEq E] in
/-- The side of an end off the tail: `E(f, w)` is on the left iff `sgn(f, r) ≠ 1`. -/
theorem piR_left_ne {f : E} {w : V} (h : w ≠ G.tl f) : hubR_Left P r f w ↔ P.sgn f r ≠ 1 := by
  unfold hubR_Left
  simp [h]

end Read

section Eight

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- `Φ(t)`: the place reading value at `ι(2, t + 1)` along `A₀`. -/
def piR_Phi (P : Pattern (eight hm hn)) (t : ℕ) : ℤ :=
  hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 2))
      ((eight hm hn).tl (xfAlt_B m hn (t + 1))) (xfAlt_B m hn 2) (xfAlt_B m hn t)
    - hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 2))
      ((eight hm hn).tl (xfAlt_B m hn (t + 1))) (xfAlt_B m hn 1) (xfAlt_B m hn t)
    - hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 2))
      ((eight hm hn).tl (xfAlt_B m hn (t + 1))) (xfAlt_B m hn 2) (xfAlt_B m hn (t + 1))
    + hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 2))
      ((eight hm hn).tl (xfAlt_B m hn (t + 1))) (xfAlt_B m hn 1) (xfAlt_B m hn (t + 1))

theorem piR_B_ne {s u : ℕ} (hs : s < n) (hu : u < n) (h : s ≠ u) :
    xfAlt_B m hn s ≠ xfAlt_B m hn u := by
  rw [xfAlt_B_eq hs, xfAlt_B_eq hu]
  intro e
  simp only [Sum.inr.injEq, Fin.mk.injEq] at e
  exact h e

theorem piR_indep_A0 {t : ℕ} (h0 : 0 < t) (ht : t + 1 < n) :
    (eight hm hn).Indep (xfAlt_B m hn t) (xfAlt_A0 hm n) :=
  xfAlt_indep_B h0 ht _

/-- **The place reading on the eight.** At `ι(2, t + 1) = (b₂, b_{t+1}; B₁, B₂; B_t, B_{t+1})` along
 `A₀`, for `3 ≤ t` and `t + 3 ≤ n`: `k2Rhs = Φ(t)`. -/
theorem piR_eight (P : Pattern (eight hm hn)) {t : ℕ} (ht : 3 ≤ t) (htn : t + 3 ≤ n) :
    k2Rhs P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 2))
      ((eight hm hn).tl (xfAlt_B m hn (t + 1))) (xfAlt_B m hn 1) (xfAlt_B m hn 2)
      (xfAlt_B m hn t) (xfAlt_B m hn (t + 1)) = piR_Phi P t :=
  piR_read P _ (piR_indep_A0 (by omega) (by omega)) (piR_indep_A0 (by omega) (by omega))
    (piR_indep_A0 (by omega) (by omega)) (piR_indep_A0 (by omega) (by omega))
    (piR_B_ne (by omega) (by omega) (by omega)) (piR_B_ne (by omega) (by omega) (by omega))
    (piR_B_ne (by omega) (by omega) (by omega)) (piR_B_ne (by omega) (by omega) (by omega))
    (piR_B_ne (by omega) (by omega) (by omega))

/-- **The four sides of the place reading on the eight.** `E(B₁, b₂)` is on the left iff `s₁ ≠ 1`,
 `E(B₂, b₂)` iff `s₂ = 1`, `E(B_t, b_{t+1})` iff `s_t ≠ 1`, `E(B_{t+1}, b_{t+1})` iff `s_{t+1} = 1`,
 where `s_j = sgn(B_j, A₀)`. -/
theorem piR_eight_sides (P : Pattern (eight hm hn)) {t : ℕ} (ht : 3 ≤ t) (htn : t + 3 ≤ n) :
    (hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn 1) ((eight hm hn).tl (xfAlt_B m hn 2)) ↔
        P.sgn (xfAlt_B m hn 1) (xfAlt_A0 hm n) ≠ 1) ∧
      (hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn 2) ((eight hm hn).tl (xfAlt_B m hn 2)) ↔
        P.sgn (xfAlt_B m hn 2) (xfAlt_A0 hm n) = 1) ∧
      (hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn t)
          ((eight hm hn).tl (xfAlt_B m hn (t + 1))) ↔
        P.sgn (xfAlt_B m hn t) (xfAlt_A0 hm n) ≠ 1) ∧
      (hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn (t + 1))
          ((eight hm hn).tl (xfAlt_B m hn (t + 1))) ↔
        P.sgn (xfAlt_B m hn (t + 1)) (xfAlt_A0 hm n) = 1) := by
  refine ⟨piR_left_ne P _ ?_, piR_left_tl P _ _, piR_left_ne P _ ?_, piR_left_tl P _ _⟩
  · rw [xfAlt_tl_B (by omega) (by omega), xfAlt_tl_B (by omega) (by omega)]
    simp
  · rw [xfAlt_tl_B (by omega) (by omega), xfAlt_tl_B (by omega) (by omega)]
    simp

end Eight

end ConwayThrackle.Gen.EightHub
