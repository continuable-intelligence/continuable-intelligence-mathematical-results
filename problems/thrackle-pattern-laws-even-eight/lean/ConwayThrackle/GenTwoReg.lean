import ConwayThrackle.GenSum

set_option autoImplicit false

/-!
# Condition (K2) on graphs of maximum degree two (reduction for fixed certificates)

One instance of (K2) at `(r, z, w)` with the pairs `(e₁, e₂)` at `z` and `(f₁, f₂)` at `w` is
equivalent to the instance with `e₁, e₂` exchanged (`k2_swap_e`) and to the instance with `f₁, f₂`
exchanged (`k2_swap_f`): both sides of (1) change their sign. Exchanging `e₁, e₂` replaces each
`ε_z` by its negative (`epsOut_eq_neg`), and the arc `(P₂, P₁)` is the complement of `(P₁, P₂)`
(`between_flip`).

Consequence (`condK2_of_two`): on a graph where every vertex has exactly two edges, named
`ein z ≠ eout z`, (K2) holds as soon as it holds for the one instance
`(e₁, e₂, f₁, f₂) = (ein z, eout z, ein w, eout w)` at every `r` and every pair `z ≠ w` off `r`.
For a fixed pattern on a fixed graph with `n` edges this leaves `n · n · n` instances in place of
the instances over all quadruples of edges.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- One instance of (K2): equation (1) for the cut edge `r`, the vertices `z, w`, the edges
`e₁, e₂` at `z` and `f₁, f₂` at `w`. -/
def K2At (P : Pattern G) (r : E) (z w : V) (e₁ e₂ f₁ f₂ : E) : Prop :=
  term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
      + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
      + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
      + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
    = (if between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
      - (if between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)

instance (P : Pattern G) (r : E) (z w : V) (e₁ e₂ f₁ f₂ : E) :
    Decidable (K2At P r z w e₁ e₂ f₁ f₂) := by
  unfold K2At; infer_instance

theorem condK2_iff_K2At (P : Pattern G) :
    CondK2 P ↔ ∀ (r : E) (z w : V), z ≠ w → z ≠ G.tl r → z ≠ G.hd r → w ≠ G.tl r →
      w ≠ G.hd r → ∀ e₁ e₂ f₁ f₂ : E, e₁ ≠ e₂ → G.Incident e₁ z → G.Incident e₂ z →
        f₁ ≠ f₂ → G.Incident f₁ w → G.Incident f₂ w → K2At P r z w e₁ e₂ f₁ f₂ :=
  Iff.rfl

omit [DecidableEq E] in
/-- At an end `z` of `e`, `ε` for "directed away from `z`" is minus `ε` for "directed towards". -/
theorem epsOut_eq_neg {e : E} {z : V} (h : G.Incident e z) : epsOut G e z = -epsIn G e z := by
  unfold epsOut epsIn
  have hth := G.tl_ne_hd e
  rcases h with h | h
  · subst h
    rw [if_pos rfl, if_neg (Ne.symm hth)]
    rfl
  · subst h
    rw [if_neg hth, if_pos rfl]

theorem term_neg_left (P : Pattern G) (r : E) (z w : V) (e f : E) (εe εf : ℤ) :
    term P r z w e f (-εe) εf = -term P r z w e f εe εf := by
  unfold term
  split_ifs <;> ring

theorem term_neg_right (P : Pattern G) (r : E) (z w : V) (e f : E) (εe εf : ℤ) :
    term P r z w e f εe (-εf) = -term P r z w e f εe εf := by
  unfold term
  split_ifs <;> ring

/-- The complementary arc as an integer indicator. -/
theorem ite_flip {x y : Bool} (h : bz x + bz y = 1) :
    (if y = true then (1 : ℤ) else 0) = 1 - (if x = true then 1 else 0) := by
  cases x <;> cases y
  · exact absurd h (by rw [show bz false + bz false = 0 from rfl]; exact zero_ne_one)
  · rfl
  · rfl
  · exact absurd h (by rw [show bz true + bz true = 0 from rfl]; exact zero_ne_one)

/-- **Exchanging the two edges at `z`** changes the sign of both sides of (1). -/
theorem k2_swap_e (P : Pattern G) {r : E} {z w : V} (hzw : z ≠ w) (hz : Off G r z)
    (hw : Off G r w) {e₁ e₂ f₁ f₂ : E} (he : e₁ ≠ e₂) (he1 : G.Incident e₁ z)
    (he2 : G.Incident e₂ z) (hf1 : G.Incident f₁ w) (hf2 : G.Incident f₂ w) :
    K2At P r z w e₂ e₁ f₁ f₂ ↔ K2At P r z w e₁ e₂ f₁ f₂ := by
  unfold K2At
  have vP1 := legEnd_valid P he1 hz
  have vP2 := legEnd_valid P he2 hz
  have vQ1 := legEnd_valid P hf1 hw
  have vQ2 := legEnd_valid P hf2 hw
  have n12 : legEnd P r e₁ z ≠ legEnd P r e₂ z := legEnd_ne_lab P he
  have fl1 := between_flip P r vQ1 vP1 vP2 (legEnd_ne P hf1 he1 (Ne.symm hzw) hw hz)
    (legEnd_ne P hf1 he2 (Ne.symm hzw) hw hz) n12
  have fl2 := between_flip P r vQ2 vP1 vP2 (legEnd_ne P hf2 he1 (Ne.symm hzw) hw hz)
    (legEnd_ne P hf2 he2 (Ne.symm hzw) hw hz) n12
  rw [ite_flip fl1, ite_flip fl2, epsOut_eq_neg he1, epsOut_eq_neg he2]
  simp only [term_neg_left]
  constructor <;> intro h <;> linear_combination -h

/-- **Exchanging the two edges at `w`** changes the sign of both sides of (1). -/
theorem k2_swap_f (P : Pattern G) {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E}
    (hf1 : G.Incident f₁ w) (hf2 : G.Incident f₂ w) :
    K2At P r z w e₁ e₂ f₂ f₁ ↔ K2At P r z w e₁ e₂ f₁ f₂ := by
  unfold K2At
  rw [epsOut_eq_neg hf1, epsOut_eq_neg hf2]
  simp only [term_neg_right]
  constructor <;> intro h <;> linear_combination -h

/-- **(K2) on a graph whose vertices have exactly two edges** follows from the instances with the
edges at `z` and at `w` in a fixed order. -/
theorem condK2_of_two (P : Pattern G) (ein eout : V → E) (hne : ∀ z, ein z ≠ eout z)
    (hin : ∀ z, G.Incident (ein z) z) (hout : ∀ z, G.Incident (eout z) z)
    (hall : ∀ e z, G.Incident e z → e = ein z ∨ e = eout z)
    (h : ∀ (r : E) (z w : V), z ≠ w → Off G r z → Off G r w →
      K2At P r z w (ein z) (eout z) (ein w) (eout w)) :
    CondK2 P := by
  intro r z w hzw hz1 hz2 hw1 hw2 e₁ e₂ f₁ f₂ he he1 he2 hf hf1 hf2
  have hz : Off G r z := ⟨hz1, hz2⟩
  have hw : Off G r w := ⟨hw1, hw2⟩
  have base := h r z w hzw hz hw
  -- the edges at `w` in the order of `f₁, f₂`
  have hw' : K2At P r z w (ein z) (eout z) f₁ f₂ := by
    rcases hall f₁ w hf1 with rfl | rfl <;> rcases hall f₂ w hf2 with rfl | rfl
    · exact absurd rfl hf
    · exact base
    · exact (k2_swap_f P (hout w) (hin w)).mp base
    · exact absurd rfl hf
  rcases hall e₁ z he1 with rfl | rfl <;> rcases hall e₂ z he2 with rfl | rfl
  · exact absurd rfl he
  · exact hw'
  · exact (k2_swap_e P hzw hz hw (hne z) (hin z) (hout z) hf1 hf2).mpr hw'
  · exact absurd rfl he

end ConwayThrackle.Gen
