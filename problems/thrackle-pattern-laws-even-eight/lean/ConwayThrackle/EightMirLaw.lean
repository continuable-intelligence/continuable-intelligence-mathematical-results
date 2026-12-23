import ConwayThrackle.EightXFCons
import ConwayThrackle.GenSum

set_option autoImplicit false

/-!
* `jmir_condK` (the mirror law, a law for every graph): `CondK P → CondK (jmir_pat P)`.
* `jmir_rot_flip`: on the mirror a rotation bit at three edges is negated, so on `Glue.eight` the
  hub bits `β₁ = β₂ = true` of `P` become `ρ₀` of the mirror.
* `jmir_of_O10F`: `xfc_O10F → xfc_MIR`.
* `jmir_eightQuestion_of_O10F`, `jmir_eightQuestion`: `xfc_O10F`, or `xfc_CPLC` and `xfc_BLK`, give
  `EightQuestion p q` on `F`; `xfc_MIR` is no longer an argument of the figure-eight chain.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz zmod2_add_self)

variable {V E : Type} {G : DGraph V E}

/-- **The mirror pattern**: the same orders `<ₑ`, every sign negated, every rotation reversed
(`rot' u a b c = rot u a c b`). -/
def jmir_pat (P : Pattern G) : Pattern G where
  sgn e f := - P.sgn e f
  lt := P.lt
  rot u a b c := P.rot u a c b
  sgn_unit e f h := by
    rcases P.sgn_unit e f h with h' | h'
    · right; rw [h']
    · left; rw [h']; rfl
  sgn_anti e f h := by rw [P.sgn_anti e f h]
  lt_dom := P.lt_dom
  lt_irrefl := P.lt_irrefl
  lt_trans := P.lt_trans
  lt_total := P.lt_total
  rot_dom u a b c h := by
    obtain ⟨ha, hc, hb, hac, hcb, hab⟩ := P.rot_dom u a c b h
    exact ⟨ha, hb, hc, hab, Ne.symm hcb, hac⟩
  rot_cyc u a b c h := P.rot_cyc _ _ _ _ (P.rot_cyc _ _ _ _ h)
  rot_asymm u a b c h := by
    cases hx : P.rot u c a b
    · rfl
    · have h1 := P.rot_cyc _ _ _ _ (P.rot_cyc _ _ _ _ hx)
      rw [P.rot_asymm _ _ _ _ h] at h1
      exact absurd h1 Bool.false_ne_true
  rot_trans u a b c d h1 h2 := P.rot_trans u a d c b h2 h1
  rot_total u a b c ha hb hc hab hbc hac := by
    rcases P.rot_total u a c b ha hc hb hac (Ne.symm hbc) hab with h | h
    · exact Or.inl h
    · exact Or.inr (P.rot_cyc _ _ _ _ h)

/-- On three edges at `u` in the order `a, b, c`, the mirror reads `a, b, c` as not in order. -/
theorem jmir_rot_flip (P : Pattern G) {u : V} {a b c : E} (h : P.rot u a b c = true) :
    P.rot u a c b = false := by
  cases h' : P.rot u a c b
  · rfl
  · have h2 := P.rot_cyc _ _ _ _ h'
    rw [P.rot_asymm _ _ _ _ h] at h2
    exact absurd h2 Bool.false_ne_true

/-- The exchange of the two sides of the cut; the corners stay. -/
def jmir_phi : LegEnd E → LegEnd E
  | .left e => .right e
  | .cornerY e => .cornerY e
  | .right e => .left e
  | .cornerX e => .cornerX e

/-- `1` on the corner `x`, `0` elsewhere. -/
def jmir_cx : LegEnd E → ZMod 2
  | .cornerX _ => 1
  | _ => 0

theorem jmir_phi_phi (X : LegEnd E) : jmir_phi (jmir_phi X) = X := by
  cases X <;> rfl

theorem jmir_phi_ne {X Y : LegEnd E} (h : X ≠ Y) : jmir_phi X ≠ jmir_phi Y := by
  intro h'
  apply h
  rw [← jmir_phi_phi X, h', jmir_phi_phi]

theorem jmir_valid_phi {r : E} {X : LegEnd E} (h : Valid G r X) : Valid G r (jmir_phi X) := by
  cases X <;> exact h

/-- **The reading of the mirror**: in `ZMod 2`,
`[φA ≺' φB] = [B ≺ A] + [A corner x] + [B corner x]`. -/
theorem jmir_bz_prec (P : Pattern G) (r : E) (X Y : LegEnd E) :
    bz (prec (jmir_pat P) r (jmir_phi X) (jmir_phi Y)) =
      bz (prec P r Y X) + jmir_cx X + jmir_cx Y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  cases X <;> cases Y <;> simp [prec, jmir_phi, jmir_cx, jmir_pat, block, add_assoc, h11]

theorem jmir_bz_flip (P : Pattern G) (r : E) {X Y : LegEnd E} (hX : Valid G r X)
    (hY : Valid G r Y) (h : X ≠ Y) : bz (prec P r X Y) = 1 + bz (prec P r Y X) := by
  rcases prec_total P r hX hY h with h1 | h1
  · rw [h1, prec_asymm P r h1]; rfl
  · rw [h1, prec_asymm P r h1]; rfl

theorem jmir_bz_inj {a b : Bool} (h : bz a = bz b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h zero_ne_one
  · exact absurd h one_ne_zero
  · rfl

/-- **The mirror reverses the cyclic order of leg ends.** -/
theorem jmir_between (P : Pattern G) (r : E) {X P₁ P₂ : LegEnd E} (hX : Valid G r X)
    (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    between (jmir_pat P) r (jmir_phi X) (jmir_phi P₁) (jmir_phi P₂) = between P r X P₂ P₁ := by
  apply jmir_bz_inj
  rw [between_bz (jmir_pat P) r (jmir_valid_phi hX) (jmir_valid_phi h₁) (jmir_valid_phi h₂)
      (jmir_phi_ne hX1) (jmir_phi_ne hX2) (jmir_phi_ne h12),
    between_bz P r hX h₂ h₁ hX2 hX1 (Ne.symm h12), jmir_bz_prec, jmir_bz_prec, jmir_bz_prec,
    jmir_bz_flip P r hX h₁ hX1, jmir_bz_flip P r hX h₂ hX2]
  linear_combination zmod2_add_self 1 + zmod2_add_self (jmir_cx P₁) +
    zmod2_add_self (jmir_cx X) + zmod2_add_self (jmir_cx P₂)

/-- The two arcs between two leg ends: `[X ∈ (P₂, P₁)] = ¬[X ∈ (P₁, P₂)]`. -/
theorem jmir_between_swap (P : Pattern G) (r : E) {X P₁ P₂ : LegEnd E} (hX : Valid G r X)
    (h₁ : Valid G r P₁) (h₂ : Valid G r P₂) (hX1 : X ≠ P₁) (hX2 : X ≠ P₂) (h12 : P₁ ≠ P₂) :
    between P r X P₂ P₁ = !between P r X P₁ P₂ := by
  have h := between_flip P r hX h₁ h₂ hX1 hX2 h12
  cases h1 : between P r X P₁ P₂ <;> cases h2 : between P r X P₂ P₁ <;> rw [h1, h2] at h
  · exact absurd h zero_ne_one
  · rfl
  · rfl
  · rw [zmod2_add_self] at h
    exact absurd h zero_ne_one

section Dec

variable [DecidableEq V] [DecidableEq E]

/-- **The leg ends of the mirror**: those of `P` with the two sides exchanged. -/
theorem jmir_legEnd (P : Pattern G) (r e : E) (z : V) :
    legEnd (jmir_pat P) r e z = jmir_phi (legEnd P r e z) := by
  unfold legEnd
  by_cases hi : G.Indep e r
  · rw [if_pos hi, if_pos hi]
    have hs : (jmir_pat P).sgn e r = - P.sgn e r := rfl
    rw [hs]
    rcases P.sgn_unit e r hi with h | h <;> rw [h] <;> by_cases hz : z = G.tl e <;>
      simp [hz, jmir_phi]
  · rw [if_neg hi, if_neg hi]
    split_ifs <;> rfl

theorem jmir_term (P : Pattern G) (r : E) (z w : V) (e f : E) (εe εf : ℤ) :
    term (jmir_pat P) r z w e f εe εf = - term P r z w e f εe εf := by
  unfold term
  have hm : ∀ e z f, MeetsLeg (jmir_pat P) r e z f ↔ MeetsLeg P r e z f := fun _ _ _ => Iff.rfl
  simp only [hm]
  split_ifs
  · simp only [jmir_pat]; ring
  · simp

/-- **The mirror law: the mirror of a (K)-pattern is a (K)-pattern**, on every graph. -/
theorem jmir_condK (P : Pattern G) (hK : CondK P) : CondK (jmir_pat P) := by
  refine ⟨?_, ?_⟩
  · intro r z h1 h2 a b c habc
    have hz : Off G r z := ⟨h1, h2⟩
    obtain ⟨ha, hc, hb, hac, hcb, hab⟩ := P.rot_dom z a c b habc
    have k := hK.1 r z h1 h2 c b a (P.rot_cyc _ _ _ _ habc)
    simp only [jmir_legEnd]
    rw [jmir_between P r (legEnd_valid P hb hz) (legEnd_valid P ha hz) (legEnd_valid P hc hz)
      (legEnd_ne_lab P (Ne.symm hab)) (legEnd_ne_lab P (Ne.symm hcb)) (legEnd_ne_lab P hac)]
    exact k
  · intro r z w hzw hz1 hz2 hw1 hw2 e₁ e₂ f₁ f₂ he12 he1 he2 hf12 hf1 hf2
    have hz : Off G r z := ⟨hz1, hz2⟩
    have hw : Off G r w := ⟨hw1, hw2⟩
    have k := hK.2 r z w hzw hz1 hz2 hw1 hw2 e₁ e₂ f₁ f₂ he12 he1 he2 hf12 hf1 hf2
    have v1 := legEnd_valid P he1 hz
    have v2 := legEnd_valid P he2 hz
    have n12 : legEnd P r e₁ z ≠ legEnd P r e₂ z := legEnd_ne_lab P he12
    have q11 := legEnd_ne P hf1 he1 (Ne.symm hzw) hw hz
    have q12 := legEnd_ne P hf1 he2 (Ne.symm hzw) hw hz
    have q21 := legEnd_ne P hf2 he1 (Ne.symm hzw) hw hz
    have q22 := legEnd_ne P hf2 he2 (Ne.symm hzw) hw hz
    simp only [jmir_term, jmir_legEnd]
    rw [jmir_between P r (legEnd_valid P hf1 hw) v1 v2 q11 q12 n12,
      jmir_between P r (legEnd_valid P hf2 hw) v1 v2 q21 q22 n12,
      jmir_between_swap P r (legEnd_valid P hf1 hw) v1 v2 q11 q12 n12,
      jmir_between_swap P r (legEnd_valid P hf2 hw) v1 v2 q21 q22 n12]
    cases b1 : between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) <;>
      cases b2 : between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) <;>
      simp only [b1, b2, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true,
        if_false] at k ⊢ <;> linarith

end Dec

/-- **The mirror exclusion from the touching exclusion on F**: the mirror sends a (K)-pattern with `β₁
 = β₂ = true` on an F-eight to a (K)-pattern with `ρ₀` on the same eight. -/
theorem jmir_of_O10F (h : xfc_O10F) : xfc_MIR := by
  intro p q hp hq hF P hK h1 h2
  refine h p q hp hq hF (jmir_pat P) (jmir_condK P hK) ⟨?_, ?_⟩
  · unfold xfc_b1 at h1 ⊢
    exact jmir_rot_flip P h1
  · unfold xfc_b2 at h2 ⊢
    exact jmir_rot_flip P h2

/-- **The figure-eight chain without the mirror exclusion**: the touching exclusion on F gives
 `EightQuestion p q` for every `(p, q) ∈ F`. -/
theorem jmir_eightQuestion_of_O10F (h : xfc_O10F) :
    ∀ (p q : ℕ) (h1 : 3 ≤ p) (h2 : 3 ≤ q), 9 ≤ p + q →
      EightQuestion p q (by omega) (by omega) :=
  xfc_eightQuestion_of_cplC (xfc_O10F_iff.mp h).1 (xfc_O10F_iff.mp h).2 (jmir_of_O10F h)

/-- **With two arguments**: `xfc_CPLC → xfc_BLK → EightQuestion p q` on `F`. -/
theorem jmir_eightQuestion (hC : xfc_CPLC) (hB : xfc_BLK) :
    ∀ (p q : ℕ) (h1 : 3 ≤ p) (h2 : 3 ≤ q), 9 ≤ p + q →
      EightQuestion p q (by omega) (by omega) :=
  jmir_eightQuestion_of_O10F (xfc_O10F_iff.mpr ⟨hC, hB⟩)

end ConwayThrackle.Gen
