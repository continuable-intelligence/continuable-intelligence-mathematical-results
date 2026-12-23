import ConwayThrackle.GenBlock

set_option autoImplicit false

/-!
# Class (b) of (K2) on block tables: the left side is free of the cut

* `meetsLeg_cut_free`: on `Block P S T` (along every edge of `S` the edges of `T` form one block)
  the window `MeetsLeg P r e z f` of a self edge `f` along `e ∈ S` is the same for every cut `r ∈ T`
  independent of `e` and `f` (BT1, `block_side`, `block_side'`).
* `term_cut_free`: hence every term of the left side of (K2) at such an instance is free of the cut:
  `[e ∥ f] ε ε sgn(e, f) M(e, z, f) M(f, w, e)` with `M(e, z, f) = [z = tl e] β_e(f) + [z = hd e] (1
  - β_e(f))`, `β_e(f) = [f <_e T]`.
* `selfK2_rhs_cut_free` : under (K2), for any two admissible cuts `r, r' ∈ T`, the right side `[Q₁ ∈
  (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]` (`k2Rhs`) is the same along `r` and `r'`: the class (b) family is one
  equation per instance `(z, w; e₁, e₂; f₁, f₂)`, not one per cut.

All statements are laws for every pattern and every pair of families; no size parameter.
-/

namespace ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The right side of (K2) at an instance: `[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]` along the cut `r`,
`Pᵢ = E(eᵢ, z)`, `Qᵢ = E(fᵢ, w)`. -/
def k2Rhs (P : Pattern G) (r : E) (z w : V) (e₁ e₂ f₁ f₂ : E) : ℤ :=
  (if between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
    - (if between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)

section CutFree

variable (P : Pattern G) {S T : E → Prop}

omit [DecidableEq V] [DecidableEq E] in
/-- On a block table the window of a self edge `f` along `e ∈ S` does not depend on the cut
`r ∈ T`. -/
theorem meetsLeg_cut_free (hB : Block P S T) {r r' e f : E} {z : V} (se : S e) (sf : S f)
    (tr : T r) (tr' : T r') (ier : G.Indep e r) (ier' : G.Indep e r') (ief : G.Indep e f)
    (ifr : G.Indep f r) (ifr' : G.Indep f r') :
    MeetsLeg P r e z f ↔ MeetsLeg P r' e z f := by
  have h1 : P.lt e f r = P.lt e f r' :=
    block_side' P hB se tr tr' sf ier ier' ief (fun h => ifr.1 h.symm)
      (fun h => ifr'.1 h.symm)
  have h2 : P.lt e r f = P.lt e r' f :=
    block_side P hB se tr tr' sf ier ier' ief (fun h => ifr.1 h.symm)
      (fun h => ifr'.1 h.symm)
  unfold MeetsLeg
  rw [h1, h2]
  constructor
  · rintro (h | h)
    · exact absurd ier h
    · exact Or.inr h
  · rintro (h | h)
    · exact absurd ier' h
    · exact Or.inr h

/-- Every term of the left side of (K2) at a class (b) instance is free of the cut. -/
theorem term_cut_free (hB : Block P S T) {r r' e f : E} {z w : V} (εe εf : ℤ) (se : S e)
    (sf : S f) (tr : T r) (tr' : T r') (ier : G.Indep e r) (ier' : G.Indep e r')
    (ifr : G.Indep f r) (ifr' : G.Indep f r') :
    term P r z w e f εe εf = term P r' z w e f εe εf := by
  unfold term
  by_cases hef : G.Indep e f
  · have hfe : G.Indep f e := indep_comm.mp hef
    have m1 := meetsLeg_cut_free P hB (z := z) se sf tr tr' ier ier' hef ifr ifr'
    have m2 := meetsLeg_cut_free P hB (z := w) sf se tr tr' ifr ifr' hfe ier ier'
    by_cases c : G.Indep e f ∧ MeetsLeg P r e z f ∧ MeetsLeg P r f w e
    · rw [if_pos c, if_pos ⟨c.1, m1.mp c.2.1, m2.mp c.2.2⟩]
    · rw [if_neg c, if_neg (fun c' => c ⟨c'.1, m1.mpr c'.2.1, m2.mpr c'.2.2⟩)]
  · rw [if_neg (fun h => hef h.1), if_neg (fun h => hef h.1)]

/-- **The cut-free law.** Under (K2), on `Block P S T`, the right side of (K2) at a class (b)
 instance (`z, w` off both cuts, the four edges in `S` and independent of both cuts) is the same
 along any two cuts `r, r' ∈ T`. -/
theorem selfK2_rhs_cut_free (hK : CondK2 P) (hB : Block P S T) {r r' e₁ e₂ f₁ f₂ : E}
    {z w : V} (tr : T r) (tr' : T r') (s₁ : S e₁) (s₂ : S e₂) (t₁ : S f₁) (t₂ : S f₂)
    (hzw : z ≠ w) (hz : Off G r z) (hz' : Off G r' z) (hw : Off G r w) (hw' : Off G r' w)
    (h12 : e₁ ≠ e₂) (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z)
    (k12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w)
    (i₁ : G.Indep e₁ r) (i₁' : G.Indep e₁ r') (i₂ : G.Indep e₂ r) (i₂' : G.Indep e₂ r')
    (j₁ : G.Indep f₁ r) (j₁' : G.Indep f₁ r') (j₂ : G.Indep f₂ r) (j₂' : G.Indep f₂ r') :
    k2Rhs P r z w e₁ e₂ f₁ f₂ = k2Rhs P r' z w e₁ e₂ f₁ f₂ := by
  have k := hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ h12 he₁ he₂ k12 hf₁ hf₂
  have k' := hK r' z w hzw hz'.1 hz'.2 hw'.1 hw'.2 e₁ e₂ f₁ f₂ h12 he₁ he₂ k12 hf₁ hf₂
  unfold k2Rhs
  rw [← k, ← k', term_cut_free P hB _ _ s₁ t₁ tr tr' i₁ i₁' j₁ j₁',
    term_cut_free P hB _ _ s₁ t₂ tr tr' i₁ i₁' j₂ j₂',
    term_cut_free P hB _ _ s₂ t₁ tr tr' i₂ i₂' j₁ j₁',
    term_cut_free P hB _ _ s₂ t₂ tr tr' i₂ i₂' j₂ j₂']

end CutFree

end ConwayThrackle.Gen
