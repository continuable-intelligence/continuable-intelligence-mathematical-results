import ConwayThrackle.EightXFMalNo

set_option autoImplicit false

/-!
# The invariant of class (b) on block tables and its hub reading (law the hub correction law)

* `selfInv` (the invariant `I`): the left side of (K2) at the instance read along a cut `r`;
  `selfInv_cut_free`: on `Block P S T` it is the same along every cut `r ∈ T` independent of the
  four edges (no (K2) needed), so `I` is a function of the self data of `S` (the signs `sgn(e, f)`
  and the block sides `β_e(f) = [f <_e T]`).
* `selfInv_eq_rhs`: under (K2) the cut reading `k2Rhs` (the signed interleaving of the two vertex
  chords of leg ends along the cut) equals `I`.
* `hubTerm`, `term_hub_sub`, **`hub_cf`** (law the hub correction law): for a cut `r₀ ∈ T` sharing
  an end with `e₁` (on the eight `e₁ = B₀`, `r₀ = A₀`, the hub) and a cut `r ∈ T` independent of the
  four edges, under (K2) the hub reading is `k2Rhs P r₀ = I + H`, where `H = Σ_{f ∈ {f₁, f₂}} [e₁ ∥
  f] ε_z(e₁) ε_w(f) sgn(e₁, f) [¬ M_r(e₁, z, f)] M_r(f, w, e₁)` is again self data of `S` only;
  `hub_cf_sub` is the difference form `k2Rhs P r₀ - k2Rhs P r = H`.
* `hubTerm_head`: at `z = hd e₁` the factor `[¬ M_r(e₁, z, f)]` is `β_{e₁}(f) = [f <_{e₁} r]`.

All laws hold for every pattern and every pair of families; no size parameter.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The invariant `I`: the left side of (K2) at the instance `(z, w; e₁, e₂; f₁, f₂)` read
along the cut `r`. -/
def selfInv (P : Pattern G) (r : E) (z w : V) (e₁ e₂ f₁ f₂ : E) : ℤ :=
  term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
    + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
    + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
    + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)

/-- One term of the hub correction `H`: the pair `(e, f)` counts when the leg of `e` at `z`
cut along `r` misses `f` while the leg of `f` at `w` meets `e`. -/
def hubTerm (P : Pattern G) (r : E) (z w : V) (e f : E) (εe εf : ℤ) : ℤ :=
  if G.Indep e f ∧ ¬ MeetsLeg P r e z f ∧ MeetsLeg P r f w e then εe * εf * P.sgn e f else 0

section Laws

variable (P : Pattern G) {S T : E → Prop}

/-- **The invariant is well defined on a block table**: the same along any two cuts `r, r' ∈ T`
independent of the four edges. No (K2) is used. -/
theorem selfInv_cut_free (hB : Block P S T) {r r' e₁ e₂ f₁ f₂ : E} {z w : V} (tr : T r)
    (tr' : T r') (s₁ : S e₁) (s₂ : S e₂) (t₁ : S f₁) (t₂ : S f₂)
    (i₁ : G.Indep e₁ r) (i₁' : G.Indep e₁ r') (i₂ : G.Indep e₂ r) (i₂' : G.Indep e₂ r')
    (j₁ : G.Indep f₁ r) (j₁' : G.Indep f₁ r') (j₂ : G.Indep f₂ r) (j₂' : G.Indep f₂ r') :
    selfInv P r z w e₁ e₂ f₁ f₂ = selfInv P r' z w e₁ e₂ f₁ f₂ := by
  unfold selfInv
  rw [term_cut_free P hB _ _ s₁ t₁ tr tr' i₁ i₁' j₁ j₁',
    term_cut_free P hB _ _ s₁ t₂ tr tr' i₁ i₁' j₂ j₂',
    term_cut_free P hB _ _ s₂ t₁ tr tr' i₂ i₂' j₁ j₁',
    term_cut_free P hB _ _ s₂ t₂ tr tr' i₂ i₂' j₂ j₂']

/-- **Under (K2) the cut reading is the invariant.** -/
theorem selfInv_eq_rhs (hK : CondK2 P) {r e₁ e₂ f₁ f₂ : E} {z w : V} (hzw : z ≠ w)
    (hz : Off G r z) (hw : Off G r w) (h12 : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (k12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w) :
    selfInv P r z w e₁ e₂ f₁ f₂ = k2Rhs P r z w e₁ e₂ f₁ f₂ :=
  hK r z w hzw hz.1 hz.2 hw.1 hw.2 e₁ e₂ f₁ f₂ h12 he₁ he₂ k12 hf₁ hf₂

/-- **One term at the hub cut.** If `e` shares an end with `r₀` (one leg, meeting every edge)
and is independent of `r`, the term of `(e, f)` along `r₀` exceeds the one along `r` by the
hub term. -/
theorem term_hub_sub (hB : Block P S T) {r₀ r e f : E} {z w : V} (εe εf : ℤ) (se : S e)
    (sf : S f) (tr₀ : T r₀) (tr : T r) (ne₀ : ¬ G.Indep e r₀) (ner₀ : e ≠ r₀)
    (ier : G.Indep e r) (ifr₀ : G.Indep f r₀) (ifr : G.Indep f r) :
    term P r₀ z w e f εe εf - term P r z w e f εe εf = hubTerm P r z w e f εe εf := by
  unfold term hubTerm
  by_cases hef : G.Indep e f
  · have hfe : G.Indep f e := indep_comm.mp hef
    have hm : MeetsLeg P r₀ e z f := Or.inl ne₀
    have h1 : P.lt f e r₀ = P.lt f e r :=
      block_side' P hB sf tr₀ tr se ifr₀ ifr hfe (fun h => ner₀ h.symm)
        (fun h => ier.1 h.symm)
    have h2 : P.lt f r₀ e = P.lt f r e :=
      block_side P hB sf tr₀ tr se ifr₀ ifr hfe (fun h => ner₀ h.symm)
        (fun h => ier.1 h.symm)
    have hc : MeetsLeg P r₀ f w e ↔ MeetsLeg P r f w e := by
      unfold MeetsLeg
      rw [h1, h2]
      constructor
      · rintro (h | h)
        · exact absurd ifr₀ h
        · exact Or.inr h
      · rintro (h | h)
        · exact absurd ifr h
        · exact Or.inr h
    by_cases hb : MeetsLeg P r e z f <;> by_cases hd : MeetsLeg P r f w e <;>
      simp [hef, hm, hc, hb, hd]
  · simp [hef]

/-- **The hub correction law.** Under (K2) on `Block P S T`: for a cut `r₀ ∈ T` sharing an end with
 `e₁` and a cut `r ∈ T` independent of the four edges (`e₂, f₁, f₂` independent of `r₀` as well),
 the reading of the instance along the hub cut is the invariant plus the hub correction: `k2Rhs P r₀
 = I + H`. -/
theorem hub_cf (hK : CondK2 P) (hB : Block P S T) {r₀ r e₁ e₂ f₁ f₂ : E} {z w : V}
    (tr₀ : T r₀) (tr : T r) (s₁ : S e₁) (s₂ : S e₂) (t₁ : S f₁) (t₂ : S f₂) (hzw : z ≠ w)
    (hz₀ : Off G r₀ z) (hw₀ : Off G r₀ w) (h12 : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (k12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w)
    (n₁ : ¬ G.Indep e₁ r₀) (ne₁ : e₁ ≠ r₀) (i₁ : G.Indep e₁ r) (i₂₀ : G.Indep e₂ r₀)
    (i₂ : G.Indep e₂ r) (j₁₀ : G.Indep f₁ r₀) (j₁ : G.Indep f₁ r) (j₂₀ : G.Indep f₂ r₀)
    (j₂ : G.Indep f₂ r) :
    k2Rhs P r₀ z w e₁ e₂ f₁ f₂ = selfInv P r z w e₁ e₂ f₁ f₂
      + (hubTerm P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
        + hubTerm P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)) := by
  rw [← selfInv_eq_rhs P hK hzw hz₀ hw₀ h12 he₁ he₂ k12 hf₁ hf₂,
    ← term_hub_sub P hB _ _ s₁ t₁ tr₀ tr n₁ ne₁ i₁ j₁₀ j₁,
    ← term_hub_sub P hB _ _ s₁ t₂ tr₀ tr n₁ ne₁ i₁ j₂₀ j₂]
  unfold selfInv
  rw [term_cut_free P hB _ _ s₂ t₁ tr₀ tr i₂₀ i₂ j₁₀ j₁,
    term_cut_free P hB _ _ s₂ t₂ tr₀ tr i₂₀ i₂ j₂₀ j₂]
  ring

/-- **The hub correction law, difference form**: with `r` admissible for (K2) as well, `k2Rhs P r₀ -
 k2Rhs P r = H`. -/
theorem hub_cf_sub (hK : CondK2 P) (hB : Block P S T) {r₀ r e₁ e₂ f₁ f₂ : E} {z w : V}
    (tr₀ : T r₀) (tr : T r) (s₁ : S e₁) (s₂ : S e₂) (t₁ : S f₁) (t₂ : S f₂) (hzw : z ≠ w)
    (hz₀ : Off G r₀ z) (hw₀ : Off G r₀ w) (hz : Off G r z) (hw : Off G r w) (h12 : e₁ ≠ e₂)
    (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z) (k12 : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w)
    (hf₂ : G.Incident f₂ w) (n₁ : ¬ G.Indep e₁ r₀) (ne₁ : e₁ ≠ r₀) (i₁ : G.Indep e₁ r)
    (i₂₀ : G.Indep e₂ r₀) (i₂ : G.Indep e₂ r) (j₁₀ : G.Indep f₁ r₀) (j₁ : G.Indep f₁ r)
    (j₂₀ : G.Indep f₂ r₀) (j₂ : G.Indep f₂ r) :
    k2Rhs P r₀ z w e₁ e₂ f₁ f₂ - k2Rhs P r z w e₁ e₂ f₁ f₂ =
      hubTerm P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
        + hubTerm P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w) := by
  rw [hub_cf P hK hB tr₀ tr s₁ s₂ t₁ t₂ hzw hz₀ hw₀ h12 he₁ he₂ k12 hf₁ hf₂ n₁ ne₁ i₁ i₂₀ i₂
      j₁₀ j₁ j₂₀ j₂,
    ← selfInv_eq_rhs P hK hzw hz hw h12 he₁ he₂ k12 hf₁ hf₂]
  ring

/-- **The `β` form of a hub term.** At `z = hd e` (`z ≠ tl e`), with `e`, `f` independent of `r`,
the leg of `e` at `z` misses `f` exactly when `f <_e r`. -/
theorem hubTerm_head {r e f : E} {z w : V} (εe εf : ℤ) (hz : z = G.hd e) (hz' : z ≠ G.tl e)
    (ier : G.Indep e r) (ifr : G.Indep f r) :
    hubTerm P r z w e f εe εf =
      if G.Indep e f ∧ P.lt e f r = true ∧ MeetsLeg P r f w e then εe * εf * P.sgn e f
      else 0 := by
  unfold hubTerm
  have hm : G.Indep e f → (¬ MeetsLeg P r e z f ↔ P.lt e f r = true) := by
    intro hef
    have hflip : P.lt e r f = !P.lt e f r := lt_flip P hef ier ifr.1
    unfold MeetsLeg
    rw [hflip]
    subst hz
    cases P.lt e f r
    · simp [ier]
    · simp [ier, hz']
  have key : (G.Indep e f ∧ ¬ MeetsLeg P r e z f ∧ MeetsLeg P r f w e) ↔
      (G.Indep e f ∧ P.lt e f r = true ∧ MeetsLeg P r f w e) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (hm h1).mp h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (hm h1).mpr h2, h3⟩
  exact if_congr key rfl rfl

end Laws

section MalNoRecord

theorem malNo_defect : ∀ i : Fin 6, i ≠ 0 → ConwayThrackle.RankParity.nxt i ≠ 0 →
    selfInv MalNo.T (MalNo.cA.a i) (MalNo.cB.v 3) (MalNo.cB.v 0) (MalNo.cB.a 2)
        (MalNo.cB.a 3) (MalNo.cB.a 5) (MalNo.cB.a 0) = 0 ∧
      k2Rhs MalNo.T (MalNo.cA.a i) (MalNo.cB.v 3) (MalNo.cB.v 0) (MalNo.cB.a 2)
        (MalNo.cB.a 3) (MalNo.cB.a 5) (MalNo.cB.a 0) = 1 := fun i h₁ h₂ => by
  unfold selfInv
  exact MalNo.malNo_selfB_sides i h₁ h₂

/-- **The invariant is not its cut reading on `MalNo.T`** (at `A₁`): the defect is nonzero. -/
theorem malNo_defect_ne :
    selfInv MalNo.T (MalNo.cA.a 1) (MalNo.cB.v 3) (MalNo.cB.v 0) (MalNo.cB.a 2)
        (MalNo.cB.a 3) (MalNo.cB.a 5) (MalNo.cB.a 0) ≠
      k2Rhs MalNo.T (MalNo.cA.a 1) (MalNo.cB.v 3) (MalNo.cB.v 0) (MalNo.cB.a 2)
        (MalNo.cB.a 3) (MalNo.cB.a 5) (MalNo.cB.a 0) := by
  obtain ⟨h₀, h₁⟩ := malNo_defect 1 (by decide) (by decide)
  rw [h₀, h₁]
  norm_num

end MalNoRecord

end ConwayThrackle.Gen.EightHub
