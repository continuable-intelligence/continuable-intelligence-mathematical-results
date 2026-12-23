import ConwayThrackle.GenPattern

set_option autoImplicit false

/-!
# Locality of condition (K2): where the rotation system enters

* `k2Eq_congr`, `k2Eq_congr_of_tieFree`: two patterns with the same signs and orders have the same
  (K2) equation at every instance without a corner tie (no `rot` read).
* `between_tieY`: at a corner tie at `y = hd r` the indicator `[E(f, w) ∈ (E(e, z), P₂)]` is the
  rotation bit `rot y r f e`, for every leg end `P₂` not at `y`.
* `k2Eq_tieY_iff`: at a corner tie of `e₁` and `f₁` at `y` the (K2) equation is the closed form
  `[rot y r f₁ e₁] = LHS + [E(f₂, w) ∈ (E(e₁, z), E(e₂, z))]`.
* `rot_eq_of_k2_tieY`: hence two patterns with the same signs and orders that both meet (K2) at such
  a tie (with no second tie at `x = tl r` between `e₂` and `f₂`) have the same rotation bit there:
  (K2) determines the corner order at a tie from the signs and orders.

All statements are laws for every graph and every pattern; no size parameter. The declarations live
in the namespace `ConwayThrackle.Gen.PatternGenLoc` (helper names such as `not_indep_of_common` also
occur in GenLaws).
-/

namespace ConwayThrackle.Gen.PatternGenLoc

variable {V E : Type} {G : DGraph V E}

/-- Two leg ends are not a corner tie: they are not two different ends at one corner. -/
def NoTie : LegEnd E → LegEnd E → Prop
  | .cornerY a, .cornerY b => a = b
  | .cornerX a, .cornerX b => a = b
  | _, _ => True

/-- Away from a corner tie the order of two leg ends reads only the orders `<ₑ`. -/
theorem prec_congr {P P' : Pattern G} (hlt : P.lt = P'.lt) (r : E) {X Y : LegEnd E}
    (h : NoTie X Y) : prec P r X Y = prec P' r X Y := by
  cases X <;> cases Y <;> simp only [NoTie] at h <;> simp only [prec, hlt]
  all_goals (subst h; rw [rot_irrefl, rot_irrefl])

/-- Away from corner ties the cyclic betweenness reads only the orders `<ₑ`. -/
theorem between_congr {P P' : Pattern G} (hlt : P.lt = P'.lt) (r : E) {X P₁ P₂ : LegEnd E}
    (h₁₂ : NoTie P₁ P₂) (h₁ : NoTie P₁ X) (h₂ : NoTie X P₂) :
    between P r X P₁ P₂ = between P' r X P₁ P₂ := by
  unfold between
  rw [prec_congr hlt r h₁₂, prec_congr hlt r h₁, prec_congr hlt r h₂]

section Dec

variable [DecidableEq V] [DecidableEq E]

/-- The (K2) equation at one instance. -/
def K2Eq (P : Pattern G) (r : E) (z w : V) (e₁ e₂ f₁ f₂ : E) : Prop :=
  term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
      + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
      + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
      + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
    = (if between P r (legEnd P r f₁ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)
      - (if between P r (legEnd P r f₂ w) (legEnd P r e₁ z) (legEnd P r e₂ z) then 1 else 0)

theorem condK2_iff_k2Eq (P : Pattern G) : CondK2 P ↔
    ∀ (r : E) (z w : V), z ≠ w → z ≠ G.tl r → z ≠ G.hd r → w ≠ G.tl r → w ≠ G.hd r →
      ∀ e₁ e₂ f₁ f₂ : E, e₁ ≠ e₂ → G.Incident e₁ z → G.Incident e₂ z →
        f₁ ≠ f₂ → G.Incident f₁ w → G.Incident f₂ w → K2Eq P r z w e₁ e₂ f₁ f₂ :=
  Iff.rfl

theorem legEnd_congr {P P' : Pattern G} (hsgn : P.sgn = P'.sgn) (r e : E) (z : V) :
    legEnd P r e z = legEnd P' r e z := by
  unfold legEnd
  rw [hsgn]

theorem term_congr {P P' : Pattern G} (hsgn : P.sgn = P'.sgn) (hlt : P.lt = P'.lt) (r : E)
    (z w : V) (e f : E) (εe εf : ℤ) : term P r z w e f εe εf = term P' r z w e f εe εf := by
  simp only [term, MeetsLeg, hsgn, hlt]
  congr

/-- **Locality of (K2), the leg-end form.** Two patterns with the same signs and orders have the
same (K2) equation at an instance whose four leg ends contain no corner tie. -/
theorem k2Eq_congr {P P' : Pattern G} (hsgn : P.sgn = P'.sgn) (hlt : P.lt = P'.lt) (r : E)
    (z w : V) (e₁ e₂ f₁ f₂ : E)
    (h₁₂ : NoTie (legEnd P r e₁ z) (legEnd P r e₂ z))
    (h₁₁ : NoTie (legEnd P r e₁ z) (legEnd P r f₁ w))
    (h₁₂' : NoTie (legEnd P r f₁ w) (legEnd P r e₂ z))
    (h₂₁ : NoTie (legEnd P r e₁ z) (legEnd P r f₂ w))
    (h₂₂ : NoTie (legEnd P r f₂ w) (legEnd P r e₂ z)) :
    K2Eq P r z w e₁ e₂ f₁ f₂ ↔ K2Eq P' r z w e₁ e₂ f₁ f₂ := by
  unfold K2Eq
  rw [between_congr hlt r h₁₂ h₁₁ h₁₂', between_congr hlt r h₁₂ h₂₁ h₂₂]
  simp only [term_congr hsgn hlt, legEnd_congr hsgn]

/-! ## Tie-free instances -/

omit [DecidableEq V] [DecidableEq E] in
theorem ne_of_incident_off {r e : E} {z : V} (he : G.Incident e z) (hz₁ : z ≠ G.tl r)
    (hz₂ : z ≠ G.hd r) : e ≠ r := by
  rintro rfl
  rcases he with h | h
  · exact hz₁ h
  · exact hz₂ h

omit [DecidableEq V] [DecidableEq E] in
theorem incident_tl_of {r e : E} (her : e ≠ r) (hind : ¬ G.Indep e r)
    (hy : ¬ G.Incident e (G.hd r)) : G.Incident e (G.tl r) := by
  unfold DGraph.Incident at hy ⊢
  rw [not_or] at hy
  by_contra h
  rw [not_or] at h
  exact hind ⟨her, fun h' => h.1 h'.symm, fun h' => hy.1 h'.symm, fun h' => h.2 h'.symm,
    fun h' => hy.2 h'.symm⟩

omit [DecidableEq V] [DecidableEq E] in
theorem not_indep_of_common {r e : E} {u : V} (he : G.Incident e u) (hr : G.Incident r u) :
    ¬ G.Indep e r := by
  rintro ⟨-, h1, h2, h3, h4⟩
  rcases he with rfl | rfl <;> rcases hr with h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

omit [DecidableEq V] [DecidableEq E] in
/-- Two edges with the same two different ends are equal (the graph is simple). -/
theorem eq_of_ends {e f : E} {z y : V} (hzy : z ≠ y) (hez : G.Incident e z)
    (hey : G.Incident e y) (hfz : G.Incident f z) (hfy : G.Incident f y) : e = f := by
  apply G.simple
  rcases hez with h1 | h1 <;> rcases hey with h2 | h2 <;> rcases hfz with h3 | h3 <;>
    rcases hfy with h4 | h4 <;>
    first
    | exact absurd (h1.trans h2.symm) hzy
    | exact absurd (h3.trans h4.symm) hzy
    | exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
    | exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
    | exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
    | exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

theorem legEnd_side (P : Pattern G) {r e : E} (z : V) (h : G.Indep e r) :
    legEnd P r e z = .left e ∨ legEnd P r e z = .right e := by
  unfold legEnd
  rw [if_pos h]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem legEnd_hd (P : Pattern G) {r e : E} (z : V) (h : ¬ G.Indep e r)
    (hy : G.Incident e (G.hd r)) : legEnd P r e z = .cornerY e := by
  unfold legEnd
  rw [if_neg h, if_pos hy]

theorem legEnd_tl (P : Pattern G) {r e : E} (z : V) (h : ¬ G.Indep e r)
    (hy : ¬ G.Incident e (G.hd r)) : legEnd P r e z = .cornerX e := by
  unfold legEnd
  rw [if_neg h, if_neg hy]

/-- Leg ends of two edges that do not share an end of `r` (unless equal) are not a corner tie. -/
theorem noTie_legEnd (P : Pattern G) {r a b : E} (z w : V) (ha : a ≠ r) (hb : b ≠ r)
    (hY : a ≠ b → ¬ (G.Incident a (G.hd r) ∧ G.Incident b (G.hd r)))
    (hX : a ≠ b → ¬ (G.Incident a (G.tl r) ∧ G.Incident b (G.tl r))) :
    NoTie (legEnd P r a z) (legEnd P r b w) := by
  by_cases hai : G.Indep a r
  · rcases legEnd_side P z hai with h | h <;> rw [h] <;> generalize legEnd P r b w = Y <;>
      cases Y <;> exact trivial
  by_cases hbi : G.Indep b r
  · rcases legEnd_side P w hbi with h | h <;> rw [h] <;> generalize legEnd P r a z = Y <;>
      cases Y <;> exact trivial
  by_cases hay : G.Incident a (G.hd r)
  · rw [legEnd_hd P z hai hay]
    by_cases hby : G.Incident b (G.hd r)
    · rw [legEnd_hd P w hbi hby]
      change a = b
      by_contra hne
      exact hY hne ⟨hay, hby⟩
    · rw [legEnd_tl P w hbi hby]
      exact trivial
  · rw [legEnd_tl P z hai hay]
    by_cases hby : G.Incident b (G.hd r)
    · rw [legEnd_hd P w hbi hby]
      exact trivial
    · rw [legEnd_tl P w hbi hby]
      change a = b
      by_contra hne
      exact hX hne ⟨incident_tl_of ha hai hay, incident_tl_of hb hbi hby⟩

/-- No two different edges of the instance share an end of `r`. -/
def TieFree (G : DGraph V E) (r e₁ e₂ f₁ f₂ : E) : Prop :=
  ∀ a ∈ [e₁, e₂, f₁, f₂], ∀ b ∈ [e₁, e₂, f₁, f₂], a ≠ b →
    ¬ (G.Incident a (G.hd r) ∧ G.Incident b (G.hd r)) ∧
      ¬ (G.Incident a (G.tl r) ∧ G.Incident b (G.tl r))

/-- **Locality of (K2) (LOC (i)).** Two patterns with the same signs and orders have the same
(K2) equation at every instance without a corner tie: away from corner ties (K2) does not read
the rotation system. -/
theorem k2Eq_congr_of_tieFree {P P' : Pattern G} (hsgn : P.sgn = P'.sgn) (hlt : P.lt = P'.lt)
    {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E} (hz₁ : z ≠ G.tl r) (hz₂ : z ≠ G.hd r)
    (hw₁ : w ≠ G.tl r) (hw₂ : w ≠ G.hd r) (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z)
    (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w) (hT : TieFree G r e₁ e₂ f₁ f₂) :
    K2Eq P r z w e₁ e₂ f₁ f₂ ↔ K2Eq P' r z w e₁ e₂ f₁ f₂ := by
  have n : ∀ a ∈ [e₁, e₂, f₁, f₂], ∀ b ∈ [e₁, e₂, f₁, f₂], a ≠ r → b ≠ r → ∀ x y : V,
      NoTie (legEnd P r a x) (legEnd P r b y) := fun a ha b hb har hbr x y =>
    noTie_legEnd P x y har hbr (fun h => (hT a ha b hb h).1) (fun h => (hT a ha b hb h).2)
  have r₁ := ne_of_incident_off he₁ hz₁ hz₂
  have r₂ := ne_of_incident_off he₂ hz₁ hz₂
  have r₃ := ne_of_incident_off hf₁ hw₁ hw₂
  have r₄ := ne_of_incident_off hf₂ hw₁ hw₂
  exact k2Eq_congr hsgn hlt r z w e₁ e₂ f₁ f₂ (n e₁ (by simp) e₂ (by simp) r₁ r₂ z z)
    (n e₁ (by simp) f₁ (by simp) r₁ r₃ z w) (n f₁ (by simp) e₂ (by simp) r₃ r₂ w z)
    (n e₁ (by simp) f₂ (by simp) r₁ r₄ z w) (n f₂ (by simp) e₂ (by simp) r₄ r₂ w z)

/-! ## A corner tie: (K2) fixes the rotation bit -/

omit [DecidableEq V] [DecidableEq E] in
/-- At a corner tie at `y = hd r` the indicator of the tied pair is the rotation bit
`rot y r a b`, whatever the third leg end off `y`. -/
theorem between_tieY (P : Pattern G) (r : E) (a b : E) {Q : LegEnd E} (hQ : block Q ≠ 1) :
    between P r (.cornerY a) (.cornerY b) Q = P.rot (G.hd r) r a b := by
  unfold between
  cases Q <;> simp_all [prec, block]

/-- The second edge at `z` is not at the corner `y` of a tie of the first. -/
theorem block_legEnd_ne_one (P : Pattern G) {r e₁ e₂ : E} {z : V} (hz : z ≠ G.hd r)
    (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z)
    (hey : G.Incident e₁ (G.hd r)) : block (legEnd P r e₂ z) ≠ 1 := by
  by_cases hi : G.Indep e₂ r
  · rcases legEnd_side P z hi with h | h <;> rw [h] <;> simp [block]
  by_cases hy : G.Incident e₂ (G.hd r)
  · exact absurd (eq_of_ends hz he₁ hey he₂ hy) he
  · rw [legEnd_tl P z hi hy]
    simp [block]

/-- **(K2) at a corner tie, closed form (LOC (ii)).** If `e₁` (at `z`) and `f₁` (at `w`) share
the end `y = hd r`, the (K2) equation is
`[rot y r f₁ e₁] = LHS + [E(f₂, w) ∈ (E(e₁, z), E(e₂, z))]`. -/
theorem k2Eq_tieY_iff (P : Pattern G) {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E}
    (hz : z ≠ G.hd r) (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z) (he₂ : G.Incident e₂ z)
    (hey : G.Incident e₁ (G.hd r)) (hfy : G.Incident f₁ (G.hd r)) :
    K2Eq P r z w e₁ e₂ f₁ f₂ ↔
      (if P.rot (G.hd r) r f₁ e₁ then (1 : ℤ) else 0) =
        term P r z w e₁ f₁ (epsIn G e₁ z) (epsIn G f₁ w)
          + term P r z w e₁ f₂ (epsIn G e₁ z) (epsOut G f₂ w)
          + term P r z w e₂ f₁ (epsOut G e₂ z) (epsIn G f₁ w)
          + term P r z w e₂ f₂ (epsOut G e₂ z) (epsOut G f₂ w)
          + (if between P r (legEnd P r f₂ w) (.cornerY e₁) (legEnd P r e₂ z) then 1 else 0) := by
  have hy : G.Incident r (G.hd r) := Or.inr rfl
  unfold K2Eq
  rw [legEnd_hd P z (not_indep_of_common hey hy) hey,
    legEnd_hd P w (not_indep_of_common hfy hy) hfy,
    between_tieY P r f₁ e₁ (block_legEnd_ne_one P hz he he₁ he₂ hey)]
  constructor <;> intro h <;> linarith

omit [DecidableEq V] [DecidableEq E] in
theorem noTie_cornerY_left {a : E} {Y : LegEnd E} (h : block Y ≠ 1) :
    NoTie (.cornerY a) Y := by
  cases Y
  · exact trivial
  · exact absurd rfl h
  · exact trivial
  · exact trivial

/-- **(K2) determines the corner order at a tie.** Two patterns with the same signs and orders
that both meet (K2) at an instance where `e₁` and `f₁` share the end `y = hd r` (and `e₂`,
`f₂` do not share `x = tl r` unless equal) have the same rotation bit `rot y r f₁ e₁`. -/
theorem rot_eq_of_k2_tieY {P P' : Pattern G} (hsgn : P.sgn = P'.sgn) (hlt : P.lt = P'.lt)
    {r : E} {z w : V} {e₁ e₂ f₁ f₂ : E} (hz₁ : z ≠ G.tl r) (hz₂ : z ≠ G.hd r)
    (hw₁ : w ≠ G.tl r) (hw₂ : w ≠ G.hd r) (he : e₁ ≠ e₂) (he₁ : G.Incident e₁ z)
    (he₂ : G.Incident e₂ z) (hf : f₁ ≠ f₂) (hf₁ : G.Incident f₁ w) (hf₂ : G.Incident f₂ w)
    (hey : G.Incident e₁ (G.hd r)) (hfy : G.Incident f₁ (G.hd r))
    (hX : f₂ ≠ e₂ → ¬ (G.Incident f₂ (G.tl r) ∧ G.Incident e₂ (G.tl r)))
    (hK : K2Eq P r z w e₁ e₂ f₁ f₂) (hK' : K2Eq P' r z w e₁ e₂ f₁ f₂) :
    P.rot (G.hd r) r f₁ e₁ = P'.rot (G.hd r) r f₁ e₁ := by
  have A := (k2Eq_tieY_iff P hz₂ he he₁ he₂ hey hfy).mp hK
  have B := (k2Eq_tieY_iff P' hz₂ he he₁ he₂ hey hfy).mp hK'
  have hb₂ := block_legEnd_ne_one P hz₂ he he₁ he₂ hey
  have hb₄ := block_legEnd_ne_one P hw₂ hf hf₁ hf₂ hfy
  have hQP : NoTie (legEnd P r f₂ w) (legEnd P r e₂ z) :=
    noTie_legEnd P w z (ne_of_incident_off hf₂ hw₁ hw₂) (ne_of_incident_off he₂ hz₁ hz₂)
      (fun hne h => hf (eq_of_ends hw₂ hf₁ hfy hf₂ h.1)) hX
  rw [← term_congr hsgn hlt, ← term_congr hsgn hlt, ← term_congr hsgn hlt,
    ← term_congr hsgn hlt, ← legEnd_congr hsgn, ← legEnd_congr hsgn,
    ← between_congr hlt r (noTie_cornerY_left hb₂) (noTie_cornerY_left hb₄) hQP] at B
  have hc : (if P.rot (G.hd r) r f₁ e₁ then (1 : ℤ) else 0) =
      if P'.rot (G.hd r) r f₁ e₁ then 1 else 0 := A.trans B.symm
  revert hc
  cases P.rot (G.hd r) r f₁ e₁ <;> cases P'.rot (G.hd r) r f₁ e₁ <;> simp

end Dec

end ConwayThrackle.Gen.PatternGenLoc
