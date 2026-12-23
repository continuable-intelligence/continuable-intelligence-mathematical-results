import ConwayThrackle.O5GenRot
import ConwayThrackle.O6Restrict

set_option autoImplicit false

/-!
# The pattern of a thrackle of a general graph and its restriction law

* `patternOf T hT : Gen.Pattern (dgraphOf G)`: signs `sgnOf T`; `f <ₑ g` iff `e` meets `f` before
  `g` (`crossParam`, Filković, Definition 2.1); `rot u a b c` iff the end arcs of `a, b, c` at `u`
  meet every small circle about `u` in counterclockwise cyclic order (`o5g_rotP`); the eleven axioms
  of `Gen.Pattern`.
* `o5g_pattern_eq`: two patterns with the same three data fields are equal.
* `o5g_rotP_restrict`, **`o5g_restrict`** (RESTRICT): the pull-back of `patternOf T hT` along the
  inclusion `inclEmb h` of a subgraph is the pattern of the restricted thrackle.
-/

namespace ConwayThrackle.Draw.O5Gen

open Set
open ConwayThrackle.Draw.O6Restrict

variable {V : Type} {G : SimpleGraph V} (T : Thrackle G)

open scoped Classical in
/-- **The pattern of a thrackle without triple points**. -/
noncomputable def patternOf (hT : NoTriple T) : Gen.Pattern (dgraphOf G) where
  sgn := sgnOf T
  lt e f g := decide ((dgraphOf G).Indep e f ∧ (dgraphOf G).Indep e g ∧
    crossParam T e f < crossParam T e g)
  rot u a b c := decide (o5g_rotP T u a b c)
  sgn_unit e f _ := sgnOf_unit T e f
  sgn_anti _ _ h := sgnOf_anti T h
  lt_dom e f g h := by
    have h' := of_decide_eq_true h
    exact ⟨h'.1, h'.2.1⟩
  lt_irrefl e f := decide_eq_false (fun h => lt_irrefl _ h.2.2)
  lt_trans e f g k h1 h2 := by
    have a := of_decide_eq_true h1
    have b := of_decide_eq_true h2
    exact decide_eq_true ⟨a.1, b.2.1, a.2.2.trans b.2.2⟩
  lt_total e f g hf hg hfg := by
    rcases lt_or_gt_of_ne (crossParam_ne T hT hf hg hfg) with h | h
    · exact Or.inl (decide_eq_true ⟨hf, hg, h⟩)
    · exact Or.inr (decide_eq_true ⟨hg, hf, h⟩)
  rot_dom u a b c h := by
    obtain ⟨ha, hb, hc, hab, hbc, hac, -⟩ := of_decide_eq_true h
    exact ⟨(incident_iff a u).2 ha, (incident_iff b u).2 hb, (incident_iff c u).2 hc, hab, hbc,
      hac⟩
  rot_cyc u a b c h := decide_eq_true (o5g_rot_cyc T (of_decide_eq_true h))
  rot_asymm u a b c h := decide_eq_false (o5g_rot_asymm T (of_decide_eq_true h))
  rot_trans u a b c d h1 h2 :=
    decide_eq_true (o5g_rot_trans T (of_decide_eq_true h1) (of_decide_eq_true h2))
  rot_total u a b c ha hb hc h1 h2 h3 := by
    rcases o5g_rot_total T ((incident_iff a u).1 ha) ((incident_iff b u).1 hb)
        ((incident_iff c u).1 hc) h1 h2 h3 with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)

/-- Two patterns with the same data fields are equal. -/
theorem o5g_pattern_eq {W E : Type} {D : Gen.DGraph W E} {P Q : Gen.Pattern D}
    (h1 : P.sgn = Q.sgn) (h2 : P.lt = Q.lt) (h3 : P.rot = Q.rot) : P = Q := by
  cases P
  cases Q
  cases h1
  cases h2
  cases h3
  rfl

variable {G' : SimpleGraph V}

/-- The small-circle rotation of the restricted thrackle is that of the drawing. -/
theorem o5g_rotP_restrict (h : G' ≤ G) (u : V) (a b c : G'.edgeSet) :
    o5g_rotP (restrict h T) u a b c ↔
      o5g_rotP T u (inclEdge h a) (inclEdge h b) (inclEdge h c) := by
  unfold o5g_rotP
  rw [(inclEdge_injective h).ne_iff, (inclEdge_injective h).ne_iff,
    (inclEdge_injective h).ne_iff]
  rfl

open scoped Classical in
/-- **Restriction law (RESTRICT).** The pull-back of the pattern of `T` along the inclusion of
a subgraph is the pattern of the restricted thrackle. -/
theorem o5g_restrict (h : G' ≤ G) (hT : NoTriple T) :
    (inclEmb h).comap (patternOf T hT) =
      patternOf (restrict h T) (noTriple_restrict h T hT) := by
  apply o5g_pattern_eq
  · rfl
  · funext e f g
    change decide (_ ∧ _ ∧ _) = decide (_ ∧ _ ∧ _)
    refine decide_eq_decide.2 ?_
    rw [← (inclEmb h).indep_iff e f, ← (inclEmb h).indep_iff e g]
    rfl
  · funext u a b c
    change decide _ = decide _
    exact decide_eq_decide.2 (o5g_rotP_restrict T h u a b c).symm

end ConwayThrackle.Draw.O5Gen
