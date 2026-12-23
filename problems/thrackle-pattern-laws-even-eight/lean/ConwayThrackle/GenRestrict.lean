import ConwayThrackle.GenFour

set_option autoImplicit false

/-!
# Restriction of (K)-patterns to subgraphs

For an embedding `φ : G' → G` of graphs with directed edges (injective on vertices and on edges,
commuting with tails and heads), the pull-back of an abstract pattern on `G` is an abstract pattern
on `G'` (`DEmb.comap`), and it satisfies (K1), (K2) whenever the given pattern does
(`DEmb.condK1_comap`, `DEmb.condK2_comap`, `DEmb.condK_comap`). Every ingredient of (K) - the leg
ends of Definition 2.4, their cyclic order, the meeting of legs, the signs - is local to the edges
and vertices named in the condition, so the pull-back commutes with each of them (`map_legEnd`,
`map_prec`, `map_between`, `meetsLeg_comap`, `term_comap`, `epsIn_comap`).

Consequence: whatever a (K)-pattern excludes on a graph (a 4-cycle, two vertex-disjoint odd cycles,
the figure-eights and thetas of the wrong parity) it excludes on every graph containing it
(`GCycle.map` carries cycles along an embedding).
-/

namespace ConwayThrackle.Gen

variable {V E V' E' : Type}

/-- An embedding of graphs with directed edges: injective on vertices and on edges, and an edge
of `G'` goes to an edge of `G` with the images of its tail and head as tail and head. -/
structure DEmb (G' : DGraph V' E') (G : DGraph V E) where
  /-- The map on vertices -/
  fv : V' → V
  /-- The map on edges -/
  fe : E' → E
  fv_inj : Function.Injective fv
  fe_inj : Function.Injective fe
  tl_map : ∀ e, G.tl (fe e) = fv (G'.tl e)
  hd_map : ∀ e, G.hd (fe e) = fv (G'.hd e)

namespace DEmb

variable {G' : DGraph V' E'} {G : DGraph V E} (φ : DEmb G' G)

theorem incident_iff (e : E') (z : V') : G.Incident (φ.fe e) (φ.fv z) ↔ G'.Incident e z := by
  unfold DGraph.Incident
  rw [φ.tl_map, φ.hd_map, φ.fv_inj.eq_iff, φ.fv_inj.eq_iff]

theorem indep_iff (e f : E') : G.Indep (φ.fe e) (φ.fe f) ↔ G'.Indep e f := by
  unfold DGraph.Indep
  simp only [φ.tl_map, φ.hd_map, ne_eq, φ.fv_inj.eq_iff, φ.fe_inj.eq_iff]

/-- The pull-back of an abstract pattern along an embedding. -/
def comap (P : Pattern G) : Pattern G' where
  sgn e f := P.sgn (φ.fe e) (φ.fe f)
  lt e f g := P.lt (φ.fe e) (φ.fe f) (φ.fe g)
  rot u a b c := P.rot (φ.fv u) (φ.fe a) (φ.fe b) (φ.fe c)
  sgn_unit e f h := P.sgn_unit _ _ ((φ.indep_iff e f).mpr h)
  sgn_anti e f h := P.sgn_anti _ _ ((φ.indep_iff e f).mpr h)
  lt_dom e f g h := by
    obtain ⟨h1, h2⟩ := P.lt_dom _ _ _ h
    exact ⟨(φ.indep_iff e f).mp h1, (φ.indep_iff e g).mp h2⟩
  lt_irrefl e f := P.lt_irrefl _ _
  lt_trans e f g h := P.lt_trans _ _ _ _
  lt_total e f g h1 h2 h3 :=
    P.lt_total _ _ _ ((φ.indep_iff e f).mpr h1) ((φ.indep_iff e g).mpr h2) (φ.fe_inj.ne h3)
  rot_dom u a b c h := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P.rot_dom _ _ _ _ h
    exact ⟨(φ.incident_iff a u).mp h1, (φ.incident_iff b u).mp h2, (φ.incident_iff c u).mp h3,
      fun x => h4 (congrArg φ.fe x), fun x => h5 (congrArg φ.fe x), fun x => h6 (congrArg φ.fe x)⟩
  rot_cyc u a b c := P.rot_cyc _ _ _ _
  rot_asymm u a b c := P.rot_asymm _ _ _ _
  rot_trans u a b c d := P.rot_trans _ _ _ _ _
  rot_total u a b c ha hb hc h1 h2 h3 :=
    P.rot_total _ _ _ _ ((φ.incident_iff a u).mpr ha) ((φ.incident_iff b u).mpr hb)
      ((φ.incident_iff c u).mpr hc) (φ.fe_inj.ne h1) (φ.fe_inj.ne h2) (φ.fe_inj.ne h3)

/-- The image of a leg end. -/
def mapEnd : LegEnd E' → LegEnd E
  | .left e => .left (φ.fe e)
  | .cornerY e => .cornerY (φ.fe e)
  | .right e => .right (φ.fe e)
  | .cornerX e => .cornerX (φ.fe e)

variable (P : Pattern G)

theorem map_prec (r : E') (X Y : LegEnd E') :
    prec (φ.comap P) r X Y = prec P (φ.fe r) (φ.mapEnd X) (φ.mapEnd Y) := by
  cases X <;> cases Y
  all_goals first
    | rfl
    | exact (congrArg (fun u => P.rot u (φ.fe r) _ _) (φ.hd_map r)).symm
    | exact (congrArg (fun u => P.rot u (φ.fe r) _ _) (φ.tl_map r)).symm

theorem map_between (r : E') (X P₁ P₂ : LegEnd E') :
    between (φ.comap P) r X P₁ P₂ =
      between P (φ.fe r) (φ.mapEnd X) (φ.mapEnd P₁) (φ.mapEnd P₂) := by
  unfold between
  simp only [φ.map_prec]

variable [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']

theorem map_legEnd (r e : E') (z : V') :
    φ.mapEnd (legEnd (φ.comap P) r e z) = legEnd P (φ.fe r) (φ.fe e) (φ.fv z) := by
  unfold legEnd
  by_cases hi : G'.Indep e r
  · rw [if_pos hi, if_pos ((φ.indep_iff e r).mpr hi), φ.tl_map]
    have hz : decide (φ.fv z = φ.fv (G'.tl e)) = decide (z = G'.tl e) := by
      simp only [φ.fv_inj.eq_iff]
    rw [hz]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  · rw [if_neg hi, if_neg (fun h => hi ((φ.indep_iff e r).mp h))]
    by_cases hy : G'.Incident e (G'.hd r)
    · rw [if_pos hy, if_pos (by rw [φ.hd_map]; exact (φ.incident_iff e _).mpr hy)]
      rfl
    · rw [if_neg hy, if_neg (by rw [φ.hd_map]; exact fun h => hy ((φ.incident_iff e _).mp h))]
      rfl

omit [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E'] in
theorem meetsLeg_comap (r e : E') (z : V') (f : E') :
    MeetsLeg (φ.comap P) r e z f ↔ MeetsLeg P (φ.fe r) (φ.fe e) (φ.fv z) (φ.fe f) := by
  unfold MeetsLeg
  rw [φ.indep_iff, φ.tl_map, φ.hd_map, φ.fv_inj.eq_iff, φ.fv_inj.eq_iff]
  rfl

theorem term_comap (r : E') (z w : V') (e f : E') (εe εf : ℤ) :
    term (φ.comap P) r z w e f εe εf =
      term P (φ.fe r) (φ.fv z) (φ.fv w) (φ.fe e) (φ.fe f) εe εf := by
  unfold term
  have hc : (G'.Indep e f ∧ MeetsLeg (φ.comap P) r e z f ∧ MeetsLeg (φ.comap P) r f w e) ↔
      (G.Indep (φ.fe e) (φ.fe f) ∧ MeetsLeg P (φ.fe r) (φ.fe e) (φ.fv z) (φ.fe f) ∧
        MeetsLeg P (φ.fe r) (φ.fe f) (φ.fv w) (φ.fe e)) := by
    rw [φ.indep_iff, φ.meetsLeg_comap, φ.meetsLeg_comap]
  by_cases h : G'.Indep e f ∧ MeetsLeg (φ.comap P) r e z f ∧ MeetsLeg (φ.comap P) r f w e
  · rw [if_pos h, if_pos (hc.mp h)]
    rfl
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

omit [DecidableEq E] [DecidableEq E'] in
theorem epsIn_comap (e : E') (z : V') : epsIn G (φ.fe e) (φ.fv z) = epsIn G' e z := by
  simp only [epsIn, φ.hd_map, φ.fv_inj.eq_iff]

omit [DecidableEq E] [DecidableEq E'] in
theorem epsOut_comap (e : E') (z : V') : epsOut G (φ.fe e) (φ.fv z) = epsOut G' e z := by
  simp only [epsOut, φ.tl_map, φ.fv_inj.eq_iff]

/-- **(K1) restricts to subgraphs.** -/
theorem condK1_comap (h : CondK1 P) : CondK1 (φ.comap P) := by
  intro r z hz1 hz2 a b c hrot
  have k := h (φ.fe r) (φ.fv z) (by rw [φ.tl_map]; exact φ.fv_inj.ne hz1)
    (by rw [φ.hd_map]; exact φ.fv_inj.ne hz2) (φ.fe a) (φ.fe b) (φ.fe c) hrot
  rw [φ.map_between, φ.map_legEnd, φ.map_legEnd, φ.map_legEnd]
  exact k

/-- **(K2) restricts to subgraphs.** -/
theorem condK2_comap (h : CondK2 P) : CondK2 (φ.comap P) := by
  intro r z w hzw hz1 hz2 hw1 hw2 e₁ e₂ f₁ f₂ he he1 he2 hf hf1 hf2
  have k := h (φ.fe r) (φ.fv z) (φ.fv w) (φ.fv_inj.ne hzw)
    (by rw [φ.tl_map]; exact φ.fv_inj.ne hz1) (by rw [φ.hd_map]; exact φ.fv_inj.ne hz2)
    (by rw [φ.tl_map]; exact φ.fv_inj.ne hw1) (by rw [φ.hd_map]; exact φ.fv_inj.ne hw2)
    (φ.fe e₁) (φ.fe e₂) (φ.fe f₁) (φ.fe f₂) (φ.fe_inj.ne he) ((φ.incident_iff _ _).mpr he1)
    ((φ.incident_iff _ _).mpr he2) (φ.fe_inj.ne hf) ((φ.incident_iff _ _).mpr hf1)
    ((φ.incident_iff _ _).mpr hf2)
  rw [φ.epsIn_comap, φ.epsIn_comap, φ.epsOut_comap, φ.epsOut_comap] at k
  rw [φ.term_comap, φ.term_comap, φ.term_comap, φ.term_comap, φ.map_between, φ.map_between,
    φ.map_legEnd, φ.map_legEnd, φ.map_legEnd, φ.map_legEnd]
  exact k

/-- **(K) restricts to subgraphs**. -/
theorem condK_comap (h : CondK P) : CondK (φ.comap P) :=
  ⟨φ.condK1_comap P h.1, φ.condK2_comap P h.2⟩

end DEmb

/-- A cycle of `G'` carried along an embedding `G' → G`. -/
def GCycle.map {G' : DGraph V' E'} {G : DGraph V E} (φ : DEmb G' G) {p : ℕ} (C : GCycle G' p) :
    GCycle G p where
  v k := φ.fv (C.v k)
  a k := φ.fe (C.a k)
  v_inj := φ.fv_inj.comp C.v_inj
  a_ends k := by
    rw [φ.tl_map, φ.hd_map, φ.fv_inj.eq_iff, φ.fv_inj.eq_iff, φ.fv_inj.eq_iff,
      φ.fv_inj.eq_iff]
    exact C.a_ends k

/-- **A graph that contains a 4-cycle has no (K2)-pattern, through any embedding**: if `G'`
embeds in `G` and `G'` has a 4-cycle, no pattern on `G` satisfies (K2). -/
theorem no_four_cycle_of_emb [DecidableEq V] [DecidableEq E] {G' : DGraph V' E'}
    {G : DGraph V E} (φ : DEmb G' G) (P : Pattern G) (hK : CondK2 P) (C : GCycle G' 4) : False :=
  no_four_cycle P hK (C.map φ)

end ConwayThrackle.Gen
