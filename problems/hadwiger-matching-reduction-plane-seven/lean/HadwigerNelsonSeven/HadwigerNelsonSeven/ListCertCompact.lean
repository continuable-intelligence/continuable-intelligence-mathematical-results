import Mathlib
import HadwigerNelsonSeven.RealizedAnnulusRigid

set_option autoImplicit false

/-!
# List certificates by compactness

`exists_colouring_of_finite_lists`: a list constraint `L : Plane → Fin 6 → Prop` that every finite
set of points meets together with properness on its unit pairs is met by one proper colouring of
the whole plane (Tychonoff: `Plane → Fin 6` is compact, the constraint of one pair of points is
closed).

`listCert_iff`: `ListCert T0` holds exactly when no proper 6-colouring of the plane, measurable or
not, colours the unit circle about the origin inside `T0`.

`listCert_of_not_colourable`: the first conjunct of the Statement (no proper 6-colouring of the
plane) gives every certificate, hence `TLA` and `M1Realized`. Conversely
`exists_circleTriple_of_not_tla`: a counterexample to `TLA` (a measurable weak 6-colouring with a
unit annulus asymptotically in three labels) gives a proper 6-colouring of the plane with a unit
circle in three colours.
-/

namespace HadwigerNelsonSeven

open Set

/-- **Compactness for list colourings of the plane.** -/
theorem exists_colouring_of_finite_lists {L : Plane → Fin 6 → Prop}
    (h : ∀ V : Finset Plane, ∃ col : Plane → Fin 6,
      (∀ v ∈ V, ∀ w ∈ V, dist v w = 1 → col v ≠ col w) ∧ ∀ v ∈ V, L v (col v)) :
    ∃ col : Plane → Fin 6, IsProperColouring col ∧ ∀ v, L v (col v) := by
  have hS : ∀ xy : Plane × Plane, IsClosed
      {col : Plane → Fin 6 | (dist xy.1 xy.2 = 1 → col xy.1 ≠ col xy.2) ∧ L xy.1 (col xy.1)} := by
    intro xy
    have hcont : Continuous fun col : Plane → Fin 6 => (col xy.1, col xy.2) :=
      (continuous_apply xy.1).prodMk (continuous_apply xy.2)
    exact (isClosed_discrete
      {q : Fin 6 × Fin 6 | (dist xy.1 xy.2 = 1 → q.1 ≠ q.2) ∧ L xy.1 q.1}).preimage hcont
  obtain ⟨col, -, hcol⟩ := isCompact_univ.inter_iInter_nonempty _ hS fun u => by
    classical
    obtain ⟨col, hp, hL⟩ := h (u.image Prod.fst ∪ u.image Prod.snd)
    refine ⟨col, mem_univ _, mem_iInter₂.2 fun xy hxy => ⟨fun hd => ?_, ?_⟩⟩
    · exact hp xy.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxy))
        xy.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxy)) hd
    · exact hL xy.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxy))
  rw [mem_iInter] at hcol
  exact ⟨col, fun x y hxy => (hcol (x, y)).1 hxy, fun v => (hcol (v, v)).2⟩

/-- **A list certificate is the negation of one colouring of the plane.** -/
theorem listCert_iff (T0 : Finset (Fin 6)) :
    ListCert T0 ↔
      ¬ ∃ col : Plane → Fin 6, IsProperColouring col ∧ ∀ v : Plane, ‖v‖ = 1 → col v ∈ T0 := by
  constructor
  · rintro ⟨V, hV⟩ ⟨col, hcol, hcirc⟩
    obtain ⟨v, -, hv1, hvT⟩ := hV col fun v _ w _ hvw => hcol v w hvw
    exact hvT (hcirc v hv1)
  · intro hno
    by_contra hL
    refine hno (exists_colouring_of_finite_lists (L := fun v i => ‖v‖ = 1 → i ∈ T0) fun V => ?_)
    by_contra hV
    refine hL ⟨V, fun col hcol => ?_⟩
    by_contra hall
    refine hV ⟨col, hcol, fun v hv hv1 => ?_⟩
    by_contra hvT
    exact hall ⟨v, hv, hv1, hvT⟩

/-- **The first conjunct of the Statement gives every certificate.** -/
theorem listCert_of_not_colourable (h : ¬ ∃ c : Plane → Fin 6, IsProperColouring c)
    (T0 : Finset (Fin 6)) : ListCert T0 :=
  (listCert_iff T0).2 fun ⟨col, hcol, _⟩ => h ⟨col, hcol⟩

/-- **No proper 6-colouring of the plane gives `TLA`.** -/
theorem tla_of_not_colourable (h : ¬ ∃ c : Plane → Fin 6, IsProperColouring c) : TLA :=
  tla_of_listCert fun T _ => listCert_of_not_colourable h T

/-- **No proper 6-colouring of the plane gives `M1Realized`.** -/
theorem m1Realized_of_not_colourable (h : ¬ ∃ c : Plane → Fin 6, IsProperColouring c) :
    M1Realized :=
  m1Realized_of_tla (tla_of_not_colourable h)

/-- If no proper 6-colouring of the plane colours the unit circle inside the triple `T0`, then `TLA`
holds. -/
theorem tla_of_no_circleTriple {T0 : Finset (Fin 6)} (hT0 : T0.card = 3)
    (h : ¬ ∃ col : Plane → Fin 6, IsProperColouring col ∧ ∀ v : Plane, ‖v‖ = 1 → col v ∈ T0) :
    TLA :=
  tla_of_listCert_triple hT0 ((listCert_iff T0).2 h)

/-- **A counterexample to `TLA` gives a proper 6-colouring of the plane with a unit circle in
three colours.** -/
theorem exists_circleTriple_of_not_tla (h : ¬ TLA) :
    ∃ T0 : Finset (Fin 6), T0.card = 3 ∧
      ∃ col : Plane → Fin 6, IsProperColouring col ∧ ∀ v : Plane, ‖v‖ = 1 → col v ∈ T0 := by
  by_contra hno
  exact h (tla_of_listCert fun T hT => (listCert_iff T).2 fun hcol => hno ⟨T, hT, hcol⟩)

/-- **A counterexample to `TLA` gives a proper 6-colouring of the plane.** -/
theorem exists_proper_of_not_tla (h : ¬ TLA) : ∃ col : Plane → Fin 6, IsProperColouring col := by
  obtain ⟨_, _, col, hcol, _⟩ := exists_circleTriple_of_not_tla h
  exact ⟨col, hcol⟩

end HadwigerNelsonSeven
