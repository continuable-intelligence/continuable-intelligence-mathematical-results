import ConwayThrackle.GenCondT
import ConwayThrackle.GenBridge
import ConwayThrackle.Sanity

set_option autoImplicit false

/-!
# Condition (T) is satisfiable together with (K): the pentagram pattern on `C₅`

Satisfiability witness for `CondT`. The pattern is the pentagram pattern of `Sanity.lean` read on
the general graph `cycleGraph 5` (`ofN1`).

On `C₅` with edges `aₖ = (vₖ, v_{k+1})` every vertex `u = vₖ` carries exactly one triangle up to the
order of `e₁, e₂`: `{e₁, e₂} = {a_{k-1}, a_k}`, `r = a_{k+2}` (`pentagram_triangle` shows one). The
edges other than `e₁, e₂, r` are `a_{k+1}` and `a_{k+3}`; neither meets a side of the triangle in
the sense of Definition 2.2 (`no_side_met`): `a_{k+1}` is crossed before `a_{k+2}` along `a_{k-1}`,
which is entered at its head `u`, and `a_{k+3}` is crossed after `a_{k+2}` along `a_k`, which leaves
`u` at its tail; the other sides are adjacent to them. So every right side of (T) is `0`, and the
zero colouring (`cv = 0`, `ce = 0`) satisfies (T) for every triangle (`condT_pentagram`).
-/

namespace ConwayThrackle.Gen

/-- The pentagram pattern on the general graph `C₅`. -/
abbrev penta : Pattern (cycleGraph 5 (by norm_num)) := ofN1 (by norm_num) RankParity.pentagram

instance (P : Pattern (cycleGraph 5 (by norm_num))) (u : Fin 5) (e₁ e₂ r s f : Fin 5) :
    Decidable (MeetsSide P u e₁ e₂ r s f) := by
  unfold MeetsSide; infer_instance

/-- No edge outside a triangle of the pentagram meets a side of that triangle. -/
theorem no_side_met : ∀ u e₁ e₂ r : Fin 5, e₁ ≠ e₂ → (cycleGraph 5 (by norm_num)).Incident e₁ u →
    (cycleGraph 5 (by norm_num)).Incident e₂ u → (cycleGraph 5 (by norm_num)).Indep r e₁ →
    (cycleGraph 5 (by norm_num)).Indep r e₂ → ∀ e, e ≠ e₁ → e ≠ e₂ → e ≠ r →
    ∀ s, (s = e₁ ∨ s = e₂ ∨ s = r) →
      ¬ ((cycleGraph 5 (by norm_num)).Indep e s ∧ MeetsSide penta u e₁ e₂ r s e) := by
  decide

/-- **(T) holds for the pentagram pattern**, with the zero colouring for every triangle. -/
theorem condT_pentagram : CondT penta := by
  intro u e₁ e₂ r h12 h1 h2 hr1 hr2
  refine ⟨0, fun _ _ => 0, fun _ _ => rfl, ?_⟩
  intro e he1 he2 her p q _ _ _
  have hz : ∀ s ∈ ({e₁, e₂, r} : Finset (Fin 5)),
      ¬ ((cycleGraph 5 (by norm_num)).Indep e s ∧ ext penta e p (.crs s) ∧
        ext penta e (.crs s) q ∧ MeetsSide penta u e₁ e₂ r s e) := by
    rintro s hs ⟨hi, -, -, hm⟩
    have hs' : s = e₁ ∨ s = e₂ ∨ s = r := by simpa using hs
    exact no_side_met u e₁ e₂ r h12 h1 h2 hr1 hr2 e he1 he2 her s hs' ⟨hi, hm⟩
  rw [Finset.sum_eq_zero fun s hs => if_neg (hz s hs)]
  cases p <;> cases q <;> simp [col]

/-- A triangle of the pentagram: `u = v₀`, `e₁ = a₄`, `e₂ = a₀`, `r = a₂` ((T) is not vacuous). -/
theorem pentagram_triangle : (4 : Fin 5) ≠ 0 ∧ (cycleGraph 5 (by norm_num)).Incident 4 0 ∧
    (cycleGraph 5 (by norm_num)).Incident 0 0 ∧ (cycleGraph 5 (by norm_num)).Indep 2 4 ∧
    (cycleGraph 5 (by norm_num)).Indep 2 0 := by
  decide

/-- **Satisfiability of `CondT P ∧ CondK P`** on a graph with a triangle. -/
theorem condTK_satisfiable :
    ∃ P : Pattern (cycleGraph 5 (by norm_num)), CondT P ∧ CondK P :=
  ⟨penta, condT_pentagram, (condK_ofN1 RankParity.pentagram).mpr RankParity.pentagram_condK⟩

end ConwayThrackle.Gen
