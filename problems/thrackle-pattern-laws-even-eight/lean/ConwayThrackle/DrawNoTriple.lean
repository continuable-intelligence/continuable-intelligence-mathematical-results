import ConwayThrackle.DrawCross

set_option autoImplicit false

/-!
# Triple points need three pairwise independent edges

`adj_meet`: two different edges with a common end `x` meet exactly in the point of `x`.
`noTriple_iff`: a thrackle has no triple point (`NoTriple`) iff no point off the vertex points lies
on three pairwise independent arcs. `noTriple_of_card_le_five`: on at most five vertices there are
no three pairwise independent edges (they would need six different ends), so every thrackle of such
a graph, in particular of `C₅`, satisfies `NoTriple`.

The injectivity in `noTriple_of_card_le_five` is checked by `fin_cases` on the fixed `Fin 6 × Fin 6`
(one object of constant size).
-/

namespace ConwayThrackle.Draw

open Set

variable {V : Type} {G : SimpleGraph V} (T : Thrackle G)

/-- Two different edges with a common end meet exactly in the point of that end. -/
theorem adj_meet {e f : G.edgeSet} (hne : e ≠ f) {x : V} (hxe : x ∈ (e : Sym2 V))
    (hxf : x ∈ (f : Sym2 V)) : T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 = {T.pos x} := by
  obtain ⟨p, hp, -⟩ := T.meet_once e f hne
  have mem : ∀ g : G.edgeSet, x ∈ (g : Sym2 V) → T.pos x ∈ T.arc g '' Icc 0 1 := by
    intro g hg
    rcases (T.arc_ends g x).1 hg with h | h
    · exact ⟨0, left_mem_Icc.2 zero_le_one, h.symm⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, h.symm⟩
  have hx : T.pos x ∈ T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 := ⟨mem e hxe, mem f hxf⟩
  rw [hp, mem_singleton_iff] at hx
  rw [hp, hx]

/-- A triple point needs three pairwise independent edges. -/
theorem noTriple_iff : NoTriple T ↔ ∀ e f g : G.edgeSet, (dgraphOf G).Indep e f →
    (dgraphOf G).Indep f g → (dgraphOf G).Indep e g →
      T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 ∩ T.arc g '' Icc 0 1 ⊆ range T.pos := by
  constructor
  · intro h e f g hef hfg heg
    exact h e f g hef.1 hfg.1 heg.1
  · intro h e f g hef hfg heg z hz
    by_cases h1 : (dgraphOf G).Indep e f
    · by_cases h2 : (dgraphOf G).Indep f g
      · by_cases h3 : (dgraphOf G).Indep e g
        · exact h e f g h1 h2 h3 hz
        · obtain ⟨x, hxe, hxg⟩ : ∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (g : Sym2 V) := by
            by_contra hc
            push Not at hc
            exact h3 ((indep_iff e g).2 ⟨heg, hc⟩)
          have := adj_meet T heg hxe hxg
          have hz' : z ∈ T.arc e '' Icc 0 1 ∩ T.arc g '' Icc 0 1 := ⟨hz.1.1, hz.2⟩
          rw [this, mem_singleton_iff] at hz'
          exact ⟨x, hz'.symm⟩
      · obtain ⟨x, hxf, hxg⟩ : ∃ x, x ∈ (f : Sym2 V) ∧ x ∈ (g : Sym2 V) := by
          by_contra hc
          push Not at hc
          exact h2 ((indep_iff f g).2 ⟨hfg, hc⟩)
        have := adj_meet T hfg hxf hxg
        have hz' : z ∈ T.arc f '' Icc 0 1 ∩ T.arc g '' Icc 0 1 := ⟨hz.1.2, hz.2⟩
        rw [this, mem_singleton_iff] at hz'
        exact ⟨x, hz'.symm⟩
    · obtain ⟨x, hxe, hxf⟩ : ∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (f : Sym2 V) := by
        by_contra hc
        push Not at hc
        exact h1 ((indep_iff e f).2 ⟨hef, hc⟩)
      have := adj_meet T hef hxe hxf
      rw [this] at hz
      exact ⟨x, (mem_singleton_iff.1 hz.1).symm⟩

/-- On at most five vertices there are no three pairwise independent edges, so every thrackle
has no triple point. -/
theorem noTriple_of_card_le_five [Fintype V] (hV : Fintype.card V ≤ 5) : NoTriple T := by
  rw [noTriple_iff]
  intro e f g hef hfg heg
  exfalso
  obtain ⟨-, a1, a2, a3, a4⟩ := hef
  obtain ⟨-, b1, b2, b3, b4⟩ := hfg
  obtain ⟨-, c1, c2, c3, c4⟩ := heg
  have he := etl_ne_ehd e
  have hf := etl_ne_ehd f
  have hg := etl_ne_ehd g
  let w : Fin 6 → V := ![etl e, ehd e, etl f, ehd f, etl g, ehd g]
  have hw : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [w, dgraphOf, Eq.comm]
  have := Fintype.card_le_of_injective w hw
  simp only [Fintype.card_fin] at this
  omega

end ConwayThrackle.Draw
