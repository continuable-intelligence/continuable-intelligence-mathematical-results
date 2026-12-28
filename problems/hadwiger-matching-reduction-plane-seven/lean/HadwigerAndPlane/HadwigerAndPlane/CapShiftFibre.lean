import HadwigerAndPlane.CapZeroFibre

set_option autoImplicit false

/-!
# The fibre law of a complete union of shifted graphs

For ZMod 2-modules `W`, `U` and `S = {(x, F x + c) | x ∈ X, c ∈ C}` in `W × U`, with `F` affine
on the triples of `X` (`F x + F y + F (x + y) + F 0 = 0` whenever `x, y, x + y ∈ X`, the
conclusion of `add_add_add_eq_zero_of_shift_union` for complete caps with every nonzero vector in
`3S`):

* `fibre_of_shift_union`: if `S` is complete, then over every `x₀ ∈ X \ {0}` every `u ∈ U` has
  `u + F x₀ ∈ C` or `u + F x₀ = c + c' + F 0` with `c, c' ∈ C`, so `U = C ∪ (F 0 + C + C)` after
  the shift by `F x₀`: the sums over the fibre of `x₀` meet one translate of `C + C` only.
* `graph_iff_shift_union`, `card_le_two_of_graph`, `card_le_two_of_graph_of_cap`: a complete
  graph `{(x, F x) | x ∈ X}` over a set `X` with a nonzero point has `|U| ≤ 2`; for a complete cap
  with every nonzero vector in `3S` the triple law is `add_add_add_eq_zero_of_shift_union`.
-/

namespace HadwigerAndPlane

open Finset

section ShiftFibre

variable {W U : Type} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup U] [Module (ZMod 2) U]

omit [Module (ZMod 2) W] in
/-- Fibre law: in a complete union of shifted graphs with `F` affine on the triples of `X`, every
`u ∈ U` over a nonzero `x₀ ∈ X` has `u + F x₀ ∈ C` or `u + F x₀ = c + c' + F 0` with
`c, c' ∈ C`. -/
theorem fibre_of_shift_union {S : Finset (W × U)} {X : Finset W} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (htri : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X → F x + F y + F (x + y) + F 0 = 0)
    {x₀ : W} (hx₀ : x₀ ∈ X) (hx₀0 : x₀ ≠ 0) (u : U) :
    u + F x₀ ∈ C ∨ ∃ c ∈ C, ∃ c' ∈ C, u + F x₀ = c + c' + F 0 := by
  have hne : ((x₀, u) : W × U) ≠ 0 := fun h => hx₀0 (congrArg Prod.fst h)
  rcases hcomp _ hne with h | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl ((hS _).1 h).2
  · right
    obtain ⟨haX, haC⟩ := (hS a).1 ha
    obtain ⟨hbX, hbC⟩ := (hS b).1 hb
    have h1 : a.1 + b.1 = x₀ := congrArg Prod.fst hab
    have h2 : a.2 + b.2 = u := congrArg Prod.snd hab
    have ht := htri a.1 haX b.1 hbX (by rw [h1]; exact hx₀)
    rw [h1] at ht
    have ht' : F a.1 + F b.1 + F x₀ = F 0 := eq_of_add_eq_zero_of_two ht
    have hF : F x₀ = F a.1 + F b.1 + F 0 :=
      calc F x₀ = F a.1 + F b.1 + (F a.1 + F b.1 + F x₀) := (add_add_self_left _ _).symm
        _ = F a.1 + F b.1 + F 0 := by rw [ht']
    refine ⟨a.2 + F a.1, haC, b.2 + F b.1, hbC, ?_⟩
    rw [← h2, hF]
    abel

omit [AddCommGroup W] [Module (ZMod 2) W] in
/-- A graph `{(x, F x) | x ∈ X}` is the union of shifted graphs with `C = {0}`. -/
theorem graph_iff_shift_union {S : Finset (W × U)} {X : Finset W} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 = F p.1) (p : W × U) :
    p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ ({0} : Finset U) := by
  rw [hS, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, add_self_zmod_two]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, eq_of_add_eq_zero_of_two h2⟩

omit [Module (ZMod 2) W] in
/-- A complete graph `{(x, F x) | x ∈ X}` with `F` affine on the triples of `X` over a set `X`
with a nonzero point has `|U| ≤ 2`. -/
theorem card_le_two_of_graph [Fintype U] {S : Finset (W × U)} {X : Finset W}
    {F : W → U} (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 = F p.1)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (htri : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X → F x + F y + F (x + y) + F 0 = 0)
    {x₀ : W} (hx₀ : x₀ ∈ X) (hx₀0 : x₀ ≠ 0) : Fintype.card U ≤ 2 := by
  classical
  have hsub : (univ : Finset U) ⊆ {F x₀, F x₀ + F 0} := by
    intro u _
    rcases fibre_of_shift_union (graph_iff_shift_union hS) hcomp htri hx₀ hx₀0 u with
      h | ⟨c, hc, c', hc', h⟩
    · rw [mem_singleton] at h
      exact mem_insert.2 (Or.inl (eq_of_add_eq_zero_of_two h))
    · rw [mem_singleton] at hc hc'
      rw [hc, hc', add_zero, zero_add] at h
      refine mem_insert.2 (Or.inr (mem_singleton.2 ?_))
      rw [← h, add_comm u, add_add_self_left]
  have h := card_le_card hsub
  rw [card_univ] at h
  exact h.trans ((card_insert_le _ _).trans (by rw [card_singleton]))

/-- A complete graph cap `{(x, F x) | x ∈ X}` with every nonzero vector in `3S`, over a set `X`
with a nonzero point, has `|U| ≤ 2`. -/
theorem card_le_two_of_graph_of_cap [Fintype U] {S : Finset (W × U)}
    {X : Finset W} {F : W → U} (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 = F p.1)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hap : ∀ f : W × U, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f)
    {x₀ : W} (hx₀ : x₀ ∈ X) (hx₀0 : x₀ ≠ 0) : Fintype.card U ≤ 2 :=
  card_le_two_of_graph hS hcomp
    (fun _ hx _ hy hxy => add_add_add_eq_zero_of_shift_union (graph_iff_shift_union hS) hcap
      hcomp hap hx hy hxy) hx₀ hx₀0

end ShiftFibre

end HadwigerAndPlane
