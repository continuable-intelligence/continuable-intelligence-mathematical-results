import Mathlib
import HadwigerNelsonSeven.CircleTwoCertificate

set_option autoImplicit false

/-!
# The five-chromatic core of a two-coloured circle law

`exists_offCore_of_circlePair`: if every proper 6-colouring of the plane puts a point of the unit
circle outside `{a, b}` with `a ≠ b`, then some finite set off the circle has no proper
4-colouring of its unit pairs. By compactness (`listCert_iff`) the hypothesis gives one finite
certificate; a proper 4-colouring of its part off the circle and the side law on the circle would
give a proper 6-colouring of the certificate with the circle inside `{a, b}`
(`exists_circlePair_colouring`).
-/

namespace HadwigerNelsonSeven

/-- **The core law of a two-coloured circle.** The circle law for one pair `a ≠ b` gives a finite
set off the unit circle with no proper 4-colouring. -/
theorem exists_offCore_of_circlePair {a b : Fin 6} (hab : a ≠ b)
    (h : ∀ col : Plane → Fin 6, IsProperColouring col →
      ∃ v : Plane, ‖v‖ = 1 ∧ col v ≠ a ∧ col v ≠ b) :
    ∃ W : Finset Plane, (∀ w ∈ W, ‖w‖ ≠ 1) ∧
      ¬ ∃ col : Plane → Fin 4, ∀ v ∈ W, ∀ w ∈ W, dist v w = 1 → col v ≠ col w := by
  classical
  have hL : ListCert {a, b} := by
    rw [listCert_iff]
    rintro ⟨col, hcol, hcirc⟩
    obtain ⟨v, hv1, hva, hvb⟩ := h col hcol
    have hm := hcirc v hv1
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e
    · exact hva e
    · exact hvb e
  obtain ⟨V, hV⟩ := hL
  refine ⟨V.filter fun v => ‖v‖ ≠ 1, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rintro ⟨c4, hc4⟩
  obtain ⟨col, hcol, hcirc⟩ := exists_circlePair_colouring hab (V := V)
    ⟨c4, fun v hv w hw hv1 hw1 hvw =>
      hc4 v (Finset.mem_filter.2 ⟨hv, hv1⟩) w (Finset.mem_filter.2 ⟨hw, hw1⟩) hvw⟩
  obtain ⟨v, -, hv1, hvT⟩ := hV col hcol
  rcases hcirc v hv1 with e | e
  · exact hvT (by rw [e]; simp)
  · exact hvT (by rw [e]; simp)

end HadwigerNelsonSeven
