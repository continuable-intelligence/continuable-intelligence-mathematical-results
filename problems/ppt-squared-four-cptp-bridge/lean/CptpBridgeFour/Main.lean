import CptpBridgeFour.Normalize

/-!
# The main theorem

(→) Write `Ψ = Ψ' ∘ Ad B` and `Ad B ∘ Φ = Φ' ∘ Ad C` with `Φ'`, `Ψ'` PPT and trace preserving
(`normalize`; `Ad B ∘ Φ` is PPT by `ppt_adMap_comp`). Then `Ψ ∘ Φ = (Ψ' ∘ Φ') ∘ Ad C`, and
pre-composition with a congruence keeps entanglement breaking (`eb_comp_adMap`).
(←) The trace hypotheses are dropped.
-/

set_option autoImplicit false

namespace CptpBridgeFour

/-- At `(4, 4, 4)` the trace-preserving form of the PPT squared conjecture is equivalent to the
form for arbitrary completely positive, completely copositive pairs. -/
theorem main : Statement := by
  constructor
  · intro H Φ Ψ hΦ hΨ
    obtain ⟨Ψ', B, hΨ'p, hΨ't, rfl⟩ := normalize Ψ hΨ
    obtain ⟨Φ', C, hΦ'p, hΦ't, hΦe⟩ := normalize (adMap B ∘ₗ Φ) (ppt_adMap_comp Φ B hΦ)
    have e : (Ψ' ∘ₗ adMap B) ∘ₗ Φ = (Ψ' ∘ₗ Φ') ∘ₗ adMap C := by
      rw [LinearMap.comp_assoc, hΦe, ← LinearMap.comp_assoc]
    rw [e]
    exact eb_comp_adMap _ C (H Φ' Ψ' hΦ'p hΨ'p hΦ't hΨ't)
  · intro H Φ Ψ hΦ hΨ _ _
    exact H Φ Ψ hΦ hΨ

end CptpBridgeFour
