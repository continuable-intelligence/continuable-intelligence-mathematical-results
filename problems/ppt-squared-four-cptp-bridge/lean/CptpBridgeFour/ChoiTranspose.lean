import CptpBridgeFour.Statement

/-!
# The partial transpose of a Choi matrix

The partial transpose of the Choi matrix of `Φ` is the Choi matrix of `ϑ ∘ Φ`, where `ϑ` is the
transpose map. So `IsPPT Φ` says that the Choi matrices of `Φ` and of `ϑ ∘ Φ` are positive
semidefinite: complete positivity and complete copositivity in the source's sense, under Choi's
theorem (cited in the note, not proved here).
-/

namespace CptpBridgeFour

/-- `Γ(C_Φ) = C_{ϑ ∘ Φ}`: the partial transpose of the Choi matrix is the Choi matrix of the
transpose map after `Φ`. -/
theorem partialTranspose_choi (Φ : Mat →ₗ[ℂ] Mat) :
    partialTranspose (choi Φ) =
      choi ((Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ Φ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rfl

end CptpBridgeFour
