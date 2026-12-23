import TridiscTetrablockParrott.GammaN.Complete
import TridiscTetrablockParrott.SizeTwoExact

/-!
# Pal's question for `Γ_n`, `n` odd: rational dilation fails with `3 × 3` matrices

S. Pal (arXiv:1712.05707v3, Example 5.11) asks whether every `Γ_n`-contraction consisting of
commuting matrices dilates to a `Γ_n`-unitary. For every odd `n ≥ 3` the row Parrott tuple
`T_j = [[0, a_j], [0, 0]]` on `ℂ¹ ⊕ ℂ²` with `a₁ = (n²(n − 2)/D, 0)`, `a₂ = (0, n(n − 1)/D)`,
`a_j = 0` for `j ≥ 3`, `D = n² − 2n + 2`, commutes, has `Γ_n` as a spectral set (`specN`), has
`Γ_n` not as a complete spectral set (`ncompN`) and has no normal dilation with joint spectrum in
the distinguished boundary `bΓ_n` (`not_hasNormalDilationN`): the answer is "no" for odd `n`, with
`3 × 3` matrices (`gammaN_odd_failure`). Size `3` is the least matrix size of a failure on `Γ_n`
for odd `n`, since in dimension at most two a spectral set is a complete spectral set
(`isLeast_gammaFailureSizes`). The spectral clause holds for every `n ≥ 2` (`specN` uses no
parity); the parity enters only through the variance row `rowv_odd`.
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott.GammaN

universe v

/-- **Rational dilation fails on `Γ_n` for every odd `n ≥ 3`, with `3 × 3` matrices.** -/
theorem gammaN_odd_failure {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ T : Fin n → (EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)),
      (∀ i j, Commute (T i) (T j)) ∧ IsRationalSpectralSet (closedSymmetrizedPolydisc n) T ∧
        ¬ IsCompleteRationalSpectralSet (closedSymmetrizedPolydisc n) T ∧
        ¬ HasNormalDilation.{0, v} (distinguishedBoundary (symmetrizedPolydisc n)) T := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨rowParrottN (rowAN m), rowParrottN_commute _, specN m, ncompN m hn,
    not_hasNormalDilationN.{v} m hn⟩

/-- The matrix sizes `k` at which rational dilation fails on `Γ_n`: some commuting `n`-tuple of
`k × k` complex matrices (on `ℂ^k` with its Euclidean norm) has `Γ_n` as a spectral set and not as
a complete spectral set. -/
def gammaFailureSizes (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = k ∧
    ∃ M : Fin n → Matrix ι ι ℂ,
      (∀ i j, Commute (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M i))
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M j))) ∧
        IsRationalSpectralSet (closedSymmetrizedPolydisc n)
          (fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M j)) ∧
        ¬ IsCompleteRationalSpectralSet (closedSymmetrizedPolydisc n)
          (fun j => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M j))}

/-- **For odd `n ≥ 3` the least matrix size of a failure on `Γ_n` is `3`.** -/
theorem isLeast_gammaFailureSizes {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    IsLeast (gammaFailureSizes n) 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨⟨Fin 1 ⊕ Fin 2, inferInstance, inferInstance, by simp,
    fun j => Matrix.fromBlocks 0 (rowAN m j) 0 0, rowParrottN_commute _, specN m, ncompN m hn⟩,
    fun k hk => ?_⟩
  obtain ⟨ι, _, _, hcard, M, hc, hspec, hnot⟩ := hk
  by_contra hlt
  exact hnot (SizeTwo.isCompleteRationalSpectralSet_of_finrank_le_two
    (by rw [finrank_euclideanSpace]; omega) _ hc
    ⟨0, zero_mem_closedSymmetrizedPolydisc _⟩ hspec)

end TridiscTetrablockParrott.GammaN
