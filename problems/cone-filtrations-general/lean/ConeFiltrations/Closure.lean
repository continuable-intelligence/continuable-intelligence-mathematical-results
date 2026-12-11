import ConeFiltrations.Translation

set_option autoImplicit false

/-!
# The real points of `W(M)` as a zero locus, for `d ≥ 1`

For `d ≥ 1` the set `parametrized M` is closed under complex scaling for every `M` (replace `x` by
`μ x` with `μ ^ d = c`), so every homogeneous component of a polynomial vanishing on it vanishes on
it too. Hence `realPoints M`, defined through homogeneous polynomials, is the set of real common
zeros of all polynomials vanishing on `parametrized M`: the real points of its Zariski closure.
-/

namespace ConeFiltrations

open MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- For `d ≥ 1`, `parametrized M` is closed under complex scaling, for every `M`. -/
theorem parametrized_smul_of_pos (hd : 0 < d) (M : Set (Exponent σ d)) :
    ∀ w ∈ parametrized M, ∀ c : ℂ, (fun α => c * w α) ∈ parametrized M := by
  rintro w ⟨x, hx⟩ c
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c hd
  refine ⟨fun i => μ * x i, fun α hα => ?_⟩
  change c * w α = _
  rw [value_smul, hμ, hx α hα]

/-- For `d ≥ 1`, the real points of `W(M)` are the real common zeros of all complex polynomials
vanishing on `parametrized M`. -/
theorem realPoints_eq_zeroLocus (hd : 0 < d) (M : Set (Exponent σ d)) :
    realPoints M = {z | ∀ F : MvPolynomial (Exponent σ d) ℂ,
      (∀ w ∈ parametrized M, MvPolynomial.eval w F = 0) →
        MvPolynomial.eval (fun α => (z α : ℂ)) F = 0} := by
  ext z
  constructor
  · intro hz F hF
    rw [← sum_homogeneousComponent F, map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    exact hz n _ (homogeneousComponent_isHomogeneous n F)
      (homogeneousComponent_vanish (parametrized_smul_of_pos hd M) hF n)
  · intro hz k F _ hF
    exact hz F hF

end ConeFiltrations
