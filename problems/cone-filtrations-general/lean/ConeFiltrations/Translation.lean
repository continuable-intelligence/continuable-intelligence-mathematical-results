import ConeFiltrations.Statement

set_option autoImplicit false

/-!
# Translation of a free coordinate

The real points of `W(M)` are invariant under translation of a coordinate outside `M`. A
homogeneous polynomial `F` vanishing on `parametrized M` stays zero there after the translation
`w ↦ w + t e_ν`; the translated polynomial is not homogeneous, but `parametrized M` is closed under
complex scaling, so every homogeneous component of it vanishes on `parametrized M`, and the real
point annihilates each component.
-/

namespace ConeFiltrations

open MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ}

theorem eval_smul_of_isHomogeneous {ι : Type*} {φ : MvPolynomial ι ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (c : ℂ) (w : ι → ℂ) :
    eval (fun i => c * w i) φ = c ^ n * eval w φ := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hφ.degree_eq_sum_deg_support hs]
  ring

/-- A polynomial vanishing on a set closed under complex scaling: every homogeneous component
vanishes there. -/
theorem homogeneousComponent_vanish {ι : Type*} {S : Set (ι → ℂ)}
    (hS : ∀ w ∈ S, ∀ c : ℂ, (fun i => c * w i) ∈ S) {G : MvPolynomial ι ℂ}
    (hG : ∀ w ∈ S, eval w G = 0) (n : ℕ) : ∀ w ∈ S, eval w (homogeneousComponent n G) = 0 := by
  intro w hw
  classical
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (G.totalDegree + 1),
    Polynomial.C (eval w (homogeneousComponent j G)) * Polynomial.X ^ j
  have hp : p = 0 := by
    refine Polynomial.funext fun c => ?_
    rw [Polynomial.eval_zero, ← hG _ (hS w hw c)]
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous j G), mul_comm]
  by_cases hn : n ≤ G.totalDegree
  · have := congrArg (fun q => Polynomial.coeff q n) hp
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single n] at this
    · simpa using this
    · intro j _ hj
      exact if_neg (Ne.symm hj)
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) h
  · rw [homogeneousComponent_eq_zero _ _ (lt_of_not_ge hn), map_zero]

theorem sum_exponent (α : Exponent σ d) : ∑ i, α.1 i = d :=
  (Finset.mem_finsuppAntidiag.1 α.2).1

theorem value_smul (μ : ℂ) (x : σ → ℂ) (α : Exponent σ d) :
    value (fun i => μ * x i) α.1 = μ ^ d * value x α.1 := by
  simp only [value, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_exponent]

/-- With a coordinate outside `M`, the set `parametrized M` is closed under complex scaling. -/
theorem parametrized_smul {M : Set (Exponent σ d)} {ν : Exponent σ d} (hν : ν ∉ M) :
    ∀ w ∈ parametrized M, ∀ c : ℂ, (fun α => c * w α) ∈ parametrized M := by
  rintro w ⟨x, hx⟩ c
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨x, fun α hα => absurd hα ?_⟩
    have : α = ν := by
      apply Subtype.ext
      ext i
      have h1 := Finset.sum_eq_zero_iff.1 (sum_exponent α) i (Finset.mem_univ i)
      have h2 := Finset.sum_eq_zero_iff.1 (sum_exponent ν) i (Finset.mem_univ i)
      rw [h1, h2]
    exact this ▸ hν
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq c hd
    refine ⟨fun i => μ * x i, fun α hα => ?_⟩
    change c * w α = _
    rw [value_smul, hμ, hx α hα]

theorem add_single_mem_parametrized {M : Set (Exponent σ d)} {w : Exponent σ d → ℂ}
    (hw : w ∈ parametrized M) {ν : Exponent σ d} (hν : ν ∉ M) (t : ℂ) :
    w + Pi.single ν t ∈ parametrized M := by
  obtain ⟨x, hx⟩ := hw
  refine ⟨x, fun α hα => ?_⟩
  have : α ≠ ν := fun e => hν (e ▸ hα)
  rw [Pi.add_apply, Pi.single_eq_of_ne this, add_zero, hx α hα]

/-- The real points of `W(M)` are invariant under translation of a coordinate outside `M`. -/
theorem realPoints_add_single {M : Set (Exponent σ d)} {z : Exponent σ d → ℝ}
    (hz : z ∈ realPoints M) {ν : Exponent σ d} (hν : ν ∉ M) (t : ℝ) :
    z + Pi.single ν t ∈ realPoints M := by
  intro k F _ hF
  let T : MvPolynomial (Exponent σ d) ℂ :=
    bind₁ (fun α => X α + C (Pi.single ν (t : ℂ) α)) F
  have hT : ∀ w, eval w T = eval (w + Pi.single ν (t : ℂ)) F := by
    intro w
    change eval₂Hom (RingHom.id ℂ) w (bind₁ _ F) = eval₂Hom (RingHom.id ℂ) _ F
    rw [eval₂Hom_bind₁]
    congr 2
    funext α
    simp
  have hTv : ∀ w ∈ parametrized M, eval w T = 0 := fun w hw => by
    rw [hT]
    exact hF _ (add_single_mem_parametrized hw hν _)
  have hcast : (fun α => (((z + Pi.single ν t : Exponent σ d → ℝ) α : ℝ) : ℂ)) =
      (fun α => (z α : ℂ)) + Pi.single ν (t : ℂ) := by
    funext α
    by_cases h : α = ν
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [hcast, ← hT, ← sum_homogeneousComponent T, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  exact hz n _ (homogeneousComponent_isHomogeneous n T)
    (homogeneousComponent_vanish (parametrized_smul hν) hTv n)

end ConeFiltrations
