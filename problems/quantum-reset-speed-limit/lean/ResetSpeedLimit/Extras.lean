import ResetSpeedLimit.Hamiltonian

/-!
# Further facts stated in the note

Prescribed rates, the constant channel that attains the minimum time, the comparison of ordered
eigenvalues as an equivalence, and the case of equal spectra.
-/

set_option autoImplicit false
set_option linter.unusedDecidableInType false

open MeasureTheory Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace ResetSpeedLimit

variable {n : Type} [Fintype n] [DecidableEq n]

theorem Dmax_nonneg {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) : 0 ≤ Dmax ρ σ := by
  refine le_iInf₂ fun l hl => ?_
  exact_mod_cast nonneg_of_exp_smul_le hρ hσ ((le_exp_smul_iff ρ σ l).1 hl)

/-- With a prescribed rate, `σ` is reached from `ρ` by some positive semidefinite source if and only
if it is reached by a constant replacement channel, if and only if `∫ κ ≥ Dmax ρ σ`. -/
theorem prescribed_rate_iff {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    {κ : ℝ → ℝ} (hT : 0 ≤ T) (hκ : IsRate κ T) :
    ((∃ S r : ℝ → Matrix n n ℂ, (∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) ∧
        IsTrajectory κ S T ρ r ∧ r T = σ) ↔ Dmax ρ σ ≤ (∫ t in (0 : ℝ)..T, κ t : ℝ)) ∧
    ((∃ (τ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ), IsState τ ∧ IsChannel (replacement τ) ∧
        IsTrajectory κ (fun t => replacement τ (r t)) T ρ r ∧ r T = σ) ↔
          Dmax ρ σ ≤ (∫ t in (0 : ℝ)..T, κ t : ℝ)) := by
  have suf : Dmax ρ σ ≤ (∫ t in (0 : ℝ)..T, κ t : ℝ) →
      ∃ (τ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ), IsState τ ∧ IsChannel (replacement τ) ∧
        IsTrajectory κ (fun t => replacement τ (r t)) T ρ r ∧ r T = σ := fun h =>
    sufficiency hρ hσ hT hκ ((Dmax_le_iff hρ hσ _).1 h)
  have toSource : (∃ (τ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ), IsState τ ∧
      IsChannel (replacement τ) ∧ IsTrajectory κ (fun t => replacement τ (r t)) T ρ r ∧
        r T = σ) → ∃ S r : ℝ → Matrix n n ℂ, (∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) ∧
          IsTrajectory κ S T ρ r ∧ r T = σ := by
    rintro ⟨τ, r, -, hc, hr, h⟩
    exact ⟨_, r, (necessity_positive hρ hT hκ
      (Eventually.of_forall fun _ _ => hc.isPositiveTP) hr).2, hr, h⟩
  have nec : (∃ S r : ℝ → Matrix n n ℂ, (∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) ∧
      IsTrajectory κ S T ρ r ∧ r T = σ) → Dmax ρ σ ≤ (∫ t in (0 : ℝ)..T, κ t : ℝ) := by
    rintro ⟨S, r, hS, hr, h⟩
    exact (Dmax_le_iff hρ hσ _).2 (necessity_source hρ hσ hT hκ hS hr h)
  exact ⟨⟨nec, fun h => toSource (suf h)⟩, ⟨fun h => nec (toSource h), suf⟩⟩

/-- The minimum time is attained at unit rate by one constant replacement channel. -/
theorem minTime_attained_constant {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ)
    (h : Dmax ρ σ ≠ ⊤) : ∃ (T : ℝ) (τ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ), 0 ≤ T ∧
      (T : EReal) = minTime ρ σ ∧ IsState τ ∧ IsChannel (replacement τ) ∧
      IsTrajectory (fun _ => 1) (fun t => replacement τ (r t)) T ρ r ∧ r T = σ := by
  have m := main n ρ σ hρ hσ
  obtain ⟨T, hT, -, e⟩ := m.2.2.2.1 h
  obtain ⟨hR, -⟩ := isRate_of_mem (κ := fun _ => 1) measurable_const (by simp) hT
  obtain ⟨τ, r, h1, h2, h3, h4⟩ := sufficiency hρ hσ hT hR
    (by simpa using (Dmax_le_iff hρ hσ T).1 e.ge)
  exact ⟨T, τ, r, hT, e.trans m.2.2.1.symm, h1, h2, h3, h4⟩

/-- Comparison of ordered eigenvalues up to a unitary conjugation. -/
theorem exists_unitary_iff {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) {e : ℝ}
    (he : 0 ≤ e) : (∃ W : Matrix n n ℂ, W ∈ unitary (Matrix n n ℂ) ∧
      e • ρ ≤ W.conjTranspose * σ * W) ↔ ∀ i, e * hρ.eigenvalues₀ i ≤ hσ.eigenvalues₀ i := by
  refine ⟨fun ⟨W, hW, h⟩ => mul_eigenvalues₀_le hρ hσ (Unitary.mem_iff.1 hW).1 he fun v => ?_,
    exists_unitary hρ hσ⟩
  exact (smul_le_iff_quad hρ (Matrix.isHermitian_conjTranspose_mul_mul W hσ) e).1 h v

/-- The spectral quantity vanishes exactly when the spectra agree. -/
theorem spectralDmax_eq_zero_iff {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) :
    spectralDmax hρ.1.1 hσ.1.1 = 0 ↔ hρ.1.1.eigenvalues₀ = hσ.1.1.eigenvalues₀ := by
  refine ⟨fun h => ?_, spectralDmax_eq_zero hρ hσ⟩
  have le := (spectralDmax_le_iff hρ hσ 0).1 (by rw [h]; rfl)
  simp only [neg_zero, Real.exp_zero, one_mul] at le
  have s : ∑ i, hρ.1.1.eigenvalues₀ i = ∑ i, hσ.1.1.eigenvalues₀ i := by
    have e : ∀ {X : Matrix n n ℂ} (hX : IsState X), ∑ i, hX.1.1.eigenvalues₀ i = 1 := fun hX => by
      rw [← sum_eigenvalues hX]
      exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
        hX.1.1.eigenvalues₀).symm
    rw [e hρ, e hσ]
  funext i
  exact (Finset.sum_eq_sum_iff_of_le fun j _ => le j).1 s i (Finset.mem_univ i)

end ResetSpeedLimit
