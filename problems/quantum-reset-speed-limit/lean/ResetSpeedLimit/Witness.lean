import ResetSpeedLimit.Hamiltonian

/-!
# Models of the hypotheses

One model serves every hypothesis of both statements: a qubit in the pure state `|0⟩⟨0|` relaxes
at unit rate towards `|1⟩⟨1|` for the time `ln 2` and ends in the maximally mixed state; the
Hamiltonian is `|0⟩⟨0|`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace ResetSpeedLimit.Model

/-- The initial state `|0⟩⟨0|`. -/
def ρ : Matrix (Fin 2) (Fin 2) ℂ := pure ![1, 0]

/-- The reset state `|1⟩⟨1|`. -/
def τ : Matrix (Fin 2) (Fin 2) ℂ := pure ![0, 1]

theorem ρ_eq : ρ = !![1, 0; 0, 0] := by
  ext i j
  simp only [ρ, pure, Matrix.vecMulVec_apply, Pi.star_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem τ_eq : τ = !![0, 0; 0, 1] := by
  ext i j
  simp only [τ, pure, Matrix.vecMulVec_apply, Pi.star_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The relaxation at unit rate. -/
noncomputable def r (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  τ + Real.exp (-∫ _ in (0 : ℝ)..t, (1 : ℝ)) • (ρ - τ)

/-- The time `ln 2`. -/
noncomputable def T : ℝ := Real.log 2

/-- The final state. -/
noncomputable def σ : Matrix (Fin 2) (Fin 2) ℂ := r T

theorem T_pos : 0 < T := Real.log_pos (by norm_num)

theorem isState_ρ : IsState ρ := isState_pure (by simp [dotProduct])

theorem isState_τ : IsState τ := isState_pure (by simp [dotProduct])

theorem isRate : IsRate (fun _ => 1) T :=
  (isRate_of_mem measurable_const (by simp) T_pos.le).1

theorem trajectory : IsTrajectory (fun _ => 1) (fun t => replacement τ (r t)) T ρ r :=
  replacement_trajectory isState_ρ isState_τ T_pos.le isRate

theorem isState_r : ∀ t ∈ Icc 0 T, IsState (r t) :=
  (necessity_positive (Φ := fun _ => replacement τ) isState_ρ T_pos.le isRate
    (Eventually.of_forall fun _ _ => (isChannel_replacement isState_τ).isPositiveTP)
    trajectory).1

theorem isState_σ : IsState σ := isState_r T ⟨T_pos.le, le_rfl⟩

theorem positive : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (replacement τ) :=
  Eventually.of_forall fun _ _ => (isChannel_replacement isState_τ).isPositiveTP

theorem source : ∀ᵐ t, t ∈ Icc 0 T → (replacement τ (r t)).PosSemidef :=
  Eventually.of_forall fun t ht =>
    (isChannel_replacement isState_τ).isPositiveTP.1 _ (isState_r t ht).1

theorem inequality : Real.exp (-∫ _ in (0 : ℝ)..T, (1 : ℝ)) • ρ ≤ σ :=
  necessity_source isState_ρ isState_σ T_pos.le isRate source trajectory rfl

theorem hamiltonian : IsHamiltonianTrajectory (fun _ => ρ) (fun _ => 1)
    (fun t => replacement τ (r t)) T ρ r := by
  have c1 : ρ * τ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ_eq, τ_eq]
  have c2 : τ * ρ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ_eq, τ_eq]
  have c : ∀ t, ρ * r t - r t * ρ = 0 := fun t => by
    simp [r, mul_add, add_mul, mul_sub, sub_mul, c1, c2]
  have h := trajectory
  simpa only [IsHamiltonianTrajectory, IsTrajectory, c, smul_zero, zero_add] using h

theorem isHermitian : ∀ᵐ t : ℝ, t ∈ Icc 0 T → ρ.IsHermitian :=
  Eventually.of_forall fun _ _ => isState_ρ.1.1

theorem eigenvalue_inequality (i : Fin (Fintype.card (Fin 2))) :
    Real.exp (-∫ _ in (0 : ℝ)..T, (1 : ℝ)) * isState_ρ.1.1.eigenvalues₀ i ≤
      isState_σ.1.1.eigenvalues₀ i :=
  necessity_hamiltonian isState_ρ isState_σ T_pos.le isHermitian intervalIntegrable_const isRate
    source hamiltonian rfl i

theorem Dmax_ne_top : Dmax ρ σ ≠ ⊤ := by
  have h := (Dmax_le_iff isState_ρ isState_σ T).2 (by simpa using inequality)
  exact ne_top_of_le_ne_top (EReal.coe_ne_top T) h

theorem spectralDmax_ne_top : spectralDmax isState_ρ.1.1 isState_σ.1.1 ≠ ⊤ := by
  have h := (spectralDmax_le_iff isState_ρ isState_σ T).2 (by simpa using eigenvalue_inequality)
  exact ne_top_of_le_ne_top (EReal.coe_ne_top T) h

theorem spectralDmax_pos : 0 < spectralDmax isState_ρ.1.1 isState_σ.1.1 := by
  by_contra h
  have le := (spectralDmax_le_iff isState_ρ isState_σ 0).1 (by exact_mod_cast not_lt.1 h)
  have le' : ∀ j ∈ Finset.univ,
      isState_ρ.1.1.eigenvalues j ≤ isState_σ.1.1.eigenvalues j := fun j _ => by
    have := le ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)
    simpa [Matrix.IsHermitian.eigenvalues] using this
  have eq := (Finset.sum_eq_sum_iff_of_le le').1
    ((sum_eigenvalues isState_ρ).trans (sum_eigenvalues isState_σ).symm)
  have det : ρ.det = σ.det := by
    rw [isState_ρ.1.1.det_eq_prod_eigenvalues, isState_σ.1.1.det_eq_prod_eigenvalues]
    exact Finset.prod_congr rfl fun j hj => by rw [eq j hj]
  have e : Real.exp (-∫ _ in (0 : ℝ)..T, (1 : ℝ)) = 1 / 2 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, T, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  rw [σ, r, e] at det
  norm_num [Matrix.det_fin_two, ρ_eq, τ_eq] at det

/-- The hypotheses of `Statement` have a model. -/
theorem statement_witness :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (ρ σ : Matrix n n ℂ)
      (_ : IsState ρ) (_ : IsState σ),
      (∃ (T : ℝ) (_ : 0 ≤ T), True) ∧
      (∃ (T : ℝ) (_ : 0 ≤ T), True) ∧
      (∃ (_ : Dmax ρ σ ≠ ⊤), True) ∧
      (∃ (T : ℝ) (κ : ℝ → ℝ) (S r : ℝ → Matrix n n ℂ) (_ : 0 ≤ T) (_ : IsRate κ T)
        (_ : ∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) (_ : IsTrajectory κ S T ρ r)
        (_ : r T = σ), True) ∧
      (∃ (T : ℝ) (κ : ℝ → ℝ) (Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (r : ℝ → Matrix n n ℂ)
        (_ : 0 ≤ T) (_ : IsRate κ T) (_ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
        (_ : IsTrajectory κ (fun t => Φ t (r t)) T ρ r),
        (∃ (t : ℝ) (_ : t ∈ Icc 0 T), True) ∧ ∃ (_ : r T = σ), True) ∧
      ∃ (T : ℝ) (κ : ℝ → ℝ) (_ : 0 ≤ T) (_ : IsRate κ T)
        (_ : Real.exp (-∫ t in (0 : ℝ)..T, κ t) • ρ ≤ σ), True :=
  ⟨Fin 2, inferInstance, inferInstance, ρ, σ, isState_ρ, isState_σ,
    ⟨T, T_pos.le, trivial⟩, ⟨T, T_pos.le, trivial⟩, ⟨Dmax_ne_top, trivial⟩,
    ⟨T, fun _ => 1, fun t => replacement τ (r t), r, T_pos.le, isRate, source, trajectory, rfl,
      trivial⟩,
    ⟨T, fun _ => 1, fun _ => replacement τ, r, T_pos.le, isRate, positive, trajectory,
      ⟨T, ⟨T_pos.le, le_rfl⟩, trivial⟩, rfl, trivial⟩,
    ⟨T, fun _ => 1, T_pos.le, isRate, inequality, trivial⟩⟩

/-- The hypotheses of `StatementHamiltonian` have a model. -/
theorem statement_hamiltonian_witness :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (ρ σ : Matrix n n ℂ)
      (hρ : IsState ρ) (hσ : IsState σ),
      (∃ (T : ℝ) (_ : 0 < T), True) ∧
      (∃ (T : ℝ) (_ : 0 < T), True) ∧
      (∃ (_ : 0 < spectralDmax hρ.1.1 hσ.1.1) (_ : spectralDmax hρ.1.1 hσ.1.1 ≠ ⊤), True) ∧
      (∃ (T : ℝ) (H : ℝ → Matrix n n ℂ) (κ : ℝ → ℝ) (S r : ℝ → Matrix n n ℂ) (_ : 0 ≤ T)
        (_ : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) (_ : IntervalIntegrable H volume 0 T)
        (_ : IsRate κ T) (_ : ∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef)
        (_ : IsHamiltonianTrajectory H κ S T ρ r) (_ : r T = σ)
        (_ : Fin (Fintype.card n)), True) ∧
      (∃ (T : ℝ) (H : ℝ → Matrix n n ℂ) (κ : ℝ → ℝ) (Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
        (r : ℝ → Matrix n n ℂ) (_ : 0 ≤ T) (_ : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian)
        (_ : IntervalIntegrable H volume 0 T) (_ : IsRate κ T)
        (_ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
        (_ : IsHamiltonianTrajectory H κ (fun t => Φ t (r t)) T ρ r),
        (∃ (t : ℝ) (_ : t ∈ Icc 0 T), True) ∧
          ∃ (_ : r T = σ) (_ : Fin (Fintype.card n)), True) ∧
      ∃ (T : ℝ) (κ : ℝ → ℝ) (_ : 0 < T) (_ : IsRate κ T)
        (_ : ∀ i, Real.exp (-∫ t in (0 : ℝ)..T, κ t) * hρ.1.1.eigenvalues₀ i ≤
          hσ.1.1.eigenvalues₀ i), True :=
  ⟨Fin 2, inferInstance, inferInstance, ρ, σ, isState_ρ, isState_σ,
    ⟨T, T_pos, trivial⟩, ⟨T, T_pos, trivial⟩, ⟨spectralDmax_pos, spectralDmax_ne_top, trivial⟩,
    ⟨T, fun _ => ρ, fun _ => 1, fun t => replacement τ (r t), r, T_pos.le, isHermitian,
      intervalIntegrable_const, isRate, source, hamiltonian, rfl, ⟨0, by simp⟩, trivial⟩,
    ⟨T, fun _ => ρ, fun _ => 1, fun _ => replacement τ, r, T_pos.le, isHermitian,
      intervalIntegrable_const, isRate, positive, hamiltonian,
      ⟨T, ⟨T_pos.le, le_rfl⟩, trivial⟩, rfl, ⟨0, by simp⟩, trivial⟩,
    ⟨T, fun _ => 1, T_pos, isRate, eigenvalue_inequality, trivial⟩⟩

end ResetSpeedLimit.Model
