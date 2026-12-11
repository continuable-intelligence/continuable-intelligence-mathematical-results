import Mathlib

/-!
# Minimum time of reset-type quantum dynamics

States are density matrices on `ℂ^n`, `n` a finite type. The dynamics is
`ρ' = κ_t (Φ_t(ρ) - ρ)` with a measurable rate `0 ≤ κ_t ≤ 1` and quantum channels `Φ_t`, read as
an integral equation. `Statement` asserts that `σ` is reachable from `ρ` within time `T` iff
`e^{-T} ρ ≤ σ`, that the minimum time is the max-relative entropy `D_max(ρ‖σ)` and is attained,
and, for an arbitrary integrable rate, the same with `∫ κ` in place of `T`; necessity is asserted
in a weaker class of dynamics and sufficiency in a stronger one. `StatementHamiltonian` is the
same question with a free Hamiltonian term.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace ResetSpeedLimit

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### States and maps -/

/-- A state of `ℂ^n`: a positive semidefinite matrix of trace one. -/
def IsState (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A quantum channel: a linear map which is completely positive (in the sense of mathlib) and
preserves the trace. -/
def IsChannel (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  (∃ φ : CompletelyPositiveMap (Matrix n n ℂ) (Matrix n n ℂ), φ.toLinearMap = Φ) ∧
    ∀ X, (Φ X).trace = X.trace

/-- A positive trace-preserving linear map; no complete positivity. -/
def IsPositiveTP (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  (∀ X : Matrix n n ℂ, X.PosSemidef → (Φ X).PosSemidef) ∧ ∀ X, (Φ X).trace = X.trace

/-- The replacement map `X ↦ tr(X) τ`. -/
def replacement (τ : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (Matrix.traceLinearMap n ℂ ℂ).smulRight τ

/-! ### Dynamics -/

/-- `r` solves `r' = κ_t (S_t - r)`, `r(0) = ρ`, on `[0,T]`: the right-hand side is integrable and
`r` is its primitive. `S` is the state after the reset, `S_t = Φ_t(r_t)`. -/
def IsTrajectory (κ : ℝ → ℝ) (S : ℝ → Matrix n n ℂ) (T : ℝ) (ρ : Matrix n n ℂ)
    (r : ℝ → Matrix n n ℂ) : Prop :=
  IntervalIntegrable (fun s => κ s • (S s - r s)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, r t = ρ + ∫ s in (0 : ℝ)..t, κ s • (S s - r s)

/-- A rate on `[0,T]`: integrable and almost everywhere nonnegative. -/
def IsRate (κ : ℝ → ℝ) (T : ℝ) : Prop :=
  IntervalIntegrable κ volume 0 T ∧ ∀ᵐ t, t ∈ Icc 0 T → 0 ≤ κ t

/-- A measurable family of channels: each entry of `Φ_t(X)` is a measurable function of `t`. -/
def IsChannelFamily (Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  (∀ t, IsChannel (Φ t)) ∧ ∀ X i j, Measurable fun t => Φ t X i j

/-- `σ` is reachable from `ρ` in time exactly `T` by `ρ' = κ_t (Φ_t(ρ) - ρ)` with a measurable
rate in `[0,1]` and a measurable family of channels. -/
def Reachable (T : ℝ) (ρ σ : Matrix n n ℂ) : Prop :=
  ∃ (κ : ℝ → ℝ) (Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (r : ℝ → Matrix n n ℂ),
    Measurable κ ∧ (∀ t, κ t ∈ Icc (0 : ℝ) 1) ∧ IsChannelFamily Φ ∧
      IsTrajectory κ (fun t => Φ t (r t)) T ρ r ∧ r T = σ

/-- The minimum time, as an infimum in the extended reals; `⊤` when no time suffices. -/
noncomputable def minTime (ρ σ : Matrix n n ℂ) : EReal :=
  ⨅ T ∈ {T : ℝ | 0 ≤ T ∧ Reachable T ρ σ}, (T : EReal)

/-- The max-relative entropy `D_max(ρ‖σ) = inf {l : ℝ | ρ ≤ e^l σ}` (natural logarithm), with
values in the extended reals; `⊤` when the set is empty. -/
noncomputable def Dmax (ρ σ : Matrix n n ℂ) : EReal :=
  ⨅ l ∈ {l : ℝ | ρ ≤ Real.exp l • σ}, (l : EReal)

/-- The main statement. -/
def Statement : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ), IsState ρ → IsState σ →
    -- the reachable set
    (∀ T : ℝ, 0 ≤ T → (Reachable T ρ σ ↔ Real.exp (-T) • ρ ≤ σ)) ∧
    -- the minimum time
    (∀ T : ℝ, 0 ≤ T → (Reachable T ρ σ ↔ Dmax ρ σ ≤ T)) ∧
    minTime ρ σ = Dmax ρ σ ∧
    (Dmax ρ σ ≠ ⊤ → ∃ T : ℝ, 0 ≤ T ∧ Reachable T ρ σ ∧ (T : EReal) = Dmax ρ σ) ∧
    -- necessity for any integrable rate and any positive semidefinite source, with no channel
    (∀ (T : ℝ) (κ : ℝ → ℝ) (S r : ℝ → Matrix n n ℂ), 0 ≤ T → IsRate κ T →
      (∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) → IsTrajectory κ S T ρ r → r T = σ →
        Real.exp (-∫ t in (0 : ℝ)..T, κ t) • ρ ≤ σ) ∧
    -- necessity for positive trace-preserving maps, with no measurability of the family
    (∀ (T : ℝ) (κ : ℝ → ℝ) (Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (r : ℝ → Matrix n n ℂ),
      0 ≤ T → IsRate κ T → (∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t)) →
        IsTrajectory κ (fun t => Φ t (r t)) T ρ r →
          (∀ t ∈ Icc 0 T, IsState (r t)) ∧
            (r T = σ → Real.exp (-∫ t in (0 : ℝ)..T, κ t) • ρ ≤ σ)) ∧
    -- sufficiency for any integrable rate, by one constant replacement channel
    (∀ (T : ℝ) (κ : ℝ → ℝ), 0 ≤ T → IsRate κ T →
      Real.exp (-∫ t in (0 : ℝ)..T, κ t) • ρ ≤ σ →
        ∃ (τ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ), IsState τ ∧ IsChannel (replacement τ) ∧
          IsTrajectory κ (fun t => replacement τ (r t)) T ρ r ∧ r T = σ)

/-! ### A free Hamiltonian -/

/-- `r` solves `r' = -i [H_t, r] + κ_t (S_t - r)`, `r(0) = ρ`, on `[0,T]`. -/
def IsHamiltonianTrajectory (H : ℝ → Matrix n n ℂ) (κ : ℝ → ℝ) (S : ℝ → Matrix n n ℂ) (T : ℝ)
    (ρ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ) : Prop :=
  IntervalIntegrable
      (fun s => -Complex.I • (H s * r s - r s * H s) + κ s • (S s - r s)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, r t = ρ + ∫ s in (0 : ℝ)..t,
      (-Complex.I • (H s * r s - r s * H s) + κ s • (S s - r s))

/-- `σ` is reachable from `ρ` in time exactly `T` by `ρ' = -i[H_t,ρ] + κ_t (Φ_t(ρ) - ρ)` with
`κ` and `Φ` as in `Reachable` and `H` an integrable family of Hermitian matrices without any
bound on its norm. -/
def ReachableHamiltonian (T : ℝ) (ρ σ : Matrix n n ℂ) : Prop :=
  ∃ (H : ℝ → Matrix n n ℂ) (κ : ℝ → ℝ) (Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (r : ℝ → Matrix n n ℂ),
    (∀ t, (H t).IsHermitian) ∧ (∀ i j, Measurable fun t => H t i j) ∧
      IntervalIntegrable H volume 0 T ∧
      Measurable κ ∧ (∀ t, κ t ∈ Icc (0 : ℝ) 1) ∧ IsChannelFamily Φ ∧
      IsHamiltonianTrajectory H κ (fun t => Φ t (r t)) T ρ r ∧ r T = σ

/-- The infimum of the times of `ReachableHamiltonian`. -/
noncomputable def infTimeHamiltonian (ρ σ : Matrix n n ℂ) : EReal :=
  ⨅ T ∈ {T : ℝ | 0 ≤ T ∧ ReachableHamiltonian T ρ σ}, (T : EReal)

/-- `max_i ln(λ_i(ρ)/λ_i(σ))` over the eigenvalues in decreasing order, with `0/0 = 0`,
`a/0 = ⊤` for `a > 0`, `ln 0 = ⊥`, `ln ⊤ = ⊤`. -/
noncomputable def spectralDmax {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    EReal :=
  ⨆ i, ENNReal.log (ENNReal.ofReal (hρ.eigenvalues₀ i) / ENNReal.ofReal (hσ.eigenvalues₀ i))

/-- The statement with a free Hamiltonian. The infimum time is the spectral quantity; it is
attained when it is positive and finite, and when it is zero it is attained only for `σ = ρ`. -/
def StatementHamiltonian : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (hρ : IsState ρ)
    (hσ : IsState σ),
    -- the reachable set at a positive time
    (∀ T : ℝ, 0 < T → (ReachableHamiltonian T ρ σ ↔
      ∀ i, Real.exp (-T) * hρ.1.1.eigenvalues₀ i ≤ hσ.1.1.eigenvalues₀ i)) ∧
    -- the reachable set at time zero
    (ReachableHamiltonian 0 ρ σ ↔ σ = ρ) ∧
    -- the infimum time
    (∀ T : ℝ, 0 < T → (ReachableHamiltonian T ρ σ ↔ spectralDmax hρ.1.1 hσ.1.1 ≤ T)) ∧
    infTimeHamiltonian ρ σ = spectralDmax hρ.1.1 hσ.1.1 ∧
    (0 < spectralDmax hρ.1.1 hσ.1.1 → spectralDmax hρ.1.1 hσ.1.1 ≠ ⊤ →
      ∃ T : ℝ, ReachableHamiltonian T ρ σ ∧ (T : EReal) = spectralDmax hρ.1.1 hσ.1.1) ∧
    -- necessity for any integrable rate and Hamiltonian and any positive semidefinite source
    (∀ (T : ℝ) (H : ℝ → Matrix n n ℂ) (κ : ℝ → ℝ) (S r : ℝ → Matrix n n ℂ), 0 ≤ T →
      (∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) → IntervalIntegrable H volume 0 T → IsRate κ T →
      (∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) → IsHamiltonianTrajectory H κ S T ρ r → r T = σ →
        ∀ i, Real.exp (-∫ t in (0 : ℝ)..T, κ t) * hρ.1.1.eigenvalues₀ i ≤
          hσ.1.1.eigenvalues₀ i) ∧
    -- necessity for positive trace-preserving maps, with no measurability of the family
    (∀ (T : ℝ) (H : ℝ → Matrix n n ℂ) (κ : ℝ → ℝ) (Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
      (r : ℝ → Matrix n n ℂ), 0 ≤ T →
      (∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) → IntervalIntegrable H volume 0 T → IsRate κ T →
      (∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t)) →
      IsHamiltonianTrajectory H κ (fun t => Φ t (r t)) T ρ r →
        (∀ t ∈ Icc 0 T, IsState (r t)) ∧
          (r T = σ → ∀ i, Real.exp (-∫ t in (0 : ℝ)..T, κ t) * hρ.1.1.eigenvalues₀ i ≤
            hσ.1.1.eigenvalues₀ i)) ∧
    -- sufficiency for any integrable rate, by a constant Hamiltonian and replacement channels
    (∀ (T : ℝ) (κ : ℝ → ℝ), 0 < T → IsRate κ T →
      (∀ i, Real.exp (-∫ t in (0 : ℝ)..T, κ t) * hρ.1.1.eigenvalues₀ i ≤
        hσ.1.1.eigenvalues₀ i) →
        ∃ (H : Matrix n n ℂ) (τ r : ℝ → Matrix n n ℂ), H.IsHermitian ∧ Continuous τ ∧
          (∀ t, IsState (τ t) ∧ IsChannel (replacement (τ t))) ∧
          IsHamiltonianTrajectory (fun _ => H) κ (fun t => replacement (τ t) (r t)) T ρ r ∧
          r T = σ)

end ResetSpeedLimit
