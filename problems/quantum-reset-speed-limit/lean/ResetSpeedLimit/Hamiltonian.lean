import ResetSpeedLimit.Frame
import ResetSpeedLimit.Spectral

/-!
# The theorem with a free Hamiltonian
-/

set_option autoImplicit false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

namespace ResetSpeedLimit

variable {n : Type} [Fintype n] [DecidableEq n]

theorem isHamiltonianTrajectory_iff {H S r : ℝ → Matrix n n ℂ} {κ : ℝ → ℝ} {T : ℝ}
    {ρ : Matrix n n ℂ} (hT : 0 ≤ T) :
    IsHamiltonianTrajectory H κ S T ρ r ↔
      IsPrimitive T (fun s => -Complex.I • (H s * r s - r s * H s) + κ s • (S s - r s)) r ∧
        r 0 = ρ := by
  constructor
  · intro h
    have h0 : r 0 = ρ := by simpa using h.2 0 ⟨le_rfl, hT⟩
    exact ⟨⟨h.1, fun t ht => by rw [h0]; exact h.2 t ht⟩, h0⟩
  · rintro ⟨h, rfl⟩
    exact h

/-- The propagator of an integrable Hermitian family. -/
theorem exists_unitary_propagator {H : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hH : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) (hi : IntervalIntegrable H volume 0 T) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧
      IsPrimitive T (fun t => (-Complex.I • H t) * U t) U ∧
        ∀ t ∈ Icc 0 T, (U t).conjTranspose * U t = 1 := by
  obtain ⟨U, h0, hU⟩ := exists_propagator hT (A := fun t => -Complex.I • H t) 
    (by simpa using! hi.smul (-Complex.I))
  exact ⟨U, h0, hU, propagator_unitary hT hH h0 hU⟩

/-! ### Necessity -/

theorem necessity_hamiltonian {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    {H S r : ℝ → Matrix n n ℂ} {κ : ℝ → ℝ} (hT : 0 ≤ T)
    (hH : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) (hi : IntervalIntegrable H volume 0 T)
    (hκ : IsRate κ T) (hS : ∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef)
    (hr : IsHamiltonianTrajectory H κ S T ρ r) (h : r T = σ) (i : Fin (Fintype.card n)) :
    Real.exp (-∫ t in (0 : ℝ)..T, κ t) * hρ.1.1.eigenvalues₀ i ≤ hσ.1.1.eigenvalues₀ i := by
  obtain ⟨p, r0⟩ := (isHamiltonianTrajectory_iff hT).1 hr
  obtain ⟨U, U0, hU, u⟩ := exists_unitary_propagator hT hH hi
  have f := frame_forward hT hH hU p
  have hS' : ∀ᵐ t, t ∈ Icc 0 T → ((U t).conjTranspose * S t * U t).PosSemidef := by
    filter_upwards [hS] with t ht hm
    exact (ht hm).conjTranspose_mul_mul_same _
  refine mul_eigenvalues₀_le hρ.1.1 hσ.1.1 (u T ⟨hT, le_rfl⟩) (Real.exp_pos _).le (fun v => ?_) i
  have := quad_decay (r := fun s => (U s).conjTranspose * r s * U s) hT hκ f hS' v T ⟨hT, le_rfl⟩
  simpa [U0, r0, h] using this

theorem states_hamiltonian {ρ : Matrix n n ℂ} (hρ : IsState ρ) {T : ℝ}
    {H r : ℝ → Matrix n n ℂ} {κ : ℝ → ℝ} {Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : 0 ≤ T)
    (hH : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) (hi : IntervalIntegrable H volume 0 T)
    (hκ : IsRate κ T) (hΦ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
    (hr : IsHamiltonianTrajectory H κ (fun t => Φ t (r t)) T ρ r) :
    ∀ t ∈ Icc 0 T, IsState (r t) := by
  obtain ⟨p, r0⟩ := (isHamiltonianTrajectory_iff hT).1 hr
  obtain ⟨U, U0, hU, u⟩ := exists_unitary_propagator hT hH hi
  have u' : ∀ t ∈ Icc 0 T, U t * (U t).conjTranspose = 1 := fun t ht =>
    mul_eq_one_comm.1 (u t ht)
  have back : ∀ t ∈ Icc 0 T, U t * ((U t).conjTranspose * r t * U t) * (U t).conjTranspose = r t :=
    fun t ht => by
      calc _ = (U t * (U t).conjTranspose) * r t * (U t * (U t).conjTranspose) := by
            simp only [mul_assoc]
        _ = r t := by rw [u' t ht, one_mul, mul_one]
  have f := frame_forward hT hH hU p
  have st := isState_of_positiveTP (r := fun s => (U s).conjTranspose * r s * U s)
    (Φ := fun t => LinearMap.mulLeft ℂ (U t).conjTranspose ∘ₗ LinearMap.mulRight ℂ (U t) ∘ₗ Φ t ∘ₗ
      LinearMap.mulLeft ℂ (U t) ∘ₗ LinearMap.mulRight ℂ (U t).conjTranspose) hT hκ ?_ ?_ ?_
  · intro t ht
    have := isState_conj (st t ht) (u t ht)
    rwa [back t ht] at this
  · filter_upwards [hΦ] with t h ht
    exact isPositiveTP_conj (h ht) (u t ht)
  · refine f.congr hT (Eventually.of_forall fun t ht => ?_)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc (U t), back t ht, mul_assoc]
  · simpa [U0, r0] using hρ

theorem necessity_hamiltonian_positive {ρ : Matrix n n ℂ} (hρ : IsState ρ) {T : ℝ}
    {H r : ℝ → Matrix n n ℂ} {κ : ℝ → ℝ} {Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hT : 0 ≤ T)
    (hH : ∀ᵐ t, t ∈ Icc 0 T → (H t).IsHermitian) (hi : IntervalIntegrable H volume 0 T)
    (hκ : IsRate κ T) (hΦ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
    (hr : IsHamiltonianTrajectory H κ (fun t => Φ t (r t)) T ρ r) :
    (∀ t ∈ Icc 0 T, IsState (r t)) ∧
      ∀ᵐ t, t ∈ Icc 0 T → (Φ t (r t)).PosSemidef := by
  have st := states_hamiltonian hρ hT hH hi hκ hΦ hr
  refine ⟨st, ?_⟩
  filter_upwards [hΦ] with t h ht
  exact (h ht).1 _ (st t ht).1

/-! ### Sufficiency -/

theorem sufficiency_hamiltonian {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    {κ : ℝ → ℝ} (hT : 0 < T) (hκ : IsRate κ T)
    (h : ∀ i, Real.exp (-∫ t in (0 : ℝ)..T, κ t) * hρ.1.1.eigenvalues₀ i ≤
      hσ.1.1.eigenvalues₀ i) :
    ∃ (H : Matrix n n ℂ) (τ r : ℝ → Matrix n n ℂ), H.IsHermitian ∧ Continuous τ ∧
      (∀ t, IsState (τ t) ∧ IsChannel (replacement (τ t))) ∧
      IsHamiltonianTrajectory (fun _ => H) κ (fun t => replacement (τ t) (r t)) T ρ r ∧
      r T = σ := by
  obtain ⟨W, hW, le⟩ := exists_unitary hρ.1.1 hσ.1.1 h
  obtain ⟨H, hH, eW⟩ := exists_generator hW hT
  have w1 : W.conjTranspose * W = 1 := (Unitary.mem_iff.1 hW).1
  have w2 : W * W.conjTranspose = 1 := (Unitary.mem_iff.1 hW).2
  have hσ' : IsState (W.conjTranspose * σ * W) := by
    have := isState_conj (U := W.conjTranspose) hσ (by rwa [Matrix.conjTranspose_conjTranspose])
    rwa [Matrix.conjTranspose_conjTranspose] at this
  obtain ⟨τ₀, hτ₀, e⟩ :=
    exists_replacement hρ hσ' (rate_integral_nonneg hκ ⟨hT.le, le_rfl⟩) le
  set a : Matrix n n ℂ := -Complex.I • H with ha
  set U : ℝ → Matrix n n ℂ := fun t => NormedSpace.exp (t • a) with hU
  have U0 : U 0 = 1 := by simp [hU]
  have pU : ∀ T, IsPrimitive T (fun t => (-Complex.I • H) * U t) U := fun T =>
    isPrimitive_exp T a
  have cU : Continuous U := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t).continuousAt
  have uU : ∀ t, (U t).conjTranspose * U t = 1 := fun t => by
    have sk : t • a ∈ skewAdjoint (Matrix n n ℂ) := by
      rw [skewAdjoint.mem_iff, ha, star_smul, star_smul, Matrix.star_eq_conjTranspose, hH.eq]
      simp
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    exact (Unitary.mem_iff.1 (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint sk)).1
  set q : ℝ → Matrix n n ℂ := fun t => τ₀ + Real.exp (-∫ s in (0 : ℝ)..t, κ s) • (ρ - τ₀) with hq
  have trq : ∀ t, (q t).trace = 1 := fun t => by
    rw [hq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, hρ.2, hτ₀.2]
    simp
  obtain ⟨pq, q0⟩ := (isTrajectory_iff hT.le).1 (replacement_trajectory hρ hτ₀ hT.le hκ)
  have st : ∀ t, IsState (U t * τ₀ * (U t).conjTranspose) := fun t => isState_conj hτ₀ (uU t)
  refine ⟨H, fun t => U t * τ₀ * (U t).conjTranspose, fun t => U t * q t * (U t).conjTranspose,
    hH, ?_, fun t => ⟨st t, isChannel_replacement (st t)⟩, ?_, ?_⟩
  · exact (cU.mul continuous_const).mul cU.matrix_conjTranspose
  · refine (isHamiltonianTrajectory_iff hT.le).2 ⟨?_, ?_⟩
    · refine (frame_backward (H := fun _ => H) hT.le (fun _ => hH) (pU T) pq).congr hT.le
        (Eventually.of_forall fun t _ => ?_)
      have tr : (U t * q t * (U t).conjTranspose).trace = 1 := by
        rw [Matrix.trace_mul_cycle, uU, one_mul, trq]
      rw [replacement_apply, replacement_apply, tr, one_smul]
      change _ + κ t • (U t * ((q t).trace • τ₀) * (U t).conjTranspose - _) = _
      rw [trq, one_smul]
    · rw [U0, one_mul, Matrix.conjTranspose_one, mul_one]
      exact q0
  · have UT : U T = W := eW
    have qT : q T = W.conjTranspose * σ * W := e
    beta_reduce
    rw [UT, qT]
    calc _ = (W * W.conjTranspose) * σ * (W * W.conjTranspose) := by simp only [mul_assoc]
      _ = σ := by rw [w2, one_mul, mul_one]

/-! ### The reachable set -/

theorem eigenvalues₀_nonneg {ρ : Matrix n n ℂ} (hρ : IsState ρ) (i : Fin (Fintype.card n)) :
    0 ≤ hρ.1.1.eigenvalues₀ i := by
  have h := hρ.1.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  simpa [Matrix.IsHermitian.eigenvalues] using h

theorem reachableHamiltonian_iff {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    (hT : 0 < T) : ReachableHamiltonian T ρ σ ↔
      ∀ i, Real.exp (-T) * hρ.1.1.eigenvalues₀ i ≤ hσ.1.1.eigenvalues₀ i := by
  constructor
  · rintro ⟨H, κ, Φ, r, hH, -, hi, hm, hκ, hΦ, hr, h⟩ i
    obtain ⟨hR, hle⟩ := isRate_of_mem hm hκ hT.le
    have hH' : ∀ᵐ t : ℝ, t ∈ Icc 0 T → (H t).IsHermitian :=
      Eventually.of_forall fun t _ => hH t
    have pos := necessity_hamiltonian_positive hρ hT.le hH' hi hR
      (Eventually.of_forall fun t _ => (hΦ.1 t).isPositiveTP) hr
    refine le_trans ?_ (necessity_hamiltonian hρ hσ hT.le hH' hi hR pos.2 hr h i)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) ?_
    exact eigenvalues₀_nonneg hρ i
  · intro h
    obtain ⟨hR, -⟩ := isRate_of_mem (κ := fun _ => 1) measurable_const (by simp) hT.le
    obtain ⟨H, τ, r, hH, hτ, hc, hr, e⟩ := sufficiency_hamiltonian hρ hσ hT hR (by simpa using h)
    refine ⟨fun _ => H, fun _ => 1, fun t => replacement (τ t), r, fun _ => hH,
      fun _ _ => measurable_const, intervalIntegrable_const, measurable_const, by simp,
      ⟨fun t => (hc t).2, fun X i j => ?_⟩, hr, e⟩
    simp only [replacement_apply, Matrix.smul_apply]
    simp only [smul_eq_mul]
    exact (continuous_const.mul (hτ.matrix_elem i j)).measurable

/-- The spectral quantity through the inequalities of the ordered eigenvalues. -/
theorem spectralDmax_le_iff {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) (T : ℝ) :
    spectralDmax hρ.1.1 hσ.1.1 ≤ T ↔
      ∀ i, Real.exp (-T) * hρ.1.1.eigenvalues₀ i ≤ hσ.1.1.eigenvalues₀ i := by
  rw [spectralDmax, iSup_le_iff]
  refine forall_congr' fun i => ?_
  have b := eigenvalues₀_nonneg hσ i
  have eT : (T : EReal) = ENNReal.log (ENNReal.ofReal (Real.exp T)) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos T), Real.log_exp]
  rw [eT, ENNReal.log_le_log_iff,
    ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (Real.exp_pos T).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos T).le b), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos T)]

theorem sum_eigenvalues {ρ : Matrix n n ℂ} (hρ : IsState ρ) :
    ∑ i, hρ.1.1.eigenvalues i = 1 := by
  have t := hρ.2.symm.trans hρ.1.1.trace_eq_sum_eigenvalues
  simpa using (congrArg Complex.re t).symm

theorem nonneg_of_eigenvalues {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    (h : ∀ i, Real.exp (-T) * hρ.1.1.eigenvalues₀ i ≤ hσ.1.1.eigenvalues₀ i) : 0 ≤ T := by
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    h ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)
  have s' : ∑ j, Real.exp (-T) * hρ.1.1.eigenvalues j ≤ ∑ j, hσ.1.1.eigenvalues j := s
  rw [← Finset.mul_sum, sum_eigenvalues hρ, sum_eigenvalues hσ, mul_one] at s'
  linarith [Real.exp_le_one_iff.1 s']

theorem spectralDmax_nonneg {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) :
    0 ≤ spectralDmax hρ.1.1 hσ.1.1 := by
  by_contra h
  obtain ⟨x, hx, h0⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 h)
  have := nonneg_of_eigenvalues hρ hσ ((spectralDmax_le_iff hρ hσ x).1 hx.le)
  have h0' : x < 0 := by exact_mod_cast h0
  linarith

/-- The theorem with a free Hamiltonian. -/
theorem main_hamiltonian : StatementHamiltonian := by
  intro n _ _ ρ σ hρ hσ
  have R : ∀ T : ℝ, 0 < T →
      (ReachableHamiltonian T ρ σ ↔ spectralDmax hρ.1.1 hσ.1.1 ≤ T) := fun T hT =>
    (reachableHamiltonian_iff hρ hσ hT).trans (spectralDmax_le_iff hρ hσ T).symm
  have D0 := spectralDmax_nonneg hρ hσ
  refine ⟨fun T hT => reachableHamiltonian_iff hρ hσ hT, reachableHamiltonian_zero_iff ρ σ, R,
    le_antisymm ?_ ?_, ?_, ?_, ?_, ?_⟩
  · refine EReal.le_of_forall_lt_iff_le.1 fun x hx => ?_
    have x0 : 0 < x := by exact_mod_cast D0.trans_lt hx
    exact iInf₂_le x ⟨x0.le, (R x x0).2 hx.le⟩
  · refine le_iInf₂ fun T hT => ?_
    rcases hT.1.eq_or_lt with h | h
    · have hr := hT.2
      rw [← h] at hr ⊢
      obtain rfl := (reachableHamiltonian_zero_iff ρ σ).1 hr
      exact (spectralDmax_le_iff hρ hσ 0).2 fun i => by simp
    · exact (R T h).1 hT.2
  · intro h ht
    have nb : spectralDmax hρ.1.1 hσ.1.1 ≠ ⊥ := fun e => by simp [e] at h
    have e := EReal.coe_toReal ht nb
    refine ⟨_, (R _ ?_).2 e.ge, e⟩
    rw [← e] at h
    exact_mod_cast h
  · intro T H κ S r hT hH hi hκ hS hr h
    exact necessity_hamiltonian hρ hσ hT hH hi hκ hS hr h
  · intro T H κ Φ r hT hH hi hκ hΦ hr
    have p := necessity_hamiltonian_positive hρ hT hH hi hκ hΦ hr
    exact ⟨p.1, fun h => necessity_hamiltonian hρ hσ hT hH hi hκ p.2 hr h⟩
  · intro T κ hT hκ h
    exact sufficiency_hamiltonian hρ hσ hT hκ h

end ResetSpeedLimit
