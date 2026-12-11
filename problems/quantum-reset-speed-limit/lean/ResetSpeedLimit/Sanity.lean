import ResetSpeedLimit.Statement

/-!
# Checks of the definitions

Channels: mathlib's complete positivity agrees with the Kraus form; replacement maps and the
identity are channels; channels are positive. Dynamics: a trajectory is continuous and solves the
differential equation almost everywhere; at time zero only the initial state is reachable; an
explicit relaxation is reachable at every time. `Dmax` of a state and itself is zero; of two
distinct pure states it is infinite, and the inequality of the reachable set fails at every time.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace ResetSpeedLimit

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Channels -/

/-- A map `X ↦ ∑ K_j X K_jᴴ` is completely positive in the sense of mathlib. -/
theorem exists_cp_of_kraus {ι : Type} [Fintype ι] (K : ι → Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h : ∀ X, Φ X = ∑ j, K j * X * (K j).conjTranspose) :
    ∃ φ : CompletelyPositiveMap (Matrix n n ℂ) (Matrix n n ℂ), φ.toLinearMap = Φ := by
  refine ⟨⟨Φ, fun k M hM => ?_⟩, rfl⟩
  let D : ι → CStarMatrix (Fin k) (Fin k) (Matrix n n ℂ) := fun j =>
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ => K j)
  have e : M.map Φ = ∑ j, D j * M * star (D j) := by
    refine CStarMatrix.ext fun a b => ?_
    have sum_entry : ∀ (s : Finset ι) (F : ι → CStarMatrix (Fin k) (Fin k) (Matrix n n ℂ)),
        (∑ j ∈ s, F j) a b = ∑ j ∈ s, F j a b := fun s F => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj,
          CStarMatrix.add_apply, ih]
    rw [sum_entry, CStarMatrix.map_apply, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, D, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply]
    simp [Matrix.star_eq_conjTranspose, apply_ite Matrix.conjTranspose]
  rw [e]
  exact Finset.sum_nonneg fun j _ => star_right_conjugate_nonneg hM _

/-- A nonnegative element of a C*-algebra is `b* b`. -/
theorem exists_eq_star_mul_self {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) : ∃ b : A, a = star b * b :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.1 ha

/-- Complete positivity in the sense of mathlib gives a Kraus form (Choi). -/
theorem exists_kraus_of_cp (φ : CompletelyPositiveMap (Matrix n n ℂ) (Matrix n n ℂ)) :
    ∃ K : n × n → Matrix n n ℂ, ∀ X,
      φ.toLinearMap X = ∑ j, K j * X * (K j).conjTranspose := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k₀⟩⟩
  · exact ⟨0, fun X => Subsingleton.elim _ _⟩
  let N : CStarMatrix n n (Matrix n n ℂ) :=
    CStarMatrix.ofMatrix fun k j => if k = k₀ then Matrix.single k₀ j 1 else 0
  have hE : ∀ i j, (star N * N) i j = Matrix.single i j (1 : ℂ) := fun i j => by
    have hN : ∀ k j, N k j = if k = k₀ then Matrix.single k₀ j (1 : ℂ) else 0 :=
      fun _ _ => rfl
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, hN]
    simp [Matrix.star_eq_conjTranspose]
  obtain ⟨B, hB⟩ := exists_eq_star_mul_self
    (φ.map_cstarMatrix_nonneg (star N * N) (star_mul_self_nonneg N))
  have hφ : ∀ i j, φ.toLinearMap (Matrix.single i j 1) = ∑ k, star (B k i) * B k j :=
    fun i j => by
      have := congrArg (fun M : CStarMatrix n n (Matrix n n ℂ) => M i j) hB
      simp only [CStarMatrix.map_apply, hE, CStarMatrix.mul_apply, CStarMatrix.star_apply] at this
      exact this
  refine ⟨fun p => Matrix.of fun a i => star (B p.1 i p.2 a), fun X => ?_⟩
  have hX : φ.toLinearMap X = ∑ i, ∑ j, X i j • φ.toLinearMap (Matrix.single i j 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hX]
  ext a b
  simp only [hφ, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply, star_star,
    Fintype.sum_prod_type, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  have swap : ∀ F : n → n → n → n → ℂ,
      ∑ i, ∑ j, ∑ k, ∑ c, F i j k c = ∑ k, ∑ c, ∑ j, ∑ i, F i j k c := fun F => by
    calc _ = ∑ i, ∑ k, ∑ j, ∑ c, F i j k c :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ c, F i j k c := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ c, ∑ j, F i j k c :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ c, ∑ i, ∑ j, F i j k c :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [swap]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A channel is a map with a Kraus form that preserves the trace. -/
theorem isChannel_iff_kraus (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsChannel Φ ↔ (∃ K : n × n → Matrix n n ℂ,
      ∀ X, Φ X = ∑ j, K j * X * (K j).conjTranspose) ∧ ∀ X, (Φ X).trace = X.trace := by
  constructor
  · rintro ⟨⟨φ, rfl⟩, h⟩
    exact ⟨exists_kraus_of_cp φ, h⟩
  · rintro ⟨⟨K, hK⟩, h⟩
    exact ⟨exists_cp_of_kraus K Φ hK, h⟩

/-- A channel is a positive trace-preserving map. -/
theorem IsChannel.isPositiveTP {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsChannel Φ) :
    IsPositiveTP Φ := by
  obtain ⟨⟨K, hK⟩, ht⟩ := (isChannel_iff_kraus Φ).1 h
  refine ⟨fun X hX => ?_, ht⟩
  rw [hK]
  exact Matrix.posSemidef_sum _ fun j _ => hX.mul_mul_conjTranspose_same _

/-- The identity is a channel. -/
theorem isChannel_id : IsChannel (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  ⟨exists_cp_of_kraus (ι := Unit) (fun _ => 1) _ (by simp), by simp⟩

omit [DecidableEq n] in
theorem replacement_apply (τ X : Matrix n n ℂ) : replacement τ X = X.trace • τ := by
  simp [replacement]

/-- The replacement map of a state is a channel. -/
theorem isChannel_replacement {τ : Matrix n n ℂ} (hτ : IsState τ) :
    IsChannel (replacement τ) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hτ.1.nonneg
  refine ⟨exists_cp_of_kraus (ι := n × n)
    (fun p => Matrix.of fun a m => if m = p.2 then star (B p.1 a) else 0) _ fun X => ?_,
    fun X => ?_⟩
  · rw [replacement_apply, hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.star_eq_conjTranspose, smul_eq_mul, apply_ite (star : ℂ → ℂ), star_star, star_zero,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [replacement_apply, Matrix.trace_smul, hτ.2, smul_eq_mul, mul_one]

/-! ### Dynamics -/

/-- A trajectory starts at `ρ`. -/
theorem IsTrajectory.zero {κ : ℝ → ℝ} {S : ℝ → Matrix n n ℂ} {T : ℝ} {ρ : Matrix n n ℂ}
    {r : ℝ → Matrix n n ℂ} (h : IsTrajectory κ S T ρ r) (hT : 0 ≤ T) : r 0 = ρ := by
  simpa using h.2 0 ⟨le_rfl, hT⟩

/-- A trajectory is continuous on `[0,T]`. -/
theorem IsTrajectory.continuousOn {κ : ℝ → ℝ} {S : ℝ → Matrix n n ℂ} {T : ℝ}
    {ρ : Matrix n n ℂ} {r : ℝ → Matrix n n ℂ} (h : IsTrajectory κ S T ρ r) (hT : 0 ≤ T) :
    ContinuousOn r (Icc 0 T) := by
  have c := intervalIntegral.continuousOn_primitive_interval' h.1 left_mem_uIcc
  rw [uIcc_of_le hT] at c
  exact (continuousOn_const.add c).congr h.2

/-- A trajectory solves the differential equation almost everywhere on `[0,T]`. -/
theorem IsTrajectory.ae_hasDerivAt {κ : ℝ → ℝ} {S : ℝ → Matrix n n ℂ} {T : ℝ}
    {ρ : Matrix n n ℂ} {r : ℝ → Matrix n n ℂ} (h : IsTrajectory κ S T ρ r) (hT : 0 ≤ T) :
    ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt r (κ t • (S t - r t)) t := by
  filter_upwards [h.1.ae_hasDerivAt_integral] with t ht hmem
  have hm : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hmem
  refine ((ht hm 0 left_mem_uIcc).const_add ρ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs
  exact h.2 s (Ioo_subset_Icc_self hs)

/-- At time zero only the initial state is reachable. -/
theorem reachable_zero_iff (ρ σ : Matrix n n ℂ) : Reachable 0 ρ σ ↔ σ = ρ := by
  constructor
  · rintro ⟨κ, Φ, r, -, -, -, h, rfl⟩
    exact h.zero le_rfl
  · rintro rfl
    refine ⟨fun _ => 0, fun _ => LinearMap.id, fun _ => σ, measurable_const, by simp,
      ⟨fun _ => isChannel_id, fun _ _ _ => measurable_const⟩, ⟨by simp, by simp⟩, rfl⟩

/-- The same with a Hamiltonian. -/
theorem reachableHamiltonian_zero_iff (ρ σ : Matrix n n ℂ) :
    ReachableHamiltonian 0 ρ σ ↔ σ = ρ := by
  constructor
  · rintro ⟨H, κ, Φ, r, -, -, -, -, -, -, h, rfl⟩
    simpa using h.2 0 ⟨le_rfl, le_rfl⟩
  · rintro rfl
    refine ⟨fun _ => 0, fun _ => 0, fun _ => LinearMap.id, fun _ => σ,
      fun _ => Matrix.isHermitian_zero, fun _ _ => measurable_const, by simp,
      measurable_const, by simp,
      ⟨fun _ => isChannel_id, fun _ _ _ => measurable_const⟩, ⟨by simp, by simp⟩, rfl⟩

/-- Without a Hamiltonian the second model is the first. -/
theorem isHamiltonianTrajectory_zero_iff (κ : ℝ → ℝ) (S : ℝ → Matrix n n ℂ) (T : ℝ)
    (ρ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ) :
    IsHamiltonianTrajectory 0 κ S T ρ r ↔ IsTrajectory κ S T ρ r := by
  simp [IsHamiltonianTrajectory, IsTrajectory]

theorem Reachable.hamiltonian {T : ℝ} {ρ σ : Matrix n n ℂ} (h : Reachable T ρ σ) :
    ReachableHamiltonian T ρ σ := by
  obtain ⟨κ, Φ, r, h1, h2, h3, h4, h5⟩ := h
  exact ⟨0, κ, Φ, r, fun _ => Matrix.isHermitian_zero, fun _ _ => measurable_const,
    intervalIntegrable_const, h1, h2, h3,
    (isHamiltonianTrajectory_zero_iff _ _ _ _ _).2 h4, h5⟩

/-- Full-rate replacement by `τ` relaxes `ρ` exponentially; the reachable set at every time is
nonempty and contains states different from `ρ`. -/
theorem reachable_relaxation {ρ τ : Matrix n n ℂ} (hρ : IsState ρ) (hτ : IsState τ) (T : ℝ) :
    Reachable T ρ (Real.exp (-T) • ρ + (1 - Real.exp (-T)) • τ) := by
  let r : ℝ → Matrix n n ℂ := fun t => Real.exp (-t) • ρ + (1 - Real.exp (-t)) • τ
  have tr : ∀ t, (r t).trace = 1 := fun t => by
    simp [r, Matrix.trace_add, Matrix.trace_smul, hρ.2, hτ.2]
  have e : ∀ t, (1 : ℝ) • (replacement τ (r t) - r t) = Real.exp (-t) • (τ - ρ) := fun t => by
    rw [replacement_apply, tr]
    simp only [r, one_smul, sub_smul, smul_sub]
    abel
  have d : ∀ t, HasDerivAt r (Real.exp (-t) • (τ - ρ)) t := fun t => by
    have h := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    have h' := (h.smul_const ρ).add ((h.const_sub 1).smul_const τ)
    refine h'.congr_deriv ?_
    simp only [mul_neg, mul_one, neg_smul, neg_neg, smul_sub]
    abel
  have c : Continuous fun t : ℝ => Real.exp (-t) • (τ - ρ) := by fun_prop
  refine ⟨fun _ => 1, fun _ => replacement τ, r, measurable_const, by simp,
    ⟨fun _ => isChannel_replacement hτ, fun _ _ _ => measurable_const⟩, ?_, rfl⟩
  refine ⟨?_, fun t _ => ?_⟩
  · simp only [e]
    exact c.intervalIntegrable _ _
  · simp only [e]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
      (c.intervalIntegrable _ _)]
    simp [r]

/-! ### The max-relative entropy -/

omit [DecidableEq n] in
/-- The number `D_max` of a state and itself is zero. -/
theorem Dmax_self {ρ : Matrix n n ℂ} (hρ : IsState ρ) : Dmax ρ ρ = 0 := by
  apply le_antisymm
  · refine iInf₂_le_of_le (0 : ℝ) ?_ (by simp)
    simp
  · refine le_iInf₂ fun l hl => ?_
    have t : 0 ≤ (Real.exp l • ρ - ρ).trace := (Matrix.le_iff.1 hl).trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, hρ.2] at t
    have t' : (1 : ℝ) ≤ Real.exp l := by
      have := (Complex.le_def.1 t).1
      rw [Complex.sub_re, Complex.real_smul] at this
      simpa [-Complex.ofReal_exp] using this
    exact_mod_cast Real.one_le_exp_iff.1 t'

/-- The minimum time from a state to itself is zero. -/
theorem minTime_self (ρ : Matrix n n ℂ) : minTime ρ ρ = 0 := by
  apply le_antisymm
  · exact iInf₂_le_of_le (0 : ℝ) ⟨le_rfl, (reachable_zero_iff ρ ρ).2 rfl⟩ (by simp)
  · exact le_iInf₂ fun T hT => by exact_mod_cast hT.1

omit [DecidableEq n] in
/-- If `c ρ ≤ σ` with `c > 0`, the kernel of `σ` is contained in the kernel of `ρ`. -/
theorem mulVec_eq_zero_of_smul_le {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) {c : ℝ} (hc : 0 < c)
    (h : c • ρ ≤ σ) (v : n → ℂ) (hv : σ.mulVec v = 0) : ρ.mulVec v = 0 := by
  have a := (Matrix.le_iff.1 h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, zero_sub, dotProduct_neg,
    dotProduct_smul] at a
  have b := hρ.1.dotProduct_mulVec_nonneg v
  have z : dotProduct (star v) (ρ.mulVec v) = 0 := by
    apply le_antisymm _ b
    have a' : c • dotProduct (star v) (ρ.mulVec v) ≤ 0 := by simpa using a
    have := smul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hc).le a'
    rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  exact (hρ.1.dotProduct_mulVec_zero_iff v).1 z

/-- The pure state of a unit vector. -/
def pure (v : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec v (star v)

omit [DecidableEq n] in
theorem isState_pure {v : n → ℂ} (hv : dotProduct v (star v) = 1) : IsState (pure v) :=
  ⟨Matrix.posSemidef_vecMulVec_self_star v, by simpa [pure, Matrix.trace_vecMulVec] using hv⟩

omit [DecidableEq n] in
theorem pure_mulVec (v u : n → ℂ) : (pure v).mulVec u = dotProduct (star v) u • v := by
  ext i
  simp [pure, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]

omit [DecidableEq n] in
/-- Distinct pure states: no positive multiple of the first is below the second. -/
theorem not_smul_pure_le {v w : n → ℂ} (hv : dotProduct v (star v) = 1)
    (hw : dotProduct w (star w) = 1) (hne : pure v ≠ pure w) {c : ℝ} (hc : 0 < c) :
    ¬ c • pure v ≤ pure w := by
  intro h
  have hw' : dotProduct (star w) w = 1 := by rw [dotProduct_comm]; exact hw
  set a : ℂ := dotProduct (star w) v
  set u : n → ℂ := v - a • w with hu
  have wu : dotProduct (star w) u = 0 := by
    rw [hu, dotProduct_sub, dotProduct_smul, hw', smul_eq_mul, mul_one, sub_self]
  have v0 : v ≠ 0 := by rintro rfl; simp at hv
  have vu : dotProduct (star v) u = 0 := by
    have k := mulVec_eq_zero_of_smul_le (isState_pure hv) hc h u (by simp [pure_mulVec, wu])
    rw [pure_mulVec] at k
    exact (smul_eq_zero.1 k).resolve_right v0
  have u0 : u = 0 := by
    apply dotProduct_star_self_eq_zero.1
    conv_lhs => rw [hu]
    rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, ← hu, vu, wu]
    simp
  have va : v = a • w := sub_eq_zero.1 u0
  have hp : pure v = (a * star a) • pure w := by
    rw [va]
    ext i j
    simp [pure, Matrix.vecMulVec_apply]
    ring
  have ha : a * star a = 1 := by
    have t := congrArg Matrix.trace hp
    rw [Matrix.trace_smul, (isState_pure hv).2, (isState_pure hw).2, smul_eq_mul, mul_one] at t
    exact t.symm
  exact hne (by rw [hp, ha, one_smul])

omit [DecidableEq n] in
/-- Distinct pure states: the inequality of the reachable set fails at every time. -/
theorem not_exp_smul_pure_le {v w : n → ℂ} (hv : dotProduct v (star v) = 1)
    (hw : dotProduct w (star w) = 1) (hne : pure v ≠ pure w) (T : ℝ) :
    ¬ Real.exp (-T) • pure v ≤ pure w :=
  not_smul_pure_le hv hw hne (Real.exp_pos _)

omit [Fintype n] [DecidableEq n] in
/-- The two inequalities `ρ ≤ e^l σ` and `e^{-l} ρ ≤ σ` are the same. -/
theorem le_exp_smul_iff (ρ σ : Matrix n n ℂ) (l : ℝ) :
    ρ ≤ Real.exp l • σ ↔ Real.exp (-l) • ρ ≤ σ := by
  rw [Matrix.le_iff, Matrix.le_iff]
  constructor
  · intro h
    have := h.smul (Real.exp_pos (-l)).le
    rwa [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at this
  · intro h
    have := h.smul (Real.exp_pos l).le
    rwa [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at this

omit [DecidableEq n] in
/-- Distinct pure states: `D_max` is infinite. -/
theorem Dmax_pure_eq_top {v w : n → ℂ} (hv : dotProduct v (star v) = 1)
    (hw : dotProduct w (star w) = 1) (hne : pure v ≠ pure w) : Dmax (pure v) (pure w) = ⊤ := by
  refine top_unique (le_iInf₂ fun l hl => ?_)
  exact absurd ((le_exp_smul_iff _ _ l).1 hl) (not_exp_smul_pure_le hv hw hne l)

/-! ### The spectral quantity -/

/-- Some eigenvalue of a state is positive. -/
theorem exists_eigenvalue_pos {ρ : Matrix n n ℂ} (hρ : IsState ρ) :
    ∃ i, 0 < hρ.1.1.eigenvalues₀ i := by
  by_contra h
  push Not at h
  have t := hρ.2.symm.trans hρ.1.1.trace_eq_sum_eigenvalues
  have t' : (1 : ℝ) = ∑ i, hρ.1.1.eigenvalues i := by
    simpa using congrArg Complex.re t
  have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) =>
    h ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
  have : ∑ i, hρ.1.1.eigenvalues i ≤ 0 := this
  linarith

/-- The spectral quantity of two states with the same spectrum is zero. By
`reachableHamiltonian_zero_iff` the infimum time zero is then attained only for `σ = ρ`. -/
theorem spectralDmax_eq_zero {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ)
    (h : hρ.1.1.eigenvalues₀ = hσ.1.1.eigenvalues₀) : spectralDmax hρ.1.1 hσ.1.1 = 0 := by
  have one : ∀ x : ℝ, 0 < x → ENNReal.log (ENNReal.ofReal x / ENNReal.ofReal x) = 0 :=
    fun x hx => by
      rw [ENNReal.div_self (by simpa using hx) ENNReal.ofReal_ne_top, ENNReal.log_one]
  unfold spectralDmax
  rw [← h]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rcases le_or_gt (hρ.1.1.eigenvalues₀ i) 0 with hi | hi
    · simp [ENNReal.ofReal_of_nonpos hi]
    · exact (one _ hi).le
  · obtain ⟨i, hi⟩ := exists_eigenvalue_pos hρ
    exact (one _ hi).ge.trans (le_iSup (fun i => ENNReal.log
      (ENNReal.ofReal (hρ.1.1.eigenvalues₀ i) / ENNReal.ofReal (hρ.1.1.eigenvalues₀ i))) i)

/-! ### Satisfiability of the hypotheses -/

omit [DecidableEq n] in
/-- A state exists in every nonempty dimension. -/
theorem exists_isState [Nonempty n] : ∃ ρ : Matrix n n ℂ, IsState ρ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty n›
  exact ⟨pure (Pi.single i 1), isState_pure (by simp)⟩

/-- Two distinct pure states of a qubit. -/
theorem exists_distinct_pure : ∃ v w : Fin 2 → ℂ, dotProduct v (star v) = 1 ∧
    dotProduct w (star w) = 1 ∧ pure v ≠ pure w := by
  refine ⟨![1, 0], ![0, 1], by simp [dotProduct], by simp [dotProduct], fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  simp [pure, Matrix.vecMulVec_apply] at this

end ResetSpeedLimit
