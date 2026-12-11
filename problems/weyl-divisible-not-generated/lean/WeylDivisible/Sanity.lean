import WeylDivisible.Generators

/-! # Checks of the definitions -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-- Covariance for the two generators implies covariance for all Weyl matrices. -/
theorem IsWeylCovariant.commute_weyl {T : Superop} (hT : IsWeylCovariant T) (k l : Fin 3) :
    Commute T (ad (weyl k l)) := by
  rw [weyl, ad_mul, ad_pow, ad_pow]
  exact (hT.1.pow_right _).mul_right (hT.2.pow_right _)

theorem isWeylCovariant_ad_weyl (k l : Fin 3) : IsWeylCovariant (ad (weyl k l)) := by
  have hω : ∀ n : ℕ, ω ^ n * star (ω ^ n) = 1 := fun n => by
    rw [star_pow, ← mul_pow, ω_mul_conj, one_pow]
  constructor
  · rw [Commute, SemiconjBy, ← ad_mul, ← ad_mul, weyl_mul_X, ad_smul, hω, one_smul]
  · rw [Commute, SemiconjBy, ← ad_mul, ← ad_mul, Z_mul_weyl, ad_smul, hω, one_smul]

theorem IsWeylCovariant.add {S T : Superop} (hS : IsWeylCovariant S) (hT : IsWeylCovariant T) :
    IsWeylCovariant (S + T) :=
  ⟨hS.1.add_left hT.1, hS.2.add_left hT.2⟩

theorem IsWeylCovariant.smul {T : Superop} (hT : IsWeylCovariant T) (c : ℂ) :
    IsWeylCovariant (c • T) :=
  ⟨hT.1.smul_left c, hT.2.smul_left c⟩

theorem isWeylCovariant_one : IsWeylCovariant 1 := ⟨Commute.one_left _, Commute.one_left _⟩

/-- Nonnegative rates of Weyl jumps give a Weyl-covariant GKSL generator. -/
theorem weylDissipator (q : Fin 3 → Fin 3 → ℝ) (hq : ∀ k l, 0 ≤ q k l) :
    IsGKSL (∑ k, ∑ l, (q k l : ℂ) • (ad (weyl k l) - 1)) ∧
      IsWeylCovariant (∑ k, ∑ l, (q k l : ℂ) • (ad (weyl k l) - 1)) := by
  constructor
  · refine isGKSL_of_jumps (ι := Fin 3 × Fin 3)
      (fun g => ((Real.sqrt (q g.1 g.2) : ℝ) : ℂ) • weyl g.1 g.2) fun ρ => ?_
    rw [Fintype.sum_prod_type]
    simp only [sum_app]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hs : ((Real.sqrt (q k l) : ℝ) : ℂ) * ((Real.sqrt (q k l) : ℝ) : ℂ) = (q k l : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq k l)]
    have hst : star ((Real.sqrt (q k l) : ℝ) : ℂ) = ((Real.sqrt (q k l) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    simp only [Matrix.conjTranspose_smul, hst, smul_mul_assoc, mul_smul_comm, smul_smul, hs,
      weyl_unitary', one_mul, mul_one, smul_app,
      sub_app, ad_apply, one_app]
    module
  · have h : ∀ k l, IsWeylCovariant ((q k l : ℂ) • (ad (weyl k l) - 1)) := fun k l => by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (1 : Superop)]
      exact ((isWeylCovariant_ad_weyl k l).add (isWeylCovariant_one.smul _)).smul _
    exact ⟨Commute.sum_left _ _ _ fun k _ => Commute.sum_left _ _ _ fun l _ => (h k l).1,
      Commute.sum_left _ _ _ fun k _ => Commute.sum_left _ _ _ fun l _ => (h k l).2⟩

/-- The exponential of one generator is a finite product of exponentials. -/
theorem exp_mem_expProducts {S : Set Superop} {L : Superop} (hL : L ∈ S) :
    NormedSpace.exp L ∈ expProducts S :=
  ⟨[L], by simpa using hL, by simp⟩

theorem one_mem_expProducts (S : Set Superop) : 1 ∈ expProducts S := ⟨[], by simp, by simp⟩

theorem one_mem_divisible : 1 ∈ divisible := one_mem_expProducts _

/-- The identity channel lies in the Weyl-generated class. -/
theorem one_mem_weylGenerated : 1 ∈ weylGenerated := subset_closure (one_mem_expProducts _)

/-- The completely depolarizing channel `ρ ↦ (tr ρ / 3) 1`. -/
noncomputable def depolarizing : Superop :=
  LinearMap.toContinuousLinearMap
    (((1 / 3 : ℂ) • Matrix.traceLinearMap (Fin 3) ℂ ℂ).smulRight (1 : M3))

theorem depolarizing_apply (ρ : M3) : depolarizing ρ = (ρ.trace / 3) • (1 : M3) := by
  simp [depolarizing, div_eq_inv_mul]

theorem depolarizing_idempotent : depolarizing * depolarizing = depolarizing := by
  ext1 ρ
  rw [mul_app, depolarizing_apply, depolarizing_apply, Matrix.trace_smul, Matrix.trace_one]
  simp

theorem isWeylCovariant_depolarizing : IsWeylCovariant depolarizing := by
  have h : ∀ A : M3, A * Aᴴ = 1 → Commute depolarizing (ad A) := fun A hA => by
    change depolarizing * ad A = ad A * depolarizing
    ext1 ρ
    rw [mul_app, mul_app, ad_apply, depolarizing_apply, depolarizing_apply, ad_apply,
      Matrix.trace_mul_comm, ← mul_assoc, mul_eq_one_comm.mp hA, one_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, hA]
  exact ⟨h X X_unitary, h Z Z_unitary⟩

/-- `depolarizing - 1` is a GKSL generator with jump operators `3^{-1/2} |i><j|`. -/
theorem isGKSL_depolarizing : IsGKSL (depolarizing - 1) := by
  refine isGKSL_of_jumps (ι := Fin 3 × Fin 3)
    (fun g => ((Real.sqrt (1 / 3) : ℝ) : ℂ) • Matrix.single g.1 g.2 (1 : ℂ)) fun ρ => ?_
  have hs : ((Real.sqrt (1 / 3) : ℝ) : ℂ) * ((Real.sqrt (1 / 3) : ℝ) : ℂ) = 1 / 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hst : star ((Real.sqrt (1 / 3) : ℝ) : ℂ) = ((Real.sqrt (1 / 3) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [sub_app, depolarizing_apply, one_app]
  simp only [Matrix.conjTranspose_smul, hst, smul_mul_assoc, mul_smul_comm, smul_smul, hs,
    Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.single_apply, Matrix.mul_apply, Matrix.trace] <;> ring

/-- The completely depolarizing channel lies in the closure: it is the limit of
`exp (t (depolarizing - 1))`. -/
theorem depolarizing_mem_weylGenerated : depolarizing ∈ weylGenerated := by
  let _ : NormedAlgebra ℚ Superop := NormedAlgebra.restrictScalars ℚ ℂ Superop
  have hQ : (1 - depolarizing) * (1 - depolarizing) = 1 - depolarizing := by
    rw [mul_sub, mul_one, sub_mul, one_mul, depolarizing_idempotent, sub_self, sub_zero]
  have hmem : ∀ n : ℕ, 1 + (Complex.exp (-(n : ℂ)) - 1) • (1 - depolarizing) ∈
      expProducts {L | IsGKSL L ∧ IsWeylCovariant L} := by
    intro n
    have hcov : IsWeylCovariant (depolarizing - 1) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (1 : Superop)]
      exact isWeylCovariant_depolarizing.add (isWeylCovariant_one.smul _)
    refine ⟨List.replicate n (depolarizing - 1), ?_, ?_⟩
    · intro L hL
      rw [List.eq_of_mem_replicate hL]
      exact ⟨isGKSL_depolarizing, hcov⟩
    · rw [List.map_replicate, List.prod_replicate, ← NormedSpace.exp_nsmul n (depolarizing - 1),
        ← exp_smul_idempotent hQ]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ]
      module
  have hlim : Filter.Tendsto
      (fun n : ℕ => 1 + (Complex.exp (-(n : ℂ)) - 1) • (1 - depolarizing)) Filter.atTop
      (nhds (1 + ((0 : ℂ) - 1) • (1 - depolarizing))) := by
    refine tendsto_const_nhds.add (Filter.Tendsto.smul_const (Filter.Tendsto.sub_const ?_ _) _)
    have h : (fun n : ℕ => Complex.exp (-(n : ℂ))) = fun n : ℕ =>
        ((Real.exp (-(n : ℝ)) : ℝ) : ℂ) := by
      funext n; push_cast; rfl
    rw [h, ← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp
      ((Real.tendsto_exp_neg_atTop_nhds_zero).comp tendsto_natCast_atTop_atTop)
  have e : 1 + ((0 : ℂ) - 1) • (1 - depolarizing) = depolarizing := by module
  rw [e] at hlim
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- The identity is a Weyl-diagonal channel. -/
theorem isWeylDiagonal_one : IsWeylDiagonal 1 := by
  refine ⟨fun k l => if k = 0 ∧ l = 0 then 1 else 0, fun k l => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [Fin.sum_univ_three]
    simp [show (2 : Fin 3) ≠ 0 by decide]
  · ext1 ρ
    simp [Fin.sum_univ_three, weyl]

/-- Nonnegative multiples of GKSL generators are GKSL generators. -/
theorem IsGKSL.smul {L : Superop} (hL : IsGKSL L) {r : ℝ} (hr : 0 ≤ r) : IsGKSL ((r : ℂ) • L) := by
  obtain ⟨H, m, K, hH, h⟩ := hL
  have hs : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  have hst : ∀ r : ℝ, star ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := fun r => Complex.conj_ofReal _
  refine ⟨(r : ℂ) • H, m, fun j => ((Real.sqrt r : ℝ) : ℂ) • K j, ?_, fun ρ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hst, hH.eq]
  · rw [smul_app, h ρ, smul_add, Finset.smul_sum]
    simp only [Matrix.conjTranspose_smul, hst, smul_mul_assoc, mul_smul_comm, smul_smul, hs]
    congr 1
    · module
    · refine Finset.sum_congr rfl fun j _ => ?_
      module

/-- Every element of `divisible` is a product of exponentials of GKSL generators which are
arbitrarily close to the identity. -/
theorem divisible_fine {T : Superop} (hT : T ∈ divisible) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List Superop, (∀ L ∈ l, IsGKSL L ∧ ‖NormedSpace.exp L - 1‖ ≤ ε) ∧
      T = (l.map NormedSpace.exp).prod := by
  let _ : NormedAlgebra ℚ Superop := NormedAlgebra.restrictScalars ℚ ℂ Superop
  obtain ⟨s, hs, rfl⟩ := hT
  induction s with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons L s ih =>
    obtain ⟨l, hl, e⟩ := ih fun L' h' => hs L' (List.mem_cons_of_mem _ h')
    obtain ⟨n, hn⟩ : ∃ n : ℕ,
        ‖NormedSpace.exp (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • L) - 1‖ < ε := by
      have hc : Continuous fun x : ℝ => NormedSpace.exp ((x : ℂ) • L) :=
        exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
      have hg : Continuous fun x : ℝ => ‖NormedSpace.exp ((x : ℂ) • L) - 1‖ :=
        (hc.sub continuous_const).norm
      have h0 : ‖NormedSpace.exp (((0 : ℝ) : ℂ) • L) - 1‖ < ε := by
        have hz : (((0 : ℝ) : ℂ) • L) = 0 := by rw [Complex.ofReal_zero]; exact zero_smul ℂ L
        rw [hz, NormedSpace.exp_zero, sub_self, norm_zero]
        exact hε
      have hev := (hg.tendsto 0).eventually (gt_mem_nhds h0)
      exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hev).exists
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hM := (hs L List.mem_cons_self).smul (r := 1 / ((n : ℝ) + 1)) (by positivity)
    have e2 : (n + 1) • ((((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) • L) = L := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      push_cast
      rw [mul_one_div_cancel hn1, one_smul]
    generalize ((((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) • L) = M at hn hM e2
    have e3 : NormedSpace.exp L = NormedSpace.exp M ^ (n + 1) := by
      rw [← e2]; exact NormedSpace.exp_nsmul (n + 1) M
    refine ⟨List.replicate (n + 1) M ++ l, fun L' h' => ?_, ?_⟩
    · rcases List.mem_append.mp h' with h | h
      · rw [List.eq_of_mem_replicate h]
        exact ⟨hM, le_of_lt hn⟩
      · exact hl L' h
    · rw [List.map_append, List.prod_append, ← e, List.map_cons, List.prod_cons,
        List.map_replicate, List.prod_replicate, e3]

end WeylDivisible
