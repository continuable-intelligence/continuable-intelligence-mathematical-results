import WeylDivisible.Main

/-! # Two remarks: the role of the unitary freedom, and time-independent generators -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-! ### Without the unitary freedom the question is trivial -/

/-- The Hamiltonian `-(2π/3) diag(0, 1, 2)`. -/
noncomputable def clockH : M3 := Matrix.diagonal fun j => -(2 * Real.pi / 3 * (j : ℕ) : ℂ)

noncomputable def clockL : Superop :=
  LinearMap.toContinuousLinearMap
    ((-Complex.I) • (LinearMap.mulLeft ℂ clockH - LinearMap.mulRight ℂ clockH))

theorem clockL_apply (ρ : M3) : clockL ρ = -Complex.I • (clockH * ρ - ρ * clockH) := rfl

theorem isGKSL_clockL : IsGKSL clockL := by
  refine isGKSL_of_fintype (ι := Fin 0) (H := clockH) ?_ (fun _ => 0) fun ρ => ?_
  · rw [Matrix.IsHermitian, clockH, Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    simp [Pi.star_apply, Complex.conj_ofReal]
  · rw [clockL_apply]
    simp

theorem clockL_unit (a b : Fin 3) : clockL (unit a b) =
    (2 * Real.pi * Complex.I / 3 * ((a : ℕ) - (b : ℕ)) : ℂ) • unit a b := by
  rw [clockL_apply]
  ext i j
  simp only [unit, clockH, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.single_apply, smul_eq_mul]
  by_cases h : a = i ∧ b = j
  · rw [if_pos h, h.1, h.2]
    ring
  · rw [if_neg h]
    ring

theorem ω_pow_eq (n : ℕ) : ω ^ n = Complex.exp (2 * Real.pi * Complex.I / 3 * n) := by
  rw [ω, ← Complex.exp_nat_mul, mul_comm]

theorem exp_clockL : NormedSpace.exp clockL = ad Z := by
  ext1 ρ
  have hb : ∀ a b : Fin 3, NormedSpace.exp clockL (unit a b) = ad Z (unit a b) := by
    intro a b
    rw [exp_apply_eigen (clockL_unit a b), ad_apply]
    ext i j
    simp only [unit, Z, Matrix.smul_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.single_apply, smul_eq_mul, Pi.star_apply]
    by_cases h : a = i ∧ b = j
    · rw [if_pos h, h.1, h.2, mul_sub, Complex.exp_sub, ← ω_pow_eq, ← ω_pow_eq]
      have hb0 : ω ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (ω_primitive.ne_zero (by norm_num))
      have hb1 : ω ^ (j : ℕ) * star (ω ^ (j : ℕ)) = 1 := by
        rw [star_pow, ← mul_pow, ω_mul_conj, one_pow]
      rw [div_mul_eq_mul_div, div_eq_iff hb0]
      linear_combination (-ω ^ (i : ℕ)) * hb1
    · rw [if_neg h]
      ring
  have hρ : ρ = ∑ a, ∑ b, ρ a b • unit a b := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
    simp [unit]
  rw [hρ]
  simp only [map_sum, map_smul, hb]

/-- A Weyl conjugation is divisible (a unitary evolution) and is not Weyl-generated, so without
the freedom of unitary conjugations the question is trivial. -/
theorem ad_Z_divisible_not_generated : ad Z ∈ divisible ∧ ad Z ∉ weylGenerated := by
  refine ⟨⟨[clockL], by simpa using isGKSL_clockL, by simp [exp_clockL]⟩, fun h => ?_⟩
  obtain ⟨c, hc, hg⟩ := weylGenerated_eigen h (k := 1) (l := 0) (by simp)
  have e1 : ad Z (weyl 1 0) = ω • weyl 1 0 := by
    rw [ad_apply, Z_mul_weyl, smul_mul_assoc, mul_assoc, Z_unitary, mul_one]
    simp
  have hcω : c = ω := by
    rw [e1] at hc
    have := congrFun (congrFun hc 1) 0
    simpa [weyl_entry] using this.symm
  have h1 := hg.1
  rw [hcω] at h1
  have r3 : (ω ^ 3).re = 1 := by rw [ω_cube]; simp
  simp only [entry, ← pow_succ] at h1
  norm_num [ω_re, ω_sq_re, r3] at h1

/-! ### The witness is not Markovian, even with a generator without symmetry -/

theorem kappa_pos : 0 < kappa := by
  have := tau_sq
  have := tau_pos
  unfold kappa
  nlinarith

/-- Traceless eigenvectors of the witness for an eigenvalue other than `2τ²` are diagonal. -/
theorem eigen_diagonal {A : M3} {c : ℂ} (hA : A.trace = 0) (hc : (2 * tau ^ 2 : ℂ) - c ≠ 0)
    (h : witness A = c • A) :
    (∀ i j, i ≠ j → A i j = 0) ∧ ∀ i, -(kappa : ℂ) * A (i + 1) (i + 1) = c * A i i := by
  rw [witness_traceless hA] at h
  constructor
  · intro i j hij
    have := congrFun (congrFun h i) j
    simp only [dpart, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
      smul_eq_mul, sub_zero, mul_zero] at this
    have h0 : ((2 * tau ^ 2 : ℂ) - c) * A i j = 0 := by linear_combination this
    exact (mul_eq_zero.mp h0).resolve_left hc
  · intro i
    have := congrFun (congrFun h i) i
    simp only [dpart, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul, sub_self, mul_zero, zero_sub] at this
    linear_combination this

theorem witness_one : witness 1 = 1 := by
  have ht := tau_sq_complex
  rw [witness_apply]
  simp only [Matrix.one_apply_eq, Matrix.diagonal_one]
  rw [← add_smul, ← add_smul, ← add_smul]
  have : (2 * tau ^ 2 + (tau ^ 3 + tau + tau ^ 2) : ℂ) = 1 := by
    linear_combination (tau + 1 : ℂ) * ht
  rw [this, one_smul]

theorem eq_smul_Z {B : M3} (o : ∀ i j, i ≠ j → B i j = 0)
    (d0 : B (0 + 1) (0 + 1) = ω * B 0 0) (d1 : B (1 + 1) (1 + 1) = ω * B 1 1) :
    B = B 0 0 • Z := by
  simp only [zero_add, show (1 + 1 : Fin 3) = 2 from rfl] at d0 d1
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp [Z]
    · simp [Z, d0, mul_comm]
    · simp [Z, d1, d0]
      ring
  · rw [o i j hij]
    simp [Z, hij]

/-- The witness is not the exponential of any GKSL generator. -/
theorem not_markovian {L : Superop} (hL : IsGKSL L) : NormedSpace.exp L ≠ witness := by
  intro he
  have h1 := two_tau_lt
  have h2 := tau_pos
  have hκ := kappa_pos
  have hcomm : ∀ A, witness (L A) = L (witness A) := by
    intro A
    let _ : NormedAlgebra ℚ Superop := NormedAlgebra.restrictScalars ℚ ℂ Superop
    have : Commute L (NormedSpace.exp L) := (Commute.refl L).exp_right
    rw [he] at this
    exact (congrArg (fun S : Superop => S A) this.eq).symm
  have hk0 : (kappa : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hk3 : (kappa : ℂ) ^ 3 + 1 ≠ 0 := by
    have : kappa ^ 3 + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have hne1 : (2 * tau ^ 2 : ℂ) - 1 ≠ 0 := by
    have : 2 * tau ^ 2 - 1 ≠ 0 := by
      rw [tau_sq]
      have := tau_sq
      nlinarith
    exact_mod_cast this
  have hL1 : L 1 = 0 := by
    obtain ⟨o, d⟩ := eigen_diagonal (hL.trace_eq_zero 1) (c := 1) hne1
      (by rw [hcomm, witness_one, one_smul])
    have d0 := d 0
    have d1 := d 1
    have d2 := d 2
    simp only [zero_add, show (1 + 1 : Fin 3) = 2 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl, one_mul] at d0 d1 d2
    have h0 : ((kappa : ℂ) ^ 3 + 1) * L 1 0 0 = 0 := by
      linear_combination -d0 + kappa * d1 - kappa ^ 2 * d2
    have z0 : L 1 0 0 = 0 := (mul_eq_zero.mp h0).resolve_left hk3
    have z2 : L 1 2 2 = 0 := by linear_combination -d2 - (kappa : ℂ) * z0
    have z1 : L 1 1 1 = 0 := by linear_combination -d1 - (kappa : ℂ) * z2
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      exacts [z0, z1, z2]
    · exact o i j hij
  have hZt : Z.trace = 0 := by
    have := trace_weyl (k := 0) (l := 1) (by simp)
    simpa [weyl] using this
  have hZ : witness Z = (-(kappa : ℂ) * ω) • Z := by
    rw [witness_traceless hZt]
    have hd : dpart Z = Z := by simp [dpart, Z]
    rw [hd, sub_self, smul_zero, zero_sub]
    ext i j
    by_cases hij : i = j
    · subst hij
      have := ω_cube
      fin_cases i <;> simp [Z, show (1 + 1 : Fin 3) = 2 from rfl,
        show (2 + 1 : Fin 3) = 0 from rfl]
      · ring
      · linear_combination (-kappa : ℂ) * this
    · simp [Z, hij]
  have hneω : (2 * tau ^ 2 : ℂ) - -(kappa : ℂ) * ω ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have e : ((2 * tau ^ 2 : ℂ) - -(kappa : ℂ) * ω).im = kappa * ω.im := by
      have : (2 * tau ^ 2 : ℂ) = ((2 * tau ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.sub_im, Complex.ofReal_im, ← Complex.ofReal_neg, Complex.im_ofReal_mul]
      ring
    rw [e, Complex.zero_im] at hi
    have hsq := ω_im_sq
    rcases mul_eq_zero.mp hi with h' | h'
    · exact hκ.ne' h'
    · rw [h'] at hsq
      norm_num at hsq
  obtain ⟨o, d⟩ := eigen_diagonal (hL.trace_eq_zero Z) hneω (by rw [hcomm, hZ, map_smul])
  have dd : ∀ i, L Z (i + 1) (i + 1) = ω * L Z i i := fun i =>
    mul_left_cancel₀ (neg_ne_zero.mpr hk0) (by rw [d i]; ring)
  have hLZ : L Z = L Z 0 0 • Z := eq_smul_Z o (dd 0) (dd 1)
  have hw : weyl 0 1 = Z := by simp [weyl]
  have hZ2 : Z * Z = Zᴴ := by
    have := weyl_sq 0 1
    rwa [hw] at this
  have hcone := hL.mem_cone hL1 Z_unitary hZ2 hZt hLZ
  have hexp := exp_apply_eigen hLZ
  rw [he, hZ] at hexp
  have h00 : -(kappa : ℂ) * ω = Complex.exp (L Z 0 0) := by
    have := congrFun (congrFun hexp 0) 0
    have z00 : Z 0 0 = 1 := by simp [Z]
    simpa only [Matrix.smul_apply, z00, smul_eq_mul, mul_one] using this
  refine not_good (c := Complex.exp (L Z 0 0)) ?_ (entry_exp hcone)
  rw [← h00]
  linear_combination (-(kappa : ℂ) ^ 3) * ω_cube

end WeylDivisible
