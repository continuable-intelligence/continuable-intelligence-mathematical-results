import WeylDivisible.Witness

/-! # The main theorem -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-- The diagonal part. -/
noncomputable def dpart (A : M3) : M3 := Matrix.diagonal fun i => A i i

/-- `κ = τ (1 - τ) = 3τ - 1`. -/
noncomputable def kappa : ℝ := 3 * tau - 1

theorem tau_sq_complex : (tau : ℂ) ^ 2 = 1 - 2 * tau := by
  have := tau_sq
  exact_mod_cast this

theorem trace_three (A : M3) : A.trace = A 0 0 + A 1 1 + A 2 2 := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- On traceless matrices the witness scales the coherences and shifts the diagonal. -/
theorem witness_traceless {A : M3} (hA : A.trace = 0) : witness A =
    (2 * tau ^ 2 : ℂ) • (A - dpart A) -
      (kappa : ℂ) • Matrix.diagonal fun i => A (i + 1) (i + 1) := by
  have ht := tau_sq_complex
  have hk : (kappa : ℂ) = 3 * tau - 1 := by unfold kappa; push_cast; ring
  rw [trace_three] at hA
  rw [witness_apply, hk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dpart, show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl,
      show (1 + 1 : Fin 3) = 2 from rfl, show (2 + 1 : Fin 3) = 0 from rfl]
  · linear_combination (tau : ℂ) * hA + (tau * A 0 0 + A 1 1) * ht
  · linear_combination (tau : ℂ) * hA + (tau * A 1 1 + A 2 2) * ht
  · linear_combination (tau : ℂ) * hA + (tau * A 2 2 + A 0 0) * ht

/-- The inner product of the images of traceless matrices. -/
theorem witness_inner {A B : M3} (hA : A.trace = 0) (hB : B.trace = 0) :
    ((witness A)ᴴ * witness B).trace = (4 * tau ^ 4 : ℂ) * (Aᴴ * B).trace -
      (4 * tau ^ 4 - kappa ^ 2 : ℂ) * ((dpart A)ᴴ * B).trace := by
  rw [witness_traceless hA, witness_traceless hB]
  have hst : ∀ r : ℝ, (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dpart,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
  simp [hst, show (1 + 1 : Fin 3) = 2 from rfl, show (2 + 1 : Fin 3) = 0 from rfl]
  ring

theorem kappa_facts : 4 * tau ^ 4 - kappa ^ 2 ≠ 0 := by
  have h := tau_sq
  have h1 := two_tau_lt
  have h2 := tau_pos
  have : 4 * tau ^ 4 - kappa ^ 2 = 4 * (1 - 2 * tau) ^ 2 - (3 * tau - 1) ^ 2 := by
    rw [← h]; unfold kappa; ring
  rw [this]
  nlinarith

/-- The unitary image of a Weyl matrix, `V W V*`. -/
noncomputable def rot (V : M3) (k l : Fin 3) : M3 := V * weyl k l * Vᴴ

theorem rot_trace {V : M3} (hV : Vᴴ * V = 1) {k l : Fin 3} (h : ¬(k = 0 ∧ l = 0)) :
    (rot V k l).trace = 0 := by
  rw [rot, Matrix.trace_mul_comm, ← mul_assoc, hV, one_mul, trace_weyl h]

theorem rot_inner {V : M3} (hV : Vᴴ * V = 1) (k l k' l' : Fin 3) :
    ((rot V k l)ᴴ * rot V k' l').trace = if k = k' ∧ l = l' then 3 else 0 := by
  rw [← inner_weyl, rot, rot, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc (V * ((weyl k l)ᴴ * Vᴴ) * (V * weyl k' l' * Vᴴ)).trace
      = (V * ((weyl k l)ᴴ * (Vᴴ * V) * weyl k' l' * Vᴴ)).trace := by simp only [mul_assoc]
    _ = ((weyl k l)ᴴ * weyl k' l' * (Vᴴ * V)).trace := by
      rw [Matrix.trace_mul_comm, hV, mul_one, mul_assoc, mul_one]
      rw [mul_assoc, hV, mul_one]
    _ = _ := by rw [hV, mul_one]

theorem eq_zero_of_rot {V : M3} (hV : Vᴴ * V = 1) {A : M3}
    (h : ∀ k l, ((rot V k l)ᴴ * A).trace = 0) : A = 0 := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have h0 : Vᴴ * A * V = 0 := by
    refine eq_zero_of_orthogonal fun k l => ?_
    rw [← h k l, rot, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc ((weyl k l)ᴴ * (Vᴴ * A * V)).trace = (((weyl k l)ᴴ * Vᴴ * A) * V).trace := by
          simp only [mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
  calc A = V * (Vᴴ * A * V) * Vᴴ := by
        rw [show V * (Vᴴ * A * V) * Vᴴ = (V * Vᴴ) * A * (V * Vᴴ) by simp only [mul_assoc], hV',
          one_mul, mul_one]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

theorem dpart_inner (A B : M3) : ((dpart A)ᴴ * B).trace = (Aᴴ * dpart B).trace := by
  simp [dpart, Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]

theorem dpart_trace (A : M3) : (dpart A).trace = A.trace := by
  simp [dpart, Matrix.trace]

/-- Some nontrivial rotated Weyl matrix is diagonal, if the composition of the witness with the
rotation is diagonal in the Weyl basis. -/
theorem exists_diagonal {V : M3} (hV : Vᴴ * V = 1)
    (horth : ∀ k l k' l', ¬(k = 0 ∧ l = 0) → ¬(k' = 0 ∧ l' = 0) → ¬(k = k' ∧ l = l') →
      ((witness (rot V k l))ᴴ * witness (rot V k' l')).trace = 0) :
    ∃ k l, ¬(k = 0 ∧ l = 0) ∧ dpart (rot V k l) = rot V k l := by
  have hne : (4 * (tau : ℂ) ^ 4 - (kappa : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast kappa_facts
  have hd : ∀ k l k' l', ¬(k = 0 ∧ l = 0) → ¬(k' = 0 ∧ l' = 0) → ¬(k = k' ∧ l = l') →
      ((rot V k l)ᴴ * dpart (rot V k' l')).trace = 0 := by
    intro k l k' l' h h' hn
    have := horth k l k' l' h h' hn
    rw [witness_inner (rot_trace hV h) (rot_trace hV h'), rot_inner hV, if_neg hn, mul_zero,
      zero_sub, neg_eq_zero, dpart_inner] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  have h00 : rot V 0 0 = 1 := by rw [rot, weyl_zero, mul_one, mul_eq_one_comm.mp hV]
  -- some diagonal part does not vanish
  have hex : ∃ k l, ¬(k = 0 ∧ l = 0) ∧ dpart (rot V k l) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hZ : Z = 0 := by
      refine eq_zero_of_rot hV fun k l => ?_
      by_cases h : k = 0 ∧ l = 0
      · rw [h.1, h.2, h00, Matrix.conjTranspose_one, one_mul]
        have := trace_weyl (k := 0) (l := 1) (by simp)
        simpa [weyl] using this
      · have hz : dpart Z = Z := by simp [dpart, Z]
        rw [← hz, ← dpart_inner, hcon k l (fun h1 h2 => h ⟨h1, h2⟩)]
        simp
    have := Z_unitary
    rw [hZ, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨k, l, h, hD⟩ := hex
  refine ⟨k, l, h, ?_⟩
  set c := ((rot V k l)ᴴ * dpart (rot V k l)).trace / 3 with hc
  have hexp : dpart (rot V k l) = c • rot V k l := by
    rw [← sub_eq_zero]
    refine eq_zero_of_rot hV fun k' l' => ?_
    rw [mul_sub, Matrix.trace_sub, mul_smul_comm, Matrix.trace_smul, rot_inner hV]
    by_cases h0 : k' = 0 ∧ l' = 0
    · rw [h0.1, h0.2, h00, Matrix.conjTranspose_one, one_mul, dpart_trace, rot_trace hV h,
        if_neg (fun e => h ⟨e.1.symm, e.2.symm⟩), smul_zero, sub_zero]
    · by_cases he : k' = k ∧ l' = l
      · rw [if_pos he, he.1, he.2, hc, smul_eq_mul]
        ring
      · rw [if_neg he, hd k' l' k l h0 h he, smul_zero, sub_zero]
  have hdd : dpart (dpart (rot V k l)) = dpart (rot V k l) := by simp [dpart]
  have hds : dpart (c • rot V k l) = c • dpart (rot V k l) := by
    ext i j
    by_cases hij : i = j <;> simp [dpart, hij]
  have hc1 : c • dpart (rot V k l) = dpart (rot V k l) := by rw [← hds, ← hexp, hdd]
  have hc0 : c = 1 := by
    by_contra hcne
    have : (c - 1) • dpart (rot V k l) = 0 := by rw [sub_smul, one_smul, hc1, sub_self]
    exact (smul_eq_zero.mp this).elim (fun h => hcne (sub_eq_zero.mp h)) hD
  rw [hexp, hc0, one_smul]

/-- The cube of the witness on a traceless diagonal matrix of order three. -/
theorem witness_cube {A : M3} (hA : A.trace = 0) (hd : dpart A = A) (h3 : A * A * A = 1) :
    witness A * witness A * witness A = (-(kappa : ℂ) ^ 3) • (1 : M3) := by
  have hw : witness A = (-kappa : ℂ) • Matrix.diagonal fun i => A (i + 1) (i + 1) := by
    rw [witness_traceless hA, hd, sub_self, smul_zero, zero_sub, neg_smul]
  have hcube : ∀ i, A i i * A i i * A i i = 1 := by
    intro i
    rw [← hd] at h3
    simp only [dpart, Matrix.diagonal_mul_diagonal] at h3
    have := congrFun (congrFun h3 i) i
    simpa using this
  rw [hw, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [hcube, Matrix.diagonal_one]
  congr 1
  ring

/-- No eigenvalue with cube `-κ³` satisfies the quadratic inequalities. -/
theorem not_good {c : ℂ} (hc : c ^ 3 = -(kappa : ℂ) ^ 3) : ¬Good c := by
  have ht := tau_sq
  have h1 := two_tau_lt
  have h2 := tau_pos
  have hroot : c = -kappa ∨ c = -kappa * ω ∨ c = -kappa * ω ^ 2 := by
    have : (c + kappa) * ((c + kappa * ω) * (c + kappa * ω ^ 2)) = 0 := by
      linear_combination hc + (c ^ 2 * kappa + c * kappa ^ 2) * ω_sum +
        (kappa ^ 3 + c * kappa ^ 2) * ω_cube
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · rcases mul_eq_zero.mp h with h | h
      · right; left; linear_combination h
      · right; right; linear_combination h
  have hre : ∀ w : ℂ, (-(kappa : ℂ) * w).re = -kappa * w.re := by
    intro w; simp
  have hv : ∀ n w, ω ^ n * (-(kappa : ℂ) * w) = -(kappa : ℂ) * (ω ^ n * w) := by intros; ring
  have r1 := ω_re
  have r2 := ω_sq_re
  have r3 : (ω ^ 3).re = 1 := by rw [ω_cube]; simp
  have r4 : (ω ^ 4).re = -1 / 2 := by rw [ω_pow_four, r1]
  have hk : kappa = 3 * tau - 1 := rfl
  rintro ⟨g1, g2⟩
  rcases hroot with h | h | h
  · have e : c = -(kappa : ℂ) * ω ^ 0 := by rw [h]; ring
    rw [e] at g1 g2
    simp only [entry, hv, hre, ← pow_add] at g1 g2
    norm_num [r1, r2, hk] at g1 g2
    nlinarith
  · have e : c = -(kappa : ℂ) * ω ^ 1 := by rw [h]; ring
    rw [e] at g1 g2
    simp only [entry, hv, hre, ← pow_add] at g1 g2
    norm_num [r1, r2, r3, hk] at g1 g2
    nlinarith
  · rw [h] at g1 g2
    simp only [entry, hv, hre, ← pow_add] at g1 g2
    norm_num [r1, r2, r3, r4, hk] at g1 g2
    nlinarith

/-- No unitary rotation of the witness is Weyl-generated. -/
theorem witness_not_weylGenerated (U V : Matrix.unitaryGroup (Fin 3) ℂ) :
    ad U * witness * ad V ∉ weylGenerated := by
  intro hmem
  have hU : (U : M3)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hV : (V : M3)ᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  have hap : ∀ k l : Fin 3, (ad U * witness * ad V) (weyl k l) =
      (U : M3) * witness (rot V k l) * (U : M3)ᴴ := by
    intro k l
    rw [mul_app, mul_app, ad_apply, ad_apply, rot]
  have hwit : ∀ (k l : Fin 3) (c : ℂ), (ad U * witness * ad V) (weyl k l) = c • weyl k l →
      witness (rot V k l) = c • ((U : M3)ᴴ * weyl k l * U) := by
    intro k l c h
    rw [hap] at h
    calc witness (rot V k l) = ((U : M3)ᴴ * U) * witness (rot V k l) * ((U : M3)ᴴ * U) := by
          rw [hU, one_mul, mul_one]
      _ = (U : M3)ᴴ * ((U : M3) * witness (rot V k l) * (U : M3)ᴴ) * U := by
          simp only [mul_assoc]
      _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]
  have hU' : (U : M3) * (U : M3)ᴴ = 1 := mul_eq_one_comm.mp hU
  obtain ⟨k, l, h, hd⟩ := exists_diagonal hV (by
    intro k l k' l' h h' hn
    obtain ⟨c, hc, -⟩ := weylGenerated_eigen hmem h
    obtain ⟨c', hc', -⟩ := weylGenerated_eigen hmem h'
    rw [hwit k l c hc, hwit k' l' c' hc']
    have hr : ∀ i j, (U : M3)ᴴ * weyl i j * U = rot (U : M3)ᴴ i j := by
      intro i j; rw [rot, Matrix.conjTranspose_conjTranspose]
    rw [hr, hr, Matrix.conjTranspose_smul, smul_mul_smul_comm, Matrix.trace_smul,
      rot_inner (by rw [Matrix.conjTranspose_conjTranspose, hU']), if_neg hn, smul_zero])
  obtain ⟨c, hc, hgood⟩ := weylGenerated_eigen hmem h
  have hw3 : weyl k l * weyl k l * weyl k l = 1 := by rw [weyl_sq, weyl_unitary']
  have conj3 : ∀ A B : M3, A * B = 1 → ∀ W : M3, W * W * W = 1 →
      (B * W * A) * (B * W * A) * (B * W * A) = B * A := by
    intro A B hAB W hW
    calc (B * W * A) * (B * W * A) * (B * W * A) = B * (W * (A * B) * W * (A * B) * W) * A := by
          simp only [mul_assoc]
      _ = _ := by rw [hAB, mul_one, mul_one, hW, mul_one]
  have ha : rot V k l * rot V k l * rot V k l = 1 := by
    rw [rot, conj3 (V : M3)ᴴ V hV _ hw3, mul_eq_one_comm.mp hV]
  have hcube := witness_cube (rot_trace hV h) hd ha
  rw [hwit k l c hc, smul_mul_smul_comm, smul_mul_smul_comm,
    conj3 (U : M3) (U : M3)ᴴ hU' _ hw3, hU] at hcube
  have h00 := congrFun (congrFun hcube 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact not_good (by rw [← h00]; ring) hgood

theorem main : Statement :=
  ⟨witness, isWeylDiagonal_witness, witness_mem_divisible, witness_not_weylGenerated⟩

end WeylDivisible
