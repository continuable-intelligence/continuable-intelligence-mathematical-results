import WeylDivisible.Weyl

/-! # GKSL generators -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-- Any finite index type may be used for the jump operators. -/
theorem isGKSL_of_fintype {ι : Type} [Fintype ι] {L : Superop} {H : M3} (hH : H.IsHermitian)
    (K : ι → M3) (h : ∀ ρ : M3, L ρ = -Complex.I • (H * ρ - ρ * H) +
      ∑ j, (K j * ρ * (K j)ᴴ - (1 / 2 : ℂ) • ((K j)ᴴ * K j * ρ + ρ * ((K j)ᴴ * K j)))) :
    IsGKSL L := by
  refine ⟨H, Fintype.card ι, fun j => K ((Fintype.equivFin ι).symm j), hH, fun ρ => ?_⟩
  rw [h ρ]
  congr 1
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm
    fun j => (K j * ρ * (K j)ᴴ - (1 / 2 : ℂ) • ((K j)ᴴ * K j * ρ + ρ * ((K j)ᴴ * K j)))).symm

/-- Without Hamiltonian. -/
theorem isGKSL_of_jumps {ι : Type} [Fintype ι] {L : Superop}
    (K : ι → M3) (h : ∀ ρ : M3, L ρ =
      ∑ j, (K j * ρ * (K j)ᴴ - (1 / 2 : ℂ) • ((K j)ᴴ * K j * ρ + ρ * ((K j)ᴴ * K j)))) :
    IsGKSL L :=
  isGKSL_of_fintype (H := 0) Matrix.isHermitian_zero K fun ρ => by rw [h ρ]; simp

theorem isGKSL_zero : IsGKSL 0 :=
  isGKSL_of_jumps (ι := Fin 0) (fun _ => 0) fun ρ => by simp

/-- A GKSL generator annihilates the trace. -/
theorem IsGKSL.trace_eq_zero {L : Superop} (hL : IsGKSL L) (ρ : M3) : (L ρ).trace = 0 := by
  obtain ⟨H, m, K, -, h⟩ := hL
  rw [h ρ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ,
    sub_self, smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_comm ρ ((K j)ᴴ * K j), Matrix.trace_mul_comm (K j * ρ) (K j)ᴴ,
    ← Matrix.mul_assoc, ← two_mul, smul_eq_mul]
  ring

/-- A GKSL generator preserves Hermitian conjugation. -/
theorem IsGKSL.conjTranspose {L : Superop} (hL : IsGKSL L) (ρ : M3) : L ρᴴ = (L ρ)ᴴ := by
  obtain ⟨H, m, K, hH, h⟩ := hL
  have half : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [h ρᴴ, h ρ, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, Matrix.conjTranspose_sum]
  congr 1
  · rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul, ← smul_neg, neg_sub]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, half, mul_assoc]
    rw [add_comm]

/-- The transition rate between orthogonal positive matrices is nonnegative. -/
theorem IsGKSL.rate_nonneg {L : Superop} (hL : IsGKSL L) {P Q : M3}
    (hP : Pᴴ * P = P) (hQ : Qᴴ * Q = Q) (hPQ : P * Q = 0) : 0 ≤ (Q * L P).trace.re := by
  obtain ⟨H, m, K, -, h⟩ := hL
  have hPh : Pᴴ = P := by
    rw [← hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQh : Qᴴ = Q := by
    rw [← hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : P * P = P := by rwa [hPh] at hP
  have hQQ : Q * Q = Q := by rwa [hQh] at hQ
  have hQP : Q * P = 0 := by
    have := congrArg Matrix.conjTranspose hPQ
    rwa [Matrix.conjTranspose_mul, hPh, hQh, Matrix.conjTranspose_zero] at this
  have e : (Q * L P).trace = ∑ j, ((Q * K j * P)ᴴ * (Q * K j * P)).trace := by
    have a1 : ∀ A : M3, (Q * (A * P)).trace = 0 := fun A => by
      rw [Matrix.trace_mul_comm, mul_assoc, hPQ, mul_zero, Matrix.trace_zero]
    have a2 : ∀ A : M3, (Q * (P * A)).trace = 0 := fun A => by
      rw [← mul_assoc, hQP, zero_mul, Matrix.trace_zero]
    rw [h P, mul_add, mul_smul_comm, mul_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_sub, a1, a2, sub_zero, smul_zero, zero_add, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, mul_smul_comm, mul_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      a1, a2, add_zero, smul_zero, sub_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hPh, hQh]
    calc (Q * (K j * P * (K j)ᴴ)).trace = (Q * K j * (P * P) * (K j)ᴴ * Q).trace := by
          rw [hPP, Matrix.trace_mul_comm _ Q]
          simp only [← mul_assoc, hQQ]
      _ = _ := by
          rw [show Q * K j * (P * P) * (K j)ᴴ * Q = (Q * K j * P) * (P * ((K j)ᴴ * Q)) by
            simp only [mul_assoc], Matrix.trace_mul_comm]
  rw [e, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end WeylDivisible
