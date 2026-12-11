import DivisibleIntrinsicTime.Cone

/-!
# Lindblad form gives GKSL generators

A map `L ρ = A ρ + ρ A* + ∑ⱼ Kⱼ ρ Kⱼ*` with `A + A* + ∑ⱼ Kⱼ* Kⱼ = 0` satisfies `IsGKSL`; the
textbook form `-i[H, ρ] + ∑ⱼ (Kⱼ ρ Kⱼ* - ½{Kⱼ* Kⱼ, ρ})` with Hermitian `H` is the case
`A = -i H - ½ ∑ⱼ Kⱼ* Kⱼ`. The Choi matrix of such a map is
`a ω* + ω b* + ∑ⱼ vⱼ vⱼ*` with `ω = ∑ eᵢ ⊗ eᵢ`, so on `x ⊥ ω` its quadratic form is `∑ⱼ |vⱼ* x|²`.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DivisibleIntrinsicTime

variable {d : ℕ}

/-- The unnormalised maximally entangled vector `∑ eᵢ ⊗ eᵢ`. -/
def omegaVec (d : ℕ) : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then 1 else 0

theorem mul_single_one_apply (A : Mat d) (a b k l : Fin d) :
    (A * single a b 1 : Mat d) k l = A k a * (if b = l then 1 else 0) := by
  rw [mul_apply]
  simp [single_apply, ite_and]

theorem single_one_mul_apply (B : Mat d) (a b k l : Fin d) :
    (single a b 1 * B : Mat d) k l = (if a = k then 1 else 0) * B b l := by
  rw [mul_apply]
  simp [single_apply, ite_and]

theorem mul_single_one_mul_apply (K B : Mat d) (a b k l : Fin d) :
    (K * single a b 1 * B : Mat d) k l = K k a * B b l := by
  rw [mul_apply]
  simp only [mul_single_one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp

theorem omegaVec_dotProduct (x : Fin d × Fin d → ℂ) :
    omegaVec d ⬝ᵥ x = ∑ i, x (i, i) := by
  simp only [dotProduct, omegaVec, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem dotProduct_omegaVec (x : Fin d × Fin d → ℂ) :
    star x ⬝ᵥ omegaVec d = star (∑ i, x (i, i)) := by
  rw [dotProduct_comm, omegaVec_dotProduct, star_sum]
  rfl

theorem quad_vecMulVec (u w x : Fin d × Fin d → ℂ) :
    star x ⬝ᵥ (vecMulVec u w *ᵥ x) = (star x ⬝ᵥ u) * (w ⬝ᵥ x) := by
  have e : vecMulVec u w *ᵥ x = (w ⬝ᵥ x) • u := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, dotProduct_smul, smul_eq_mul, mul_comm]

theorem star_dotProduct_eq (v x : Fin d × Fin d → ℂ) :
    star v ⬝ᵥ x = star (star x ⬝ᵥ v) := by
  simp [dotProduct, star_sum, mul_comm]

/-- The Lindblad form `A ρ + ρ A* + ∑ⱼ Kⱼ ρ Kⱼ*` with `A + A* + ∑ⱼ Kⱼ* Kⱼ = 0` is GKSL. -/
theorem isGKSL_of_form {m : ℕ} (A : Mat d) (K : Fin m → Mat d)
    (hA : A + Aᴴ + ∑ j, (K j)ᴴ * K j = 0) (L : Superop d)
    (hL : ∀ ρ, L ρ = A * ρ + ρ * Aᴴ + ∑ j, K j * ρ * (K j)ᴴ) : IsGKSL L := by
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun x hx => ?_⟩
  · have e : (L ρ).trace = ((A + Aᴴ + ∑ j, (K j)ᴴ * K j) * ρ).trace := by
      rw [hL]
      simp only [trace_add, trace_sum, add_mul, Finset.sum_mul]
      rw [trace_mul_comm ρ Aᴴ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_mul_cycle]
    rw [e, hA, zero_mul, trace_zero]
  · rw [hL, hL]
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_sum, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    abel
  · have hc : choi L = vecMulVec (fun p => A p.2 p.1) (omegaVec d) +
        vecMulVec (omegaVec d) (fun q => Aᴴ q.1 q.2) +
        ∑ j, vecMulVec (fun p => K j p.2 p.1) (star fun q => K j q.2 q.1) := by
      ext p q
      simp only [choi, of_apply, hL, Matrix.add_apply, Matrix.sum_apply, mul_single_one_apply,
        single_one_mul_apply, mul_single_one_mul_apply, vecMulVec_apply, omegaVec,
        Pi.star_apply, conjTranspose_apply]
    rw [hc, add_mulVec, add_mulVec, sum_mulVec, dotProduct_add, dotProduct_add, dotProduct_sum,
      quad_vecMulVec, quad_vecMulVec, omegaVec_dotProduct, dotProduct_omegaVec, hx, star_zero,
      mul_zero, zero_mul, zero_add, zero_add]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [quad_vecMulVec, star_dotProduct_eq (fun q => K j q.2 q.1) x]
    exact mul_star_self_nonneg _

/-- The textbook Lindblad form `-i[H, ρ] + ∑ⱼ (Kⱼ ρ Kⱼ* - ½{Kⱼ* Kⱼ, ρ})` with Hermitian `H` is
GKSL. -/
theorem isGKSL_lindblad {m : ℕ} (H : Mat d) (hH : H.IsHermitian) (K : Fin m → Mat d)
    (L : Superop d)
    (hL : ∀ ρ, L ρ = -Complex.I • (H * ρ - ρ * H) +
      ∑ j, (K j * ρ * (K j)ᴴ - (1 / 2 : ℂ) • ((K j)ᴴ * K j * ρ + ρ * ((K j)ᴴ * K j)))) :
    IsGKSL L := by
  set S : Mat d := ∑ j, (K j)ᴴ * K j with hSdef
  have hS : Sᴴ = S := by
    simp only [hSdef, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
  have hAH : (-Complex.I • H - (1 / 2 : ℂ) • S)ᴴ = Complex.I • H - (1 / 2 : ℂ) • S := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hH.eq, hS]
    congr 1
    · simp
    · congr 1; simp
  refine isGKSL_of_form (-Complex.I • H - (1 / 2 : ℂ) • S) K ?_ L ?_
  · rw [hAH, ← hSdef]
    module
  · intro ρ
    rw [hL, hAH]
    have e1 : S * ρ = ∑ j, (K j)ᴴ * K j * ρ := by rw [hSdef, Finset.sum_mul]
    have e2 : ρ * S = ∑ j, ρ * ((K j)ᴴ * K j) := by rw [hSdef, Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← e1, ← e2,
      sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module

end DivisibleIntrinsicTime
